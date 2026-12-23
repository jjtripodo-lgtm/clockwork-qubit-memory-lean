module

public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.FinCases

@[expose] public section
set_option autoImplicit false

namespace ClockworkTransport
open scoped BigOperators
variable {A I V : Type*} [Fintype I] [AddCommGroup V] [Module ℝ V]
def suffixFunctional (M : A → V →ₗ[ℝ] V) (mass : V →ₗ[ℝ] ℝ) :
    List A → V →ₗ[ℝ] ℝ
  | [] => mass
  | a::w => (suffixFunctional M mass w).comp (M a)

def clockedLaw (K : ℕ → I → A → I → ℝ) :
    List A → ℕ → I → ℝ
  | [], _, _ => 1
  | a::w, t, i => ∑ j, K t i a j * clockedLaw K w (t+1) j
end ClockworkTransport

namespace ClockworkUpper
open scoped BigOperators
open Real Matrix
abbrev V := Fin 3 → ℝ

abbrev Symbol := Bool ⊕ (Fin 12 × Fin 12)

noncomputable def mass : V →ₗ[ℝ] ℝ := LinearMap.proj 0

noncomputable def v3 (m x y : ℝ) : V := ![m,x,y]

noncomputable def prepareAngle (i : Fin 12) : ℝ := 2*π*(i.val:ℝ)/12

noncomputable def prep (i : Fin 12) : V :=
  v3 1 ((2/5)*cos (prepareAngle i)) ((2/5)*sin (prepareAngle i))

noncomputable def readout (k : Fin 12) : V →ₗ[ℝ] ℝ :=
  LinearMap.proj 0 - cos (prepareAngle k) • LinearMap.proj 1 -
    sin (prepareAngle k) • LinearMap.proj 2

noncomputable def rotor (α : ℝ) : V →ₗ[ℝ] V where
  toFun v := v3 (v 0) (cos (2*π*α)*v 1 - sin (2*π*α)*v 2)
    (sin (2*π*α)*v 1 + cos (2*π*α)*v 2)
  map_add' u v := by
    funext i
    fin_cases i <;> simp [v3] <;> ring
  map_smul' r v := by
    funext i
    fin_cases i <;> simp [v3] <;> ring

noncomputable def channel (q α : ℝ) : Symbol → V →ₗ[ℝ] V :=
  fun a => match a with
  | .inl false => (q/2) • LinearMap.id
  | .inl true => (q/2) • rotor α
  | .inr (k,i) => ((1-q)/144) • (readout k).smulRight (prep i)

noncomputable def record (q α : ℝ) (N : ℕ) (w : Fin N → Symbol) : ℝ :=
  ClockworkTransport.suffixFunctional (channel q α) mass (List.ofFn w) (v3 1 0 0)

noncomputable def chronologicalCut (q α : ℝ) (t s : ℕ) :
    Matrix (Fin t → Symbol) (Fin s → Symbol) ℝ :=
  fun w z => ClockworkTransport.suffixFunctional (channel q α) mass
    (List.ofFn w ++ List.ofFn z) (v3 1 0 0)
end ClockworkUpper

namespace ClockworkCohorts
open scoped BigOperators
variable {A I : Type*} [Fintype A] [Fintype I]
noncomputable def mixtureLaw (K : ℕ → I → A → I → ℝ) (μ : I→ℝ)
    (N : ℕ) (w : Fin N → A) : ℝ :=
  ∑ j,μ j * ClockworkTransport.clockedLaw K (List.ofFn w) 0 j
end ClockworkCohorts

namespace ClockworkPhysical
open Matrix Complex Real ClockworkUpper
open scoped ComplexConjugate Matrix
abbrev Q := Matrix (Fin 2) (Fin 2) ℂ
open ClockworkUpper

noncomputable def bloch (v : V) : Q :=
  ![![(v 0:ℂ)/2, ((v 1:ℂ)-Complex.I*(v 2:ℂ))/2],
    ![((v 1:ℂ)+Complex.I*(v 2:ℂ))/2, (v 0:ℂ)/2]]

noncomputable def phase (θ : ℝ) : ℂ := (Real.cos θ:ℂ)+Complex.I*(Real.sin θ:ℂ)

noncomputable def U (α : ℝ) : Q :=
  diagonal ![1, phase (2*Real.pi*α)]

noncomputable def ket (θ : ℝ) (b : Bool) : Fin 2 → ℂ :=
  ![1, if b then phase θ else -phase θ]

noncomputable def outer (u v : Fin 2 → ℂ) : Q :=
  fun i j => u i * (starRingEnd ℂ) (v j)

noncomputable def plusKet (i : Fin 12) := ket (prepareAngle i) true

noncomputable def minusKet (i : Fin 12) := ket (prepareAngle i) false

noncomputable def kraus (q α : ℝ) (a : Symbol) (b : Bool) : Q :=
  match a with
  | .inl false => if b then (Real.sqrt (q/2):ℂ) • (1:Q) else 0
  | .inl true => if b then (Real.sqrt (q/2):ℂ) • U α else 0
  | .inr (k,i) => (Real.sqrt (((1-q)/144)*(if b then 7/20 else 3/20)):ℂ) •
      outer (ket (prepareAngle i) b) (minusKet k)

noncomputable def physicalMap (q α : ℝ) (a : Symbol) (X : Q) : Q :=
  kraus q α a false * X * (kraus q α a false)ᴴ +
    kraus q α a true * X * (kraus q α a true)ᴴ

noncomputable def effect (q α : ℝ) (a : Symbol) : Q :=
  (kraus q α a false)ᴴ*kraus q α a false +
  (kraus q α a true)ᴴ*kraus q α a true

noncomputable def liftK {A : Type*} [Fintype A] [DecidableEq A] (M : Q) :
    Matrix (Fin 2 × A) (Fin 2 × A) ℂ :=
  fun i j => M i.1 j.1 * if i.2=j.2 then 1 else 0

noncomputable def quantumWord (q α : ℝ) : List Symbol → Q → Q
  | [], X => X
  | a::w,X => quantumWord q α w (physicalMap q α a X)
end ClockworkPhysical

namespace ClockworkHeadline
open ClockworkUpper ClockworkTransport ClockworkCohorts ClockworkPhysical Matrix
open scoped BigOperators Matrix ComplexOrder
noncomputable def α : ℝ := (Real.sqrt 5-1)/2

noncomputable def q : ℝ := 1/2

def IsGenerator {I : Type*} [Fintype I] (K : ℕ → I → Symbol → I → ℝ) (μ : I → ℝ) : Prop :=
  (∀ t i a j, 0≤K t i a j) ∧
  (∀ t i, ∑ a,∑ j,K t i a j=1) ∧
  (∀ i,0≤μ i) ∧ (∑ i,μ i=1)

noncomputable def P (N : ℕ) (w : Fin N→Symbol) : ℝ := record q α N w

def ExactWidth (m N : ℕ) : Prop :=
  ∃ K : ℕ→Fin m→Symbol→Fin m→ℝ, ∃ μ : Fin m→ℝ,
    IsGenerator K μ ∧ ∀ w : Fin N→Symbol, mixtureLaw K μ N w=P N w

def ApproxWidth (ε : ℝ) (m N : ℕ) : Prop :=
  ∃ K : ℕ→Fin m→Symbol→Fin m→ℝ, ∃ μ : Fin m→ℝ,
    IsGenerator K μ ∧ (1/2:ℝ)*(∑ w:Fin N→Symbol, |P N w-mixtureLaw K μ N w|)≤ε

def CutRankThree : Prop :=
  ∀ t s:ℕ,
    (chronologicalCut q α (t+1) (s+1)).rank = 3 ∧
    (∃ L : Matrix (Fin (t+1) → Symbol) (Fin 3) ℝ,
      ∃ R : Matrix (Fin 3) (Fin (s+1) → Symbol) ℝ,
       (∀ w i, 0 ≤ L w i) ∧ (∀ i z, 0 ≤ R i z) ∧
       chronologicalCut q α (t+1) (s+1) = L*R) ∧
    ∀ (m : ℕ) (L : Matrix (Fin (t+1) → Symbol) (Fin m) ℝ)
      (R : Matrix (Fin m) (Fin (s+1) → Symbol) ℝ),
      chronologicalCut q α (t+1) (s+1) = L*R → 3 ≤ m

def ExactRate : Prop :=
  (∃ C : ℝ,0<C ∧ ∀ N : ℕ,0<N→∃ m : ℕ,0<m ∧ (m:ℝ)^3≤C*N ∧ ExactWidth m N) ∧
  (∃ C : ℝ,0<C ∧ ∀ m N:ℕ,ExactWidth m N→(N:ℝ)≤C*(m:ℝ)^3)

def FixedRate : Prop :=
  ∀ ε:ℝ,0<ε→ε<1→
    (∃ C:ℝ,0<C ∧ ∀ N:ℕ,0<N→∃ m:ℕ,0<m ∧ (m:ℝ)^3≤C*Real.log ((N:ℝ)+2) ∧ ApproxWidth ε m N) ∧
    (∃ C:ℝ,0<C ∧ ∀ m N:ℕ,ApproxWidth ε m N→Real.log ((N:ℝ)+2)≤C*(m:ℝ)^3)

theorem physical_record :
    (∑ a : Symbol, effect q α a) = (1:Q) ∧
    (bloch (v3 1 0 0)).PosSemidef ∧ (bloch (v3 1 0 0)).trace = 1 ∧
    (∑ a : Symbol, physicalMap q α a (bloch (v3 1 0 0))) = bloch (v3 1 0 0) ∧
    (∀ X : Q, (∑ a : Symbol, (physicalMap q α a X).trace) = X.trace) ∧
    (∀ (N:ℕ) (w:Fin N→Symbol), (quantumWord q α (List.ofFn w) (bloch (v3 1 0 0))).trace=(P N w:ℂ)) ∧
    (∀ (A : Type) [Fintype A] [DecidableEq A] (a:Symbol)
       (X:Matrix (Fin 2 × A) (Fin 2 × A) ℂ), X.PosSemidef →
       ((liftK (kraus q α a false))*X*(liftK (kraus q α a false))ᴴ +
         (liftK (kraus q α a true))*X*(liftK (kraus q α a true))ᴴ).PosSemidef) := by sorry

theorem sharp_clocked_memory : CutRankThree ∧ ExactRate ∧ FixedRate := by sorry
end ClockworkHeadline
