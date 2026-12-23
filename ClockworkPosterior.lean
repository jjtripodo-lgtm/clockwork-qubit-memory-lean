module

public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.FieldSimp

@[expose] public section

namespace ClockworkPosterior

open scoped BigOperators

abbrev Plane := Fin 2 → ℝ

def sq (x : Plane) : ℝ := x 0 ^ 2 + x 1 ^ 2

theorem sq_nonneg (x : Plane) : 0 ≤ sq x := by unfold sq; positivity

/-- A literal finite weighted variance identity. No probability space,
conditional expectation infrastructure or metric approximations are hidden. -/
theorem weighted_variance {I : Type*} [Fintype I]
    (w : I→ℝ) (x : I→Plane) (z : Plane)
    (hmean : (∑ i,w i) • z = ∑ i,w i • x i) :
    (∑ i,w i*sq (x i-z)) = (∑ i,w i*sq (x i))-(∑ i,w i)*sq z := by
  classical
  have h0 : (∑ i,w i)*z 0 = ∑ i,w i*x i 0 := by
    simpa [Finset.sum_apply,smul_eq_mul] using congrFun hmean 0
  have h1 : (∑ i,w i)*z 1 = ∑ i,w i*x i 1 := by
    simpa [Finset.sum_apply,smul_eq_mul] using congrFun hmean 1
  have hcoord (k : Fin 2) (hk : (∑ i,w i)*z k=∑ i,w i*x i k) :
      (∑ i,w i*(x i k-z k)^2) =
      (∑ i,w i*(x i k)^2)-(∑ i,w i)*(z k)^2 := by
    calc
      _ = ∑ i,(w i*(x i k)^2 - 2*z k*(w i*x i k)+w i*(z k)^2) := by
        apply Finset.sum_congr rfl
        intro i _
        ring
      _ = _ := by
        rw [Finset.sum_add_distrib,Finset.sum_sub_distrib,← Finset.mul_sum,← Finset.sum_mul,← hk]
        ring
  unfold sq
  simp only [Pi.sub_apply,mul_add,Finset.sum_add_distrib]
  rw [hcoord 0 h0,hcoord 1 h1]
  ring

theorem weighted_jensen_shift {I : Type*} [Fintype I]
    (w : I→ℝ) (x : I→Plane) (z target : Plane)
    (hw0 : ∀ i,0≤w i) (hw1 : ∑ i,w i=1)
    (hmean : ∑ i,w i • x i=z) :
    sq (z-target) ≤ ∑ i,w i*sq (x i-target) := by
  have hs : (∑ i,w i) • (z-target)=∑ i,w i • (x i-target) := by
    simp_rw [smul_sub]
    rw [Finset.sum_sub_distrib,← Finset.sum_smul,hmean,hw1,one_smul,one_smul]
  have hvar := weighted_variance w (fun i=>x i-target) (z-target) hs
  have hn : 0≤∑ i,w i*sq (x i-target-(z-target)) :=
    Finset.sum_nonneg fun i _ => mul_nonneg (hw0 i) (sq_nonneg _)
  rw [hw1,one_mul] at hvar
  linarith

section Tree

variable {B : Type*} [Fintype B] {X : ℕ → Type*}

/-- Backward finite Markov tree: each node carries its suffix-dependent
predictor and each emitted choice specifies the preceding node. -/
def terminalSq
    (p : (n : ℕ) → X (n+1) → B → ℝ)
    (next : (n : ℕ) → X (n+1) → B → X n)
    (val : (n : ℕ) → X n → Plane) (target : Plane) :
    (n : ℕ) → X n → ℝ
  | 0, s => sq (val 0 s-target)
  | n+1,s => ∑ b,p n s b*terminalSq p next val target n (next n s b)

/-- Probability of ever first exiting the ball along the reverse tree,
where exits at the current node are counted exactly once. -/
noncomputable def exitProbability
    (p : (n : ℕ) → X (n+1) → B → ℝ)
    (next : (n : ℕ) → X (n+1) → B → X n)
    (val : (n : ℕ) → X n → Plane) (target : Plane) (a2 : ℝ) :
    (n : ℕ) → X n → ℝ := by
  classical
  exact fun n => Nat.rec
    (fun s => if a2≤sq (val 0 s-target) then 1 else 0)
    (fun n prev s => if a2≤sq (val (n+1) s-target) then 1 else ∑ b,p n s b*prev (next n s b)) n

theorem terminalSq_jensen
    (p : (n : ℕ) → X (n+1) → B → ℝ)
    (next : (n : ℕ) → X (n+1) → B → X n)
    (val : (n : ℕ) → X n → Plane) (target : Plane)
    (hp0 : ∀ n s b,0≤p n s b) (hp1 : ∀ n s,∑ b,p n s b=1)
    (hm : ∀ n s,∑ b,p n s b • val n (next n s b)=val (n+1) s) :
    ∀ n s,sq (val n s-target)≤terminalSq p next val target n s := by
  intro n
  induction n with
  | zero => intro s; rfl
  | succ n ih =>
    intro s
    rw [terminalSq]
    exact (weighted_jensen_shift (p n s) (fun b=>val n (next n s b))
      (val (n+1) s) target (hp0 n s) (hp1 n s) (hm n s)).trans
      (Finset.sum_le_sum fun b _=>mul_le_mul_of_nonneg_left (ih (next n s b)) (hp0 n s b))

/-- Discrete first-exit bound, proved by finite tree induction. The
martingale condition concerns each backward conditional mean, not just
unconditional endpoint means. -/
theorem finite_first_exit
    (p : (n : ℕ) → X (n+1) → B → ℝ)
    (next : (n : ℕ) → X (n+1) → B → X n)
    (val : (n : ℕ) → X n → Plane) (target : Plane) (a2 : ℝ)
    (hp0 : ∀ n s b,0≤p n s b) (hp1 : ∀ n s,∑ b,p n s b=1)
    (hm : ∀ n s,∑ b,p n s b • val n (next n s b)=val (n+1) s) :
    ∀ n s,a2*exitProbability p next val target a2 n s≤terminalSq p next val target n s := by
  classical
  intro n
  induction n with
  | zero =>
    intro s
    simp only [exitProbability,Nat.rec_zero,terminalSq]
    split_ifs
    · simpa using ‹a2≤sq (val 0 s-target)›
    · simpa using sq_nonneg (val 0 s-target)
  | succ n ih =>
    intro s
    change a2 * (if a2≤sq (val (n+1) s-target) then 1 else ∑ b,p n s b*exitProbability p next val target a2 n (next n s b)) ≤ _
    split_ifs with h
    · rw [mul_one]
      exact h.trans (terminalSq_jensen p next val target hp0 hp1 hm (n+1) s)
    · rw [terminalSq,Finset.mul_sum]
      apply Finset.sum_le_sum
      intro b _
      calc
        _ = p n s b * (a2*exitProbability p next val target a2 n (next n s b)) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left (ih (next n s b)) (hp0 n s b)

end Tree

end ClockworkPosterior
#print axioms ClockworkPosterior.weighted_variance
#print axioms ClockworkPosterior.finite_first_exit

namespace ClockworkPosterior

open scoped BigOperators

section Joint
variable {S H J : Type*} [Fintype S] [Fintype H] [Fintype J]

def marginal (p : S→H→ℝ) (s : S) : ℝ := ∑ h,p s h

def moment (p : S→H→ℝ) (x : H→Plane) (s : S) : Plane := ∑ h,p s h • x h

noncomputable def center (p : S→H→ℝ) (x : H→Plane) (s : S) : Plane :=
  (marginal p s)⁻¹ • moment p x s

omit [Fintype S] in
theorem marginal_nonneg (p : S→H→ℝ) (hp : ∀ s h,0≤p s h) (s : S) :
    0≤marginal p s := Finset.sum_nonneg fun h _=>hp s h

omit [Fintype S] in
theorem mass_center (p : S→H→ℝ) (x : H→Plane) (hp : ∀ s h,0≤p s h) (s : S) :
    marginal p s • center p x s=moment p x s := by
  classical
  unfold center
  by_cases hzero : marginal p s=0
  · have hz (h : H) : p s h=0 := by
      have hh : p s h≤marginal p s :=
        Finset.single_le_sum (f := fun h=>p s h) (fun k _=>hp s k) (Finset.mem_univ h)
      linarith [hp s h]
    simp [hzero,moment,hz]
  · rw [smul_smul,mul_inv_cancel₀ hzero,one_smul]

/-- Literal labelled stochastic extension of a finite joint history law:
old state and history determine the prefix mass; the arbitrary kernel
depends only on old state, emits j and chooses new state. -/
def nextJoint (p : S→H→ℝ) (K : S→J→S→ℝ) : S→(S×J×H)→ℝ :=
  fun s' u => p u.1 u.2.2 * K u.1 u.2.1 s'

def nextValue (x : H→Plane) (R : J→Plane→ₗ[ℝ] Plane) : S×J×H→Plane :=
  fun u => R u.2.1 (x u.2.2)

omit [Fintype S] [Fintype H] [Fintype J] in
theorem nextJoint_nonneg (p : S→H→ℝ) (K : S→J→S→ℝ)
    (hp : ∀ s h,0≤p s h) (hK : ∀ s j t,0≤K s j t) :
    ∀ s u,0≤nextJoint p K s u := fun _s _u=>mul_nonneg (hp _ _) (hK _ _ _)

theorem next_marginal (p : S→H→ℝ) (K : S→J→S→ℝ) (t : S) :
    marginal (nextJoint p K) t=∑ s,∑ j,marginal p s*K s j t := by
  unfold marginal nextJoint
  simp_rw [Fintype.sum_prod_type,Finset.sum_mul]

theorem next_moment (p : S→H→ℝ) (x : H→Plane) (K : S→J→S→ℝ)
    (R : J→Plane→ₗ[ℝ] Plane) (hp : ∀ s h,0≤p s h) (t : S) :
    moment (nextJoint p K) (nextValue (S := S) x R) t =
      ∑ s,∑ j,(marginal p s*K s j t) • R j (center p x s) := by
  unfold moment nextJoint nextValue
  simp_rw [Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro s _
  apply Finset.sum_congr rfl
  intro j _
  calc
    _ = K s j t • R j (moment p x s) := by
      unfold moment
      rw [map_sum,Finset.smul_sum]
      simp_rw [map_smul,smul_smul,mul_comm (K s j t)]
    _ = _ := by rw [← mass_center p x hp s,map_smul,smul_smul,mul_comm (K s j t)]

/-- Actual reverse conditional mean numerator, with its precise new
marginal; valid including zero-probability labels. -/
theorem posterior_transport (p : S→H→ℝ) (x : H→Plane) (K : S→J→S→ℝ)
    (R : J→Plane→ₗ[ℝ] Plane) (hp : ∀ s h,0≤p s h)
    (hK : ∀ s j t,0≤K s j t) (t : S) :
    marginal (nextJoint p K) t • center (nextJoint p K) (nextValue (S:=S) x R) t =
      ∑ s,∑ j,(marginal p s*K s j t) • R j (center p x s) := by
  rw [mass_center _ _ (nextJoint_nonneg p K hp hK), next_moment p x K R hp]

/-- Exact decrement of posterior squared radius. The old distribution,
label law and next conditional mean are constructed, not assumed. -/
theorem posterior_energy_drift (p : S→H→ℝ) (x : H→Plane) (K : S→J→S→ℝ)
    (R : J→Plane→ₗ[ℝ] Plane) (hp : ∀ s h,0≤p s h)
    (hK0 : ∀ s j t,0≤K s j t) (hK1 : ∀ s,∑ j,∑ t,K s j t=1)
    (hR : ∀ j v,sq (R j v)=sq v) :
    let z := center p x
    let z' := center (nextJoint p K) (nextValue (S:=S) x R)
    (∑ t,∑ s,∑ j,marginal p s*K s j t*sq (R j (z s)-z' t)) =
      (∑ s,marginal p s*sq (z s))-(∑ t,marginal (nextJoint p K) t*sq (z' t)) := by
  let z := center p x
  let z' := center (nextJoint p K) (nextValue (S:=S) x R)
  have hv (t : S) :
      (∑ s,∑ j,marginal p s*K s j t*sq (R j (z s)-z' t)) =
        (∑ s,∑ j,marginal p s*K s j t*sq (z s)) -
          marginal (nextJoint p K) t*sq (z' t) := by
    have hm : (∑ u : S×J,marginal p u.1*K u.1 u.2 t) • z' t =
        ∑ u : S×J,(marginal p u.1*K u.1 u.2 t) • R u.2 (z u.1) := by
      simp_rw [Fintype.sum_prod_type,← next_marginal]
      exact posterior_transport p x K R hp hK0 t
    have h := weighted_variance (fun u : S×J => marginal p u.1*K u.1 u.2 t)
      (fun u => R u.2 (z u.1)) (z' t) hm
    simp_rw [Fintype.sum_prod_type,hR,← next_marginal] at h
    exact h
  change (∑ t,∑ s,∑ j,marginal p s*K s j t*sq (R j (z s)-z' t)) = (∑ s,marginal p s*sq (z s))-(∑ t,marginal (nextJoint p K) t*sq (z' t))
  simp_rw [hv]
  rw [Finset.sum_sub_distrib]
  congr 1
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro s _
  rw [Finset.sum_comm]
  have hex (j : J) : (∑ t, marginal p s*K s j t*sq (z s)) =
      marginal p s*(∑ t,K s j t)*sq (z s) := by
    rw [← Finset.sum_mul,← Finset.mul_sum]
  simp_rw [hex,← Finset.sum_mul,← Finset.mul_sum,hK1,mul_one]

end Joint

end ClockworkPosterior
#print axioms ClockworkPosterior.posterior_transport
#print axioms ClockworkPosterior.posterior_energy_drift

namespace ClockworkPosterior
open scoped BigOperators

section Path

variable {S J : Type*} [Fintype S] [Fintype J]

universe u v

/-- Every complete previous path is included in the hidden-history index.
No initial state, label or transition randomness is conditioned away. -/
def History (S : Type u) (J : Type v) : ℕ → Type (max u v)
  | 0 => PUnit
  | n+1 => S×J×History S J n

@[instance_reducible] noncomputable def historyFintype (S J : Type*) [Fintype S] [Fintype J] :
    (n : ℕ) → Fintype (History S J n)
  | 0 => inferInstanceAs (Fintype PUnit)
  | n+1 => let _ : Fintype (History S J n) := historyFintype S J n
    inferInstanceAs (Fintype (S×J×History S J n))

noncomputable instance (n : ℕ) : Fintype (History S J n) := historyFintype S J n

def forwardJoint (μ : S→ℝ) (K : ℕ→S→J→S→ℝ) :
    (n : ℕ) → S→History S J n→ℝ
  | 0,s,_=>μ s
  | n+1,s,u=>forwardJoint μ K n u.1 u.2.2*K n u.1 u.2.1 s

def historyValue (x0 : Plane) (R : J→Plane→ₗ[ℝ] Plane) :
    (n : ℕ) → History S J n → Plane
  | 0,_=>x0
  | n+1,u=>R u.2.1 (historyValue x0 R n u.2.2)

omit [Fintype S] [Fintype J] in
theorem forwardJoint_nonneg (μ : S→ℝ) (K : ℕ→S→J→S→ℝ)
    (hμ : ∀ s,0≤μ s) (hK : ∀ n s j t,0≤K n s j t) :
    ∀ n s u,0≤forwardJoint μ K n s u := by
  intro n
  induction n with
  | zero=>intro s u; exact hμ s
  | succ n ih=>intro s u; exact mul_nonneg (ih _ _) (hK _ _ _ _)

noncomputable def pMass (μ : S→ℝ) (K : ℕ→S→J→S→ℝ) (n : ℕ) (s : S) : ℝ :=
  marginal (forwardJoint μ K n) s

noncomputable def pCenter (μ : S→ℝ) (K : ℕ→S→J→S→ℝ) (R : J→Plane→ₗ[ℝ] Plane)
    (x0 : Plane) (n : ℕ) (s : S) : Plane :=
  center (forwardJoint μ K n) (historyValue x0 R n) s

theorem pMass_step (μ : S→ℝ) (K : ℕ→S→J→S→ℝ) (n : ℕ) (t : S) :
    pMass μ K (n+1) t=∑ s,∑ j,pMass μ K n s*K n s j t := by
  exact next_marginal (forwardJoint μ K n) (K n) t

theorem pMass_nonneg (μ : S→ℝ) (K : ℕ→S→J→S→ℝ)
    (hμ : ∀ s,0≤μ s) (hK : ∀ n s j t,0≤K n s j t) (n : ℕ) (s : S) :
    0≤pMass μ K n s :=
  marginal_nonneg _ (forwardJoint_nonneg μ K hμ hK n) s

theorem pTransport (μ : S→ℝ) (K : ℕ→S→J→S→ℝ) (R : J→Plane→ₗ[ℝ] Plane)
    (x0 : Plane) (hμ : ∀ s,0≤μ s) (hK : ∀ n s j t,0≤K n s j t) (n : ℕ) (t : S) :
    pMass μ K (n+1) t • pCenter μ K R x0 (n+1) t =
      ∑ s,∑ j,(pMass μ K n s*K n s j t) • R j (pCenter μ K R x0 n s) :=
  posterior_transport _ _ _ _ (forwardJoint_nonneg μ K hμ hK n) (hK n) t

theorem pEnergy_step (μ : S→ℝ) (K : ℕ→S→J→S→ℝ) (R : J→Plane→ₗ[ℝ] Plane)
    (x0 : Plane) (hμ : ∀ s,0≤μ s) (hK : ∀ n s j t,0≤K n s j t)
    (hK1 : ∀ n s,∑ j,∑ t,K n s j t=1) (hR : ∀ j v,sq (R j v)=sq v)
    (n : ℕ) :
    (∑ t,∑ s,∑ j,pMass μ K n s*K n s j t*
        sq (R j (pCenter μ K R x0 n s)-pCenter μ K R x0 (n+1) t)) =
      (∑ s,pMass μ K n s*sq (pCenter μ K R x0 n s))-
      (∑ t,pMass μ K (n+1) t*sq (pCenter μ K R x0 (n+1) t)) :=
  posterior_energy_drift _ _ _ _ (forwardJoint_nonneg μ K hμ hK n) (hK n) (hK1 n) hR

/-- Exact backward history kernel. At a zero-mass destination its values
are zero, which suffices for path balance; it is a stochastic probability
row at every actual positive-mass destination. -/
noncomputable def backwardKernel (μ : S→ℝ) (K : ℕ→S→J→S→ℝ)
    (n : ℕ) (t s : S) (j : J) : ℝ :=
  pMass μ K n s*K n s j t/pMass μ K (n+1) t

theorem backward_nonneg (μ : S→ℝ) (K : ℕ→S→J→S→ℝ)
    (hμ : ∀ s,0≤μ s) (hK : ∀ n s j t,0≤K n s j t) (n : ℕ) (t s : S) (j : J) :
    0≤backwardKernel μ K n t s j :=
  div_nonneg (mul_nonneg (pMass_nonneg μ K hμ hK _ _) (hK _ _ _ _))
    (pMass_nonneg μ K hμ hK _ _)

theorem backward_row (μ : S→ℝ) (K : ℕ→S→J→S→ℝ)
    (n : ℕ) (t : S) (ht : 0<pMass μ K (n+1) t) :
    ∑ s,∑ j,backwardKernel μ K n t s j=1 := by
  simp_rw [backwardKernel,div_eq_mul_inv,← Finset.sum_mul,← pMass_step]
  exact mul_inv_cancel₀ (ne_of_gt ht)

theorem backward_balance (μ : S→ℝ) (K : ℕ→S→J→S→ℝ)
    (hμ : ∀ s,0≤μ s) (hK : ∀ n s j t,0≤K n s j t)
    (n : ℕ) (t s : S) (j : J) :
    pMass μ K n s*K n s j t =
      pMass μ K (n+1) t*backwardKernel μ K n t s j := by
  by_cases h : pMass μ K (n+1) t=0
  · have hh : pMass μ K n s*K n s j t≤pMass μ K (n+1) t := by
      rw [pMass_step]
      have h1 : pMass μ K n s*K n s j t≤∑ j,pMass μ K n s*K n s j t :=
        Finset.single_le_sum (f := fun j : J => pMass μ K n s * K n s j t) (fun j _ => mul_nonneg (pMass_nonneg μ K hμ hK n s) (hK n s j t)) (Finset.mem_univ j)
      exact h1.trans (Finset.single_le_sum (f := fun s : S => ∑ j, pMass μ K n s * K n s j t)
        (fun s _ => Finset.sum_nonneg fun j _ => mul_nonneg (pMass_nonneg μ K hμ hK n s) (hK n s j t)) (Finset.mem_univ s))
    rw [h,zero_mul]
    exact le_antisymm (h ▸ hh) (mul_nonneg (pMass_nonneg μ K hμ hK _ _) (hK _ _ _ _))
  · unfold backwardKernel
    field_simp

/-- The actual backward conditional mean for the normalized finite
history law, at every positive-mass state. -/
theorem backward_mean (μ : S→ℝ) (K : ℕ→S→J→S→ℝ) (R : J→Plane→ₗ[ℝ] Plane)
    (x0 : Plane) (hμ : ∀ s,0≤μ s) (hK : ∀ n s j t,0≤K n s j t)
    (n : ℕ) (t : S) (ht : 0<pMass μ K (n+1) t) :
    (∑ s,∑ j,backwardKernel μ K n t s j • R j (pCenter μ K R x0 n s)) =
      pCenter μ K R x0 (n+1) t := by
  simp_rw [backwardKernel,div_eq_mul_inv,mul_comm (_*_) (_⁻¹),← smul_smul,← Finset.smul_sum]
  have hh := pTransport μ K R x0 hμ hK n t
  simp_rw [← smul_smul,← Finset.smul_sum] at hh
  rw [← hh,smul_smul,inv_mul_cancel₀ (ne_of_gt ht),one_smul]

/-- Exact path-weight equality under time reversal, for every state and
label path including paths of zero weight. -/
def fwdProduct (K : ℕ→S→J→S→ℝ) : List (J×S) → ℕ → S → ℝ
  | [],_,_=>1
  | (j,t)::w,n,s=>K n s j t*fwdProduct K w (n+1) t

noncomputable def bwdProduct (μ : S→ℝ) (K : ℕ→S→J→S→ℝ) : List (J×S) → ℕ → S → ℝ
  | [],_,_=>1
  | (j,t)::w,n,s=>backwardKernel μ K n t s j*bwdProduct μ K w (n+1) t

def lastState : List (J×S)→S→S
  | [],s=>s
  | (_,t)::w,_=>lastState w t

theorem path_reverse_balance (μ : S→ℝ) (K : ℕ→S→J→S→ℝ)
    (hμ : ∀ s,0≤μ s) (hK : ∀ n s j t,0≤K n s j t) :
    ∀ w n s,pMass μ K n s*fwdProduct K w n s =
      pMass μ K (n+w.length) (lastState w s)*bwdProduct μ K w n s := by
  intro w
  induction w with
  | nil=>intro n s; simp [fwdProduct,bwdProduct,lastState]
  | cons edge w ih=>
    obtain ⟨j,t⟩:=edge
    intro n s
    simp only [fwdProduct,bwdProduct,lastState,List.length_cons]
    rw [← mul_assoc,backward_balance μ K hμ hK n t s j]
    calc
      _ = backwardKernel μ K n t s j*(pMass μ K (n+1) t*fwdProduct K w (n+1) t) := by ring
      _ = _ := by rw [ih]; rw [show n+1+w.length=n+(w.length+1) by omega]; ring

end Path

end ClockworkPosterior
#print axioms ClockworkPosterior.pEnergy_step
#print axioms ClockworkPosterior.backward_mean
#print axioms ClockworkPosterior.path_reverse_balance

namespace ClockworkPosterior
open scoped BigOperators

section ReverseTree
variable {S J : Type*} [Fintype S] [Fintype J]

/-- A cemetery branch completes the reverse chain on zero-mass labels.
All positive-mass rows are exactly the Bayes reverse kernel. -/
noncomputable def reverseProb (μ : S→ℝ) (K : ℕ→S→J→S→ℝ) (n : ℕ)
    (t : Option S) (b : Option (S×J)) : ℝ := by
  classical
  exact match t,b with
  | none,none=>1
  | none,some _=>0
  | some t,none=>if pMass μ K (n+1) t=0 then 1 else 0
  | some t,some (s,j)=>backwardKernel μ K n t s j

theorem reverseProb_nonneg (μ : S→ℝ) (K : ℕ→S→J→S→ℝ)
    (hμ : ∀ s,0≤μ s) (hK : ∀ n s j t,0≤K n s j t)
    (n : ℕ) (t : Option S) (b : Option (S×J)) :
    0≤reverseProb μ K n t b := by
  classical
  cases t with
  | none=>cases b <;> simp [reverseProb]
  | some t=>
    rcases b with _|⟨s,j⟩
    · change 0≤(if pMass μ K (n+1) t=0 then (1:ℝ) else 0)
      split_ifs <;> norm_num
    · exact backward_nonneg μ K hμ hK n t s j

theorem reverseProb_row (μ : S→ℝ) (K : ℕ→S→J→S→ℝ)
    (hμ : ∀ s,0≤μ s) (hK : ∀ n s j t,0≤K n s j t) (n : ℕ) (t : Option S) :
    ∑ b,reverseProb μ K n t b=1 := by
  classical
  cases t with
  | none=>simp [Fintype.sum_option,reverseProb]
  | some t=>
    rw [Fintype.sum_option,Fintype.sum_prod_type]
    by_cases ht : pMass μ K (n+1) t=0
    · simp [reverseProb,backwardKernel,ht]
    · have ht' : 0<pMass μ K (n+1) t :=
        lt_of_le_of_ne (pMass_nonneg μ K hμ hK _ _) (Ne.symm ht)
      simp [reverseProb,ht,backward_row μ K n t ht']

abbrev ReverseState (S : Type*) := Option S × (Plane→ₗ[ℝ] Plane)

def reverseNext (R : J→Plane→ₗ[ℝ] Plane) (s : ReverseState S)
    (b : Option (S×J)) : ReverseState S :=
  match b with
  | none=>(none,s.2)
  | some (u,j)=>(some u,s.2.comp (R j))

noncomputable def reverseVal (μ : S→ℝ) (K : ℕ→S→J→S→ℝ) (R : J→Plane→ₗ[ℝ] Plane)
    (x0 : Plane) (n : ℕ) (s : ReverseState S) : Plane :=
  match s.1 with
  | none=>0
  | some u=>s.2 (pCenter μ K R x0 n u)

theorem reverse_tree_mean (μ : S→ℝ) (K : ℕ→S→J→S→ℝ) (R : J→Plane→ₗ[ℝ] Plane)
    (x0 : Plane) (hμ : ∀ s,0≤μ s) (hK : ∀ n s j t,0≤K n s j t)
    (n : ℕ) (s : ReverseState S) :
    ∑ b,reverseProb μ K n s.1 b • reverseVal μ K R x0 n (reverseNext R s b) =
      reverseVal μ K R x0 (n+1) s := by
  classical
  rcases s with ⟨opt,T⟩
  cases opt with
  | none=>simp [Fintype.sum_option,reverseProb,reverseVal,reverseNext]
  | some t=>
    rw [Fintype.sum_option,Fintype.sum_prod_type]
    by_cases ht : pMass μ K (n+1) t=0
    · have hCenter : pCenter μ K R x0 (n+1) t=0 := by
        change marginal (forwardJoint μ K (n+1)) t=0 at ht
        simp [pCenter,center,ht]
      simp [reverseProb,backwardKernel,ht,reverseNext,reverseVal,hCenter]
    · have ht' : 0<pMass μ K (n+1) t :=
        lt_of_le_of_ne (pMass_nonneg μ K hμ hK _ _) (Ne.symm ht)
      simp only [reverseProb,reverseVal,reverseNext,ht,↓reduceIte,zero_smul,zero_add,
        LinearMap.comp_apply]
      simp_rw [← map_smul,← map_sum]
      simp_rw [map_smul (R _)]
      rw [backward_mean μ K R x0 hμ hK n t ht']

/-- First-exit bound for the actual reverse conditional tree generated
from an arbitrary stochastic labelled prefix law. The only input
hypotheses are nonnegativity of initial/transition masses; no martingale
or posterior equation is supplied as an assumption. -/
theorem actual_backward_first_exit
    (μ : S→ℝ) (K : ℕ→S→J→S→ℝ) (R : J→Plane→ₗ[ℝ] Plane)
    (x0 : Plane) (hμ : ∀ s,0≤μ s) (hK : ∀ n s j t,0≤K n s j t)
    (i n : ℕ) (s : ReverseState S) (target : Plane) (a2 : ℝ) :
    a2*exitProbability (X:=fun _=>ReverseState S)
      (fun n s b=>reverseProb μ K (i+n) s.1 b)
      (fun _ s b=>reverseNext R s b)
      (fun n s=>reverseVal μ K R x0 (i+n) s) target a2 n s ≤
    terminalSq (X:=fun _=>ReverseState S)
      (fun n s b=>reverseProb μ K (i+n) s.1 b)
      (fun _ s b=>reverseNext R s b)
      (fun n s=>reverseVal μ K R x0 (i+n) s) target n s := by
  apply finite_first_exit
  · intro d s b
    exact reverseProb_nonneg μ K hμ hK _ _ _
  · intro d s
    exact reverseProb_row μ K hμ hK _ _
  · intro d s
    simpa [Nat.add_assoc] using reverse_tree_mean μ K R x0 hμ hK (i+d) s

end ReverseTree
end ClockworkPosterior
#print axioms ClockworkPosterior.actual_backward_first_exit

namespace ClockworkPosterior
open scoped BigOperators

def dot (x y : Plane) : ℝ := x 0*y 0+x 1*y 1

theorem sq_sub (x y : Plane) : sq (x-y)=sq x+sq y-2*dot x y := by
  simp [sq,dot]
  ring

theorem dot_self (x : Plane) : dot x x=sq x := by
  unfold dot sq
  ring

section Shift
variable {B : Type*} [Fintype B] {X : ℕ→Type*}

theorem weighted_dot {I : Type*} [Fintype I] (p : I→ℝ) (v : I→Plane)
    (z target : Plane) (hm : ∑ i,p i • v i=z) :
    (∑ i,p i*dot (v i) target)=dot z target := by
  have h0 : ∑ i,p i*v i 0=z 0 := by
    simpa [Finset.sum_apply,smul_eq_mul] using congrFun hm 0
  have h1 : ∑ i,p i*v i 1=z 1 := by
    simpa [Finset.sum_apply,smul_eq_mul] using congrFun hm 1
  unfold dot
  simp_rw [mul_add,←mul_assoc,Finset.sum_add_distrib,←Finset.sum_mul,h0,h1]

theorem terminalSq_shift
    (p : (n : ℕ)→X (n+1)→B→ℝ)
    (next : (n : ℕ)→X (n+1)→B→X n)
    (val : (n : ℕ)→X n→Plane) (hp1 : ∀ n s,∑ b,p n s b=1)
    (hm : ∀ n s,∑ b,p n s b • val n (next n s b)=val (n+1) s)
    (target : Plane) :
    ∀ n s,terminalSq p next val target n s =
      terminalSq p next val 0 n s+sq target-2*dot (val n s) target := by
  intro n
  induction n with
  | zero => intro s; simp [terminalSq,sq_sub]
  | succ n ih =>
    intro s
    rw [terminalSq,terminalSq]
    simp_rw [ih,mul_sub,mul_add,Finset.sum_sub_distrib,Finset.sum_add_distrib]
    rw [← Finset.sum_mul,hp1,one_mul]
    have hdot : ∑ b,p n s b*(2*dot (val n (next n s b)) target) = 2*dot (val (n+1) s) target := by
      simp_rw [mul_left_comm (p n s _) 2,←Finset.mul_sum]
      rw [weighted_dot (p n s) (fun b=>val n (next n s b)) _ target (hm n s)]
    rw [hdot]

end Shift

end ClockworkPosterior
#print axioms ClockworkPosterior.terminalSq_shift

namespace ClockworkPosterior
open scoped BigOperators

section Integrated
variable {S J : Type*} [Fintype S] [Fintype J]

noncomputable def actualTerminal (μ:S→ℝ) (K:ℕ→S→J→S→ℝ) (R:J→Plane→ₗ[ℝ]Plane)
    (x0:Plane) (i:ℕ) (target:Plane) (n:ℕ) (s:ReverseState S) : ℝ :=
  terminalSq (X:=fun _=>ReverseState S)
    (fun n s b=>reverseProb μ K (i+n) s.1 b)
    (fun _ s b=>reverseNext R s b)
    (fun n s=>reverseVal μ K R x0 (i+n) s) target n s

noncomputable def actualExit (μ:S→ℝ) (K:ℕ→S→J→S→ℝ) (R:J→Plane→ₗ[ℝ]Plane)
    (x0:Plane) (i:ℕ) (target:Plane) (a2:ℝ) (n:ℕ) (s:ReverseState S) : ℝ :=
  exitProbability (X:=fun _=>ReverseState S)
    (fun n s b=>reverseProb μ K (i+n) s.1 b)
    (fun _ s b=>reverseNext R s b)
    (fun n s=>reverseVal μ K R x0 (i+n) s) target a2 n s

theorem actualTerminal_succ (μ:S→ℝ) (K:ℕ→S→J→S→ℝ) (R:J→Plane→ₗ[ℝ]Plane)
    (x0:Plane) (i:ℕ) (target:Plane) (n:ℕ) (s:ReverseState S) :
    actualTerminal μ K R x0 i target (n+1) s =
      ∑ b,reverseProb μ K (i+n) s.1 b*actualTerminal μ K R x0 i target n (reverseNext R s b) := by
  rfl

/-- Rotating the entire backward word in a common orthogonal coordinate
frame has no effect on its terminal squared radius. -/
theorem actualTerminal_zero_invariant (μ:S→ℝ) (K:ℕ→S→J→S→ℝ) (R:J→Plane→ₗ[ℝ]Plane)
    (x0:Plane) (i:ℕ) (hR:∀ j v,sq (R j v)=sq v) :
    ∀ n (s:Option S) (T U:Plane→ₗ[ℝ]Plane),
      (∀ v,sq (T v)=sq v)→(∀ v,sq (U v)=sq v)→
      actualTerminal μ K R x0 i 0 n (s,T)=actualTerminal μ K R x0 i 0 n (s,U) := by
  intro n
  induction n with
  | zero=>
    intro s T U hT hU
    cases s <;> simp [actualTerminal,terminalSq,reverseVal,hT,hU]
  | succ n ih=>
    intro s T U hT hU
    rw [actualTerminal_succ,actualTerminal_succ]
    apply Finset.sum_congr rfl
    intro b _
    apply congrArg (fun x=>reverseProb μ K (i+n) s b*x)
    rcases b with _|⟨s',j⟩
    · exact ih none T U hT hU
    · apply ih (some s') (T.comp (R j)) (U.comp (R j))
      · intro v
        simp [hT,hR]
      · intro v
        simp [hU,hR]

noncomputable def reverseEnergy (μ:S→ℝ) (K:ℕ→S→J→S→ℝ) (R:J→Plane→ₗ[ℝ]Plane)
    (x0:Plane) (i n:ℕ) (s:Option S) : ℝ :=
  actualTerminal μ K R x0 i 0 n (s,LinearMap.id)

theorem reverseEnergy_none (μ:S→ℝ) (K:ℕ→S→J→S→ℝ) (R:J→Plane→ₗ[ℝ]Plane)
    (x0:Plane) (i:ℕ) : ∀ n,reverseEnergy μ K R x0 i n none=0 := by
  intro n
  induction n with
  | zero=>simp [reverseEnergy,actualTerminal,terminalSq,reverseVal,sq]
  | succ n ih=>
    unfold reverseEnergy at *
    rw [actualTerminal_succ,Fintype.sum_option]
    simp [reverseProb,reverseNext,ih]

theorem reverseEnergy_step (μ:S→ℝ) (K:ℕ→S→J→S→ℝ) (R:J→Plane→ₗ[ℝ]Plane)
    (x0:Plane) (i:ℕ) (hR:∀ j v,sq (R j v)=sq v) (n:ℕ) (s:S) :
    reverseEnergy μ K R x0 i (n+1) (some s) =
      ∑ t,∑ j,backwardKernel μ K (i+n) s t j*reverseEnergy μ K R x0 i n (some t) := by
  unfold reverseEnergy
  rw [actualTerminal_succ,Fintype.sum_option,Fintype.sum_prod_type]
  have hnone : actualTerminal μ K R x0 i 0 n (none,LinearMap.id)=0 :=
    reverseEnergy_none μ K R x0 i n
  simp only [reverseProb,reverseNext,hnone,mul_zero,zero_add]
  apply Finset.sum_congr rfl
  intro t _
  apply Finset.sum_congr rfl
  intro j _
  apply congrArg (fun z=>backwardKernel μ K (i+n) s t j*z)
  apply actualTerminal_zero_invariant μ K R x0 i hR n (some t)
  · intro v
    simpa using hR j v
  · intro v
    rfl

noncomputable def energyAt (μ:S→ℝ) (K:ℕ→S→J→S→ℝ) (R:J→Plane→ₗ[ℝ]Plane)
    (x0:Plane) (n:ℕ) : ℝ :=
  ∑ s,pMass μ K n s*sq (pCenter μ K R x0 n s)

/-- Backward integration gives exactly the original forward marginal
energy, with no assumption of stationarity. -/
theorem reverseEnergy_integrated (μ:S→ℝ) (K:ℕ→S→J→S→ℝ) (R:J→Plane→ₗ[ℝ]Plane)
    (x0:Plane) (i:ℕ) (hμ:∀ s,0≤μ s) (hK:∀ n s j t,0≤K n s j t)
    (hK1:∀ n s,∑ j,∑ t,K n s j t=1) (hR:∀ j v,sq (R j v)=sq v) :
    ∀ n,(∑ s,pMass μ K (i+n) s*reverseEnergy μ K R x0 i n (some s))=
      energyAt μ K R x0 i := by
  intro n
  induction n with
  | zero=>simp [reverseEnergy,actualTerminal,terminalSq,reverseVal,energyAt]
  | succ n ih=>
    simp_rw [reverseEnergy_step μ K R x0 i hR n,
      Finset.mul_sum,←mul_assoc,show i+(n+1)=i+n+1 by omega,
      ←backward_balance μ K hμ hK (i+n)]
    rw [Finset.sum_comm]
    have hper (t:S) :
        (∑ s,∑ j,pMass μ K (i+n) t*K (i+n) t j s*
          reverseEnergy μ K R x0 i n (some t)) =
        pMass μ K (i+n) t*reverseEnergy μ K R x0 i n (some t) := by
      rw [Finset.sum_comm]
      simp_rw [←Finset.sum_mul,←Finset.mul_sum,hK1,mul_one]
    simp_rw [hper]
    exact ih

theorem actualTerminal_shift (μ:S→ℝ) (K:ℕ→S→J→S→ℝ) (R:J→Plane→ₗ[ℝ]Plane)
    (x0:Plane) (i:ℕ) (hμ:∀ s,0≤μ s) (hK:∀ n s j t,0≤K n s j t)
    (target:Plane) (n:ℕ) (s:ReverseState S) :
    actualTerminal μ K R x0 i target n s =
      actualTerminal μ K R x0 i 0 n s + sq target -
        2*dot (reverseVal μ K R x0 (i+n) s) target := by
  unfold actualTerminal
  apply terminalSq_shift
  · intro n s
    exact reverseProb_row μ K hμ hK _ _
  · intro n s
    simpa [Nat.add_assoc] using reverse_tree_mean μ K R x0 hμ hK (i+n) s

/-- The original posterior reverse first-exit maximal estimate,
integrated over the actual terminal-state marginal. In particular the
right-hand side is exactly the forward posterior-energy drop. -/
theorem integrated_first_exit (μ:S→ℝ) (K:ℕ→S→J→S→ℝ) (R:J→Plane→ₗ[ℝ]Plane)
    (x0:Plane) (i n:ℕ) (a2:ℝ) (hμ:∀ s,0≤μ s) (hK:∀ n s j t,0≤K n s j t)
    (hK1:∀ n s,∑ j,∑ t,K n s j t=1) (hR:∀ j v,sq (R j v)=sq v) :
    a2 * (∑ s,pMass μ K (i+n) s*
      actualExit μ K R x0 i (pCenter μ K R x0 (i+n) s) a2 n (some s,LinearMap.id)) ≤
      energyAt μ K R x0 i-energyAt μ K R x0 (i+n) := by
  rw [Finset.mul_sum]
  calc
    _ ≤ ∑ s,pMass μ K (i+n) s*
      actualTerminal μ K R x0 i (pCenter μ K R x0 (i+n) s) n (some s,LinearMap.id) := by
      apply Finset.sum_le_sum
      intro s _
      rw [mul_left_comm a2]
      exact mul_le_mul_of_nonneg_left (actual_backward_first_exit μ K R x0 hμ hK i n _ _ a2)
        (pMass_nonneg μ K hμ hK _ _)
    _ = _ := by
      have hshift (s:S) : actualTerminal μ K R x0 i (pCenter μ K R x0 (i+n) s) n (some s,LinearMap.id) = actualTerminal μ K R x0 i 0 n (some s,LinearMap.id)+sq (pCenter μ K R x0 (i+n) s)-2*sq (pCenter μ K R x0 (i+n) s) := by
        rw [actualTerminal_shift μ K R x0 i hμ hK]
        simp [reverseVal,dot_self]
      simp_rw [hshift]
      have h (s:S) :
          pMass μ K (i+n) s*(actualTerminal μ K R x0 i 0 n (some s,LinearMap.id)+
            sq (pCenter μ K R x0 (i+n) s)-2*sq (pCenter μ K R x0 (i+n) s)) =
          pMass μ K (i+n) s*reverseEnergy μ K R x0 i n (some s)-
            pMass μ K (i+n) s*sq (pCenter μ K R x0 (i+n) s) := by
        unfold reverseEnergy
        ring
      simp_rw [h]
      rw [Finset.sum_sub_distrib,reverseEnergy_integrated μ K R x0 i hμ hK hK1 hR]
      rfl

end Integrated
end ClockworkPosterior
#print axioms ClockworkPosterior.integrated_first_exit

namespace ClockworkPosterior
open scoped BigOperators

section Additional
variable {S J : Type*} [Fintype S] [Fintype J]

theorem pMass_total (μ:S→ℝ) (K:ℕ→S→J→S→ℝ)
    (hμ1:∑ s,μ s=1) (hK1:∀ n s,∑ j,∑ t,K n s j t=1) :
    ∀ n,∑ s,pMass μ K n s=1 := by
  intro n
  induction n with
  | zero=>
    change (∑ s,∑ h:PUnit, μ s)=1
    simpa using hμ1
  | succ n ih=>
    simp_rw [pMass_step]
    rw [Finset.sum_comm]
    apply Eq.trans _ ih
    apply Finset.sum_congr rfl
    intro s _
    rw [Finset.sum_comm]
    simp_rw [←Finset.mul_sum,hK1,mul_one]

omit [Fintype S] [Fintype J] in
theorem historyValue_sq (R:J→Plane→ₗ[ℝ]Plane) (x0:Plane)
    (hR:∀ j v,sq (R j v)=sq v) : ∀ n (h:History S J n),sq (historyValue x0 R n h)=sq x0 := by
  intro n
  induction n with
  | zero=>intro h; rfl
  | succ n ih=>intro h; rw [historyValue,hR,ih]

omit [Fintype S] in
theorem center_sq_le {H:Type*} [Fintype H] (p:S→H→ℝ) (x:H→Plane)
    (hp:∀ s h,0≤p s h) (r2:ℝ) (hr:0≤r2) (hx:∀ h,sq (x h)≤r2) (s:S) :
    sq (center p x s)≤r2 := by
  by_cases hz : marginal p s=0
  · simp [center,hz,sq,hr]
  · have hpos:=lt_of_le_of_ne (marginal_nonneg p hp s) (Ne.symm hz)
    let w : H→ℝ := fun h=>p s h/marginal p s
    have hw0 (h:H) : 0≤w h := div_nonneg (hp _ _) hpos.le
    have hw1 : ∑ h,w h=1 := by
      simp_rw [w,div_eq_mul_inv,←Finset.sum_mul]
      exact mul_inv_cancel₀ hz
    have hmean : ∑ h,w h • x h=center p x s := by
      simp_rw [w,div_eq_mul_inv,mul_comm (p s _),←smul_smul,←Finset.smul_sum]
      rfl
    have hj:=weighted_jensen_shift w x (center p x s) 0 hw0 hw1 hmean
    simp only [sub_zero] at hj
    exact hj.trans (calc
      _ ≤ ∑ h,w h*r2 := Finset.sum_le_sum fun h _=>mul_le_mul_of_nonneg_left (hx h) (hw0 h)
      _ = _ := by rw [←Finset.sum_mul,hw1,one_mul])

theorem pCenter_sq_le (μ:S→ℝ) (K:ℕ→S→J→S→ℝ) (R:J→Plane→ₗ[ℝ]Plane) (x0:Plane)
    (hμ:∀ s,0≤μ s) (hK:∀ n s j t,0≤K n s j t) (hR:∀ j v,sq (R j v)=sq v)
    (n:ℕ) (s:S) : sq (pCenter μ K R x0 n s)≤sq x0 :=
  center_sq_le _ _ (forwardJoint_nonneg μ K hμ hK n) _ (sq_nonneg x0)
    (fun h=>(historyValue_sq (S:=S) R x0 hR n h).le) s

/-- Pointwise planar Cauchy–Schwarz for a unit terminal readout. -/
theorem dot_sq_le (x y : Plane) (hy : sq y=1) : (dot x y)^2≤sq x := by
  have h := sq_nonneg (fun i=> if i=0 then x 0*y 1-x 1*y 0 else 0)
  simp [sq,dot] at h hy ⊢
  have hid : (x 0*y 0+x 1*y 1)^2+(x 0*y 1-x 1*y 0)^2 =
      (x 0^2+x 1^2)*(y 0^2+y 1^2) := by ring
  rw [hy,mul_one] at hid
  linarith

/-- Terminal readout law depends only on current hidden state. This
discharges conditional-independence in the final witness. -/
theorem terminal_dot_conditional {H M:Type*} [Fintype H] [Fintype M]
    (p:S→H→ℝ) (x:H→Plane) (y:M→Plane) (T:S→M→ℝ)
    (hp:∀ s h,0≤p s h) :
    (∑ s,∑ m,∑ h,p s h*T s m*dot (x h) (y m)) =
      ∑ s,∑ m,marginal p s*T s m*dot (center p x s) (y m) := by
  apply Finset.sum_congr rfl
  intro s _
  apply Finset.sum_congr rfl
  intro m _
  have h0 : ∑ h,p s h*x h 0 = marginal p s*center p x s 0 := by
    simpa [moment,Finset.sum_apply,smul_eq_mul] using (congrFun (mass_center p x hp s) 0).symm
  have h1 : ∑ h,p s h*x h 1 = marginal p s*center p x s 1 := by
    simpa [moment,Finset.sum_apply,smul_eq_mul] using (congrFun (mass_center p x hp s) 1).symm
  unfold dot
  simp_rw [mul_add,Finset.sum_add_distrib]
  have hh0 : ∑ h,p s h*T s m*(x h 0*y m 0) =
      T s m*(∑ h,p s h*x h 0)*y m 0 := by
    rw [Finset.mul_sum,Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro h _
    ring
  have hh1 : ∑ h,p s h*T s m*(x h 1*y m 1) =
      T s m*(∑ h,p s h*x h 1)*y m 1 := by
    rw [Finset.mul_sum,Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro h _
    ring
  rw [hh0,hh1,h0,h1]
  ring

end Additional
end ClockworkPosterior
#print axioms ClockworkPosterior.pCenter_sq_le
#print axioms ClockworkPosterior.terminal_dot_conditional

namespace ClockworkPosterior
open scoped BigOperators

theorem weighted_scalar_square {I:Type*} [Fintype I] (w x:I→ℝ)
    (hw0:∀ i,0≤w i) (hw1:∑ i,w i=1) :
    (∑ i,w i*x i)^2≤∑ i,w i*(x i)^2 := by
  let a:=∑ i,w i*x i
  have h0 : 0≤∑ i,w i*(x i-a)^2 := Finset.sum_nonneg fun i _=>mul_nonneg (hw0 i) (by positivity)
  have he : (∑ i,w i*(x i-a)^2)=(∑ i,w i*(x i)^2)-a^2 := by
    calc
      _ = ∑ i,(w i*(x i)^2-2*a*(w i*x i)+w i*a^2) := by
        apply Finset.sum_congr rfl
        intro i _
        ring
      _ = _ := by rw [Finset.sum_add_distrib,Finset.sum_sub_distrib,←Finset.mul_sum,←Finset.sum_mul,hw1]; change _ - 2*a*a+1*a^2 = _; ring
  rw [he] at h0
  linarith

theorem terminal_dot_energy_bound {S H M:Type*} [Fintype S] [Fintype H] [Fintype M]
    (p:S→H→ℝ) (x:H→Plane) (y:M→Plane) (T:S→M→ℝ)
    (hp:∀ s h,0≤p s h) (hp1:∑ s,marginal p s=1)
    (hT:∀ s m,0≤T s m) (hT1:∀ s,∑ m,T s m=1) (hy:∀ m,sq (y m)=1) :
    (∑ s,∑ m,∑ h,p s h*T s m*dot (x h) (y m))^2≤
      ∑ s,marginal p s*sq (center p x s) := by
  rw [terminal_dot_conditional p x y T hp]
  let w (u:S×M):ℝ := marginal p u.1*T u.1 u.2
  let f (u:S×M):ℝ := dot (center p x u.1) (y u.2)
  have hw0 (u:S×M) : 0≤w u := mul_nonneg (marginal_nonneg p hp _) (hT _ _)
  have hw1 : ∑ u,w u=1 := by
    unfold w
    rw [Fintype.sum_prod_type]
    simp_rw [←Finset.mul_sum,hT1,mul_one]
    exact hp1
  calc
    _ = (∑ u,w u*f u)^2 := by simp [w,f,Fintype.sum_prod_type]
    _ ≤ ∑ u,w u*(f u)^2 := weighted_scalar_square w f hw0 hw1
    _ ≤ ∑ u,w u*sq (center p x u.1) :=
      Finset.sum_le_sum fun u _=>mul_le_mul_of_nonneg_left (dot_sq_le _ _ (hy _)) (hw0 u)
    _ = _ := by
      unfold w
      rw [Fintype.sum_prod_type]
      simp_rw [←Finset.sum_mul,←Finset.mul_sum,hT1,mul_one]

theorem witness_implies_energy {S H M:Type*} [Fintype S] [Fintype H] [Fintype M]
    (p:S→H→ℝ) (x:H→Plane) (y:M→Plane) (T:S→M→ℝ)
    (hp:∀ s h,0≤p s h) (hp1:∑ s,marginal p s=1)
    (hT:∀ s m,0≤T s m) (hT1:∀ s,∑ m,T s m=1) (hy:∀ m,sq (y m)=1)
    (hWitness:1/25≤∑ s,∑ m,∑ h,p s h*T s m*dot (x h) (y m)) :
    1/625≤∑ s,marginal p s*sq (center p x s) := by
  have h:=terminal_dot_energy_bound p x y T hp hp1 hT hT1 hy
  have hs:=mul_self_le_mul_self (show (0:ℝ)≤1/25 by norm_num) hWitness
  nlinarith only [hs,h]

/-- Numerical mass bound used by the manuscript's first-exit argument. -/
theorem high_norm_mass {I:Type*} [Fintype I] (w z:I→ℝ)
    (hw:∀ i,0≤w i) (hw1:∑ i,w i=1) (hz:∀ i,z i≤4/25)
    (he:1/625≤∑ i,w i*z i) :
    (1/200:ℝ)≤∑ i,(if (1/1250:ℝ)≤z i then w i else 0) := by
  classical
  have hh (i:I) : w i*z i≤w i*(1/1250)+(4/25)*(if (1/1250:ℝ)≤z i then w i else 0) := by
    split_ifs with h
    · have h' := mul_le_mul_of_nonneg_left (hz i) (hw i)
      linarith [hw i]
    · have h' := mul_le_mul_of_nonneg_left (le_of_not_ge h) (hw i)
      linarith
  have hs : (∑ i,w i*z i) ≤ ∑ i,(w i*(1/1250)+(4/25)*(if (1/1250:ℝ)≤z i then w i else 0)) := Finset.sum_le_sum (fun i _=>hh i)
  rw [Finset.sum_add_distrib,←Finset.sum_mul,←Finset.mul_sum,hw1] at hs
  linarith

end ClockworkPosterior
#print axioms ClockworkPosterior.witness_implies_energy
#print axioms ClockworkPosterior.high_norm_mass

namespace ClockworkPosterior
open scoped BigOperators

section Drift
variable {S J : Type*} [Fintype S] [Fintype J]

def previousOption (b : Option (S×J)) : Option S := b.map Prod.fst

noncomputable def localDrift (μ:S→ℝ) (K:ℕ→S→J→S→ℝ) (R:J→Plane→ₗ[ℝ]Plane)
    (x0:Plane) (n:ℕ) (t:Option S) (b:Option (S×J)) : ℝ :=
  match t,b with
  | some t,some (s,j)=>sq (R j (pCenter μ K R x0 n s)-pCenter μ K R x0 (n+1) t)
  | _,_=>0

theorem localDrift_nonneg (μ:S→ℝ) (K:ℕ→S→J→S→ℝ) (R:J→Plane→ₗ[ℝ]Plane)
    (x0:Plane) (n:ℕ) (t:Option S) (b:Option (S×J)) :
    0≤localDrift μ K R x0 n t b := by
  rcases t with _|t <;> rcases b with _|⟨s,j⟩ <;> simp [localDrift,sq_nonneg]

/-- Finite reverse-chain expected sum of squared transport drifts. -/
noncomputable def driftExp (μ:S→ℝ) (K:ℕ→S→J→S→ℝ) (R:J→Plane→ₗ[ℝ]Plane)
    (x0:Plane) (i:ℕ) : ℕ→Option S→ℝ
  | 0,_=>0
  | n+1,t=>∑ b,reverseProb μ K (i+n) t b*(localDrift μ K R x0 (i+n) t b+
      driftExp μ K R x0 i n (previousOption b))

theorem driftExp_none (μ:S→ℝ) (K:ℕ→S→J→S→ℝ) (R:J→Plane→ₗ[ℝ]Plane)
    (x0:Plane) (i:ℕ):∀ n,driftExp μ K R x0 i n none=0 := by
  intro n
  induction n with
  | zero=>rfl
  | succ n ih=>simp [driftExp,Fintype.sum_option,reverseProb,localDrift,previousOption,ih]

theorem driftExp_integrated (μ:S→ℝ) (K:ℕ→S→J→S→ℝ) (R:J→Plane→ₗ[ℝ]Plane)
    (x0:Plane) (i:ℕ) (hμ:∀ s,0≤μ s) (hK:∀ n s j t,0≤K n s j t)
    (hK1:∀ n s,∑ j,∑ t,K n s j t=1) (hR:∀ j v,sq (R j v)=sq v) :
    ∀ n,(∑ s,pMass μ K (i+n) s*driftExp μ K R x0 i n (some s))=
      energyAt μ K R x0 i-energyAt μ K R x0 (i+n) := by
  intro n
  induction n with
  | zero=>simp [driftExp]
  | succ n ih=>
    simp only [driftExp,Fintype.sum_option,Fintype.sum_prod_type,
      localDrift,previousOption,Option.map,driftExp_none,add_zero,mul_zero,zero_add,reverseProb]
    simp_rw [Finset.mul_sum,←mul_assoc,show i+(n+1)=i+n+1 by omega,
      ←backward_balance μ K hμ hK (i+n),mul_add,Finset.sum_add_distrib]
    have hstep := pEnergy_step μ K R x0 hμ hK hK1 hR (i+n)
    have hstep' : (∑ t,∑ s,∑ j,pMass μ K (i+n) s*K (i+n) s j t*
        sq (R j (pCenter μ K R x0 (i+n) s)-pCenter μ K R x0 (i+n+1) t)) =
          energyAt μ K R x0 (i+n)-energyAt μ K R x0 (i+n+1) := hstep
    rw [hstep']
    have hprev :
      (∑ t,∑ s,∑ j,pMass μ K (i+n) s*K (i+n) s j t*driftExp μ K R x0 i n (some s)) =
        ∑ s,pMass μ K (i+n) s*driftExp μ K R x0 i n (some s) := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro s _
      rw [Finset.sum_comm]
      simp_rw [←Finset.sum_mul,←Finset.mul_sum,hK1,mul_one]
    rw [hprev,ih]
    ring

/-- Probability that the accumulated squared drift exceeds a², computed
on exactly the same Bayes-reversed finite history tree. -/
noncomputable def driftTail (μ:S→ℝ) (K:ℕ→S→J→S→ℝ) (R:J→Plane→ₗ[ℝ]Plane)
    (x0:Plane) (i:ℕ) (a2:ℝ) : ℕ→Option S→ℝ→ℝ := by
  classical
  exact fun n => Nat.rec
    (fun _ acc=>if a2<acc then 1 else 0)
    (fun n prev t acc=>∑ b,reverseProb μ K (i+n) t b*
      prev (previousOption b) (acc+localDrift μ K R x0 (i+n) t b)) n

theorem driftTail_markov (μ:S→ℝ) (K:ℕ→S→J→S→ℝ) (R:J→Plane→ₗ[ℝ]Plane)
    (x0:Plane) (i:ℕ) (a2:ℝ) (hμ:∀ s,0≤μ s) (hK:∀ n s j t,0≤K n s j t) :
    ∀ n t acc,0≤acc→a2*driftTail μ K R x0 i a2 n t acc≤acc+driftExp μ K R x0 i n t := by
  classical
  intro n
  induction n with
  | zero=>
    intro t acc ha
    change a2*(if a2<acc then (1:ℝ) else 0)≤acc+0
    split_ifs <;> linarith
  | succ n ih=>
    intro t acc ha
    change a2*(∑ b,reverseProb μ K (i+n) t b*driftTail μ K R x0 i a2 n (previousOption b)
      (acc+localDrift μ K R x0 (i+n) t b))≤acc+driftExp μ K R x0 i (n+1) t
    rw [Finset.mul_sum]
    have hb (b:Option (S×J)) : 0≤acc+localDrift μ K R x0 (i+n) t b :=
      add_nonneg ha (localDrift_nonneg μ K R x0 (i+n) t b)
    calc
      _ ≤ ∑ b,reverseProb μ K (i+n) t b*
        (acc+localDrift μ K R x0 (i+n) t b+driftExp μ K R x0 i n (previousOption b)) := by
        apply Finset.sum_le_sum
        intro b _
        rw [mul_left_comm a2]
        exact mul_le_mul_of_nonneg_left (ih _ _ (hb b)) (reverseProb_nonneg μ K hμ hK _ _ _)
      _ = _ := by
        rw [driftExp]
        simp_rw [add_assoc,mul_add,Finset.sum_add_distrib,←Finset.sum_mul,reverseProb_row μ K hμ hK,one_mul]

/-- Markov bound on the actual accumulated squared drift, in terms of the
forward posterior-energy drop. Together with integrated_first_exit this
is the finite two-event estimate used by the lower proof. -/
theorem integrated_drift_tail (μ:S→ℝ) (K:ℕ→S→J→S→ℝ) (R:J→Plane→ₗ[ℝ]Plane)
    (x0:Plane) (i n:ℕ) (a2:ℝ) (hμ:∀ s,0≤μ s) (hK:∀ n s j t,0≤K n s j t)
    (hK1:∀ n s,∑ j,∑ t,K n s j t=1) (hR:∀ j v,sq (R j v)=sq v) :
    a2*(∑ s,pMass μ K (i+n) s*driftTail μ K R x0 i a2 n (some s) 0)≤
      energyAt μ K R x0 i-energyAt μ K R x0 (i+n) := by
  rw [Finset.mul_sum]
  calc
    _ ≤ ∑ s,pMass μ K (i+n) s*driftExp μ K R x0 i n (some s) := by
      apply Finset.sum_le_sum
      intro s _
      rw [mul_left_comm a2]
      have h := driftTail_markov μ K R x0 i a2 hμ hK n (some s) 0 (by norm_num)
      exact mul_le_mul_of_nonneg_left (by simpa using h) (pMass_nonneg μ K hμ hK _ _)
    _ = _ := driftExp_integrated μ K R x0 i hμ hK hK1 hR n

end Drift
end ClockworkPosterior
#print axioms ClockworkPosterior.integrated_drift_tail

namespace ClockworkPosterior
open scoped BigOperators

section GoodTree
variable {S J:Type*} [Fintype S] [Fintype J]

theorem actualExit_nonneg (μ:S→ℝ) (K:ℕ→S→J→S→ℝ) (R:J→Plane→ₗ[ℝ]Plane)
    (x0:Plane) (i:ℕ) (target:Plane) (a2:ℝ)
    (hμ:∀ s,0≤μ s) (hK:∀ n s j t,0≤K n s j t) :
    ∀ n s,0≤actualExit μ K R x0 i target a2 n s := by
  classical
  intro n
  induction n with
  | zero=>
    intro s
    change 0≤(if a2≤sq (reverseVal μ K R x0 i s-target) then (1:ℝ) else 0)
    split_ifs <;> norm_num
  | succ n ih=>
    intro s
    change 0≤(if a2≤sq (reverseVal μ K R x0 (i+(n+1)) s-target) then (1:ℝ)
      else ∑ b,reverseProb μ K (i+n) s.1 b*actualExit μ K R x0 i target a2 n (reverseNext R s b))
    split_ifs
    · norm_num
    · exact Finset.sum_nonneg fun b _=>mul_nonneg (reverseProb_nonneg μ K hμ hK _ _ _) (ih _)

theorem driftTail_nonneg (μ:S→ℝ) (K:ℕ→S→J→S→ℝ) (R:J→Plane→ₗ[ℝ]Plane)
    (x0:Plane) (i:ℕ) (a2:ℝ) (hμ:∀ s,0≤μ s) (hK:∀ n s j t,0≤K n s j t) :
    ∀ n t acc,0≤driftTail μ K R x0 i a2 n t acc := by
  classical
  intro n
  induction n with
  | zero=>
    intro t acc
    change 0≤(if a2<acc then (1:ℝ) else 0)
    split_ifs <;> norm_num
  | succ n ih=>
    intro t acc
    change 0≤∑ b,reverseProb μ K (i+n) t b*driftTail μ K R x0 i a2 n (previousOption b)
      (acc+localDrift μ K R x0 (i+n) t b)
    exact Finset.sum_nonneg fun b _=>mul_nonneg (reverseProb_nonneg μ K hμ hK _ _ _) (ih _ _)

/-- Probability of both staying within the target ball at all reverse
cuts and acquiring at most a² total squared drift. -/
noncomputable def goodTree (μ:S→ℝ) (K:ℕ→S→J→S→ℝ) (R:J→Plane→ₗ[ℝ]Plane)
    (x0:Plane) (i:ℕ) (target:Plane) (a2:ℝ) : ℕ→ReverseState S→ℝ→ℝ := by
  classical
  exact fun n=>Nat.rec
    (fun s acc=>if a2≤sq (reverseVal μ K R x0 i s-target) then 0
        else if acc≤a2 then 1 else 0)
    (fun n prev s acc=>if a2≤sq (reverseVal μ K R x0 (i+(n+1)) s-target) then 0
        else ∑ b,reverseProb μ K (i+n) s.1 b*
          prev (reverseNext R s b) (acc+localDrift μ K R x0 (i+n) s.1 b)) n

theorem goodTree_union (μ:S→ℝ) (K:ℕ→S→J→S→ℝ) (R:J→Plane→ₗ[ℝ]Plane)
    (x0:Plane) (i:ℕ) (target:Plane) (a2:ℝ)
    (hμ:∀ s,0≤μ s) (hK:∀ n s j t,0≤K n s j t) :
    ∀ n s acc,1-actualExit μ K R x0 i target a2 n s-
      driftTail μ K R x0 i a2 n s.1 acc≤goodTree μ K R x0 i target a2 n s acc := by
  classical
  intro n
  induction n with
  | zero=>
    intro s acc
    change 1-(if a2≤sq (reverseVal μ K R x0 i s-target) then (1:ℝ) else 0)-
      (if a2<acc then 1 else 0) ≤
      (if a2≤sq (reverseVal μ K R x0 i s-target) then 0 else if acc≤a2 then 1 else 0)
    split_ifs <;> norm_num; linarith
  | succ n ih=>
    intro s acc
    let P (b:Option (S×J)) := reverseProb μ K (i+n) s.1 b
    let s' (b:Option (S×J)) := reverseNext R s b
    let acc' (b:Option (S×J)) := acc+localDrift μ K R x0 (i+n) s.1 b
    let E (b:Option (S×J)) := actualExit μ K R x0 i target a2 n (s' b)
    let D (b:Option (S×J)) := driftTail μ K R x0 i a2 n (s' b).1 (acc' b)
    let G (b:Option (S×J)) := goodTree μ K R x0 i target a2 n (s' b) (acc' b)
    have hprev (b:Option (S×J)) : (s' b).1=previousOption b := by
      rcases b with _|⟨t,j⟩ <;> rfl
    have hSumD : (∑ b,P b*driftTail μ K R x0 i a2 n (previousOption b) (acc' b))=∑ b,P b*D b := by
      apply Finset.sum_congr rfl
      intro b _
      simp [D,hprev]
    change 1-(if a2≤sq (reverseVal μ K R x0 (i+(n+1)) s-target) then 1 else ∑ b,P b*E b)-
      (∑ b,P b*driftTail μ K R x0 i a2 n (previousOption b) (acc' b)) ≤
      (if a2≤sq (reverseVal μ K R x0 (i+(n+1)) s-target) then 0 else ∑ b,P b*G b)
    rw [hSumD]
    split_ifs
    · have hn : 0≤∑ b,P b*D b :=
        Finset.sum_nonneg fun b _=>mul_nonneg (reverseProb_nonneg μ K hμ hK _ _ _)
          (driftTail_nonneg μ K R x0 i a2 hμ hK _ _ _)
      linarith
    · calc
        _ = ∑ b,P b*(1-E b-D b) := by
          simp_rw [mul_sub,mul_one,Finset.sum_sub_distrib]
          dsimp [P]
          rw [reverseProb_row μ K hμ hK]
        _ ≤ _ := Finset.sum_le_sum fun b _=>
          mul_le_mul_of_nonneg_left (ih (s' b) (acc' b)) (reverseProb_nonneg μ K hμ hK _ _ _)

/-- Exact constants of the written good-word argument, before pushing
the event to the observable word alphabet. -/
theorem integrated_good_lower (μ:S→ℝ) (K:ℕ→S→J→S→ℝ) (R:J→Plane→ₗ[ℝ]Plane)
    (x0:Plane) (i n:ℕ) (hμ:∀ s,0≤μ s) (hμ1:∑ s,μ s=1)
    (hK:∀ n s j t,0≤K n s j t) (hK1:∀ n s,∑ j,∑ t,K n s j t=1)
    (hR:∀ j v,sq (R j v)=sq v) (hr:sq x0≤4/25)
    (hE:1/625≤energyAt μ K R x0 (i+n))
    (hDrop:energyAt μ K R x0 i-energyAt μ K R x0 (i+n)≤(4/25)/1000000) :
    (1/400:ℝ)≤ ∑ s,if (1/1250:ℝ)≤sq (pCenter μ K R x0 (i+n) s) then
      pMass μ K (i+n) s*goodTree μ K R x0 i (pCenter μ K R x0 (i+n) s)
        (1/5000) n (some s,LinearMap.id) 0 else 0 := by
  classical
  let p := pMass μ K (i+n)
  let z := pCenter μ K R x0 (i+n)
  let E (s:S):ℝ := actualExit μ K R x0 i (z s) (1/5000) n (some s,LinearMap.id)
  let D (s:S):ℝ := driftTail μ K R x0 i (1/5000) n (some s) 0
  let G (s:S):ℝ := goodTree μ K R x0 i (z s) (1/5000) n (some s,LinearMap.id) 0
  have hHigh := high_norm_mass p (fun s=>sq (z s)) (pMass_nonneg μ K hμ hK _)
    (pMass_total μ K hμ1 hK1 _) (fun s=>(pCenter_sq_le μ K R x0 hμ hK hR _ s).trans hr) hE
  have hExit := integrated_first_exit μ K R x0 i n (1/5000) hμ hK hK1 hR
  have hDrift := integrated_drift_tail μ K R x0 i n (1/5000) hμ hK hK1 hR
  change (1/5000:ℝ)*(∑ s,p s*E s)≤_ at hExit
  change (1/5000:ℝ)*(∑ s,p s*D s)≤_ at hDrift
  have hpt (s:S) : (if (1/1250:ℝ)≤sq (z s) then p s else 0)-p s*E s-p s*D s ≤
      (if (1/1250:ℝ)≤sq (z s) then p s*G s else 0) := by
    split_ifs with hs
    · have hh:=mul_le_mul_of_nonneg_left (goodTree_union μ K R x0 i (z s) (1/5000) hμ hK n (some s,LinearMap.id) 0)
        (pMass_nonneg μ K hμ hK (i+n) s)
      change p s*(1-E s-D s)≤p s*G s at hh
      nlinarith only [hh]
    · have hE0 := mul_nonneg (pMass_nonneg μ K hμ hK (i+n) s)
        (actualExit_nonneg μ K R x0 i (z s) (1/5000) hμ hK n (some s,LinearMap.id))
      have hD0 := mul_nonneg (pMass_nonneg μ K hμ hK (i+n) s)
        (driftTail_nonneg μ K R x0 i (1/5000) hμ hK n (some s) 0)
      change 0≤p s*E s at hE0
      change 0≤p s*D s at hD0
      linarith
  have hsum : (∑ s,((if (1/1250:ℝ)≤sq (z s) then p s else 0)-p s*E s-p s*D s))≤
      ∑ s,if (1/1250:ℝ)≤sq (z s) then p s*G s else 0 :=
    Finset.sum_le_sum fun s _=>hpt s
  rw [Finset.sum_sub_distrib,Finset.sum_sub_distrib] at hsum
  change (1/400:ℝ)≤∑ s,if (1/1250:ℝ)≤sq (z s) then p s*G s else 0
  linarith only [hHigh,hExit,hDrift,hDrop,hsum]

end GoodTree
end ClockworkPosterior
#print axioms ClockworkPosterior.integrated_good_lower
