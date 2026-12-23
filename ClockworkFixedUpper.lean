module

public import ClockworkExactUpper
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import ClockworkStatement

@[expose] public section

namespace ClockworkCohorts

def offset (L : ℕ) (b : Bool) : ℕ := if b then L else 0

def age (L t : ℕ) (b : Bool) : ℕ := (t + offset L b) % (2*L)

def young (L t : ℕ) : Bool := if t%(2*L)<L then false else true

theorem age_lt (L t : ℕ) (b : Bool) (hL : 0<L) :
    age L t b < 2*L := Nat.mod_lt _ (by omega)

theorem age_succ (L t : ℕ) (b : Bool) (hL : 0<L) :
    age L (t+1) b = (age L t b + 1) % (2*L) := by
  unfold age
  rw [show t+1+offset L b = (t+offset L b)+1 by omega, Nat.add_mod]
  rw [Nat.mod_eq_of_lt (show 1<2*L by omega)]

theorem age_succ_no_wrap (L t : ℕ) (b : Bool) (hL : 0<L)
    (h : age L t b+1<2*L) : age L (t+1) b = age L t b+1 := by
  rw [age_succ L t b hL, Nat.mod_eq_of_lt h]

theorem young_age (L t : ℕ) (hL : 0<L) : age L t (young L t)<L := by
  have hmod : t%(2*L)<2*L := Nat.mod_lt _ (by omega)
  unfold young
  split_ifs with h
  · simpa [age,offset] using h
  · change (t+L)%(2*L)<L
    rw [Nat.add_mod, Nat.mod_eq_of_lt (show L<2*L by omega)]
    rw [Nat.mod_eq_sub_mod (show 2*L≤t%(2*L)+L by omega)]
    rw [Nat.mod_eq_of_lt (show t%(2*L)+L-2*L<2*L by omega)]
    omega

def ordinary {B : Type*} (a : Bool ⊕ B) : Prop := match a with
  | .inl _ => True
  | .inr _ => False

instance {B} (a : Bool ⊕ B) : Decidable (ordinary a) := by
  cases a <;> simp [ordinary] <;> infer_instance

def cohortNext {B : Type*} (L t : ℕ) (b : Bool) (a : Bool ⊕ B) : Bool :=
  if ordinary a then b else young L (t+1)

def safe {B : Type*} (L : ℕ) : List (Bool ⊕ B) → ℕ → Bool → Prop
  | [],_,_ => True
  | a::w,t,b => (ordinary a → age L t b+1<2*L) ∧
      safe L w (t+1) (cohortNext L t b a)

def runFree {B : Type*} (L : ℕ) : List (Bool ⊕ B) → ℕ → Prop
  | [],_ => True
  | a::w,r => if ordinary a then r+1<L ∧ runFree L w (r+1)
      else runFree L w 0

theorem runfree_safe {B : Type*} (L : ℕ) (hL : 0<L) :
    ∀ (w : List (Bool ⊕ B)) t b r,
      r<L → age L t b < L+r → runFree L w r → safe L w t b := by
  intro w
  induction w with
  | nil => intros; trivial
  | cons a w ih =>
    intro t b r hr ha hf
    rcases a with tag|mark
    · simp [runFree,ordinary] at hf
      have hw : age L t b+1 < 2*L := by omega
      refine ⟨fun _=>hw,?_⟩
      have hnext : cohortNext (B := B) L t b (.inl tag)=b := by simp [cohortNext,ordinary]
      rw [hnext]
      apply ih (t+1) b (r+1) hf.1 _ hf.2
      rw [age_succ_no_wrap L t b hL hw]
      omega
    · simp [runFree,ordinary] at hf
      refine ⟨fun h=>False.elim h,?_⟩
      have hnext : cohortNext L t b (.inr mark)=young L (t+1) := by simp [cohortNext,ordinary]
      rw [hnext]
      exact ih (t+1) (young L (t+1)) 0 hL (by simpa using young_age L (t+1) hL) hf

end ClockworkCohorts
#print axioms ClockworkCohorts.runfree_safe

namespace ClockworkCohorts

open scoped BigOperators

variable {B I V : Type*} [Fintype I] [AddCommGroup V] [Module ℝ V]

/-- Exact agreement on any word that avoids a cohort wrap. The stochastic
kernel can do anything on wrap edges, but must not change the cohort other
than the prescribed reset choice. The finite proof tracks all hidden labels,
not just one favorable path. -/
theorem safe_suffix_transport
    (L : ℕ) (M : (Bool ⊕ B) → V →ₗ[ℝ] V) (mass : V →ₗ[ℝ] ℝ)
    (state : ℕ → Bool × I → V) (K : ℕ → Bool × I → (Bool ⊕ B) → Bool × I → ℝ)
    (hnorm : ∀ t i, mass (state t i)=1)
    (hSupp : ∀ t i a j, j.1 ≠ cohortNext L t i.1 a → K t i a j=0)
    (hTrans : ∀ t i a, (ordinary a → age L t i.1+1<2*L) →
      (∑ j,K t i a j • state (t+1) j)=M a (state t i)) :
    ∀ w t i, safe L w t i.1 →
      ClockworkTransport.clockedLaw K w t i =
        ClockworkTransport.suffixFunctional M mass w (state t i) := by
  intro w
  induction w with
  | nil => intro t i _; simp [ClockworkTransport.clockedLaw,ClockworkTransport.suffixFunctional,hnorm]
  | cons a w ih =>
    intro t i hs
    rw [ClockworkTransport.clockedLaw]
    have he (j : Bool × I) :
        K t i a j*ClockworkTransport.clockedLaw K w (t+1) j =
        K t i a j*ClockworkTransport.suffixFunctional M mass w (state (t+1) j) := by
      by_cases hj : j.1=cohortNext L t i.1 a
      · have hjSafe : safe L w (t+1) j.1 := by rw [hj]; exact hs.2
        rw [ih (t+1) j hjSafe]
      · rw [hSupp t i a j hj,zero_mul,zero_mul]
    simp_rw [he]
    change (∑ j,K t i a j * ClockworkTransport.suffixFunctional M mass w (state (t+1) j)) =
      ClockworkTransport.suffixFunctional M mass w (M a (state t i))
    simp_rw [← smul_eq_mul,← map_smul]
    rw [← map_sum,hTrans t i a hs.1]

theorem good_record_transport
    (L : ℕ) (hL : 0<L) (M : (Bool ⊕ B) → V →ₗ[ℝ] V) (mass : V →ₗ[ℝ] ℝ)
    (state : ℕ → Bool × I → V) (K : ℕ → Bool × I → (Bool ⊕ B) → Bool × I → ℝ)
    (μ : Bool × I → ℝ) (initial : V)
    (hnorm : ∀ t i, mass (state t i)=1)
    (hSupp : ∀ t i a j, j.1 ≠ cohortNext L t i.1 a → K t i a j=0)
    (hTrans : ∀ t i a, (ordinary a → age L t i.1+1<2*L) →
      (∑ j,K t i a j • state (t+1) j)=M a (state t i))
    (hμSupp : ∀ j, j.1 ≠ young L 0 → μ j=0)
    (hInit : ∑ j, μ j • state 0 j=initial) :
    ∀ w, runFree L w 0 →
      (∑ j,μ j*ClockworkTransport.clockedLaw K w 0 j) =
        ClockworkTransport.suffixFunctional M mass w initial := by
  intro w hW
  have he (j : Bool × I) : μ j*ClockworkTransport.clockedLaw K w 0 j =
      μ j*ClockworkTransport.suffixFunctional M mass w (state 0 j) := by
    by_cases hj : j.1=young L 0
    · have hs : safe L w 0 j.1 := by
        apply runfree_safe L hL w 0 j.1 0 hL _ hW
        rw [hj,Nat.add_zero]
        exact young_age L 0 hL
      rw [safe_suffix_transport L M mass state K hnorm hSupp hTrans w 0 j hs]
    · rw [hμSupp j hj,zero_mul,zero_mul]
  simp_rw [he,← smul_eq_mul,← map_smul]
  rw [← map_sum,hInit]

end ClockworkCohorts
#print axioms ClockworkCohorts.good_record_transport

namespace ClockworkUpper
open Real ClockworkCohorts
open scoped BigOperators

theorem sum_support_cohort {I X : Type*} [Fintype I] [AddCommMonoid X]
    (b : Bool) (F : Bool × I → X) (hF : ∀ j, j.1 ≠ b → F j = 0) :
    ∑ j,F j = ∑ k,F (b,k) := by
  rw [Fintype.sum_prod_type,Fintype.sum_bool]
  cases b
  · have hz (k : I) : F (true,k)=0 := hF _ (by simp)
    simp [hz]
  · have hz (k : I) : F (false,k)=0 := hF _ (by simp)
    simp [hz]

theorem cohort_good_from_geometry
    (q α c : ℝ) (L m : ℕ) (hL : 0<L)
    (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (hc : 1 ≤ c) (hpow : c^(2*L) ≤ 2)
    (W : Fin (2*m) → Fin (2*m) → ℝ)
    (hW0 : ∀ j k, 0 ≤ W j k) (hW1 : ∀ j, ∑ k,W j k=1)
    (hWC : ∀ j, cos ((j.val:ℝ)*ClockworkPolygon.mesh (2*m)+2*π*α) =
      c*(∑ k,W j k*cos ((k.val:ℝ)*ClockworkPolygon.mesh (2*m))))
    (hWS : ∀ j, sin ((j.val:ℝ)*ClockworkPolygon.mesh (2*m)+2*π*α) =
      c*(∑ k,W j k*sin ((k.val:ℝ)*ClockworkPolygon.mesh (2*m))))
    (hReset : ∀ t θ : ℝ, 0 ≤ t → t ≤ 4/5 →
        ∃ w : Fin (2*m) → ℝ, (∀ j, 0 ≤ w j) ∧ (∑ j, w j)=1 ∧
          (∑ j,w j*cos ((j.val:ℝ)*ClockworkPolygon.mesh (2*m)))=t*cos θ ∧
          (∑ j,w j*sin ((j.val:ℝ)*ClockworkPolygon.mesh (2*m)))=t*sin θ) :
    ∃ K : ℕ → (Bool × Fin (2*m)) → Symbol → (Bool × Fin (2*m)) → ℝ,
      ∃ μ : Bool × Fin (2*m) → ℝ,
      (∀ t i a j, 0 ≤ K t i a j) ∧
      (∀ t i, ∑ a,∑ j,K t i a j=1) ∧
      (∀ t i b, ∑ j,K t i (.inl b) j=q/2) ∧
      (∀ j, 0 ≤ μ j) ∧ (∑ j,μ j=1) ∧
      ∀ w : List Symbol, runFree L w 0 →
        (∑ j,μ j * ClockworkTransport.clockedLaw K w 0 j) =
          ClockworkTransport.suffixFunctional (channel q α) mass w (v3 1 0 0) := by
  classical
  have hcpos : 0 < c := by linarith
  obtain ⟨z,hz0,hz1,hzC,hzS⟩ := hReset 0 0 (by norm_num) (by norm_num)
  simp at hzC hzS
  have hrel (t : ℕ) : 0 ≤ (2/5)/radius c t ∧ (2/5)/radius c t ≤ 4/5 := by
    have hR := radius_lower c hc t
    have hR0 : 0 < radius c t := by linarith
    refine ⟨by positivity,(div_le_iff₀ hR0).mpr ?_⟩
    linarith
  choose rwgt hr0 hr1 hrC hrS using fun t : ℕ => fun i : Fin 12 =>
    hReset ((2/5)/radius c t) (prepareAngle i) (hrel t).1 (hrel t).2
  let IW : Fin (2*m) → Fin (2*m) → ℝ :=
    fun i j => (if j=i then 1/c else 0)+(1-1/c)*z j
  have hIc : 1/c ≤ 1 := (div_le_one hcpos).mpr hc
  have hI0 (i j : Fin (2*m)) : 0 ≤ IW i j := by
    dsimp [IW]
    split_ifs
    · exact add_nonneg (by positivity) (mul_nonneg (sub_nonneg.mpr hIc) (hz0 j))
    · exact add_nonneg (by norm_num) (mul_nonneg (sub_nonneg.mpr hIc) (hz0 j))
  have hIweighted (i : Fin (2*m)) (F : Fin (2*m)→ℝ) :
      (∑ j,IW i j*F j)=1/c*F i+(1-1/c)*(∑ j,z j*F j) := by
    simp [IW,add_mul,ite_mul,Finset.sum_add_distrib,mul_assoc,Finset.mul_sum]
  have hI1 (i : Fin (2*m)) : ∑ j,IW i j=1 := by
    have h := hIweighted i (fun _ => 1)
    simp [hz1] at h
    linarith
  have hIC (i : Fin (2*m)) :
      ∑ j,IW i j*cos ((j.val:ℝ)*ClockworkPolygon.mesh (2*m)) =
        cos ((i.val:ℝ)*ClockworkPolygon.mesh (2*m))/c := by
    rw [hIweighted,hzC]
    ring
  have hIS (i : Fin (2*m)) :
      ∑ j,IW i j*sin ((j.val:ℝ)*ClockworkPolygon.mesh (2*m)) =
        sin ((i.val:ℝ)*ClockworkPolygon.mesh (2*m))/c := by
    rw [hIweighted,hzS]
    ring
  have hIdle (t : ℕ) (i : Fin (2*m)) :
      ∑ j,IW i j • vertex m c (t+1) j = vertex m c t i := by
    rw [weighted_vertex,hI1,hIC,hIS,radius_succ]
    unfold vertex
    congr 1 <;> field_simp
  have hRotor (t : ℕ) (i : Fin (2*m)) :
      ∑ j,W i j • vertex m c (t+1) j = rotor α (vertex m c t i) := by
    rw [weighted_vertex,hW1,radius_succ]
    have hC : c * radius c t * (∑ k,W i k*cos ((k.val:ℝ)*ClockworkPolygon.mesh (2*m))) =
        radius c t*cos ((i.val:ℝ)*ClockworkPolygon.mesh (2*m)+2*π*α) := by
      rw [hWC i]
      ring
    have hS : c * radius c t * (∑ k,W i k*sin ((k.val:ℝ)*ClockworkPolygon.mesh (2*m))) =
        radius c t*sin ((i.val:ℝ)*ClockworkPolygon.mesh (2*m)+2*π*α) := by
      rw [hWS i]
      ring
    rw [hC,hS]
    funext d
    fin_cases d <;> simp [rotor,vertex,v3,cos_add,sin_add] <;> ring
  have hRst (t : ℕ) (i : Fin 12) :
      ∑ j,rwgt t i j • vertex m c t j = prep i := by
    rw [weighted_vertex,hr1,hrC,hrS]
    unfold prep
    have hR0 : radius c t ≠ 0 := by
      have := radius_lower c hc t
      linarith
    congr 1 <;> field_simp

  let state (t : ℕ) (i : Bool × Fin (2*m)) := vertex m c (age L t i.1) i.2
  let localK (t : ℕ) (i : Bool × Fin (2*m)) (a : Symbol) (j : Fin (2*m)) : ℝ :=
    match a with
    | .inl false => q/2 * (if age L t i.1+1<2*L then IW i.2 j else z j)
    | .inl true => q/2 * (if age L t i.1+1<2*L then W i.2 j else z j)
    | .inr (k,r) => ((1-q)/144*readout k (state t i))*rwgt (age L (t+1) (young L (t+1))) r j
  let K (t : ℕ) (i : Bool × Fin (2*m)) (a : Symbol) (j : Bool × Fin (2*m)) : ℝ :=
    if j.1=cohortNext L t i.1 a then localK t i a j.2 else 0
  have hSupp (t : ℕ) (i : Bool × Fin (2*m)) (a : Symbol) (j : Bool × Fin (2*m))
      (hj : j.1 ≠ cohortNext L t i.1 a) : K t i a j=0 := by simp [K,hj]
  have hKloc (t : ℕ) (i : Bool × Fin (2*m)) (a : Symbol) (j : Fin (2*m)) :
      K t i a (cohortNext L t i.1 a,j)=localK t i a j := by simp [K]
  have hLoc0 (t : ℕ) (i : Bool × Fin (2*m)) (a : Symbol) (j : Fin (2*m)) :
      0 ≤ localK t i a j := by
    rcases a with b|⟨k,r⟩
    · cases b
      · dsimp [localK]
        split_ifs
        · exact mul_nonneg (by positivity) (hI0 _ _)
        · exact mul_nonneg (by positivity) (hz0 _)
      · dsimp [localK]
        split_ifs
        · exact mul_nonneg (by positivity) (hW0 _ _)
        · exact mul_nonneg (by positivity) (hz0 _)
    · have hR0 : 0 ≤ radius c (age L t i.1) := by have := radius_lower c hc (age L t i.1); linarith
      have hR1 := radius_upper c hc (2*L) (age L t i.1) (le_of_lt (age_lt L t i.1 hL)) hpow
      exact mul_nonneg (mul_nonneg (by linarith) (vertex_readout_nonneg m c _ _ k hR0 hR1)) (hr0 _ _ _)
  have hK0 (t : ℕ) (i : Bool × Fin (2*m)) (a : Symbol) (j : Bool × Fin (2*m)) :
      0 ≤ K t i a j := by
    dsimp [K]
    split_ifs
    · exact hLoc0 _ _ _ _
    · norm_num
  have hKOrd (t : ℕ) (i : Bool × Fin (2*m)) (b : Bool) :
      ∑ j,K t i (.inl b) j=q/2 := by
    rw [sum_support_cohort (cohortNext L t i.1 (.inl b)) _ (hSupp t i (.inl b))]
    simp_rw [hKloc]
    cases b <;> by_cases hw : age L t i.1+1<2*L <;>
      simp [localK,hw,← Finset.mul_sum,hI1,hW1,hz1]
  have hKRst (t : ℕ) (i : Bool × Fin (2*m)) (k r : Fin 12) :
      ∑ j,K t i (.inr (k,r)) j=(1-q)/144*readout k (state t i) := by
    rw [sum_support_cohort (cohortNext L t i.1 (.inr (k,r))) _ (hSupp t i (.inr (k,r)))]
    simp [hKloc,localK,← Finset.mul_sum,hr1]
  have hK1 (t : ℕ) (i : Bool × Fin (2*m)) : ∑ a,∑ j,K t i a j=1 := by
    rw [Fintype.sum_sum_type,Fintype.sum_prod_type]
    simp_rw [hKOrd,hKRst]
    simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,Fintype.card_bool,nsmul_eq_mul]
    simp_rw [← mul_assoc]
    rw [← Finset.mul_sum]
    change 2*(q/2)+12*((1-q)/144)*(∑ k:Fin 12,readout k (vertex m c (age L t i.1) i.2))=1
    rw [vertex_readout_sum]
    ring
  have hMass (t : ℕ) (i : Bool × Fin (2*m)) : mass (state t i)=1 := by simp [state,mass,vertex,v3]
  have hTrans (t : ℕ) (i : Bool × Fin (2*m)) (a : Symbol)
      (hs : ordinary a → age L t i.1+1<2*L) :
      (∑ j,K t i a j • state (t+1) j)=channel q α a (state t i) := by
    rw [sum_support_cohort (cohortNext L t i.1 a) _
      (fun j hj => by rw [hSupp t i a j hj,zero_smul])]
    simp_rw [hKloc]
    rcases a with b|⟨k,r⟩
    · have hw := hs (show ordinary (.inl b : Symbol) by trivial)
      have hnext : age L (t+1) (cohortNext L t i.1 (.inl b : Symbol)) = age L t i.1+1 := by
        simp [cohortNext,ordinary,age_succ_no_wrap L t i.1 hL hw]
      cases b
      · simp only [localK,hw,↓reduceIte,state,hnext]
        rw [scale_weights,hIdle]
        simp [channel]
      · simp only [localK,hw,↓reduceIte,state,hnext]
        rw [scale_weights,hRotor]
        simp [channel]
    · have hnext : cohortNext L t i.1 (.inr (k,r) : Symbol)=young L (t+1) := by simp [cohortNext,ordinary]
      simp only [localK,state,hnext]
      rw [scale_weights,hRst]
      simp [channel,smul_smul]
  let μ (j : Bool × Fin (2*m)) := if j.1=young L 0 then z j.2 else 0
  have hμSupp (j : Bool × Fin (2*m)) (hj : j.1 ≠ young L 0) : μ j=0 := by simp [μ,hj]
  have hμ0 (j : Bool × Fin (2*m)) : 0≤μ j := by
    dsimp [μ]
    split_ifs
    · exact hz0 _
    · norm_num
  have hμ1 : ∑ j,μ j=1 := by
    rw [sum_support_cohort (young L 0) μ hμSupp]
    simp [μ,hz1]
  have hInit : ∑ j,μ j • state 0 j=v3 1 0 0 := by
    rw [sum_support_cohort (young L 0) _
      (fun j hj => by rw [hμSupp j hj,zero_smul])]
    simp only [μ,↓reduceIte,state]
    rw [weighted_vertex,hz1,hzC,hzS]
    simp
  exact ⟨K,μ,hK0,hK1,hKOrd,hμ0,hμ1,
    good_record_transport L hL (channel q α) mass state K μ (v3 1 0 0)
      hMass hSupp hTrans hμSupp hInit⟩

end ClockworkUpper
#print axioms ClockworkUpper.cohort_good_from_geometry

namespace ClockworkCohorts
open scoped BigOperators

def prefixOrd {B : Type*} : ℕ → List (Bool ⊕ B) → Prop
  | 0, _ => True
  | _+1, [] => False
  | L+1, a::w => ordinary a ∧ prefixOrd L w

def badRun {B : Type*} (L : ℕ) : List (Bool ⊕ B) → Prop
  | [] => False
  | a::w => prefixOrd L (a::w) ∨ badRun L w

theorem prefixOrd_of_bad_false {B : Type*} (L : ℕ) (hL : 0<L) (w : List (Bool ⊕ B)) :
    ¬badRun L w → ¬prefixOrd L w := by
  intro h
  cases w with
  | nil =>
    obtain ⟨l,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (ne_of_gt hL)
    simp [prefixOrd]
  | cons a w => exact fun hh => h (Or.inl hh)

theorem runfree_of_no_bad {B : Type*} (L : ℕ) (hL : 0<L) :
    ∀ (w : List (Bool ⊕ B)) r, r<L →
      ¬badRun L w → ¬prefixOrd (L-r) w → runFree L w r := by
  intro w
  induction w with
  | nil => intros; trivial
  | cons a w ih =>
    intro r hr hb hp
    have hb' : ¬badRun L w := fun h => hb (Or.inr h)
    rcases a with b|mark
    · have hh : r+1<L := by
        by_contra! h
        have hEq : L-r=1 := by omega
        rw [hEq] at hp
        exact hp ⟨trivial,trivial⟩
      have hp' : ¬prefixOrd (L-(r+1)) w := by
        intro he
        have hEq : L-r=(L-(r+1))+1 := by omega
        rw [hEq] at hp
        exact hp ⟨trivial,he⟩
      simp only [runFree,ordinary]
      exact ⟨hh,ih (r+1) hh hb' hp'⟩
    · simp only [runFree,ordinary]
      exact ih 0 hL hb' (by simpa using prefixOrd_of_bad_false L hL w hb')

theorem runfree_of_no_bad_start {B : Type*} (L : ℕ) (hL : 0<L) (w : List (Bool ⊕ B))
    (hb : ¬badRun L w) : runFree L w 0 :=
  runfree_of_no_bad L hL w 0 hL hb (by simpa using prefixOrd_of_bad_false L hL w hb)

section Probability

variable {A I : Type*} [Fintype A] [Fintype I]

omit [Fintype A] in
theorem clockedLaw_nonneg (K : ℕ → I → A → I → ℝ)
    (hK : ∀ t i a j, 0≤K t i a j) :
    ∀ w t i, 0≤ClockworkTransport.clockedLaw K w t i := by
  intro w
  induction w with
  | nil => intros; simp [ClockworkTransport.clockedLaw]
  | cons a w ih =>
    intro t i
    rw [ClockworkTransport.clockedLaw]
    exact Finset.sum_nonneg fun j _ => mul_nonneg (hK _ _ _ _) (ih _ _)

noncomputable def eventMass (K : ℕ → I → A → I → ℝ) (P : List A → Prop)
    (n t : ℕ) (i : I) : ℝ := by
  classical
  exact ∑ w : Fin n → A, if P (List.ofFn w) then ClockworkTransport.clockedLaw K (List.ofFn w) t i else 0

theorem eventMass_congr (K : ℕ → I → A → I → ℝ) (P Q : List A → Prop)
    (n t : ℕ) (i : I) (hPQ : ∀ w, P w ↔ Q w) :
    eventMass K P n t i = eventMass K Q n t i := by
  classical
  unfold eventMass
  simp_rw [hPQ]

theorem eventMass_zero (K : ℕ → I → A → I → ℝ) (P : List A → Prop) (t : ℕ) (i : I) :
    eventMass K P 0 t i = (by classical exact if P [] then (1:ℝ) else 0) := by
  classical
  simp [eventMass,ClockworkTransport.clockedLaw]

theorem eventMass_false (K : ℕ → I → A → I → ℝ) (n t : ℕ) (i : I) :
    eventMass K (fun _=>False) n t i=0 := by simp [eventMass]

theorem eventMass_succ (K : ℕ → I → A → I → ℝ) (P : List A → Prop)
    (n t : ℕ) (i : I) :
    eventMass K P (n+1) t i =
      ∑ a, ∑ j,K t i a j * eventMass K (fun w => P (a::w)) n (t+1) j := by
  classical
  unfold eventMass
  calc
    _ = ∑ p : A × (Fin n → A), if P (List.ofFn (Fin.cons p.1 p.2)) then
        ClockworkTransport.clockedLaw K (List.ofFn (Fin.cons p.1 p.2)) t i else 0 := by
        exact (Equiv.sum_comp (Fin.consEquiv fun _=>A) _).symm
    _ = ∑ a : A, ∑ w : Fin n → A, ∑ j,
      K t i a j*(if P (a::List.ofFn w) then ClockworkTransport.clockedLaw K (List.ofFn w) (t+1) j else 0) := by
      rw [Fintype.sum_prod_type]
      apply Finset.sum_congr rfl
      intro a _
      apply Finset.sum_congr rfl
      intro w _
      rw [List.ofFn_succ]
      simp only [Fin.cons_zero,Fin.cons_succ,ClockworkTransport.clockedLaw]
      split_ifs <;> simp
    _ = _ := by
      apply Finset.sum_congr rfl
      intro a _
      rw [Finset.sum_comm]
      simp_rw [← Finset.mul_sum]

theorem eventMass_true (K : ℕ → I → A → I → ℝ)
    (hK : ∀ t i, ∑ a,∑ j,K t i a j=1) :
    ∀ n t i, eventMass K (fun _=>True) n t i=1 := by
  intro n
  induction n with
  | zero => intros; rw [eventMass_zero]; simp
  | succ n ih =>
    intro t i
    rw [eventMass_succ]
    simp_rw [ih,mul_one]
    exact hK t i

theorem eventMass_union (K : ℕ → I → A → I → ℝ) (P Q : List A → Prop)
    (hK : ∀ t i a j, 0≤K t i a j) (n t : ℕ) (i : I) :
    eventMass K (fun w=>P w ∨ Q w) n t i ≤ eventMass K P n t i+eventMass K Q n t i := by
  classical
  unfold eventMass
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro w _
  have hn := clockedLaw_nonneg K hK (List.ofFn w) t i
  by_cases hp : P (List.ofFn w) <;> by_cases hq : Q (List.ofFn w) <;>
    simp [hp,hq]; linarith

end Probability

end ClockworkCohorts
#print axioms ClockworkCohorts.runfree_of_no_bad_start
#print axioms ClockworkCohorts.eventMass_succ

namespace ClockworkCohorts
open scoped BigOperators

section RunProbability
variable {B I : Type*} [Fintype B] [Fintype I]

theorem prefixOrd_mass_le (K : ℕ → I → (Bool ⊕ B) → I → ℝ)
    (q : ℝ) (hq : 0≤q)
    (hK0 : ∀ t i a j, 0≤K t i a j)
    (hK1 : ∀ t i, ∑ a,∑ j,K t i a j=1)
    (hOrd : ∀ t i b, ∑ j,K t i (.inl b) j=q/2) :
    ∀ L n t i, eventMass K (prefixOrd L) n t i ≤ q^L := by
  intro L
  induction L with
  | zero =>
    intro n t i
    change eventMass K (fun _=>True) n t i ≤ q^0
    rw [eventMass_true K hK1,pow_zero]
  | succ L ih =>
    intro n t i
    cases n with
    | zero =>
      rw [eventMass_zero]
      simp [prefixOrd]
      positivity
    | succ n =>
      rw [eventMass_succ,Fintype.sum_sum_type]
      have ho (b : Bool) (j : I) :
          eventMass K (fun w=>prefixOrd (L+1) (.inl b::w)) n (t+1) j =
            eventMass K (prefixOrd L) n (t+1) j := by
        apply eventMass_congr
        intro w
        simp [prefixOrd,ordinary]
      have hr (a : B) (j : I) :
          eventMass K (fun w=>prefixOrd (L+1) (.inr a::w)) n (t+1) j = 0 := by
        have he : eventMass K (fun w=>prefixOrd (L+1) (.inr a::w)) n (t+1) j =
            eventMass K (fun _=>False) n (t+1) j := by
          apply eventMass_congr
          intro w
          simp [prefixOrd,ordinary]
        rw [he,eventMass_false]
      simp_rw [ho,hr,mul_zero,Finset.sum_const_zero,add_zero]
      have hB (b : Bool) :
          (∑ j,K t i (.inl b) j*eventMass K (prefixOrd L) n (t+1) j) ≤ q/2*q^L := calc
        _ ≤ ∑ j,K t i (.inl b) j*q^L := by
          exact Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (ih n (t+1) j) (hK0 t i _ j)
        _ = _ := by rw [← Finset.sum_mul,hOrd]
      rw [Fintype.sum_bool]
      have hh := add_le_add (hB false) (hB true)
      rw [pow_succ]
      linarith

theorem badRun_mass_le (K : ℕ → I → (Bool ⊕ B) → I → ℝ)
    (q : ℝ) (hq : 0≤q) (L : ℕ) (hL : 0<L)
    (hK0 : ∀ t i a j, 0≤K t i a j)
    (hK1 : ∀ t i, ∑ a,∑ j,K t i a j=1)
    (hOrd : ∀ t i b, ∑ j,K t i (.inl b) j=q/2) :
    ∀ n t i, eventMass K (badRun L) n t i ≤ (n:ℝ)*q^L := by
  intro n
  induction n with
  | zero =>
    intro t i
    rw [eventMass_zero]
    simp [badRun]
  | succ n ih =>
    intro t i
    have hsplit : eventMass K (badRun L) (n+1) t i =
        eventMass K (fun w=>prefixOrd L w ∨ badRun L w.tail) (n+1) t i := by
      apply eventMass_congr
      intro w
      cases w with
      | nil =>
        obtain ⟨l,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (ne_of_gt hL)
        simp [prefixOrd,badRun]
      | cons a w => rfl
    have hTail : eventMass K (fun w=>badRun L w.tail) (n+1) t i ≤ (n:ℝ)*q^L := by
      rw [eventMass_succ]
      simp only [List.tail_cons]
      calc
        _ ≤ ∑ a,∑ j,K t i a j*((n:ℝ)*q^L) := by
          apply Finset.sum_le_sum
          intro a _
          exact Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (ih (t+1) j) (hK0 t i a j)
        _ = _ := by
          simp_rw [← Finset.sum_mul]
          rw [hK1,one_mul]
    rw [hsplit]
    have hU := eventMass_union K (prefixOrd L) (fun w=>badRun L w.tail) hK0 (n+1) t i
    have hP := prefixOrd_mass_le K q hq hK0 hK1 hOrd L (n+1) t i
    rw [Nat.cast_succ]
    linarith

end RunProbability
end ClockworkCohorts
#print axioms ClockworkCohorts.badRun_mass_le

namespace ClockworkCohorts
open scoped BigOperators

section FiniteProb
variable {A I : Type*} [Fintype A] [Fintype I]

omit [Fintype A] in
theorem clockedLaw_finite_nonneg (K : ℕ → I → A → I → ℝ) (N : ℕ)
    (hK : ∀ t<N,∀ i a j,0≤K t i a j) :
    ∀ w t i, t+w.length≤N → 0≤ClockworkTransport.clockedLaw K w t i := by
  intro w
  induction w with
  | nil => intros; simp [ClockworkTransport.clockedLaw]
  | cons a w ih =>
    intro t i ht
    rw [ClockworkTransport.clockedLaw]
    have hlt : t<N := by simp at ht; omega
    have hle : t+1+w.length≤N := by simp at ht; omega
    exact Finset.sum_nonneg fun j _ => mul_nonneg (hK t hlt _ _ _) (ih _ _ hle)

theorem eventMass_finite_true (K : ℕ → I → A → I → ℝ) (N : ℕ)
    (hK : ∀ t<N, ∀ i,∑ a,∑ j,K t i a j=1) :
    ∀ n t i, t+n≤N → eventMass K (fun _=>True) n t i=1 := by
  intro n
  induction n with
  | zero => intros; rw [eventMass_zero]; simp
  | succ n ih =>
    intro t i ht
    rw [eventMass_succ]
    have hlt : t<N := by omega
    have hle : t+1+n≤N := by omega
    simp_rw [ih (t+1) _ hle,mul_one]
    exact hK t hlt i


omit [Fintype A] in
theorem mixtureLaw_nonneg (K : ℕ → I → A → I → ℝ) (μ : I→ℝ) (N : ℕ)
    (hK : ∀ t<N,∀ i a j,0≤K t i a j) (hμ : ∀ i,0≤μ i) (w : Fin N→A) :
    0≤mixtureLaw K μ N w := by
  apply Finset.sum_nonneg
  intro i _
  exact mul_nonneg (hμ i) (clockedLaw_finite_nonneg K N hK _ 0 i (by simp))

theorem mixtureLaw_normalized (K : ℕ → I → A → I → ℝ) (μ : I→ℝ) (N : ℕ)
    (hK : ∀ t<N,∀ i,∑ a,∑ j,K t i a j=1) (hμ : ∑ i,μ i=1) :
    ∑ w,mixtureLaw K μ N w=1 := by
  classical
  unfold mixtureLaw
  rw [Finset.sum_comm]
  simp_rw [← Finset.mul_sum]
  have h (i : I) : ∑ w : Fin N→A, ClockworkTransport.clockedLaw K (List.ofFn w) 0 i=1 := by
    simpa [eventMass] using eventMass_finite_true K N hK N 0 i (by simp)
  simp [h,hμ]

end FiniteProb

theorem mixture_bad_le {B I : Type*} [Fintype B] [Fintype I]
    (K : ℕ → I → (Bool ⊕ B) → I → ℝ) (μ : I→ℝ) (q : ℝ) (hq : 0≤q)
    (N L : ℕ) (hL : 0<L)
    (hK0 : ∀ t i a j,0≤K t i a j) (hK1 : ∀ t i,∑ a,∑ j,K t i a j=1)
    (hOrd : ∀ t i b,∑ j,K t i (.inl b) j=q/2)
    (hμ0 : ∀ i,0≤μ i) (hμ1 : ∑ i,μ i=1) :
    (∑ w : Fin N→Bool ⊕ B, (by classical exact if badRun L (List.ofFn w) then mixtureLaw K μ N w else (0:ℝ)))
      ≤ (N:ℝ)*q^L := by
  classical
  have h (w : Fin N→Bool ⊕ B) :
      (if badRun L (List.ofFn w) then mixtureLaw K μ N w else 0) =
        ∑ j,μ j*(if badRun L (List.ofFn w) then ClockworkTransport.clockedLaw K (List.ofFn w) 0 j else 0) := by
    unfold mixtureLaw
    split_ifs <;> simp
  simp_rw [h]
  rw [Finset.sum_comm]
  simp_rw [← Finset.mul_sum]
  change (∑ j,μ j*eventMass K (badRun L) N 0 j) ≤ _
  calc
    _ ≤ ∑ j,μ j*((N:ℝ)*q^L) := by
      exact Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (badRun_mass_le K q hq L hL hK0 hK1 hOrd N 0 j) (hμ0 j)
    _ = _ := by rw [← Finset.sum_mul,hμ1,one_mul]

/-- Exact agreement away from a bad event bounds TV by its mass, without
conditioning on the event or identifying a distinguished coupling. -/
theorem tv_of_agreement_off_event {Ω : Type*} [Fintype Ω] (p q : Ω→ℝ) (B : Ω→Prop)
    [DecidablePred B]
    (hp0 : ∀ x,0≤p x) (hq0 : ∀ x,0≤q x)
    (hp1 : ∑ x,p x=1) (hq1 : ∑ x,q x=1)
    (hEq : ∀ x, ¬B x → p x=q x) :
    (1/2:ℝ)*(∑ x,|p x-q x|) ≤ ∑ x,if B x then q x else 0 := by
  classical
  have hgood : (∑ x,if B x then 0 else p x) = ∑ x,if B x then 0 else q x := by
    apply Finset.sum_congr rfl
    intro x _
    by_cases hb : B x
    · simp [hb]
    · simp [hb,hEq x hb]
  have hsplit (f : Ω→ℝ) :
      (∑ x,if B x then f x else 0)+(∑ x,if B x then 0 else f x)=∑ x,f x := by
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro x _
    split_ifs <;> simp
  have hp := hsplit p
  have hq := hsplit q
  have hbad : (∑ x,if B x then p x else 0)=∑ x,if B x then q x else 0 := by
    linarith only [hp,hq,hp1,hq1,hgood]
  have hb : (∑ x,|p x-q x|) ≤ (∑ x,if B x then p x else 0)+(∑ x,if B x then q x else 0) := by
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro x _
    by_cases hBx : B x
    · simp only [hBx,↓reduceIte]
      exact abs_le.mpr ⟨by linarith [hp0 x],by linarith [hq0 x]⟩
    · simp [hBx,hEq x hBx]
  rw [hbad] at hb
  linarith

end ClockworkCohorts
#print axioms ClockworkCohorts.tv_of_agreement_off_event
#print axioms ClockworkCohorts.mixture_bad_le

namespace ClockworkUpper
open Real

theorem uniform_cubic_budget (γ : ℝ) (hγ : 0<γ) :
    ∃ C : ℝ, 0<C ∧ ∀ N : ℕ, 0<N →
      ∃ Q : ℕ, 2≤Q ∧ 6≤γ*(Q:ℝ) ∧
        8*π^2*(N:ℝ)≤γ^2*(Q:ℝ)^3 ∧ 8*(Q:ℝ)^3≤C*(N:ℝ) := by
  classical
  obtain ⟨B₀,hB₀⟩ := exists_nat_ge (6/γ)
  let B : ℕ := max B₀ 2
  have hB2 : 2 ≤ B := le_max_right _ _
  have hBγ : 6 ≤ γ*(B:ℝ) := by
    have h : 6/γ ≤ (B:ℝ) := hB₀.trans (by exact_mod_cast (le_max_left B₀ 2))
    have hh := (div_le_iff₀ hγ).mp h
    linarith
  let C := max (8*(B:ℝ)^3) (512*π^2/γ^2)
  have hC : 0 < C := lt_of_lt_of_le (by positivity) (le_max_left _ _)
  refine ⟨C,hC,fun N hN => ?_⟩
  have hNR : (1:ℝ) ≤ (N:ℝ) := by exact_mod_cast hN
  obtain ⟨s,hs⟩ := exists_nat_ge (8*π^2*(N:ℝ)/γ^2)
  let S := max s B
  have hS2 : 2 ≤ S := hB2.trans (le_max_right _ _)
  have hS1 : (1:ℝ) ≤ (S:ℝ) := by exact_mod_cast (show 1 ≤ S by omega)
  have hS : 8*π^2*(N:ℝ) ≤ γ^2*(S:ℝ)^3 := by
    have hs' : 8*π^2*(N:ℝ)/γ^2 ≤ (S:ℝ) := hs.trans (by exact_mod_cast (le_max_left s B))
    have h₁ := (div_le_iff₀ (show 0 < γ^2 by positivity)).mp hs'
    have h₂ : (S:ℝ) ≤ (S:ℝ)^3 := by nlinarith only [sq_nonneg ((S:ℝ)-1),mul_le_mul_of_nonneg_left hS1 (show 0 ≤ (S:ℝ)^2 by positivity),mul_le_mul_of_nonneg_left hS1 (show 0 ≤ (S:ℝ) by positivity)]
    have h₃ := mul_le_mul_of_nonneg_left h₂ (show 0 ≤ γ^2 by positivity)
    linarith
  have hEx : ∃ Q : ℕ, B ≤ Q ∧ 8*π^2*(N:ℝ) ≤ γ^2*(Q:ℝ)^3 :=
    ⟨S,le_max_right _ _,hS⟩
  let Q := Nat.find hEx
  have hQB : B ≤ Q := (Nat.find_spec hEx).1
  have hQbudget : 8*π^2*(N:ℝ) ≤ γ^2*(Q:ℝ)^3 := (Nat.find_spec hEx).2
  have hQ2 : 2 ≤ Q := hB2.trans hQB
  have hQγ : 6 ≤ γ*(Q:ℝ) :=
    hBγ.trans (mul_le_mul_of_nonneg_left (by exact_mod_cast hQB) hγ.le)
  have hQbound : 8*(Q:ℝ)^3 ≤ C*(N:ℝ) := by
    by_cases he : Q=B
    · rw [he]
      exact (le_max_left _ _).trans (by nlinarith only [mul_le_mul_of_nonneg_left hNR hC.le])
    · have hQlt : B < Q := lt_of_le_of_ne hQB (Ne.symm he)
      have hprev : B ≤ Q-1 := by omega
      have hnot : ¬ (B ≤ Q-1 ∧ 8*π^2*(N:ℝ) ≤ γ^2*((Q-1:ℕ):ℝ)^3) :=
        Nat.find_min hEx (show Q-1<Q by omega)
      have hstrict : γ^2*((Q-1:ℕ):ℝ)^3 < 8*π^2*(N:ℝ) :=
        lt_of_not_ge (fun h => hnot ⟨hprev,h⟩)
      have hprevR : 0 ≤ ((Q-1:ℕ):ℝ) := by positivity
      have hqR : (Q:ℝ) ≤ 2*((Q-1:ℕ):ℝ) := by
        exact_mod_cast (show Q ≤ 2*(Q-1) by omega)
      have hcube := pow_le_pow_left₀ (show 0 ≤ (Q:ℝ) by positivity) hqR 3
      have hsB : ((Q-1:ℕ):ℝ)^3 ≤ (8*π^2*(N:ℝ))/γ^2 := by
        apply (le_div_iff₀ (show 0 < γ^2 by positivity)).mpr
        linarith
      have h8 := mul_le_mul_of_nonneg_left hsB (show 0 ≤ (64:ℝ) by norm_num)
      calc
        _ ≤ 64*((Q-1:ℕ):ℝ)^3 := by linarith only [hcube]
        _ ≤ (512*π^2/γ^2)*(N:ℝ) := by
          convert h8 using 1; ring
        _ ≤ C*(N:ℝ) := mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)
  exact ⟨Q,hQ2,hQγ,hQbudget,hQbound⟩

end ClockworkUpper

namespace ClockworkUpper
open Real ClockworkCohorts
open scoped BigOperators


theorem literal_record_probability (q α γ : ℝ)
    (hq0 : 0≤q) (hq1 : q≤1) (hγ : 0<γ)
    (hBA : ∀ v : ℕ,0<v→∀ k : ℤ,γ/(v:ℝ)≤|(v:ℝ)*α-(k:ℝ)|)
    (N : ℕ) (hN : 0<N) :
    (∀ w, 0≤record q α N w) ∧ (∑ w,record q α N w=1) := by
  obtain ⟨C,_,hE⟩ := exact_upper_cubic_order q α γ hq0 hq1 hγ hBA
  obtain ⟨m,_,_,K,μ,hK0,hK1,hμ0,hμ1,heq⟩ := hE N hN
  have h (w : Fin N → Symbol) : record q α N w=mixtureLaw K μ N w :=
    (heq (List.ofFn w) (by simp)).symm
  constructor
  · intro w
    rw [h]
    exact mixtureLaw_nonneg K μ N hK0 hμ0 w
  · simp_rw [h]
    exact mixtureLaw_normalized K μ N hK1 hμ1

/-- The actual two-cohort fixed-horizon approximation: no conditioning on
labels or observed rare runs. The whole-record TV bound is N q^L. -/
theorem fixed_upper_with_Q (q α γ : ℝ) (N L Q : ℕ)
    (hq0 : 0≤q) (hq1 : q≤1) (hγ : 0<γ) (hN : 0<N) (hL : 0<L)
    (hQ : 2≤Q) (hQγ : 6≤γ*(Q:ℝ))
    (hbudget : 8*π^2*((2*L:ℕ):ℝ) ≤ γ^2*(Q:ℝ)^3)
    (hBA : ∀ v : ℕ,0<v→∀ k : ℤ,γ/(v:ℝ)≤|(v:ℝ)*α-(k:ℝ)|) :
    ∃ m : ℕ, 3≤m ∧ m≤Q ∧
      ∃ K : ℕ → (Bool × Fin (2*m)) → Symbol → (Bool × Fin (2*m)) → ℝ,
      ∃ μ : Bool × Fin (2*m) → ℝ,
        (∀ t i a j,0≤K t i a j) ∧
        (∀ t i,∑ a,∑ j,K t i a j=1) ∧
        (∀ j,0≤μ j) ∧ (∑ j,μ j=1) ∧
        (1/2:ℝ)*(∑ w : Fin N→Symbol, |record q α N w-mixtureLaw K μ N w|)≤(N:ℝ)*q^L := by
  obtain ⟨m,hm,hmQ,c,hc,hcb,⟨W,hW0,hW1,hWC,hWS⟩,hReset⟩ :=
    ClockworkPolygon.even_mesh_rotor_and_reset α γ Q hQ hγ hQγ hBA
  let d := 4*π^2/(γ^2*(Q:ℝ)^3)
  have hden : 0<γ^2*(Q:ℝ)^3 := by positivity
  have hd : 0≤d := by positivity
  have hD : ((2*L:ℕ):ℝ)*d≤1/2 := by
    dsimp [d]
    rw [← mul_div_assoc]
    apply (div_le_iff₀ hden).mpr
    linarith only [hbudget]
  have hp := dilation_power d hd (2*L) hD
  have hcPow : c^(2*L)≤2 := (pow_le_pow_left₀ (by linarith) hcb (2*L)).trans hp
  obtain ⟨K,μ,hK0,hK1,hOrd,hμ0,hμ1,hGood⟩ :=
    cohort_good_from_geometry q α c L m hL hq0 hq1 hc hcPow W hW0 hW1 hWC hWS hReset
  obtain ⟨hP0,hP1⟩ := literal_record_probability q α γ hq0 hq1 hγ hBA N hN
  have hQ0 := mixtureLaw_nonneg K μ N (fun t _ => hK0 t) hμ0
  have hQ1 := mixtureLaw_normalized K μ N (fun t _ => hK1 t) hμ1
  have hEq (w : Fin N→Symbol) (hbad : ¬badRun L (List.ofFn w)) :
      record q α N w=mixtureLaw K μ N w :=
    (hGood (List.ofFn w) (runfree_of_no_bad_start L hL _ hbad)).symm
  classical
  have hTV := tv_of_agreement_off_event (record q α N) (mixtureLaw K μ N)
      (fun w=>badRun L (List.ofFn w)) hP0 hQ0 hP1 hQ1 hEq
  have hBad := mixture_bad_le K μ q hq0 N L hL hK0 hK1 hOrd hμ0 hμ1
  exact ⟨m,hm,hmQ,K,μ,hK0,hK1,hμ0,hμ1,hTV.trans hBad⟩

end ClockworkUpper
#print axioms ClockworkUpper.fixed_upper_with_Q

namespace ClockworkUpper
open Real ClockworkCohorts
open scoped BigOperators

theorem fixed_upper_cubic_L (q α γ : ℝ)
    (hq0 : 0≤q) (hq1 : q≤1) (hγ : 0<γ)
    (hBA : ∀ v : ℕ,0<v→∀ k : ℤ,γ/(v:ℝ)≤|(v:ℝ)*α-(k:ℝ)|) :
    ∃ C : ℝ,0<C ∧ ∀ N L : ℕ,0<N→0<L→
      ∃ m : ℕ,3≤m ∧ (4*(m:ℝ))^3≤C*(L:ℝ) ∧
        ∃ K : ℕ → (Bool × Fin (2*m)) → Symbol → (Bool × Fin (2*m)) → ℝ,
        ∃ μ : Bool × Fin (2*m) → ℝ,
          (∀ t i a j,0≤K t i a j) ∧
          (∀ t i,∑ a,∑ j,K t i a j=1) ∧
          (∀ j,0≤μ j) ∧ (∑ j,μ j=1) ∧
          (1/2:ℝ)*(∑ w : Fin N→Symbol, |record q α N w-mixtureLaw K μ N w|)≤(N:ℝ)*q^L := by
  obtain ⟨C,hC,hBudget⟩ := uniform_cubic_budget γ hγ
  refine ⟨16*C,by positivity,fun N L hN hL => ?_⟩
  obtain ⟨Q,hQ,hQγ,hbudget,hQbound⟩ := hBudget (2*L) (by omega)
  obtain ⟨m,hm,hmQ,K,μ,hK0,hK1,hμ0,hμ1,hTV⟩ :=
    fixed_upper_with_Q q α γ N L Q hq0 hq1 hγ hN hL hQ hQγ hbudget hBA
  have hmB := pow_le_pow_left₀ (show 0≤(m:ℝ) by positivity) (show (m:ℝ)≤Q by exact_mod_cast hmQ) 3
  push_cast at hQbound
  refine ⟨m,hm,?_,K,μ,hK0,hK1,hμ0,hμ1,hTV⟩
  nlinarith only [hmB,hQbound]

/-- Explicit exponential-tail cutoff selection with logarithmic cost. -/
theorem choose_log_cutoff (q ε : ℝ) (hq0 : 0<q) (hq1 : q<1)
    (hε0 : 0<ε) (hε1 : ε<1) :
    ∃ D : ℝ,0<D ∧ ∀ N : ℕ,0<N→
      ∃ L : ℕ,0<L ∧ (N:ℝ)*q^L≤ε ∧ (L:ℝ)≤D*log ((N:ℝ)+2) := by
  let a := -log q
  let b := -log ε
  have ha : 0<a := neg_pos.mpr (log_neg hq0 hq1)
  have hb : 0<b := neg_pos.mpr (log_neg hε0 hε1)
  have h3 : 0<log (3:ℝ) := log_pos (by norm_num)
  let D := 1/a+(b/a+2)/log 3
  have hD : 0<D := by positivity
  refine ⟨D,hD,fun N hN => ?_⟩
  have hNR : 0<(N:ℝ) := by exact_mod_cast hN
  have hNR1 : 1≤(N:ℝ) := by exact_mod_cast hN
  let x := (log (N:ℝ)+b)/a
  have hx : 0≤x := div_nonneg (add_nonneg (log_nonneg hNR1) hb.le) ha.le
  let L := ⌈x⌉₊+1
  have hL : 0<L := by dsimp [L]; omega
  have hLlo : x≤(L:ℝ) := (Nat.le_ceil x).trans (by dsimp [L]; push_cast; linarith)
  have hLhi : (L:ℝ)≤x+2 := by
    dsimp [L]
    push_cast
    linarith [Nat.ceil_lt_add_one hx]
  have hLX := (div_le_iff₀ ha).mp hLlo
  have htail : (N:ℝ)*q^L≤ε := by
    by_contra! h
    have hlog := log_lt_log hε0 h
    rw [log_mul (ne_of_gt hNR) (ne_of_gt (pow_pos hq0 L)),log_pow] at hlog
    dsimp [a,b] at hLX
    linarith
  have hlogN := log_le_log hNR (show (N:ℝ)≤(N:ℝ)+2 by linarith)
  have hlog3 := log_le_log (show (0:ℝ)<3 by norm_num) (show (3:ℝ)≤(N:ℝ)+2 by linarith)
  let e := (b/a+2)/log 3
  have he : 0≤e := by positivity
  have he3 : e*log 3=b/a+2 := by
    dsimp [e]
    field_simp
  have hconst := mul_le_mul_of_nonneg_left hlog3 he
  refine ⟨L,hL,htail,?_⟩
  calc
    _ ≤ x+2 := hLhi
    _ = log (N:ℝ)/a+b/a+2 := by dsimp [x]; ring
    _ ≤ log ((N:ℝ)+2)/a + e*log ((N:ℝ)+2) := by
      have hdiv := div_le_div_of_nonneg_right hlogN ha.le
      linarith only [hdiv,hconst,he3]
    _ = D*log ((N:ℝ)+2) := by dsimp [D,e]; ring

/-- Fixed whole-record TV error ε<1 and width cubed O(log(N+2)).
This is the exact upper half of the manuscript's logarithmic cube-root
law, for the same 146-symbol stationary source as the exact upper. -/
theorem fixed_upper_log_order (q α γ ε : ℝ)
    (hq0 : 0<q) (hq1 : q<1) (hγ : 0<γ) (hε0 : 0<ε) (hε1 : ε<1)
    (hBA : ∀ v : ℕ,0<v→∀ k : ℤ,γ/(v:ℝ)≤|(v:ℝ)*α-(k:ℝ)|) :
    ∃ C : ℝ,0<C ∧ ∀ N : ℕ,0<N→
      ∃ m : ℕ,3≤m ∧ (4*(m:ℝ))^3≤C*log ((N:ℝ)+2) ∧
        ∃ K : ℕ → (Bool × Fin (2*m)) → Symbol → (Bool × Fin (2*m)) → ℝ,
        ∃ μ : Bool × Fin (2*m) → ℝ,
          (∀ t i a j,0≤K t i a j) ∧
          (∀ t i,∑ a,∑ j,K t i a j=1) ∧
          (∀ j,0≤μ j) ∧ (∑ j,μ j=1) ∧
          (1/2:ℝ)*(∑ w : Fin N→Symbol, |record q α N w-mixtureLaw K μ N w|)≤ε := by
  obtain ⟨C,hC,hE⟩ := fixed_upper_cubic_L q α γ hq0.le hq1.le hγ hBA
  obtain ⟨D,hD,hCut⟩ := choose_log_cutoff q ε hq0 hq1 hε0 hε1
  refine ⟨C*D,by positivity,fun N hN=>?_⟩
  obtain ⟨L,hL,hTail,hLog⟩ := hCut N hN
  obtain ⟨m,hm,hmL,K,μ,hK0,hK1,hμ0,hμ1,hTV⟩ := hE N L hN hL
  refine ⟨m,hm,?_,K,μ,hK0,hK1,hμ0,hμ1,hTV.trans hTail⟩
  calc
    _ ≤ C*(L:ℝ) := hmL
    _ ≤ C*(D*log ((N:ℝ)+2)) := mul_le_mul_of_nonneg_left hLog hC.le
    _ = _ := by ring

end ClockworkUpper
#print axioms ClockworkUpper.fixed_upper_cubic_L
#print axioms ClockworkUpper.choose_log_cutoff
#print axioms ClockworkUpper.fixed_upper_log_order
