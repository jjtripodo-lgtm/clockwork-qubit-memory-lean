module

public import ClockworkPhysical
public import ClockworkStationary
public import ClockworkStatement

@[expose] public section

namespace ClockworkPhysical
open Matrix Complex Real
open scoped BigOperators Matrix ComplexOrder
open ClockworkUpper

theorem phase_sum : (∑ i : Fin 12, phase (prepareAngle i)) = 0 := by
  have hc : (∑ i : Fin 12, (Real.cos (prepareAngle i):ℂ)) = 0 := by exact_mod_cast prepare_cos_sum
  have hs : (∑ i : Fin 12, (Real.sin (prepareAngle i):ℂ)) = 0 := by exact_mod_cast prepare_sin_sum
  simp only [phase,Finset.sum_add_distrib,← Finset.mul_sum]
  rw [hc,hs,mul_zero,add_zero]

theorem minus_outer_sum :
    (∑ k : Fin 12, outer (minusKet k) (minusKet k)) = (12:ℂ) • (1:Q) := by
  ext i j
  change (∑ k : Fin 12, outer (minusKet k) (minusKet k) i j) = (12:ℂ)*(1:Q) i j
  simp_rw [minus_outer_entries]
  fin_cases i <;> fin_cases j
  · norm_num
  · change (∑ k : Fin 12, -(starRingEnd ℂ) (phase (prepareAngle k))) = (12:ℂ)*(1:Q) 0 1
    rw [Finset.sum_neg_distrib,← map_sum,phase_sum,map_zero,neg_zero]
    norm_num
  · change (∑ k : Fin 12, -phase (prepareAngle k)) = (12:ℂ)*(1:Q) 1 0
    rw [Finset.sum_neg_distrib,phase_sum,neg_zero]
    norm_num
  · norm_num

theorem ket_norm_twice (θ : ℝ) (b : Bool) :
    (∑ i : Fin 2, (starRingEnd ℂ) (ket θ b i) * ket θ b i) = 2 := by
  rw [Fin.sum_univ_two]
  cases b <;> norm_num [ket,phase_star_mul]

theorem outer_gram (u v : Fin 2 → ℂ) :
    (outer u v)ᴴ * outer u v =
      (∑ i : Fin 2, (starRingEnd ℂ) (u i)*u i) • outer v v := by
  rw [outer_adjoint]
  ext i j
  change (outer v u * outer u v) i j =
    (∑ k : Fin 2, (starRingEnd ℂ) (u k)*u k)*outer v v i j
  rw [Matrix.mul_apply,Fin.sum_univ_two,Fin.sum_univ_two]
  unfold outer
  ring

theorem sqrt_scale_gram (r : ℝ) (hr : 0 ≤ r) (A : Q) :
    (((Real.sqrt r:ℂ) • A)ᴴ) * ((Real.sqrt r:ℂ) • A) =
      (r:ℂ) • (Aᴴ*A) := by
  rw [Matrix.conjTranspose_smul,Matrix.smul_mul,Matrix.mul_smul,smul_smul]
  have hs : star (Real.sqrt r:ℂ) * (Real.sqrt r:ℂ) = (r:ℂ) := by
    change (starRingEnd ℂ) (Real.sqrt r:ℂ) * (Real.sqrt r:ℂ) = (r:ℂ)
    rw [Complex.conj_ofReal]
    exact_mod_cast Real.mul_self_sqrt hr
  rw [hs]


theorem reset_effect (q α : ℝ) (hq1 : q ≤ 1) (k i : Fin 12) :
    effect q α (.inr (k,i)) = (((1-q)/144:ℝ):ℂ) • outer (minusKet k) (minusKet k) := by
  have hn : 0 ≤ (1-q)/144 := by linarith
  rw [effect,kraus_reset_false,kraus_reset_true,sqrt_scale_gram _ (by positivity),
    sqrt_scale_gram _ (by positivity),outer_gram,outer_gram]
  change (↑(((1-q)/144)*(3/20)):ℂ) •
      ((∑ k : Fin 2,(starRingEnd ℂ) (ket (prepareAngle i) false k)*ket (prepareAngle i) false k) •
        outer (minusKet k) (minusKet k)) +
    (↑(((1-q)/144)*(7/20)):ℂ) •
      ((∑ k : Fin 2,(starRingEnd ℂ) (ket (prepareAngle i) true k)*ket (prepareAngle i) true k) •
        outer (minusKet k) (minusKet k)) = _
  rw [ket_norm_twice,ket_norm_twice,smul_smul,smul_smul,← add_smul]
  congr 1
  push_cast
  ring

theorem ordinary_effect (q α : ℝ) (hq0 : 0 ≤ q) (b : Bool) :
    effect q α (.inl b) = ((q/2:ℝ):ℂ) • (1:Q) := by
  rw [effect,kraus_ordinary_false]
  cases b
  · rw [kraus_id_true,sqrt_scale_gram _ (by positivity)]
    simp
  · rw [kraus_rot_true,sqrt_scale_gram _ (by positivity),unitary_U]
    simp

theorem effect_completeness (q α : ℝ) (hq0 : 0 ≤ q) (hq1 : q ≤ 1) :
    (∑ a : Symbol, effect q α a) = (1:Q) := by
  rw [Fintype.sum_sum_type,Fintype.sum_prod_type]
  simp_rw [ordinary_effect q α hq0,reset_effect q α hq1]
  have H : (∑ k : Fin 12, ∑ _i : Fin 12, (((1-q)/144:ℝ):ℂ) • outer (minusKet k) (minusKet k)) =
      ((1-q:ℝ):ℂ) • (1:Q) := by
    have h12 (k : Fin 12) :
        (∑ _i : Fin 12, (((1-q)/144:ℝ):ℂ) • outer (minusKet k) (minusKet k)) =
          (12:ℂ) • ((((1-q)/144:ℝ):ℂ) • outer (minusKet k) (minusKet k)) := by
      ext r c; change (∑ _i : Fin 12, (((1-q)/144:ℝ):ℂ)*outer (minusKet k) (minusKet k) r c) =
        (12:ℂ)*((((1-q)/144:ℝ):ℂ)*outer (minusKet k) (minusKet k) r c)
      simp
    simp_rw [h12,smul_smul]
    rw [← Finset.smul_sum,minus_outer_sum,smul_smul]
    congr 1
    push_cast
    ring
  rw [H,Fintype.sum_bool]
  ext r c
  change ((q/2:ℝ):ℂ)*(1:Q) r c + ((q/2:ℝ):ℂ)*(1:Q) r c + ((1-q:ℝ):ℂ)*(1:Q) r c = (1:Q) r c
  push_cast
  ring



theorem complete_positivity {A : Type*} [Fintype A] [DecidableEq A]
    (q α : ℝ) (a : Symbol) (X : Matrix (Fin 2 × A) (Fin 2 × A) ℂ) (hX : X.PosSemidef) :
    ((liftK (kraus q α a false))*X*(liftK (kraus q α a false))ᴴ +
    (liftK (kraus q α a true))*X*(liftK (kraus q α a true))ᴴ).PosSemidef :=
  (hX.mul_mul_conjTranspose_same _).add (hX.mul_mul_conjTranspose_same _)


theorem actual_word_trace (q α : ℝ) (hq0 : 0 ≤ q) (hq1 : q ≤ 1) :
    ∀ w v, (quantumWord q α w (bloch v)).trace =
      (ClockworkTransport.suffixFunctional (channel q α) mass w v : ℂ) := by
  intro w
  induction w with
  | nil => intro v; exact trace_bloch v
  | cons a w ih =>
    intro v
    rw [quantumWord,physical_planar_bridge q α hq0 hq1]
    exact ih _

#print axioms effect_completeness
#print axioms complete_positivity
#print axioms actual_word_trace
end ClockworkPhysical
