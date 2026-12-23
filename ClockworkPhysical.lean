module

public import ClockworkExactUpper
public import Mathlib.Analysis.Matrix.PosDef
public import ClockworkStatement

@[expose] public section

namespace ClockworkPhysical
open Matrix Complex Real
open scoped ComplexConjugate Matrix

open ClockworkUpper



theorem phase_conj (θ : ℝ) : (starRingEnd ℂ) (phase θ) = (Real.cos θ:ℂ)-Complex.I*(Real.sin θ:ℂ) := by
  simp only [phase, map_add, map_mul, Complex.conj_ofReal, Complex.conj_I, neg_mul, sub_eq_add_neg]

theorem phase_star_mul (θ : ℝ) : (starRingEnd ℂ) (phase θ) * phase θ = 1 := by
  rw [phase_conj,phase]
  calc
    _ = (Real.cos θ : ℂ)^2+(Real.sin θ : ℂ)^2 := by
      linear_combination -(Real.sin θ:ℂ)^2 * Complex.I_sq
    _ = 1 := by exact_mod_cast Real.cos_sq_add_sin_sq θ


theorem unitary_U (α : ℝ) : (U α)ᴴ * U α = 1 := by
  rw [U,Matrix.diagonal_conjTranspose,Matrix.diagonal_mul_diagonal]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [phase_star_mul]

theorem trace_bloch (v : V) : (bloch v).trace = (v 0:ℂ) := by
  simp [bloch,Matrix.trace,Matrix.diag,Fin.sum_univ_two]

theorem bloch_smul (a : ℝ) (v : V) : bloch (a • v) = (a:ℂ) • bloch v := by
  ext i j
  change bloch (a • v) i j = (a:ℂ) * bloch v i j
  fin_cases i <;> fin_cases j <;> simp [bloch,Pi.smul_apply,smul_eq_mul] <;> ring

theorem rotate_bloch (α : ℝ) (v : V) : U α * bloch v * (U α)ᴴ = bloch (rotor α v) := by
  rw [U,Matrix.diagonal_conjTranspose]
  ext i j
  rw [Matrix.mul_diagonal,Matrix.diagonal_mul]
  fin_cases i <;> fin_cases j
  · simp [bloch,rotor,v3]
  · change (1:ℂ) * (((v 1:ℂ)-Complex.I*(v 2:ℂ))/2) *
      (starRingEnd ℂ) (phase (2*Real.pi*α)) =
      ((↑(Real.cos (2*Real.pi*α)*v 1-Real.sin (2*Real.pi*α)*v 2):ℂ) -
       Complex.I*↑(Real.sin (2*Real.pi*α)*v 1+Real.cos (2*Real.pi*α)*v 2))/2
    rw [one_mul,phase_conj]
    push_cast
    linear_combination (Complex.sin (2*↑Real.pi*↑α) * (v 2:ℂ)/2) * Complex.I_sq
  · change phase (2*Real.pi*α) * (((v 1:ℂ)+Complex.I*(v 2:ℂ))/2) * star (1:ℂ) =
      ((↑(Real.cos (2*Real.pi*α)*v 1-Real.sin (2*Real.pi*α)*v 2):ℂ) +
       Complex.I*↑(Real.sin (2*Real.pi*α)*v 1+Real.cos (2*Real.pi*α)*v 2))/2
    rw [star_one,mul_one,phase]
    push_cast
    linear_combination ((Complex.sin (2*↑Real.pi*↑α)) * (v 2:ℂ)/2) * Complex.I_sq
  · change phase (2*Real.pi*α) * ((v 0:ℂ)/2) *
        (starRingEnd ℂ) (phase (2*Real.pi*α)) = (v 0:ℂ)/2
    calc
      _ = ((starRingEnd ℂ) (phase (2*Real.pi*α)) * phase (2*Real.pi*α)) * ((v 0:ℂ)/2) := by ring
      _ = _ := by rw [phase_star_mul,one_mul]

#print axioms unitary_U
#print axioms rotate_bloch


theorem phase_conj_mul (θ : ℝ) : phase θ * (starRingEnd ℂ) (phase θ) = 1 := by
  rw [mul_comm,phase_star_mul]

theorem prep_as_outers (i : Fin 12) :
    bloch (prep i) = (7/20:ℂ) • outer (plusKet i) (plusKet i) +
        (3/20:ℂ) • outer (minusKet i) (minusKet i) := by
  ext r c
  change bloch (prep i) r c = (7/20:ℂ) * outer (plusKet i) (plusKet i) r c +
      (3/20:ℂ) * outer (minusKet i) (minusKet i) r c
  fin_cases r <;> fin_cases c
  · norm_num [bloch,prep,v3,outer,plusKet,minusKet,ket]
  · simp [bloch,prep,v3,outer,plusKet,minusKet,ket,phase_conj]
    ring
  · simp [bloch,prep,v3,outer,plusKet,minusKet,ket,phase]
    ring
  · simp [bloch,prep,v3,outer,plusKet,minusKet,ket,phase_conj_mul]
    norm_num

theorem minus_outer_entries (k : Fin 12) :
    outer (minusKet k) (minusKet k) =
      ![![1,-(starRingEnd ℂ) (phase (prepareAngle k))],
        ![-phase (prepareAngle k),1]] := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [outer,minusKet,ket,phase_conj_mul]

/-- The unnormalized readout is the actual quantum trace against the rank-one
minus-direction effect; dividing it by 12 gives the POVM probability. -/
theorem readout_as_trace (k : Fin 12) (v : V) :
    (outer (minusKet k) (minusKet k) * bloch v).trace = (readout k v:ℂ) := by
  rw [minus_outer_entries, Matrix.trace, Fin.sum_univ_two]
  let B : Q := ![![1,-(starRingEnd ℂ) (phase (prepareAngle k))],
    ![-phase (prepareAngle k),1]]
  change (B * bloch v) 0 0 + (B * bloch v) 1 1 = _
  rw [Matrix.mul_apply, Matrix.mul_apply, Fin.sum_univ_two,Fin.sum_univ_two]
  simp [B,bloch,readout]
  rw [phase_conj,phase]
  push_cast
  linear_combination (Complex.sin (↑(prepareAngle k)) * (v 2:ℂ)) * Complex.I_sq

#print axioms prep_as_outers
#print axioms readout_as_trace

theorem outer_adjoint (u v : Fin 2 → ℂ) : (outer u v)ᴴ = outer v u := by
  ext i j
  simp [outer,Matrix.conjTranspose_apply,mul_comm]

theorem outer_sandwich (u v : Fin 2 → ℂ) (X : Q) :
    outer u v * X * (outer u v)ᴴ =
      ((outer v v)*X).trace • outer u u := by
  rw [outer_adjoint]
  ext i j
  change (outer u v * X * outer v u) i j = ((outer v v)*X).trace * outer u u i j
  rw [Matrix.trace,Fin.sum_univ_two]
  change _ = (((outer v v)*X) 0 0+((outer v v)*X) 1 1)*outer u u i j
  simp_rw [Matrix.mul_apply,Fin.sum_univ_two,outer]
  ring

theorem sqrt_scale_sandwich (r : ℝ) (hr : 0 ≤ r) (A X : Q) :
    (((Real.sqrt r:ℂ) • A) * X) * (((Real.sqrt r:ℂ) • A)ᴴ) =
      (r:ℂ) • (A*X*Aᴴ) := by
  rw [Matrix.conjTranspose_smul,Matrix.smul_mul,Matrix.smul_mul,Matrix.mul_smul,smul_smul]
  have hs : (Real.sqrt r:ℂ) * star (Real.sqrt r:ℂ) = (r:ℂ) := by
    change (Real.sqrt r:ℂ) * (starRingEnd ℂ) (Real.sqrt r:ℂ) = (r:ℂ)
    rw [Complex.conj_ofReal]
    exact_mod_cast Real.mul_self_sqrt hr
  rw [hs]

#print axioms outer_sandwich
#print axioms sqrt_scale_sandwich



theorem kraus_reset_false (q α : ℝ) (k i : Fin 12) :
    kraus q α (.inr (k,i)) false =
    (Real.sqrt (((1-q)/144)*(3/20)):ℂ) • outer (minusKet i) (minusKet k) := rfl
theorem kraus_reset_true (q α : ℝ) (k i : Fin 12) :
    kraus q α (.inr (k,i)) true =
    (Real.sqrt (((1-q)/144)*(7/20)):ℂ) • outer (plusKet i) (minusKet k) := rfl
theorem kraus_ordinary_false (q α : ℝ) (b : Bool) :
    kraus q α (.inl b) false = 0 := by cases b <;> rfl
theorem kraus_id_true (q α : ℝ) :
    kraus q α (.inl false) true = (Real.sqrt (q/2):ℂ) • (1:Q) := rfl
theorem kraus_rot_true (q α : ℝ) :
    kraus q α (.inl true) true = (Real.sqrt (q/2):ℂ) • U α := rfl

set_option maxHeartbeats 2000000 in
theorem reset_physical_map (q α : ℝ) (hq1 : q ≤ 1) (k i : Fin 12) (X : Q) :
    physicalMap q α (.inr (k,i)) X =
      (((1-q)/144:ℝ):ℂ) • ((((outer (minusKet k) (minusKet k))*X).trace) • bloch (prep i)) := by
  rw [physicalMap,kraus_reset_false,kraus_reset_true]
  rw [sqrt_scale_sandwich _ (by positivity),sqrt_scale_sandwich _ (by positivity),
      outer_sandwich,outer_sandwich,prep_as_outers]
  ext r c
  let p := ((outer (minusKet k) (minusKet k))*X).trace
  change (↑(((1-q)/144)*(3/20)):ℂ) * (p * outer (minusKet i) (minusKet i) r c) +
    (↑(((1-q)/144)*(7/20)):ℂ) * (p * outer (plusKet i) (plusKet i) r c) =
    (((1-q)/144:ℝ):ℂ) * (p * ((7/20:ℂ)*outer (plusKet i) (plusKet i) r c+
      (3/20:ℂ)*outer (minusKet i) (minusKet i) r c))
  push_cast
  ring

set_option maxHeartbeats 2000000 in
theorem physical_planar_bridge (q α : ℝ) (hq0 : 0 ≤ q) (hq1 : q ≤ 1)
    (a : Symbol) (v : V) :
    physicalMap q α a (bloch v) = bloch (channel q α a v) := by
  rcases a with b | ⟨k,i⟩
  · cases b
    · rw [physicalMap,kraus_ordinary_false,kraus_id_true,sqrt_scale_sandwich _ (by positivity)]
      simp [channel,bloch_smul]
    · rw [physicalMap,kraus_ordinary_false,kraus_rot_true,sqrt_scale_sandwich _ (by positivity),rotate_bloch]
      simp [channel,bloch_smul]
  · rw [reset_physical_map q α hq1,readout_as_trace]
    change (((1-q)/144:ℝ):ℂ) • ((readout k v:ℂ) • bloch (prep i)) =
      bloch (((1-q)/144) • (readout k v • prep i))
    rw [bloch_smul,bloch_smul]

#print axioms reset_physical_map
#print axioms physical_planar_bridge
end ClockworkPhysical
