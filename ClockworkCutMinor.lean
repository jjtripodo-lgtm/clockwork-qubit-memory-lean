module

public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.Analysis.Matrix.PosDef

@[expose] public section

namespace ClockworkCutMinor
open Matrix
/-- Three physical preparations at angles 0, π/2, π, versus the corresponding
three literal reset readout marks. The common positive probability scaling is
omitted. -/
def markMinor (r : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  ![![1-r, 1, 1+r], ![1, 1-r, 1], ![1+r, 1, 1-r]]

theorem markMinor_det (r : ℝ) : (markMinor r).det = 4*r^2 := by
  rw [Matrix.det_fin_three]
  simp [markMinor]
  ring

theorem physical_mark_minor_nonsingular : (markMinor (2/5)).det ≠ 0 := by
  rw [markMinor_det]
  norm_num

/-- Multiplying by the actual positive prefix probabilities and the common
positive readout probability preserves nonsingularity. -/
theorem weighted_minor_nonsingular (a : Fin 3 → ℝ) (ha : ∀ i, 0 < a i)
    (b : ℝ) (hb : 0 < b) :
    (diagonal a * markMinor (2/5) * diagonal (fun _ => b)).det ≠ 0 := by
  rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_diagonal, Matrix.det_diagonal]
  exact mul_ne_zero (mul_ne_zero (Finset.prod_ne_zero_iff.mpr
    (fun i _ => ne_of_gt (ha i))) physical_mark_minor_nonsingular)
    (Finset.prod_ne_zero_iff.mpr (fun _ _ => ne_of_gt hb))

#print axioms markMinor_det
#print axioms physical_mark_minor_nonsingular
#print axioms weighted_minor_nonsingular
end ClockworkCutMinor
