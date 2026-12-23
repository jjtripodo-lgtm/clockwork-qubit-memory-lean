module

public import Mathlib.Analysis.Matrix.PosDef

@[expose] public section

namespace ClockworkTriangle
open scoped BigOperators

/-- Explicit physical triangle of radius 4/5 around the origin. -/
noncomputable def vertexX : Fin 3 → ℝ := ![4/5,-2/5,-2/5]
noncomputable def vertexY : Fin 3 → ℝ := ![0,2*Real.sqrt 3/5,-2*Real.sqrt 3/5]

/-- Affine barycentric weights for each point of the reachable radius-2/5 disk. -/
noncomputable def weights (x y : ℝ) : Fin 3 → ℝ :=
  ![1/3+5*x/6,1/3-5*x/12+5*Real.sqrt 3*y/12,1/3-5*x/12-5*Real.sqrt 3*y/12]

theorem physical_vertices (i : Fin 3) : vertexX i ^ 2 + vertexY i ^ 2 = (4/5:ℝ)^2 := by
  have hs : Real.sqrt 3 ^2 = 3 := Real.sq_sqrt (by norm_num)
  fin_cases i <;> simp [vertexX,vertexY] <;> nlinarith

/-- The exact fixed three-state nonnegative cut factorization comes from this
barycentric identity: all reachable states admit one common triangle. -/
theorem disk_in_physical_triangle (x y : ℝ) (hd : x^2+y^2 ≤ (2/5:ℝ)^2) :
    (∀ i, 0 ≤ weights x y i) ∧ (∑ i, weights x y i) = 1 ∧
      (∑ i, weights x y i * vertexX i) = x ∧
      (∑ i, weights x y i * vertexY i) = y := by
  have hs : Real.sqrt 3 ^2 = 3 := Real.sq_sqrt (by norm_num)
  have hx2 : x^2 ≤ (2/5:ℝ)^2 := by nlinarith [sq_nonneg y]
  have hx : -(2/5:ℝ) ≤ x := by nlinarith
  have hyplus : (x+Real.sqrt 3*y)^2 ≤ (4/5:ℝ)^2 := by
    nlinarith [sq_nonneg (Real.sqrt 3*x-y), show (Real.sqrt 3)^2 * y^2 = 3*y^2 by rw [hs]]
  have hyminus : (x-Real.sqrt 3*y)^2 ≤ (4/5:ℝ)^2 := by
    nlinarith [sq_nonneg (Real.sqrt 3*x+y), show (Real.sqrt 3)^2 * y^2 = 3*y^2 by rw [hs]]
  have hp : x+Real.sqrt 3*y ≤ 4/5 := by nlinarith
  have hm : x-Real.sqrt 3*y ≤ 4/5 := by nlinarith
  refine ⟨?_,?_,?_,?_⟩
  · intro i
    fin_cases i <;> simp [weights] <;> linarith
  · simp [weights,Fin.sum_univ_succ] ; ring
  · simp [weights,vertexX,Fin.sum_univ_succ] ; ring
  · simp [weights,vertexY,Fin.sum_univ_succ] ; nlinarith [show (Real.sqrt 3)^2*y=3*y by rw [hs]]

#print axioms physical_vertices
#print axioms disk_in_physical_triangle
end ClockworkTriangle
