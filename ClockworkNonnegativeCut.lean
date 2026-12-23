module

public import ClockworkCone
public import ClockworkTriangle

@[expose] public section

namespace ClockworkUpper
open scoped BigOperators
open Matrix ClockworkTriangle

noncomputable def triVertex (j : Fin 3) : V := v3 1 (vertexX j) (vertexY j)

theorem tri_vertex_cone (j : Fin 3) : diskCone (4/5) (triVertex j) := by
  change 0 ≤ (1:ℝ) ∧ vertexX j ^2 + vertexY j ^2 ≤ ((4/5:ℝ)*1)^2
  rw [physical_vertices,mul_one]
  norm_num

theorem initial_cone : diskCone (2/5) (v3 1 0 0) := by
  norm_num [diskCone,v3]

theorem cone_tri_decomposition (v : V) (hv : diskCone (2/5) v) :
    ∃ w : Fin 3 → ℝ, (∀ i, 0 ≤ w i) ∧ (∑ i, w i • triVertex i) = v := by
  by_cases hzero : v 0 = 0
  · have hp := hv.2
    rw [hzero,mul_zero,sq] at hp
    have hx : v 1 = 0 := by nlinarith [sq_nonneg (v 1),sq_nonneg (v 2)]
    have hy : v 2 = 0 := by nlinarith [sq_nonneg (v 1),sq_nonneg (v 2)]
    refine ⟨fun _ => 0,fun _ => le_rfl,?_⟩
    simp
    funext j
    fin_cases j <;> simp [hzero,hx,hy]
  · have hm : 0 < v 0 := lt_of_le_of_ne hv.1 (Ne.symm hzero)
    have hd : (v 1/v 0)^2+(v 2/v 0)^2 ≤ (2/5:ℝ)^2 := by
      rw [div_pow,div_pow,← add_div]
      apply (div_le_iff₀ (sq_pos_of_pos hm)).mpr
      simpa [mul_pow] using hv.2
    obtain ⟨hw,hs,hx,hy⟩ := disk_in_physical_triangle _ _ hd
    let w := weights (v 1/v 0) (v 2/v 0)
    refine ⟨fun i => v 0*w i,fun i => mul_nonneg hm.le (hw i),?_⟩
    funext j
    fin_cases j
    · change (∑ i, (v 0*w i)*1) = v 0
      simp only [mul_one]
      rw [← Finset.mul_sum]
      change v 0 * ∑ i, weights (v 1/v 0) (v 2/v 0) i = v 0
      rw [hs,mul_one]
    · change (∑ i, (v 0*w i)*vertexX i) = v 1
      simp_rw [mul_assoc]
      rw [← Finset.mul_sum]
      change v 0 * (∑ i, weights (v 1/v 0) (v 2/v 0) i*vertexX i) = _
      rw [hx]; field_simp
    · change (∑ i, (v 0*w i)*vertexY i) = v 2
      simp_rw [mul_assoc]
      rw [← Finset.mul_sum]
      change v 0 * (∑ i, weights (v 1/v 0) (v 2/v 0) i*vertexY i) = _
      rw [hy]; field_simp

/-- Actual nonnegative rank at most three: two nonnegative finite matrices,
one common physical triangle for all observed prefixes, exact factorization. -/
theorem chronological_cut_nonnegative_factor (q α : ℝ) (hq0 : 0 ≤ q) (hq1 : q ≤ 1)
    (t s : ℕ) :
    ∃ L : Matrix (Fin t → Symbol) (Fin 3) ℝ,
    ∃ R : Matrix (Fin 3) (Fin s → Symbol) ℝ,
      (∀ w i, 0 ≤ L w i) ∧ (∀ i z, 0 ≤ R i z) ∧
      chronologicalCut q α t s = L*R := by
  classical
  have h (w : Fin t → Symbol) := cone_tri_decomposition _
    (prefix_cone q α (2/5) hq0 hq1 (by norm_num) (by norm_num)
      (List.ofFn w) (v3 1 0 0) initial_cone)
  choose L hL hsum using h
  let R : Matrix (Fin 3) (Fin s → Symbol) ℝ :=
    fun i z => ClockworkTransport.suffixFunctional (channel q α) mass (List.ofFn z) (triVertex i)
  refine ⟨L,R,hL,?_,?_⟩
  · intro i z
    exact suffix_nonnegative_on_cone q α (4/5) hq0 hq1 (by norm_num) (by norm_num)
      _ _ (tri_vertex_cone i)
  · ext w z
    rw [chronologicalCut,cut_factor_apply,← hsum w,map_sum]
    change _ = ∑ i, L w i * R i z
    simp only [map_smul,smul_eq_mul,R]

#print axioms cone_tri_decomposition
#print axioms chronological_cut_nonnegative_factor
end ClockworkUpper
