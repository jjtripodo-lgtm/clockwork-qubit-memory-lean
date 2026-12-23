module

public import ClockworkArcShell
public import ClockworkPosteriorPartition

@[expose] public section

namespace ClockworkPosterior
open ClockworkArc ClockworkArcShell
open scoped BigOperators
open Real

/-- Exact macro rotation by jα full turns, on the same plane as the posterior. -/
noncomputable def macroRotation (α : ℝ) {B : ℕ} (j : Fin (B+1)) : Plane →ₗ[ℝ] Plane where
  toFun z := ![rotX (2*π*((j.val:ℝ)*α)) (z 0) (z 1),
               rotY (2*π*((j.val:ℝ)*α)) (z 0) (z 1)]
  map_add' x y := by funext k; fin_cases k <;> simp [rotX,rotY] <;> ring
  map_smul' r x := by funext k; fin_cases k <;> simp [rotX,rotY,smul_eq_mul] <;> ring

theorem macroRotation_sq (α : ℝ) {B : ℕ} (j : Fin (B+1)) (z : Plane) :
    sq (macroRotation α j z) = sq z := by
  let θ := 2*π*((j.val:ℝ)*α)
  change (cos θ*z 0-sin θ*z 1)^2+(sin θ*z 0+cos θ*z 1)^2 = (z 0)^2+(z 1)^2
  calc
    _ = (cos θ ^2+sin θ ^2)*((z 0)^2+(z 1)^2) := by ring
    _ = _ := by rw [cos_sq_add_sin_sq,one_mul]

theorem reverseEdgeWeight_literal (α a ρ : ℝ) {m B : ℕ}
    (μ : Fin m → ℝ) (K : ℕ → Fin m → Fin (B+1) → Fin m → ℝ)
    (x0 : Plane) (i h t : ℕ) (j : Fin (B+1)) (cur prev : Fin m) :
    reverseEdgeWeight μ K (macroRotation α) x0 i h (a^2) (ρ^2) t j cur prev =
      let z := pCenter μ K (macroRotation α) x0 (i+h-t) cur
      let z' := pCenter μ K (macroRotation α) x0 (i+h-(t+1)) prev
      eligibleWeight α ρ a (z' 0) (z' 1) (z 0) (z 1) j := by
  classical
  unfold reverseEdgeWeight eligibleWeight
  simp only [sq,driftSq,macroRotation,LinearMap.coe_mk,AddHom.coe_mk,
    Matrix.cons_val_zero,Matrix.cons_val_one,Pi.sub_apply,one_div]
  by_cases hc : a^2 ≤ (pCenter μ K (macroRotation α) x0 (i+h-t) cur 0)^2 +
      (pCenter μ K (macroRotation α) x0 (i+h-t) cur 1)^2 <;>
    by_cases hp : a^2 ≤ (pCenter μ K (macroRotation α) x0 (i+h-(t+1)) prev 0)^2 +
      (pCenter μ K (macroRotation α) x0 (i+h-(t+1)) prev 1)^2 <;> simp [hc,hp]

/-- Actual geometric row bound plugged directly into the reverse-posterior
partition kernel, without conditional assumptions on the competitors. -/
theorem actual_reverse_rows (α γ a : ℝ) (m : ℕ) (hm : 0 < m)
    (hγ : 0 < γ) (ha : 0 < a)
    (hBA : ∀ n : ℕ, 0 < n → ∀ k : ℤ, γ/(n:ℝ) ≤ |(n:ℝ)*α-(k:ℝ)|)
    (μ : Fin m → ℝ) (K : ℕ → Fin m → Fin (24*m+1) → Fin m → ℝ)
    (x0 : Plane) (i h : ℕ) :
    let ρ := a*γ/(48*(m:ℝ))
    ∀ t cur, (∑ prev, ClockworkPathWeight.averaged
      (reverseEdgeWeight μ K (macroRotation α) x0 i h (a^2) (ρ^2)) t cur prev) ≤ 1/4 := by
  intro ρ t cur
  let z := pCenter μ K (macroRotation α) x0 (i+h-t) cur
  let z' := fun prev => pCenter μ K (macroRotation α) x0 (i+h-(t+1)) prev
  have H := reverse_row_quarter α γ a (z 0) (z 1) m hm hγ ha
    (fun prev => z' prev 0) (fun prev => z' prev 1) hBA
  simp only [ClockworkPathWeight.averaged,Fintype.card_fin]
  simp_rw [reverseEdgeWeight_literal]
  simp_rw [div_eq_mul_inv,← Finset.sum_mul]
  simp_rw [div_eq_mul_inv,← Finset.sum_mul] at H
  exact H

#print axioms macroRotation_sq
#print axioms actual_reverse_rows
end ClockworkPosterior
