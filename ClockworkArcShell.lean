module

public import ClockworkArc
public import ClockworkShell

@[expose] public section

namespace ClockworkArcShell
open ClockworkArc ClockworkShell
open scoped BigOperators
open Real

noncomputable def driftSq (α x y X Y : ℝ) {B : ℕ} (j : Fin (B+1)) : ℝ :=
  (rotX (2*π*((j.val:ℝ)*α)) x y-X)^2+
  (rotY (2*π*((j.val:ℝ)*α)) x y-Y)^2

theorem driftSq_nonneg (α x y X Y : ℝ) {B : ℕ} (j : Fin (B+1)) :
    0 ≤ driftSq α x y X Y j := by unfold driftSq; positivity

theorem avg_ind_card {J : Type*} [Fintype J] (p : J → Prop) [DecidablePred p] :
    avg (fun j => ind (p j)) = ((Finset.univ.filter p).card:ℝ)/(Fintype.card J:ℝ) := by
  classical
  unfold avg ind
  rw [← Finset.sum_filter]
  simp

/-- Actual finite uniform average of reciprocal drift weights. The only
geometric assumption is the lower radius bound on the input center. -/
theorem rotation_weight_average (α γ a ρ x y X Y : ℝ) (B : ℕ)
    (hγ : 0 < γ) (hB : 0 < B) (ha : 0 < a) (hρ : 0 < ρ)
    (hxy : a^2 ≤ x^2+y^2)
    (hBA : ∀ n : ℕ, 0 < n → ∀ k : ℤ, γ/(n:ℝ) ≤ |(n:ℝ)*α-(k:ℝ)|) :
    (∑ j : Fin (B+1), 1/(1+driftSq α x y X Y j/ρ^2))/((B+1:ℕ):ℝ) ≤
      3/(B:ℝ) + 5*ρ/(a*γ) := by
  classical
  let D : Fin (B+1) → ℝ := fun j => Real.sqrt (driftSq α x y X Y j)
  have hCDF (u : ℝ) (hu : 0 ≤ u) : avg (fun j => ind (D j≤u)) ≤ 1/(B:ℝ)+u/(a*γ) := by
    rw [avg_ind_card,Fintype.card_fin]
    have he : (Finset.univ.filter fun j => D j≤u) =
        (Finset.univ.filter fun j => driftSq α x y X Y j ≤ u^2) := by
      ext j
      simp only [Finset.mem_filter,Finset.mem_univ,true_and,D]
      rw [Real.sqrt_le_iff]
      simp [hu]
    rw [he]
    exact rotation_ball_count α γ a u x y X Y B hγ hB ha hu hxy hBA
  have H := avg_shell_bound D ρ a γ (B:ℝ) hρ ha hγ (by exact_mod_cast hB) hCDF
  unfold avg invweight at H
  simp only [D,Real.sq_sqrt (driftSq_nonneg _ _ _ _ _ _),Fintype.card_fin] at H
  exact H

/-- Reciprocal tracking weights, zeroed unless both endpoints are eligible. -/
noncomputable def eligibleWeight (α ρ a x y X Y : ℝ) {B : ℕ} (j : Fin (B+1)) : ℝ :=
  if a^2 ≤ x^2+y^2 ∧ a^2 ≤ X^2+Y^2 then
    1/(1+driftSq α x y X Y j/ρ^2) else 0

theorem eligible_average (α γ a ρ x y X Y : ℝ) (B : ℕ)
    (hγ : 0 < γ) (hB : 0 < B) (ha : 0 < a) (hρ : 0 < ρ)
    (hBA : ∀ n : ℕ, 0 < n → ∀ k : ℤ, γ/(n:ℝ) ≤ |(n:ℝ)*α-(k:ℝ)|) :
    (∑ j : Fin (B+1), eligibleWeight α ρ a x y X Y j)/((B+1:ℕ):ℝ) ≤
      3/(B:ℝ) + 5*ρ/(a*γ) := by
  by_cases he : a^2 ≤ x^2+y^2 ∧ a^2 ≤ X^2+Y^2
  · simpa [eligibleWeight,he] using rotation_weight_average α γ a ρ x y X Y B hγ hB ha hρ he.1 hBA
  · simp [eligibleWeight,he]
    positivity

/-- The reverse row contraction in the sharp lower-bound manuscript. For any
fixed current center and any m possible preceding centers, with the specified
threshold ρ and B, the row sum is below one quarter. -/
theorem reverse_row_quarter (α γ a X Y : ℝ) (m : ℕ) (hm : 0 < m)
    (hγ : 0 < γ) (ha : 0 < a)
    (x y : Fin m → ℝ)
    (hBA : ∀ n : ℕ, 0 < n → ∀ k : ℤ, γ/(n:ℝ) ≤ |(n:ℝ)*α-(k:ℝ)|) :
    let B := 24*m
    let ρ := a*γ/(48*(m:ℝ))
    (∑ i : Fin m, (∑ j : Fin (B+1), eligibleWeight α ρ a (x i) (y i) X Y j)/
      ((B+1:ℕ):ℝ)) ≤ 1/4 := by
  dsimp only
  let B := 24*m
  let ρ := a*γ/(48*(m:ℝ))
  have hB : 0 < B := by dsimp [B]; positivity
  have hmR : 0 < (m:ℝ) := by exact_mod_cast hm
  have hρ : 0 < ρ := by dsimp [ρ]; positivity
  change (∑ i : Fin m, (∑ j : Fin (B+1), eligibleWeight α ρ a (x i) (y i) X Y j)/
      ((B+1:ℕ):ℝ)) ≤ _
  calc
    _ ≤ ∑ _i : Fin m, (3/(B:ℝ)+5*ρ/(a*γ)) := Finset.sum_le_sum (fun i _ =>
      eligible_average α γ a ρ (x i) (y i) X Y B hγ hB ha hρ hBA)
    _ = (11/48:ℝ) := by
      simp [B,ρ]
      field_simp
      ring
    _ ≤ _ := by norm_num

#print axioms rotation_weight_average
#print axioms reverse_row_quarter
end ClockworkArcShell
