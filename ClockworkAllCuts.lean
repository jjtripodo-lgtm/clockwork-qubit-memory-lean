module

public import ClockworkRankLower
public import ClockworkNonnegativeCut

@[expose] public section

namespace ClockworkUpper
open Matrix

/-- Every internal chronological cut of the actual twelve-preparation source
has ordinary and nonnegative rank exactly 3.  The latter is expressed via
an explicit nonnegative width-three factorization and an unrestricted
factor-width lower bound, avoiding any convention about rank of zero. -/
theorem all_internal_cut_ranks_three (q α : ℝ) (hq0 : 0 < q) (hq1 : q < 1)
    (t s : ℕ) :
    (chronologicalCut q α (t+1) (s+1)).rank = 3 ∧
    (∃ L : Matrix (Fin (t+1) → Symbol) (Fin 3) ℝ,
      ∃ R : Matrix (Fin 3) (Fin (s+1) → Symbol) ℝ,
       (∀ w i, 0 ≤ L w i) ∧ (∀ i z, 0 ≤ R i z) ∧
       chronologicalCut q α (t+1) (s+1) = L*R) ∧
    ∀ (m : ℕ) (L : Matrix (Fin (t+1) → Symbol) (Fin m) ℝ)
      (R : Matrix (Fin m) (Fin (s+1) → Symbol) ℝ),
      chronologicalCut q α (t+1) (s+1) = L*R → 3 ≤ m := by
  have h := every_internal_cut_rank_three q α hq0 hq1 t s
  refine ⟨h,chronological_cut_nonnegative_factor q α hq0.le hq1.le _ _,?_⟩
  intro m L R he
  rw [he] at h
  rw [← h]
  exact (Matrix.rank_mul_le_left _ _).trans (by simpa using Matrix.rank_le_card_width L)

#print axioms all_internal_cut_ranks_three
end ClockworkUpper
