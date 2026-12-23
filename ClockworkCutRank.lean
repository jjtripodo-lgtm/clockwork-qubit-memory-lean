module

public import ClockworkExactUpper
public import Mathlib.LinearAlgebra.Matrix.Rank
public import ClockworkStatement

@[expose] public section

namespace ClockworkUpper
open scoped BigOperators
open Matrix

/-- Unnormalized prefix state after emitting a list of actual observed tags. -/
noncomputable def prefixState (q α : ℝ) : List Symbol → V → V
  | [], v => v
  | a::w, v => prefixState q α w (channel q α a v)

theorem cut_factor_apply (q α : ℝ) (w z : List Symbol) (v : V) :
    ClockworkTransport.suffixFunctional (channel q α) mass (w++z) v =
      ClockworkTransport.suffixFunctional (channel q α) mass z (prefixState q α w v) := by
  induction w generalizing v with
  | nil => rfl
  | cons a w ih =>
    simp only [List.cons_append,ClockworkTransport.suffixFunctional,LinearMap.comp_apply,prefixState]
    exact ih _


noncomputable def factorLeft (q α : ℝ) (t : ℕ) :
    Matrix (Fin t → Symbol) (Fin 3) ℝ :=
  fun w i => prefixState q α (List.ofFn w) (v3 1 0 0) i

noncomputable def factorRight (q α : ℝ) (s : ℕ) :
    Matrix (Fin 3) (Fin s → Symbol) ℝ :=
  fun i z => ClockworkTransport.suffixFunctional (channel q α) mass
    (List.ofFn z) (Pi.single i 1)

theorem vector_expansion (v : V) : (∑ i : Fin 3, v i • Pi.single i 1) = v := by
  funext j
  simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul]
  rw [Finset.sum_eq_single j]
  · simp
  · intro b _ h
    simp [Ne.symm h]
  · simp

theorem ordinary_factor (q α : ℝ) (t s : ℕ) :
    chronologicalCut q α t s = factorLeft q α t * factorRight q α s := by
  classical
  ext w z
  rw [chronologicalCut, Matrix.mul_apply,cut_factor_apply]
  rw [← vector_expansion (prefixState q α (List.ofFn w) (v3 1 0 0)),map_sum]
  simp only [map_smul,smul_eq_mul,factorLeft,factorRight]

theorem ordinary_rank_le_three (q α : ℝ) (t s : ℕ) :
    (chronologicalCut q α t s).rank ≤ 3 := by
  rw [ordinary_factor]
  exact (Matrix.rank_mul_le_left _ _).trans (by simpa using Matrix.rank_le_card_width (factorLeft q α t))

#print axioms ordinary_rank_le_three
end ClockworkUpper
