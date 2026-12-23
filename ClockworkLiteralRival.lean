module

public import ClockworkRawSelector
public import ClockworkLiteralSelector

@[expose] public section
namespace ClockworkLiteralSelector
open ClockworkUpper ClockworkTransport
open scoped BigOperators
variable {S A : Type*} [Fintype S]
theorem clockedLaw_eq_weight (K : ℕ → S → A → S → ℝ) :
    ∀ w t i, clockedLaw K w t i = ClockworkDoob.weight K (fun _ (_ : Unit) => 1) w t i () := by
  intro w
  induction w with
  | nil => intro t i; rfl
  | cons a w ih => intro t i; simp only [clockedLaw,ClockworkDoob.weight,ih]

theorem actual_raw_selector_eq (K : ℕ → S → Symbol → S → ℝ) (μ : S → ℝ)
    (B t : ℕ) (i : Fin 12) (w : List (Fin (B+1))) (z : Fin 12) :
    ClockworkDoob.rawSelectorWeight K μ (fun k : Fin 12 => .inr (k,i))
      (fun k p : Fin 12 => .inr (k,p)) (macroWord B) t w z =
    ∑ s : S, ∑ k : Fin 12, ∑ p : Fin 12, μ s *
      clockedLaw K ((.inr (k,i) :: (w.map (macroWord B)).flatten) ++ [.inr (z,p)]) t s := by
  simp only [ClockworkDoob.rawSelectorWeight,clockedLaw_eq_weight]

#print axioms clockedLaw_eq_weight
#print axioms actual_raw_selector_eq
end ClockworkLiteralSelector
/- Combined strict stdin replay: exit 0, every printed axiom standard only. -/
