module

public import ClockworkHeadlineBase
public import ClockworkStatement

@[expose] public section

namespace ClockworkHeadline
open ClockworkUpper ClockworkPhysical Matrix
open scoped BigOperators Matrix ComplexOrder

/-- The single fixed instrument in the memory law. All symbols are observed. -/
theorem physical_record :
    (∑ a : Symbol, effect q α a) = (1:Q) ∧
    (bloch (v3 1 0 0)).PosSemidef ∧ (bloch (v3 1 0 0)).trace = 1 ∧
    (∑ a : Symbol, physicalMap q α a (bloch (v3 1 0 0))) = bloch (v3 1 0 0) ∧
    (∀ X : Q, (∑ a : Symbol, (physicalMap q α a X).trace) = X.trace) ∧
    (∀ (N:ℕ) (w:Fin N→Symbol), (quantumWord q α (List.ofFn w) (bloch (v3 1 0 0))).trace=(P N w:ℂ)) ∧
    (∀ (A : Type) [Fintype A] [DecidableEq A] (a:Symbol)
       (X:Matrix (Fin 2 × A) (Fin 2 × A) ℂ), X.PosSemidef →
       ((liftK (kraus q α a false))*X*(liftK (kraus q α a false))ᴴ +
         (liftK (kraus q α a true))*X*(liftK (kraus q α a true))ᴴ).PosSemidef) := by
  obtain ⟨h1,h2,h3,h4,h5,h6⟩ := physical_instrument_record q α (by unfold q; norm_num) (by unfold q; norm_num)
  exact ⟨h1,h2,h3,h4,h5,fun N w=>h6 (List.ofFn w),fun A _ _ a X hX => complete_positivity q α a X hX⟩


theorem cut_rank_three : CutRankThree :=
  all_internal_cut_ranks_three q α (by unfold q;norm_num) (by unfold q;norm_num)


theorem exact_rate : ExactRate := ⟨exact_width_upper,exact_width_lower⟩

#print axioms physical_record
#print axioms cut_rank_three
#print axioms exact_rate
end ClockworkHeadline
