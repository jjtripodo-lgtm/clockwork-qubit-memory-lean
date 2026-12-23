module

public import ClockworkBlockFlatten

@[expose] public section
namespace ClockworkPrefix
open ClockworkUpper ClockworkTransport
open scoped BigOperators
noncomputable def blockTailEquiv {A : Type*} [Fintype A] (L n R : ℕ) :
    ((Fin n → Fin L → A) × (Fin R → A)) ≃ (Fin (n*L+R) → A) :=
  Equiv.ofBijective (fun a => Fin.append (blockFlattenEquiv L n a.1) a.2) (by
    apply (Fintype.bijective_iff_injective_and_card _).mpr
    constructor
    · intro a b h
      apply Prod.ext
      · apply (blockFlattenEquiv L n).injective
        funext i
        simpa using congrFun h (Fin.castAdd R i)
      · funext j
        simpa using congrFun h (Fin.natAdd (n*L) j)
    · simp [pow_mul,pow_add,Nat.mul_comm])
theorem blockTailEquiv_ofFn {A : Type*} [Fintype A] (L n R : ℕ)
    (a : (Fin n → Fin L → A) × (Fin R → A)) :
    List.ofFn (blockTailEquiv L n R a)=blockFlatten a.1++List.ofFn a.2 := by
  change List.ofFn (Fin.append (blockFlattenEquiv L n a.1) a.2)=_
  rw [List.ofFn_fin_append,blockFlattenEquiv_ofFn]

theorem tail_tv_monotone (q α : ℝ) {S : Type*} [Fintype S]
    (K : ℕ → S → Symbol → S → ℝ) (μ : S → ℝ)
    (hK : ∀ t i,∑ a,∑ j,K t i a j=1) (L n R : ℕ) :
    (∑ w : Fin n → Fin L → Symbol, |truePrefix q α (blockFlatten w)-rivalPrefix K μ (blockFlatten w)|)/2 ≤
    (∑ w : Fin (n*L+R)→Symbol,|truePrefix q α (List.ofFn w)-rivalPrefix K μ (List.ofFn w)|)/2 := by
  rw [← Equiv.sum_comp (blockTailEquiv L n R)]
  simp only [blockTailEquiv_ofFn,Fintype.sum_prod_type]
  apply div_le_div_of_nonneg_right _ (by norm_num)
  apply Finset.sum_le_sum
  intro w _
  rw [← true_prefix_consistency q α (blockFlatten w) R,← rival_prefix_consistency K μ hK (blockFlatten w) R,←Finset.sum_sub_distrib]
  exact Finset.abs_sum_le_sum_abs _ _

#print axioms blockTailEquiv_ofFn
#print axioms tail_tv_monotone
end ClockworkPrefix
/- Strict combined stdin replay exit0, two printed axioms standard-only. -/

