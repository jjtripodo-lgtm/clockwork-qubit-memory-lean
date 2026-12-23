module

public import ClockworkLiteralRawInjection
public import ClockworkLiteralRival
public import ClockworkSelectorProjection

@[expose] public section
namespace ClockworkLiteralSelector
open ClockworkUpper ClockworkTransport
def literalRawFn (B M : ℕ) (i : Fin 12)
    (a : Fin 12 × (Fin M → Fin (B+1)) × Fin 12 × Fin 12) : Fin (B*M+2) → Symbol :=
  fun n => (literalRaw B M i a).get (n.cast (literalRaw_length B M i a).symm)

theorem literalRawFn_ofFn (B M : ℕ) (i : Fin 12)
    (a : Fin 12 × (Fin M → Fin (B+1)) × Fin 12 × Fin 12) :
    List.ofFn (literalRawFn B M i a)=literalRaw B M i a := by
  apply List.ext_get
  · simp [literalRaw_length]
  · intro n h₁ h₂
    rw [List.get_ofFn]
    rfl
theorem literalRawFn_injective (B M : ℕ) (i : Fin 12) : Function.Injective (literalRawFn B M i) := by
  intro a b h
  have he := congrArg List.ofFn h
  rw [literalRawFn_ofFn,literalRawFn_ofFn] at he
  exact literalRaw_injective B M i he
#print axioms literalRawFn_injective
end ClockworkLiteralSelector
namespace ClockworkLiteralSelector
open ClockworkUpper ClockworkTransport ClockworkGroupedAffinity
open scoped BigOperators
noncomputable def actualSelectorMap (B M : ℕ) (i : Fin 12) :
    (Fin (B*M+2) → Symbol) → ((Fin M → Fin (B+1)) × Fin 12) ⊕ Unit :=
  selectAndGroup (literalRawFn B M i) (fun a => (a.2.1,a.2.2.1))

theorem actualSelector_grouped (B M : ℕ) (i : Fin 12)
    (P : (Fin (B*M+2) → Symbol) → ℝ) (w : Fin M → Fin (B+1)) (z : Fin 12) :
    grouped (actualSelectorMap B M i) P (.inl (w,z)) =
      ∑ k : Fin 12, ∑ p : Fin 12, P (literalRawFn B M i (k,w,z,p)) := by
  classical
  unfold actualSelectorMap
  rw [grouped_selected_exact (literalRawFn B M i) (literalRawFn_injective B M i)]
  simp [Finset.sum_filter,Fintype.sum_prod_type,ite_and]
  apply Finset.sum_congr rfl; intro k _
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl; intro p _
  simp
theorem actualSelector_true (B M : ℕ) (i : Fin 12) (q α : ℝ) (v : V)
    (w : Fin M → Fin (B+1)) (z : Fin 12) :
    grouped (actualSelectorMap B M i)
      (fun a => suffixFunctional (channel q α) mass (List.ofFn a) v) (.inl (w,z)) =
      trueSelected q α B i (List.ofFn w) z v := by
  rw [actualSelector_grouped]
  simp only [literalRawFn_ofFn,literalRaw,trueSelected,List.cons_append]

theorem actualSelector_rival (B M : ℕ) (i : Fin 12) (t : ℕ) {S : Type*} [Fintype S]
    (K : ℕ → S → Symbol → S → ℝ) (μ : S → ℝ)
    (w : Fin M → Fin (B+1)) (z : Fin 12) :
    grouped (actualSelectorMap B M i) (fun a => ∑ s : S, μ s*clockedLaw K (List.ofFn a) t s) (.inl (w,z)) =
      ClockworkDoob.rawSelectorWeight K μ (fun k : Fin 12 => .inr (k,i))
        (fun k p : Fin 12 => .inr (k,p)) (macroWord B) t (List.ofFn w) z := by
  rw [actualSelector_grouped,actual_raw_selector_eq]
  simp only [literalRawFn_ofFn,literalRaw]
  calc
    _ = ∑ k : Fin 12, ∑ s : S, ∑ p : Fin 12, μ s * clockedLaw K
          (.inr (k,i) :: (List.ofFn w |>.map (macroWord B)).flatten ++ [.inr (z,p)]) t s := by
      apply Finset.sum_congr rfl; intro k _; rw [Finset.sum_comm]
    _ = _ := by rw [Finset.sum_comm]
#print axioms actualSelector_true
#print axioms actualSelector_rival
end ClockworkLiteralSelector
/- Combined strict run verified all statements with standard axioms; independent modular replay pending. -/

