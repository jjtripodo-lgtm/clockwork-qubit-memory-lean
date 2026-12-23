module

public import ClockworkLiteralProjection

@[expose] public section
namespace ClockworkLiteralSelector
open ClockworkUpper ClockworkTransport ClockworkGroupedAffinity
open scoped BigOperators
theorem actual_raw_block_gap (B M : ℕ) (i : Fin 12) (q α η : ℝ) (hq : 0<q) (hq₁ : q<1)
    (hη : 0≤η) (hη₁ : η≤1) (v : V) (hv : mass v=1)
    {S : Type*} [Fintype S] (K : ℕ → S → Symbol → S → ℝ) (μ : S → ℝ) (t : ℕ)
    (P Q : (Fin (B*M+2) → Symbol) → ℝ)
    (hP : ∀ a,P a=suffixFunctional (channel q α) mass (List.ofFn a) v)
    (hQ : ∀ a,Q a=∑ s : S,μ s*clockedLaw K (List.ofFn a) t s)
    (hp : ∀ a,0≤P a) (hr : ∀ a,0≤Q a) (hp1 : ∑ a,P a=1) (hr1 : ∑ a,Q a=1)
    (hTV : let p (w : Fin M → Fin (B+1)) (z : Fin 12) := trueSelected q α B i (List.ofFn w) z v
           let r (w : Fin M → Fin (B+1)) (z : Fin 12) := ClockworkDoob.rawSelectorWeight K μ (fun k : Fin 12 => .inr (k,i))
              (fun k p : Fin 12 => .inr (k,p)) (macroWord B) t (List.ofFn w) z
           let g := ∑ w : Fin M → Fin (B+1), ∑ z,p w z
           let g' := ∑ w : Fin M → Fin (B+1), ∑ z,r w z
           0<g' → η≤ (∑ w : Fin M → Fin (B+1), ∑ z,|p w z/g-r w z/g'|)/2) :
    (∑ a,Real.sqrt (P a*Q a)) ≤
      1-(((1-q)^2/12)*(((B+1:ℕ):ℝ)*(q/2)^B)^M)*η^2/2 := by
  let p := fun (w : Fin M → Fin (B+1)) (z : Fin 12) => trueSelected q α B i (List.ofFn w) z v
  let r := fun (w : Fin M → Fin (B+1)) (z : Fin 12) => ClockworkDoob.rawSelectorWeight K μ (fun k : Fin 12 => .inr (k,i))
      (fun k p : Fin 12 => .inr (k,p)) (macroWord B) t (List.ofFn w) z
  let g := ((1-q)^2/12)*(((B+1:ℕ):ℝ)*(q/2)^B)^M
  have hg : 0<g := by dsimp [g]; positivity
  have hPG : ∀ w z, grouped (actualSelectorMap B M i) P (.inl (w,z))=p w z := by
    intro w z
    rw [actualSelector_grouped]
    simp_rw [hP,literalRawFn_ofFn,literalRaw,List.cons_append]
    rfl
  have hQG : ∀ w z, grouped (actualSelectorMap B M i) Q (.inl (w,z))=r w z := by
    intro w z
    have he : Q = fun a => ∑ s : S,μ s*clockedLaw K (List.ofFn a) t s := funext hQ
    rw [he,actualSelector_rival]
  have hG : ∑ y, grouped (actualSelectorMap B M i) P (.inl y)=g := by
    rw [Fintype.sum_prod_type]
    simp_rw [hPG]
    exact trueSelector_mass q α B M i v hv
  apply raw_selected_gap (actualSelectorMap B M i) P Q hp hr hp1 hr1 η hη hη₁ g hg hG
  dsimp
  simp_rw [Fintype.sum_prod_type,hPG,hQG]
  have hgEq : ∑ w : Fin M → Fin (B+1),∑ z,p w z = g := trueSelector_mass q α B M i v hv
  simpa only [p,r,hgEq] using hTV
#print axioms actual_raw_block_gap
end ClockworkLiteralSelector
/- Combined strict stdin replay from independent ClockworkLiteralRival and ClockworkGroupedAffinity oleans: exit 0, all nine printed declarations standard axioms only. -/

