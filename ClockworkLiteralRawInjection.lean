module

public import ClockworkLiteralSelector

@[expose] public section
namespace ClockworkLiteralSelector
open ClockworkUpper ClockworkTransport
theorem flatten_inj (B : ℕ) : ∀ (u w : List (Fin (B+1))),
    u.length=w.length → (u.map (macroWord B)).flatten=(w.map (macroWord B)).flatten → u=w := by
  intro u
  induction u with
  | nil =>
    intro w hw _
    exact (List.length_eq_zero_iff.mp hw.symm).symm
  | cons a u ih =>
    intro w hw hf
    cases w with
    | nil => simp at hw
    | cons b w =>
      simp only [List.map_cons,List.flatten_cons] at hf
      have ht := congrArg (List.take B) hf
      have ha : List.take B (macroWord B a ++ (u.map (macroWord B)).flatten) = macroWord B a := by
        simpa only [macroWord_length] using (List.take_left (l₁ := macroWord B a) (l₂ := (u.map (macroWord B)).flatten))
      have hb : List.take B (macroWord B b ++ (w.map (macroWord B)).flatten) = macroWord B b := by
        simpa only [macroWord_length] using (List.take_left (l₁ := macroWord B b) (l₂ := (w.map (macroWord B)).flatten))
      rw [ha,hb] at ht
      have hab := macroWord_injective B ht
      subst b
      have hw' : u.length=w.length := by simpa using hw
      have hu : (u.map (macroWord B)).flatten=(w.map (macroWord B)).flatten :=
        (List.append_right_inj _).mp hf
      rw [ih w hw' hu]

def literalRaw (B M : ℕ) (i : Fin 12) 
    (a : Fin 12 × (Fin M → Fin (B+1)) × Fin 12 × Fin 12) : List Symbol :=
  (.inr (a.1,i) :: ((List.ofFn a.2.1).map (macroWord B)).flatten) ++ [.inr (a.2.2.1,a.2.2.2)]

theorem literalRaw_length (B M : ℕ) (i : Fin 12)
    (a : Fin 12 × (Fin M → Fin (B+1)) × Fin 12 × Fin 12) :
    (literalRaw B M i a).length = B*M+2 := by
  have h : ∀ (w : List (Fin (B+1))), (w.map (macroWord B)).flatten.length=B*w.length := by
    intro w
    induction w with
    | nil => simp
    | cons j w ih => simp only [List.map_cons,List.flatten_cons,List.length_append,List.length_cons,macroWord_length,ih,Nat.mul_succ]; omega
  simp only [literalRaw,List.length_append,List.length_cons,List.length_nil,h,List.length_ofFn]

theorem literalRaw_injective (B M : ℕ) (i : Fin 12) : Function.Injective (literalRaw B M i) := by
  rintro ⟨a,u,k,p⟩ ⟨a',u',k',p'⟩ h
  simp only [literalRaw,List.cons_append,List.cons.injEq,Sum.inr.injEq,Prod.mk.injEq] at h
  obtain ⟨ha,h⟩ := h
  have hrev := congrArg List.reverse h
  simp only [List.reverse_append,List.reverse_singleton,List.singleton_append,List.cons.injEq,Sum.inr.injEq,Prod.mk.injEq] at hrev
  obtain ⟨⟨hk,hp⟩,hf⟩ := hrev
  have hflat := List.reverse_inj.mp hf
  have hc := flatten_inj B (List.ofFn u) (List.ofFn u') (by simp) hflat
  have hfun : u=u' := List.ofFn_injective hc
  simp [ha,hk,hp,hfun]
#print axioms literalRaw_injective
#print axioms literalRaw_length
end ClockworkLiteralSelector
/- Isolated strict stdin replay from independently built ClockworkLiteralSelector.olean: exit 0; both endpoints standard axioms only. -/

