module


public import ClockworkPosteriorMarked
public import ClockworkDoob

@[expose] public section
namespace ClockworkPosterior
open scoped BigOperators
section MarkWeight
variable {S J A:Type*} [Fintype S] [Fintype J]
theorem reversed_marked_weight (μ:S→ℝ) (K:ℕ→S→J→S→ℝ) (T:S→A→ℝ) (i:ℕ) (a:A) :
    ∀ w tail,(∑ s,reversedForwardMass μ K i w s*ClockworkDoob.weight K T tail (i+w.length) s a)=
      ∑ s,pMass μ K i s*ClockworkDoob.weight K T (w.reverse++tail) i s a := by
  intro w
  induction w with
  | nil=>intro tail;simp [reversedForwardMass]
  | cons j w ih=>
    intro tail
    simp only [reversedForwardMass,List.length_cons]
    simp_rw [Finset.sum_mul]
    rw [Finset.sum_comm]
    have hh (s:S) :
      (∑ x,reversedForwardMass μ K i w s*K (i+w.length) s j x*
          ClockworkDoob.weight K T tail (i+(w.length+1)) x a) =
        reversedForwardMass μ K i w s*ClockworkDoob.weight K T (j::tail) (i+w.length) s a := by
      simp only [ClockworkDoob.weight]
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro t _
      rw [show i+(w.length+1)=i+w.length+1 by omega]
      ring
    simp_rw [hh]
    rw [ih (j::tail)]
    simp [List.reverse_cons,List.append_assoc]
theorem pMass_zero (μ:S→ℝ) (K:ℕ→S→J→S→ℝ) (s:S) : pMass μ K 0 s=μ s := by
  change (∑ _ : PUnit,μ s)=μ s
  simp
theorem markedObs_eq_weight [Fintype A] (μ:S→ℝ) (K:ℕ→S→J→S→ℝ) (T:S→A→ℝ)
    (n:ℕ) (w:Fin n→J) (a:A) :
    markedObs μ K T n w a=∑ s,μ s*ClockworkDoob.weight K T (List.ofFn (reverseWordEquiv J n w)) 0 s a := by
  unfold markedObs
  rw [ofFn_reverseWord]
  have h:=reversed_marked_weight μ K T 0 a (List.ofFn w) []
  simpa [ClockworkDoob.weight,pMass_zero] using h
#print axioms markedObs_eq_weight
end MarkWeight
end ClockworkPosterior

