module

public import ClockworkPrefix

@[expose] public section
namespace ClockworkPrefix
open ClockworkUpper ClockworkTransport
open scoped BigOperators
noncomputable def extendKernel {S : Type*} (N : ℕ) (K : ℕ → S → Symbol → S → ℝ) :
    ℕ → S → Symbol → S → ℝ := by
  classical
  exact fun t i a j => if t<N then K t i a j else
    if a=(.inl false : Symbol) ∧ j=i then 1 else 0

theorem extendKernel_nonneg {S : Type*} (N : ℕ) (K : ℕ → S → Symbol → S → ℝ)
    (hK : ∀ t<N,∀ i a j,0≤K t i a j) :
    ∀ t i a j,0≤extendKernel N K t i a j := by
  intro t i a j
  unfold extendKernel
  split
  next ht => exact hK t ht i a j
  next ht => split <;> norm_num
theorem extendKernel_sum {S : Type*} [Fintype S] (N : ℕ) (K : ℕ → S → Symbol → S → ℝ)
    (hK1 : ∀ t<N,∀ i,∑ a,∑ j,K t i a j=1) :
    ∀ t i,∑ a,∑ j,extendKernel N K t i a j=1 := by
  classical
  intro t i
  by_cases ht : t<N
  · simp [extendKernel,ht,hK1 _ ht]
  · simp [extendKernel,ht,ite_and]
theorem extendKernel_word {S : Type*} [Fintype S] (N : ℕ) (K : ℕ → S → Symbol → S → ℝ) :
    ∀ w t i,t+w.length≤N → clockedLaw (extendKernel N K) w t i=clockedLaw K w t i := by
  intro w
  induction w with
  | nil => intro t i h; rfl
  | cons a w ih =>
    intro t i h
    have ht : t<N := by simp at h; omega
    simp only [clockedLaw]
    apply Finset.sum_congr rfl; intro j _
    have hlen : t+1+w.length≤N := by simp at h; omega
    rw [ih (t+1) j hlen]
    simp [extendKernel,ht]
#print axioms extendKernel_nonneg
#print axioms extendKernel_sum
#print axioms extendKernel_word
end ClockworkPrefix
/- Isolated strict stdin exit0 under trust0/WAE, standard axioms only. -/

