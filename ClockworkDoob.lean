module

public import Mathlib.Analysis.MeanInequalities
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Ring

@[expose] public section
namespace ClockworkDoob
open scoped BigOperators
variable {S A Z : Type*} [Fintype S] [Fintype A] [Fintype Z]
/-- Nonnegative terminal-selected word weight of a time-dependent macro kernel. -/
noncomputable def weight (K : ℕ → S → A → S → ℝ) (H : S → Z → ℝ) :
    List A → ℕ → S → Z → ℝ
  | [], _, i, z => H i z
  | a::w, t, i, z => ∑ j, K t i a j * weight K H w (t+1) j z

/-- Total suffix survival weight; no normalization or positivity premise. -/
noncomputable def survive (K : ℕ → S → A → S → ℝ) (H : S → Z → ℝ) :
    ℕ → ℕ → S → ℝ
  | 0, _, i => ∑ z, H i z
  | n+1, t, i => ∑ a, ∑ j, K t i a j * survive K H n (t+1) j

theorem survive_nonneg (K : ℕ → S → A → S → ℝ) (H : S → Z → ℝ)
    (hK : ∀ t i a j, 0 ≤ K t i a j) (hH : ∀ i z, 0 ≤ H i z) :
    ∀ n t i, 0 ≤ survive K H n t i := by
  intro n
  induction n with
  | zero => intro t i; exact Finset.sum_nonneg (fun z _ => hH i z)
  | succ n ih =>
    intro t i
    exact Finset.sum_nonneg (fun a _ => Finset.sum_nonneg
      (fun j _ => mul_nonneg (hK t i a j) (ih (t+1) j)))

theorem weight_bounds (K : ℕ → S → A → S → ℝ) (H : S → Z → ℝ)
    (hK : ∀ t i a j, 0 ≤ K t i a j) (hH : ∀ i z, 0 ≤ H i z) :
    ∀ w t i z, 0 ≤ weight K H w t i z ∧ weight K H w t i z ≤ survive K H w.length t i := by
  intro w
  induction w with
  | nil =>
    intro t i z
    exact ⟨hH i z, Finset.single_le_sum (fun z _ => hH i z) (Finset.mem_univ z)⟩
  | cons a w ih =>
    intro t i z
    constructor
    · exact Finset.sum_nonneg (fun j _ => mul_nonneg (hK t i a j) (ih (t+1) j z).1)
    · change (∑ j, K t i a j * weight K H w (t+1) j z) ≤
        ∑ b, ∑ j, K t i b j * survive K H w.length (t+1) j
      refine (Finset.sum_le_sum (fun j _ => mul_le_mul_of_nonneg_left (ih (t+1) j z).2 (hK t i a j))).trans ?_
      exact Finset.single_le_sum (f := fun b : A => ∑ j : S, K t i b j * survive K H w.length (t+1) j)
        (s := Finset.univ) (fun b _ => Finset.sum_nonneg
          (fun j _ => mul_nonneg (hK t i b j) (survive_nonneg K H hK hH w.length (t+1) j))) (Finset.mem_univ a)

/-- Positive suffix rows are Doob-normalized. Zero rows are filled by one
fixed output/destination, which never affects a selected law. -/
noncomputable def normStep (K : ℕ → S → A → S → ℝ) (H : S → Z → ℝ)
    (a₀ : A) (s₀ : S) (n t : ℕ) (i : S) (a : A) (j : S) : ℝ := by
  classical
  exact if 0 < survive K H (n+1) t i then
    K t i a j * survive K H n (t+1) j / survive K H (n+1) t i
  else if a=a₀ ∧ j=s₀ then 1 else 0

noncomputable def normEnd (H : S → Z → ℝ) (z₀ : Z) (i : S) (z : Z) : ℝ := by
  classical
  exact if 0 < (∑ z', H i z') then H i z / (∑ z', H i z')
    else if z=z₀ then 1 else 0

theorem normStep_stochastic (K : ℕ → S → A → S → ℝ) (H : S → Z → ℝ)
    (hK : ∀ t i a j, 0 ≤ K t i a j) (hH : ∀ i z, 0 ≤ H i z)
    (a₀ : A) (s₀ : S) (n t : ℕ) (i : S) :
    (∀ a j, 0 ≤ normStep K H a₀ s₀ n t i a j) ∧
    (∑ a, ∑ j, normStep K H a₀ s₀ n t i a j) = 1 := by
  classical
  constructor
  · intro a j
    unfold normStep
    split
    · rename_i h
      exact div_nonneg (mul_nonneg (hK t i a j) (survive_nonneg K H hK hH _ _ _)) h.le
    · split <;> norm_num
  · by_cases h : 0 < survive K H (n+1) t i
    · simp only [normStep,ite_eq_left h, ← Finset.sum_div]
      change survive K H (n+1) t i / survive K H (n+1) t i = 1
      exact div_self h.ne'
    · have he (a : A) : (∑ j : S, if a=a₀ ∧ j=s₀ then (1:ℝ) else 0) = if a=a₀ then 1 else 0 := by
        by_cases ha : a=a₀ <;> simp [ha]
      simp only [normStep,ite_eq_right h,he]
      simp

omit [Fintype S] in
theorem normEnd_stochastic (H : S → Z → ℝ) (hH : ∀ i z, 0 ≤ H i z)
    (z₀ : Z) (i : S) :
    (∀ z, 0 ≤ normEnd H z₀ i z) ∧ (∑ z, normEnd H z₀ i z) = 1 := by
  classical
  constructor
  · intro z
    unfold normEnd
    split
    · rename_i h
      exact div_nonneg (hH i z) h.le
    · split <;> norm_num
  · by_cases h : 0 < ∑ z', H i z'
    · simp only [normEnd,ite_eq_left h, ← Finset.sum_div]
      exact div_self h.ne'
    · simp [normEnd,h]

noncomputable def normWord (K : ℕ → S → A → S → ℝ) (H : S → Z → ℝ)
    (a₀ : A) (s₀ : S) (z₀ : Z) : List A → ℕ → S → Z → ℝ
  | [], _, i, z => normEnd H z₀ i z
  | a::w, t, i, z => ∑ j, normStep K H a₀ s₀ w.length t i a j *
      normWord K H a₀ s₀ z₀ w (t+1) j z

theorem telescope_word (K : ℕ → S → A → S → ℝ) (H : S → Z → ℝ)
    (hK : ∀ t i a j, 0 ≤ K t i a j) (hH : ∀ i z, 0 ≤ H i z)
    (a₀ : A) (s₀ : S) (z₀ : Z) :
    ∀ w t i z, survive K H w.length t i * normWord K H a₀ s₀ z₀ w t i z =
      weight K H w t i z := by
  intro w
  induction w with
  | nil =>
    intro t i z
    by_cases h : 0 < ∑ z', H i z'
    · simp only [List.length_nil,survive,normWord,normEnd,ite_eq_left h,weight]
      field_simp
    · have hz : (∑ z', H i z') = 0 := le_antisymm (le_of_not_gt h)
        (Finset.sum_nonneg (fun z _ => hH i z))
      have hw : H i z = 0 := le_antisymm (hz ▸ (weight_bounds K H hK hH [] t i z).2) (hH i z)
      simp [survive,normWord,weight,hz,hw]
  | cons a w ih =>
    intro t i z
    by_cases h : 0 < survive K H (w.length+1) t i
    · simp only [List.length_cons,normWord,normStep,ite_eq_left h,weight]
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j _
      calc
        _ = K t i a j * (survive K H w.length (t+1) j * normWord K H a₀ s₀ z₀ w (t+1) j z) := by
          field_simp
        _ = _ := by rw [ih]
    · have hz : survive K H (w.length+1) t i = 0 := le_antisymm (le_of_not_gt h)
        (survive_nonneg K H hK hH _ _ _)
      have hw := weight_bounds K H hK hH (a::w) t i z
      have hwz : weight K H (a::w) t i z = 0 := le_antisymm (by simpa [List.length_cons,hz] using hw.2) hw.1
      simp only [List.length_cons,hz,zero_mul,hwz]

#print axioms normStep_stochastic
#print axioms normEnd_stochastic
#print axioms telescope_word

/-- The suffix recursion is the sum over *all* words of the specified length,
and over terminal marks. -/
theorem survive_eq_sum (K : ℕ → S → A → S → ℝ) (H : S → Z → ℝ) :
    ∀ n t i, survive K H n t i =
      ∑ w : Fin n → A, ∑ z, weight K H (List.ofFn w) t i z := by
  intro n
  induction n with
  | zero => intro t i; simp [survive,weight,List.ofFn_zero]
  | succ n ih =>
    intro t i
    rw [← Equiv.sum_comp (Fin.consEquiv (fun _ : Fin (n+1) => A))]
    rw [Fintype.sum_prod_type]
    simp only [Fin.consEquiv_apply,List.ofFn_cons,weight]
    rw [survive]
    apply Finset.sum_congr rfl
    intro a _
    calc
      _ = ∑ j : S, K t i a j * (∑ w : Fin n → A, ∑ z, weight K H (List.ofFn w) (t+1) j z) := by
        simp_rw [ih]
      _ = ∑ j : S, ∑ w : Fin n → A, ∑ z, K t i a j * weight K H (List.ofFn w) (t+1) j z := by
        simp_rw [Finset.mul_sum]
      _ = ∑ w : Fin n → A, ∑ j : S, ∑ z, K t i a j * weight K H (List.ofFn w) (t+1) j z :=
        Finset.sum_comm
      _ = _ := by
        apply Finset.sum_congr rfl
        intro w _
        rw [Finset.sum_comm]

/-- Fixed-horizon normalized macro kernel; its time dependence uses only
the free clock and not the emitted history. -/
noncomputable def clockKernel (K : ℕ → S → A → S → ℝ) (H : S → Z → ℝ)
    (a₀ : A) (s₀ : S) (N : ℕ) (t : ℕ) : S → A → S → ℝ :=
  normStep K H a₀ s₀ (N-(t+1)) t

theorem clockKernel_stochastic (K : ℕ → S → A → S → ℝ) (H : S → Z → ℝ)
    (hK : ∀ t i a j, 0 ≤ K t i a j) (hH : ∀ i z, 0 ≤ H i z)
    (a₀ : A) (s₀ : S) (N t : ℕ) (i : S) :
    (∀ a j, 0 ≤ clockKernel K H a₀ s₀ N t i a j) ∧
    (∑ a, ∑ j, clockKernel K H a₀ s₀ N t i a j) = 1 :=
  normStep_stochastic K H hK hH a₀ s₀ (N-(t+1)) t i

theorem normWord_clocked (K : ℕ → S → A → S → ℝ) (H : S → Z → ℝ)
    (a₀ : A) (s₀ : S) (z₀ : Z) (N : ℕ) :
    ∀ w t i z, t+w.length=N →
      weight (clockKernel K H a₀ s₀ N) (normEnd H z₀) w t i z =
        normWord K H a₀ s₀ z₀ w t i z := by
  intro w
  induction w with
  | nil => intro t i z ht; rfl
  | cons a w ih =>
    intro t i z ht
    have ht' : t+1+w.length=N := by simp at ht; omega
    have hlen : N-(t+1)=w.length := by omega
    simp only [weight,normWord,clockKernel,hlen]
    exact Finset.sum_congr rfl (fun j _ => by rw [ih (t+1) j z ht'])

noncomputable def selectedMass (K : ℕ → S → A → S → ℝ) (H : S → Z → ℝ)
    (μ : S → ℝ) (n : ℕ) : ℝ :=
  ∑ i, μ i * survive K H n 0 i

noncomputable def rawSelected (K : ℕ → S → A → S → ℝ) (H : S → Z → ℝ)
    (μ : S → ℝ) (w : List A) (z : Z) : ℝ :=
  ∑ i, μ i * weight K H w 0 i z

noncomputable def initialSelected (K : ℕ → S → A → S → ℝ) (H : S → Z → ℝ)
    (μ : S → ℝ) (n : ℕ) (i : S) : ℝ :=
  μ i * survive K H n 0 i / selectedMass K H μ n

theorem selectedMass_eq_sum (K : ℕ → S → A → S → ℝ) (H : S → Z → ℝ)
    (μ : S → ℝ) (n : ℕ) :
    selectedMass K H μ n = ∑ w : Fin n → A, ∑ z, rawSelected K H μ (List.ofFn w) z := by
  unfold selectedMass rawSelected
  simp_rw [survive_eq_sum,Finset.mul_sum]
  rw [Finset.sum_comm]
  congr 1
  funext w
  rw [Finset.sum_comm]

theorem selectedMass_zero (K : ℕ → S → A → S → ℝ) (H : S → Z → ℝ)
    (μ : S → ℝ) (hK : ∀ t i a j, 0 ≤ K t i a j) (hH : ∀ i z, 0 ≤ H i z)
    (hμ : ∀ i, 0 ≤ μ i) (w : List A) (z : Z)
    (hz : selectedMass K H μ w.length = 0) : rawSelected K H μ w z = 0 := by
  refine le_antisymm ?_ (Finset.sum_nonneg fun i _ => mul_nonneg (hμ i)
    (weight_bounds K H hK hH w 0 i z).1)
  rw [← hz]
  exact Finset.sum_le_sum (fun i _ => mul_le_mul_of_nonneg_left
    (weight_bounds K H hK hH w 0 i z).2 (hμ i))

theorem selected_normalized (K : ℕ → S → A → S → ℝ) (H : S → Z → ℝ)
    (μ : S → ℝ) (hK : ∀ t i a j, 0 ≤ K t i a j) (hH : ∀ i z, 0 ≤ H i z)
    (hμ : ∀ i, 0 ≤ μ i) (a₀ : A) (s₀ : S) (z₀ : Z) (N : ℕ)
    (hg : 0 < selectedMass K H μ N) :
    (∀ i, 0 ≤ initialSelected K H μ N i) ∧
    (∑ i, initialSelected K H μ N i) = 1 ∧
    ∀ w z, w.length = N →
      (∑ i, initialSelected K H μ N i *
        weight (clockKernel K H a₀ s₀ N) (normEnd H z₀) w 0 i z) =
          rawSelected K H μ w z / selectedMass K H μ N := by
  refine ⟨fun i => div_nonneg (mul_nonneg (hμ i) (survive_nonneg K H hK hH _ _ _)) hg.le,?_,?_⟩
  · unfold initialSelected
    rw [← Finset.sum_div]
    exact div_self hg.ne'
  · intro w z hw
    unfold initialSelected rawSelected
    rw [Finset.sum_div]
    apply Finset.sum_congr rfl
    intro i _
    rw [normWord_clocked K H a₀ s₀ z₀ N w 0 i z (by simpa)]
    have ht := telescope_word K H hK hH a₀ s₀ z₀ w 0 i z
    rw [← hw] at hg ⊢
    field_simp
    rw [← ht]
    ring
#print axioms survive_eq_sum
#print axioms clockKernel_stochastic
#print axioms selectedMass_eq_sum
#print axioms selectedMass_zero
#print axioms selected_normalized
end ClockworkDoob
