module

public import ClockworkPrefix

@[expose] public section
namespace ClockworkPrefix
open ClockworkUpper ClockworkTransport
open scoped BigOperators
def blockFlatten {A : Type*} {L n : ℕ} (w : Fin n → Fin L → A) : List A :=
  ((List.ofFn w).map List.ofFn).flatten

theorem blockFlatten_length {A : Type*} {L n : ℕ} (w : Fin n → Fin L → A) :
    (blockFlatten w).length=n*L := by
  have h : ∀ (xs : List (Fin L → A)), (xs.map List.ofFn).flatten.length=xs.length*L := by
    intro xs
    induction xs with
    | nil => simp
    | cons a xs ih => simp only [List.map_cons,List.flatten_cons,List.length_append,List.length_ofFn,List.length_cons,ih,Nat.succ_mul]; omega
  simp only [blockFlatten,h,List.length_ofFn]
theorem blockFlatten_snoc {A : Type*} {L n : ℕ} (w : Fin n → Fin L → A) (a : Fin L → A) :
    blockFlatten (Fin.snoc w a)=blockFlatten w++List.ofFn a := by
  unfold blockFlatten
  rw [Fin.snoc_eq_append,List.ofFn_fin_append]
  simp [List.ofFn_succ]

theorem blockFlatten_inj {A : Type*} {L n : ℕ} : Function.Injective (blockFlatten (A:=A) (L:=L) (n:=n)) := by
  have hi : ∀ (u v : List (Fin L → A)), u.length=v.length →
      (u.map List.ofFn).flatten=(v.map List.ofFn).flatten → u=v := by
    intro u
    induction u with
    | nil => intro v hv _; exact (List.length_eq_zero_iff.mp hv.symm).symm
    | cons a u ih =>
      intro v hv h
      cases v with
      | nil => simp at hv
      | cons b v =>
        simp only [List.map_cons,List.flatten_cons] at h
        have ht := congrArg (List.take L) h
        have ha : List.take L (List.ofFn a++(u.map List.ofFn).flatten)=List.ofFn a :=
          List.take_left' List.length_ofFn
        have hb : List.take L (List.ofFn b++(v.map List.ofFn).flatten)=List.ofFn b :=
          List.take_left' List.length_ofFn
        rw [ha,hb] at ht
        have hab := List.ofFn_injective ht
        subst b
        rw [ih v (by simpa using hv) ((List.append_right_inj _).mp h)]
  intro w v h
  exact List.ofFn_injective (hi _ _ (by simp) h)

def blockFlattenFn {A : Type*} {L n : ℕ} (w : Fin n → Fin L → A) : Fin (n*L) → A :=
  fun i => (blockFlatten w).get (i.cast (blockFlatten_length w).symm)

theorem blockFlattenFn_ofFn {A : Type*} {L n : ℕ} (w : Fin n → Fin L → A) :
    List.ofFn (blockFlattenFn w)=blockFlatten w := by
  apply List.ext_get
  · simp [blockFlatten_length]
  · intro j h₁ h₂
    rw [List.get_ofFn]
    rfl

noncomputable def blockFlattenEquiv {A : Type*} [Fintype A] (L n : ℕ) :
    (Fin n → Fin L → A) ≃ (Fin (n*L) → A) :=
  Equiv.ofBijective blockFlattenFn (by
    apply (Fintype.bijective_iff_injective_and_card _).mpr
    constructor
    · intro w v h
      apply blockFlatten_inj
      have he := congrArg List.ofFn h
      simpa only [blockFlattenFn_ofFn] using he
    · simp [pow_mul,Nat.mul_comm])

theorem blockFlattenEquiv_ofFn {A : Type*} [Fintype A] (L n : ℕ) (w : Fin n → Fin L → A) :
    List.ofFn (blockFlattenEquiv L n w)=blockFlatten w := blockFlattenFn_ofFn w

theorem true_block_sum (q α : ℝ) (L n : ℕ) :
    ∑ w : Fin n → Fin L → Symbol,truePrefix q α (blockFlatten w)=1 := by
  rw [← Equiv.sum_comp (blockFlattenEquiv L n).symm]
  simp_rw [← blockFlattenEquiv_ofFn L n]
  simp only [Equiv.apply_symm_apply,truePrefix]
  rw [record_mass_sum]
  simp [mass,v3]

theorem rival_block_sum {S : Type*} [Fintype S] (K : ℕ → S → Symbol → S → ℝ) (μ : S → ℝ)
    (hK : ∀ t i, ∑ a,∑ j,K t i a j=1) (hμ : ∑ i, μ i=1) (L n : ℕ) :
    ∑ w : Fin n → Fin L → Symbol,rivalPrefix K μ (blockFlatten w)=1 := by
  rw [← Equiv.sum_comp (blockFlattenEquiv L n).symm]
  simp_rw [← blockFlattenEquiv_ofFn L n]
  simp only [Equiv.apply_symm_apply,rivalPrefix]
  rw [Finset.sum_comm]
  simp_rw [← Finset.mul_sum,rival_word_sum K hK,mul_one]
  exact hμ

#print axioms blockFlattenEquiv_ofFn
#print axioms true_block_sum
#print axioms rival_block_sum
end ClockworkPrefix
/- Strict combined replay exit0, standard axioms only. -/

