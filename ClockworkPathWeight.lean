module

public import Mathlib.Analysis.MeanInequalities

@[expose] public section
namespace ClockworkPathWeight
open scoped BigOperators
/-- A path with total squared normalized drift at most its length has
reciprocal-product tracking weight at least 2^{-h}. -/
theorem successful_path_weight {h : ℕ} (hh : 0 < h)
    (d : Fin h → ℝ) (hd : ∀ i, 0 ≤ d i)
    (hs : ∑ i, d i ≤ (h : ℝ)) :
    (2 : ℝ)⁻¹ ^ h ≤ ∏ i, (1+d i)⁻¹ := by
  let z : Fin h → ℝ := fun i => 1+d i
  have hz (i : Fin h) : 0 < z i := by dsimp [z]; linarith [hd i]
  have hprod : 0 < ∏ i, z i := Finset.prod_pos (fun i _ => hz i)
  have hhR : 0 < (h : ℝ) := by exact_mod_cast hh
  have hgm := Real.geom_mean_le_arith_mean (Finset.univ : Finset (Fin h)) (fun _ => (1:ℝ)) z
    (by simp) (by simpa using hhR) (fun i _ => (hz i).le)
  simp only [Real.rpow_one, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, mul_one, one_mul] at hgm
  have hzsum : (∑ i, z i) ≤ 2 * (h : ℝ) := by
    dsimp [z]; rw [Finset.sum_add_distrib]; simp; linarith
  have hr : (∏ i, z i) ^ (h : ℝ)⁻¹ ≤ 2 := hgm.trans ((div_le_iff₀ hhR).mpr hzsum)
  have hp : (∏ i, z i) ≤ (2 : ℝ)^h := by
    have H := Real.rpow_le_rpow (Real.rpow_nonneg hprod.le _) hr hhR.le
    rw [← Real.rpow_mul hprod.le, inv_mul_cancel₀ hhR.ne', Real.rpow_one, Real.rpow_natCast] at H
    exact H
  rw [inv_pow, Finset.prod_inv_distrib]
  exact inv_anti₀ hprod hp

#print axioms successful_path_weight

/-- Suffix path partition function, with nonnegative mean edge weights. -/
noncomputable def part {S : Type*} [Fintype S]
    (W : ℕ → S → S → ℝ) : ℕ → ℕ → S → ℝ
  | 0, _, _ => 1
  | n+1, t, i => ∑ j, W t i j * part W n (t+1) j

theorem part_bounds {S : Type*} [Fintype S]
    (W : ℕ → S → S → ℝ) (r : ℝ)
    (hr : 0 ≤ r) (hW : ∀ t i j, 0 ≤ W t i j)
    (hrow : ∀ t i, (∑ j, W t i j) ≤ r) :
    ∀ n t i, 0 ≤ part W n t i ∧ part W n t i ≤ r^n := by
  intro n
  induction n with
  | zero => intro t i; simp [part]
  | succ n ih =>
    intro t i
    constructor
    · exact Finset.sum_nonneg (fun j _ => mul_nonneg (hW t i j) (ih (t+1) j).1)
    · change (∑ j, W t i j * part W n (t+1) j) ≤ r^(n+1)
      calc
        _ ≤ ∑ j, W t i j * r^n := Finset.sum_le_sum (fun j _ =>
             mul_le_mul_of_nonneg_left (ih (t+1) j).2 (hW t i j))
        _ = (∑ j, W t i j) * r^n := Finset.sum_mul _ _ _ |>.symm
        _ ≤ r * r^n := mul_le_mul_of_nonneg_right (hrow t i) (pow_nonneg hr n)
        _ = r^(n+1) := by rw [pow_succ']

theorem partition_bound {S : Type*} [Fintype S]
    (W : ℕ → S → S → ℝ) (r : ℝ) (hr : 0 ≤ r)
    (hW : ∀ t i j, 0 ≤ W t i j) (hrow : ∀ t i, (∑ j, W t i j) ≤ r)
    (h : ℕ) :
    (∑ i, part W h 0 i) ≤ (Fintype.card S : ℝ)*r^h := by
  calc
    _ ≤ ∑ _i : S, r^h := Finset.sum_le_sum (fun i _ => (part_bounds W r hr hW hrow h 0 i).2)
    _ = _ := by simp

#print axioms part_bounds
#print axioms partition_bound

/-- Each word records both its observed rotation and a proposed next label.
Weights incorporate the uniform probability of the rotation. -/
noncomputable def wordWeight {S J : Type*} [Fintype J]
    (E : ℕ → J → S → S → ℝ) :
    (n : ℕ) → ℕ → S → (Fin n → J × S) → ℝ
  | 0, _, _, _ => 1
  | n+1, t, i, w =>
    (E t (w 0).1 i (w 0).2 / (Fintype.card J : ℝ)) *
      wordWeight E n (t+1) (w 0).2 (Fin.tail w)

noncomputable def averaged {S J : Type*} [Fintype J]
    (E : ℕ → J → S → S → ℝ) (t : ℕ) (i j : S) : ℝ :=
  ∑ a : J, E t a i j / (Fintype.card J : ℝ)

/-- The exact independent-uniform weighted path sum is the averaged
nonnegative transfer partition, not a comparison assumption. -/
theorem word_sum_eq_part {S J : Type*} [Fintype S] [Fintype J]
    (E : ℕ → J → S → S → ℝ) :
    ∀ n t i, (∑ w : Fin n → J × S, wordWeight E n t i w) = part (averaged E) n t i := by
  intro n
  induction n with
  | zero => intro t i; simp [wordWeight,part]
  | succ n ih =>
    intro t i
    rw [← Equiv.sum_comp (Fin.consEquiv (fun _ : Fin (n+1) => J × S))]
    rw [Fintype.sum_prod_type]
    simp only [Fin.consEquiv_apply,wordWeight,Fin.cons_zero,Fin.tail_cons]
    simp_rw [← Finset.mul_sum, ih]
    rw [Fintype.sum_prod_type_right]
    simp only [part,averaged,Finset.sum_mul]

#print axioms word_sum_eq_part

def pairWords {h : ℕ} {S J : Type*} :
    ((Fin h → J) × (Fin h → S)) ≃ (Fin h → J × S) where
  toFun x i := (x.1 i,x.2 i)
  invFun w := (fun i => (w i).1, fun i => (w i).2)
  left_inv x := by cases x; rfl
  right_inv w := by funext i; change ((w i).1,(w i).2) = w i; exact Prod.eta _

theorem wordWeight_nonneg {S J : Type*} [Fintype J]
    (E : ℕ → J → S → S → ℝ) (hE : ∀ t a i j, 0 ≤ E t a i j) :
    ∀ n t i w, 0 ≤ wordWeight E n t i w := by
  intro n
  induction n with
  | zero => intro t i w; norm_num [wordWeight]
  | succ n ih =>
    intro t i w
    exact mul_nonneg (div_nonneg (hE _ _ _ _) (Nat.cast_nonneg _)) (ih _ _ _)

/-- A successful observation word is counted once, regardless of how many
eligible hidden paths witness it. -/
theorem success_count_bound {S J : Type*} [Fintype S] [Fintype J]
    {h : ℕ} (E : ℕ → J → S → S → ℝ)
    (hE : ∀ t a i j, 0 ≤ E t a i j) (r b : ℝ) (hr : 0 ≤ r)
    (hrow : ∀ t i, (∑ j, averaged E t i j) ≤ r)
    (good : Finset (Fin h → J))
    (hw : ∀ w ∈ good, ∃ i : S, ∃ p : Fin h → S,
      b ≤ wordWeight E h 0 i (pairWords (w,p))) :
    (good.card : ℝ)*b ≤ (Fintype.card S : ℝ)*r^h := by
  classical
  have hnon (i : S) (w : Fin h → J) (p : Fin h → S) :
      0 ≤ wordWeight E h 0 i (pairWords (w,p)) := wordWeight_nonneg E hE _ _ _ _
  have hsum (w : Fin h → J) (hm : w ∈ good) :
      b ≤ ∑ i : S, ∑ p : Fin h → S, wordWeight E h 0 i (pairWords (w,p)) := by
    obtain ⟨i,p,hp⟩ := hw w hm
    exact hp.trans ((Finset.single_le_sum (f := fun p =>
      wordWeight E h 0 i (pairWords (w,p))) (fun p _ => hnon i w p) (Finset.mem_univ p)).trans
      (Finset.single_le_sum (fun j _ => Finset.sum_nonneg (fun p _ => hnon j w p)) (Finset.mem_univ i)))
  calc
    _ = ∑ _w ∈ good, b := by simp
    _ ≤ ∑ w ∈ good, ∑ i : S, ∑ p : Fin h → S,
        wordWeight E h 0 i (pairWords (w,p)) := Finset.sum_le_sum hsum
    _ ≤ ∑ w : Fin h → J, ∑ i : S, ∑ p : Fin h → S,
        wordWeight E h 0 i (pairWords (w,p)) := Finset.sum_le_sum_of_subset_of_nonneg
          (Finset.subset_univ _) (fun w _ _ => Finset.sum_nonneg
            (fun i _ => Finset.sum_nonneg (fun p _ => hnon i w p)))
    _ = ∑ i : S, part (averaged E) h 0 i := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro i _
      rw [← Fintype.sum_prod_type (fun x => wordWeight E h 0 i (pairWords x)),
        Equiv.sum_comp, word_sum_eq_part]
    _ ≤ _ := partition_bound _ r hr (fun t i j => Finset.sum_nonneg
      (fun a _ => div_nonneg (hE t a i j) (Nat.cast_nonneg _))) hrow h

#print axioms success_count_bound

noncomputable def rawWeight {S J : Type*}
    (E : ℕ → J → S → S → ℝ) :
    (n : ℕ) → ℕ → S → (Fin n → J × S) → ℝ
  | 0, _, _, _ => 1
  | n+1, t, i, w =>
    E t (w 0).1 i (w 0).2 * rawWeight E n (t+1) (w 0).2 (Fin.tail w)

theorem wordWeight_eq_raw {S J : Type*} [Fintype J]
    (E : ℕ → J → S → S → ℝ) :
    ∀ n t i w, wordWeight E n t i w = rawWeight E n t i w / (Fintype.card J : ℝ)^n := by
  intro n
  induction n with
  | zero => intro t i w; simp [wordWeight,rawWeight]
  | succ n ih =>
    intro t i w
    simp only [wordWeight,rawWeight,ih]
    rw [div_mul_div_comm,pow_succ']

/-- If every successful word has at least one path of raw weight at
least 2^{-h}, its uniform probability is at most m·2^{-h} under the
1/4 row contraction. -/
theorem uniform_success_bound {S J : Type*} [Fintype S] [Fintype J] [Nonempty J]
    {h : ℕ} (E : ℕ → J → S → S → ℝ)
    (hE : ∀ t a i j, 0 ≤ E t a i j)
    (hrow : ∀ t i, (∑ j, averaged E t i j) ≤ 1/4)
    (good : Finset (Fin h → J))
    (hw : ∀ w ∈ good, ∃ i : S, ∃ p : Fin h → S,
      (2 : ℝ)⁻¹ ^ h ≤ rawWeight E h 0 i (pairWords (w,p))) :
    (good.card : ℝ) / (Fintype.card J : ℝ)^h ≤
      (Fintype.card S : ℝ) * (2 : ℝ)⁻¹ ^ h := by
  have hJ : 0 < (Fintype.card J : ℝ) := by exact_mod_cast Fintype.card_pos
  have hB := success_count_bound E hE (1/4) ((2:ℝ)⁻¹^h / (Fintype.card J : ℝ)^h)
      (by norm_num) hrow good (fun w hw' => by
        obtain ⟨i,p,hp⟩ := hw w hw'
        refine ⟨i,p,?_⟩
        rw [wordWeight_eq_raw]
        exact div_le_div_of_nonneg_right hp (pow_nonneg hJ.le _))
  have hpos : 0 < (2:ℝ)⁻¹^h := pow_pos (by norm_num) _
  apply (mul_le_mul_iff_left₀ hpos).mp
  calc
    _ = (good.card : ℝ) * ((2:ℝ)⁻¹^h / (Fintype.card J : ℝ)^h) := by ring
    _ ≤ (Fintype.card S : ℝ) * (1/4:ℝ)^h := hB
    _ = _ := by rw [mul_assoc, ← mul_pow]; norm_num

#print axioms wordWeight_eq_raw
#print axioms uniform_success_bound
end ClockworkPathWeight
