module

public import Mathlib.Analysis.Matrix.PosDef

@[expose] public section

namespace ClockworkGolden

/-- Descending Fibonacci norm makes the golden-ratio polynomial nonzero
on all strictly positive denominators. No appeal to irrationality theory. -/
theorem norm_ne_zero (n k : ℕ) (hn : 0 < n) :
    (k : ℤ)^2 + (n : ℤ) * (k : ℤ) - (n : ℤ)^2 ≠ 0 := by
  induction n using Nat.strong_induction_on generalizing k with
  | ind n ih =>
    intro h
    have hnI : (0 : ℤ) < n := by exact_mod_cast hn
    have hkI : (0 : ℤ) ≤ k := by positivity
    have hk : 0 < k := by
      by_contra! hz
      have hz' : k = 0 := Nat.eq_zero_of_le_zero hz
      subst k
      norm_num at h
      nlinarith
    have hkn : k < n := by
      by_contra! hle
      have hleI : (n : ℤ) ≤ k := by exact_mod_cast hle
      nlinarith [mul_nonneg (sub_nonneg.mpr hleI) (add_nonneg hnI.le hkI),
        mul_pos hnI (show (0:ℤ) < k by exact_mod_cast hk)]
    have hnext : ((n - k : ℕ) : ℤ)^2 + (k : ℤ) * ((n - k : ℕ) : ℤ) - (k : ℤ)^2 = 0 := by
      rw [Int.ofNat_sub hkn.le]
      nlinarith
    exact ih k hkn (n-k) hk hnext

/-- Arithmetic form of the bounded-type condition for the explicit source.
The bound uses all integer numerators, not just convergents. -/
theorem golden_badly_approximable (n : ℕ) (hn : 0 < n) (k : ℤ) :
    (1 : ℝ) / (3 * n) ≤ |(n : ℝ) * ((Real.sqrt 5 - 1)/2) - k| := by
  let a : ℝ := (Real.sqrt 5 - 1)/2
  let b : ℝ := (-Real.sqrt 5 - 1)/2
  have hs : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have hsp := Real.sqrt_nonneg 5
  have ha : (1:ℝ)/2 < a := by dsimp [a]; nlinarith
  have ha' : a < (2:ℝ)/3 := by dsimp [a]; nlinarith
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (0 : ℝ) < 3*n := by positivity
  have hthird : (1:ℝ)/(3*n) ≤ 1/3 := by
    apply (div_le_iff₀ hn0).2
    linarith
  change (1 : ℝ) / (3 * n) ≤ |(n : ℝ) * a - k|
  by_cases hk0 : k ≤ 0
  · have hk0' : (k : ℝ) ≤ 0 := by exact_mod_cast hk0
    have h : (1:ℝ)/3 ≤ (n : ℝ)*a-k := by nlinarith
    exact hthird.trans (h.trans (le_abs_self _))
  by_cases hkn : (n : ℤ) ≤ k
  · have hkn' : (n : ℝ) ≤ k := by exact_mod_cast hkn
    have h : (1:ℝ)/3 ≤ -((n : ℝ)*a-k) := by nlinarith
    exact hthird.trans (h.trans (neg_le_abs _))
  by_cases hfar : (1:ℝ)/2 < |(n : ℝ)*a-k|
  · exact hthird.trans (by linarith)
  have hkpos : 0 < k := lt_of_not_ge hk0
  have hk_eq : (k.toNat : ℤ) = k := Int.toNat_of_nonneg hkpos.le
  have hnormI := norm_ne_zero n k.toNat hn
  rw [hk_eq] at hnormI
  have hnorm_abs : (1:ℤ) ≤ |k^2 + (n:ℤ)*k - (n:ℤ)^2| := by
    have hp := abs_pos.mpr hnormI
    omega
  have hnorm_absR : (1:ℝ) ≤ |(k:ℝ)^2 + (n:ℝ)*k - (n:ℝ)^2| := by exact_mod_cast hnorm_abs
  have hab : a+b = -1 := by dsimp [a,b]; ring
  have habm : a*b = -1 := by dsimp [a,b]; nlinarith
  have hprod : ((n:ℝ)*a-k)*((n:ℝ)*b-k) = (k:ℝ)^2+(n:ℝ)*k-(n:ℝ)^2 := by
    calc
      _ = (n:ℝ)^2*(a*b)-(n:ℝ)*k*(a+b)+(k:ℝ)^2 := by ring
      _ = _ := by rw [hab,habm]; ring
  have hdiff : b-a = -Real.sqrt 5 := by dsimp [a,b]; ring
  have hsq : Real.sqrt 5 ≤ 5/2 := by nlinarith
  have hb : |(n:ℝ)*b-k| ≤ 3*n := calc
    |(n:ℝ)*b-k| = |((n:ℝ)*a-k) + (n:ℝ)*(b-a)| := by congr 1; ring
    _ ≤ |(n:ℝ)*a-k| + |(n:ℝ)*(b-a)| := abs_add_le _ _
    _ ≤ 3*n := by
      rw [abs_mul,abs_of_nonneg (by positivity : (0:ℝ) ≤ n),hdiff,abs_neg,abs_of_nonneg hsp]
      have hf : |(n:ℝ)*a-k| ≤ 1/2 := le_of_not_gt hfar
      nlinarith
  have hx : (1:ℝ) ≤ |(n:ℝ)*a-k| * |(n:ℝ)*b-k| := by rw [← abs_mul,hprod]; exact hnorm_absR
  apply (div_le_iff₀ hn0).2
  exact hx.trans (mul_le_mul_of_nonneg_left hb (abs_nonneg _))

#print axioms golden_badly_approximable
end ClockworkGolden
