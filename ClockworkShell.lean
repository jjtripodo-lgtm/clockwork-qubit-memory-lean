module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Ring.GeomSum
public import Mathlib.Tactic.Linarith

@[expose] public section

namespace ClockworkShell
open scoped BigOperators

noncomputable def invweight (ρ d : ℝ) := 1/(1+d^2/ρ^2)
noncomputable def ind (p : Prop) [Decidable p] : ℝ := if p then 1 else 0

theorem invweight_nonneg (ρ d : ℝ) : 0 ≤ invweight ρ d := by unfold invweight; positivity

theorem invweight_le_one (ρ d : ℝ) : invweight ρ d ≤ 1 := by
  unfold invweight
  apply (div_le_iff₀ (by positivity)).mpr
  nlinarith [div_nonneg (sq_nonneg d) (sq_nonneg ρ)]

theorem shell_weight_le {ρ d : ℝ} (hρ : 0 < ρ) (k : ℕ)
    (hd : (2:ℝ)^k*ρ < d) :
    invweight ρ d ≤ (1/4:ℝ)^k := by
  have h1 : 0 ≤ (2:ℝ)^k*ρ := by positivity
  have hsq := pow_le_pow_left₀ h1 hd.le 2
  have hr2 : 0 < ρ^2 := by positivity
  have hD : (4:ℝ)^k ≤ d^2/ρ^2 := by
    apply (le_div_iff₀ hr2).mpr
    calc
      _ = ((2:ℝ)^k*ρ)^2 := by rw [mul_pow,← pow_mul, mul_comm k 2, pow_mul]; norm_num
      _ ≤ _ := hsq
  have hpos : 0 < (4:ℝ)^k := by positivity
  have H : 1/(1+d^2/ρ^2) ≤ 1/(4:ℝ)^k := by
    apply one_div_le_one_div_of_le hpos
    linarith
  simpa [invweight,one_div,inv_pow] using H

theorem geometric_partial (r : ℝ) (hr0 : 0 ≤ r) (hr1 : r < 1) (K : ℕ) :
    (∑ k ∈ Finset.range K, r^k) ≤ 1/(1-r) := by
  have H := geom_sum_mul_neg r K
  apply (le_div_iff₀ (by linarith : 0 < 1-r)).mpr
  nlinarith [pow_nonneg hr0 K]

/-- Finite shell domination, with no asymptotic tail or exchange of limits. -/
theorem finite_shell_domination (ρ d : ℝ) (hρ : 0 < ρ) (K : ℕ) (hK : d ≤ (2:ℝ)^K*ρ) :
    invweight ρ d ≤ ind (d≤ρ) + ∑ k ∈ Finset.range K,
      (1/4:ℝ)^k * ind (d≤(2:ℝ)^(k+1)*ρ) := by
  classical
  have hnon (k : ℕ) : 0 ≤ (1/4:ℝ)^k * ind (d≤(2:ℝ)^(k+1)*ρ) := by
    unfold ind; split <;> positivity
  by_cases h0 : d≤ρ
  · rw [show ind (d≤ρ) = 1 by simp [ind,h0]]
    exact (invweight_le_one ρ d).trans (le_add_of_nonneg_right (Finset.sum_nonneg (fun k _ => hnon k)))
  have hEx : ∃ n : ℕ, d ≤ (2:ℝ)^n*ρ := ⟨K,hK⟩
  let n := Nat.find hEx
  have hn : d ≤ (2:ℝ)^n*ρ := Nat.find_spec hEx
  have hnK : n ≤ K := Nat.find_min' hEx hK
  have hn0 : n ≠ 0 := by intro h; rw [h,pow_zero,one_mul] at hn; exact h0 hn
  let k := n-1
  have hk : k < n := by dsimp [k]; omega
  have hkn : k+1=n := by dsimp [k]; omega
  have hkd : (2:ℝ)^k * ρ < d := lt_of_not_ge (Nat.find_min hEx hk)
  have hs : d ≤ (2:ℝ)^(k+1)*ρ := by rw [hkn]; exact hn
  have hm : k ∈ Finset.range K := Finset.mem_range.mpr (lt_of_lt_of_le hk hnK)
  rw [show ind (d≤ρ) = 0 by simp [ind,h0],zero_add]
  calc
    _ ≤ (1/4:ℝ)^k := shell_weight_le hρ k hkd
    _ = (1/4:ℝ)^k * ind (d≤(2:ℝ)^(k+1)*ρ) := by simp [ind,hs]
    _ ≤ _ := Finset.single_le_sum (fun j _ => hnon j) hm

#print axioms finite_shell_domination
#print axioms geometric_partial

noncomputable def avg {J : Type*} [Fintype J] (f : J → ℝ) : ℝ :=
  (∑ j, f j)/(Fintype.card J:ℝ)

theorem avg_shell_bound {J : Type*} [Fintype J] [Nonempty J] (D : J → ℝ)
    (ρ a γ B : ℝ) (hρ : 0 < ρ) (ha : 0 < a) (hγ : 0 < γ) (hB : 0 < B)
    (hCDF : ∀ u : ℝ, 0 ≤ u → avg (fun j => ind (D j≤u)) ≤ 1/B+u/(a*γ)) :
    avg (fun j => invweight ρ (D j)) ≤ 3/B+5*ρ/(a*γ) := by
  classical
  have hJ : 0 < (Fintype.card J:ℝ) := by exact_mod_cast Fintype.card_pos
  obtain ⟨K,hK⟩ := exists_nat_ge (∑ j, |D j|/ρ)
  have hp : (K:ℝ) ≤ (2:ℝ)^K := by exact_mod_cast (Nat.le_of_lt (@Nat.lt_two_pow_self K))
  have hD (j : J) : D j ≤ (2:ℝ)^K*ρ := by
    have h := Finset.single_le_sum (s := Finset.univ) (f := fun j => |D j|/ρ)
      (fun j _ => div_nonneg (abs_nonneg _) hρ.le) (Finset.mem_univ j)
    have habs := (div_le_iff₀ hρ).mp (h.trans (hK.trans hp))
    exact (le_abs_self (D j)).trans habs
  have hpoint (j : J) := finite_shell_domination ρ (D j) hρ K (hD j)
  have hsum :
      avg (fun j => invweight ρ (D j)) ≤
      avg (fun j => ind (D j≤ρ)) + ∑ k ∈ Finset.range K,
        (1/4:ℝ)^k * avg (fun j => ind (D j≤(2:ℝ)^(k+1)*ρ)) := by
    unfold avg
    have H := Finset.sum_le_sum (fun j (_:j∈Finset.univ) => hpoint j)
    have Hd := div_le_div_of_nonneg_right H hJ.le
    rw [Finset.sum_add_distrib, Finset.sum_comm (s:=Finset.univ) (t:=Finset.range K)] at Hd
    simp_rw [← Finset.mul_sum] at Hd
    simp_rw [div_eq_mul_inv,add_mul,Finset.sum_mul,mul_assoc] at Hd ⊢
    simp_rw [Finset.sum_mul] at Hd
    exact Hd
  have hbound := add_le_add (hCDF ρ hρ.le)
    (Finset.sum_le_sum (fun k (_:k∈Finset.range K) =>
      mul_le_mul_of_nonneg_left (hCDF ((2:ℝ)^(k+1)*ρ) (by positivity))
      (pow_nonneg (by norm_num : 0≤(1/4:ℝ)) k)))
  have hrewrite :
      (∑ k ∈ Finset.range K, (1/4:ℝ)^k * (1/B+(2:ℝ)^(k+1)*ρ/(a*γ))) =
      (1/B)*(∑ k ∈ Finset.range K, (1/4:ℝ)^k) +
      (2*ρ/(a*γ))*(∑ k ∈ Finset.range K, (1/2:ℝ)^k) := by
    rw [Finset.mul_sum,Finset.mul_sum,← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro k _
    have hp' : (1/4:ℝ)^k*2^k=(1/2:ℝ)^k := by rw [← mul_pow]; norm_num
    rw [pow_succ, ← hp']
    ring
  rw [hrewrite] at hbound
  have hg1 := geometric_partial (1/4) (by norm_num) (by norm_num) K
  have hg2 := geometric_partial (1/2) (by norm_num) (by norm_num) K
  have hg := add_le_add (mul_le_mul_of_nonneg_left hg1 (by positivity : 0≤1/B))
    (mul_le_mul_of_nonneg_left hg2 (by positivity : 0≤2*ρ/(a*γ)))
  calc
    _ ≤ _ := hsum.trans hbound
    _ ≤ 1/B+ρ/(a*γ) + ((1/B)*(1/(1-1/4))+(2*ρ/(a*γ))*(1/(1-1/2))) :=
      add_le_add (le_refl _) hg
    _ ≤ _ := by
      norm_num
      have h : 0 ≤ B⁻¹ := by positivity
      ring_nf
      linarith only [h]

#print axioms avg_shell_bound
end ClockworkShell
