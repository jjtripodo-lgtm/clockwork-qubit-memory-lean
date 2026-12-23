module

public import ClockworkLiteralSelector

@[expose] public section
namespace ClockworkLiteralSelector
open Real
open ClockworkUpper ClockworkTransport Matrix
open scoped BigOperators
/-- The genuine joint selected law: IID uniform macro tags, with the marked
terminal readout retaining its exact dependence on the final state. -/
theorem trueSelected_normalized_formula (q α : ℝ) (hq : 0 < q) (hq1 : q < 1)
    (B M : ℕ) (i : Fin 12) (v : V) (hv : mass v=1)
    (w : Fin M → Fin (B+1)) (k : Fin 12) :
    trueSelected q α B i (List.ofFn w) k v /
      (∑ a : Fin M → Fin (B+1), ∑ z, trueSelected q α B i (List.ofFn a) z v) =
      (1/((B+1 : ℕ):ℝ))^M * (readout k (macroState α (List.ofFn w) (prep i))/12) := by
  rw [trueSelector_mass q α B M i v hv,trueSelected_formula q α B i _ k v hv,List.length_ofFn,mul_pow,pow_mul,div_pow]
  have hQ : (q/2:ℝ) ≠ 0 := by positivity
  have hR : 1-q ≠ 0 := by linarith
  have hB : (((B+1 : ℕ):ℝ)) ≠ 0 := by positivity
  field_simp
  have hB' : (((1+B : ℕ):ℝ)) ≠ 0 := by positivity
  have hh : (((1+B : ℕ):ℝ))^M * ((((1+B : ℕ):ℝ))⁻¹)^M = 1 := by
    rw [← mul_pow, mul_inv_cancel₀ hB', one_pow]
  calc
    _ = readout k (macroState α (List.ofFn w) (prep i)) * 1 * 144 := by ring
    _ = readout k (macroState α (List.ofFn w) (prep i)) *
      ((((1+B : ℕ):ℝ))^M * ((((1+B : ℕ):ℝ))⁻¹)^M) * 144 := by rw [hh]
    _ = _ := by ring

theorem trueSelected_iid (q α : ℝ) (hq : 0 < q) (hq1 : q < 1)
    (B M : ℕ) (i : Fin 12) (v : V) (hv : mass v=1)
    (w : Fin M → Fin (B+1)) :
    (∑ k, trueSelected q α B i (List.ofFn w) k v /
      (∑ a : Fin M → Fin (B+1), ∑ z, trueSelected q α B i (List.ofFn a) z v)) =
      ∏ _ : Fin M, (1/((B+1 : ℕ):ℝ)) := by
  simp_rw [trueSelected_normalized_formula q α hq hq1 B M i v hv w]
  rw [← Finset.mul_sum]
  simp_rw [div_eq_mul_inv]
  rw [← Finset.sum_mul, readout_sum]
  have hm : macroState α (List.ofFn w) (prep i) 0 = 1 :=
    (macroState_mass α _ _).trans (prep_mass i)
  rw [hm]
  simp

theorem trueSelector_mass_pos (q α : ℝ) (hq : 0 < q) (hq1 : q < 1)
    (B M : ℕ) (i : Fin 12) (v : V) (hv : mass v=1) :
    0 < ∑ w : Fin M → Fin (B+1), ∑ k, trueSelected q α B i (List.ofFn w) k v := by
  rw [trueSelector_mass q α B M i v hv]
  positivity

theorem trueSelector_mass_lower (q α : ℝ) (hq : 0 < q) (hq1 : q < 1)
    (B M : ℕ) (i : Fin 12) (v : V) (hv : mass v=1) :
    ((1-q)^2/12)*(q/2)^(B*M) ≤
      ∑ w : Fin M → Fin (B+1), ∑ k, trueSelected q α B i (List.ofFn w) k v := by
  rw [trueSelector_mass q α B M i v hv,mul_pow,pow_mul]
  have hb : (1:ℝ) ≤ ((B+1 : ℕ):ℝ) := by exact_mod_cast Nat.succ_le_succ (Nat.zero_le B)
  have hp := one_le_pow₀ hb (n := M)
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  simpa only [one_mul] using mul_le_mul_of_nonneg_right hp (by positivity : 0 ≤ ((q/2)^B)^M)

#print axioms trueSelected_normalized_formula
#print axioms trueSelected_iid
#print axioms trueSelector_mass_pos
#print axioms trueSelector_mass_lower
end ClockworkLiteralSelector
/- Combined strict stdin replay --trust=0 -DwarningAsError=true -j1: exit 0, four new endpoints standard axioms only. -/
