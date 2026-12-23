module

public import ClockworkExactUpper
public import Mathlib.Data.List.OfFn

@[expose] public section
namespace ClockworkLiteralSelector
open Real
open ClockworkUpper ClockworkTransport Matrix
open scoped BigOperators
theorem readout_sum (v : V) : (∑ k, readout k v) = 12 * v 0 := by
  simp only [readout,LinearMap.sub_apply,LinearMap.smul_apply,smul_eq_mul,LinearMap.proj_apply]
  rw [Finset.sum_sub_distrib,Finset.sum_sub_distrib,← Finset.sum_mul,← Finset.sum_mul,
    prepare_cos_sum,prepare_sin_sum]
  simp

def macroWord (B : ℕ) (j : Fin (B+1)) : List Symbol :=
  List.replicate (B-j.val) (.inl false) ++ List.replicate j.val (.inl true)
theorem macroWord_length (B : ℕ) (j : Fin (B+1)) : (macroWord B j).length=B := by
  simp [macroWord]
  omega
theorem macroWord_injective (B : ℕ) : Function.Injective (macroWord B) := by
  intro a b h
  have hh := congrArg (List.count (.inl true : Symbol)) h
  simp [macroWord,List.count_replicate] at hh
  exact Fin.ext hh

noncomputable def rotorPow (α : ℝ) : ℕ → V →ₗ[ℝ] V
  | 0 => LinearMap.id
  | n+1 => (rotorPow α n).comp (rotor α)

theorem rotor_mass (α : ℝ) (v : V) : mass (rotor α v) = mass v := by
  simp [mass,rotor,v3]
theorem rotorPow_mass (α : ℝ) : ∀ n v, mass (rotorPow α n v)=mass v := by
  intro n
  induction n with
  | zero => intro v; rfl
  | succ n ih => intro v; simp [rotorPow,ih,rotor_mass]

theorem I_prefix (q α : ℝ) (n : ℕ) (u : List Symbol) (v : V) :
    suffixFunctional (channel q α) mass (List.replicate n (.inl false) ++u) v =
      (q/2)^n * suffixFunctional (channel q α) mass u v := by
  induction n generalizing v with
  | zero => simp
  | succ n ih =>
    simp only [List.replicate_succ,List.cons_append,suffixFunctional,LinearMap.comp_apply]
    rw [ih]
    change (q/2)^n * suffixFunctional (channel q α) mass u ((q/2) • v) = _
    rw [map_smul, smul_eq_mul,pow_succ]
    ring

theorem R_prefix (q α : ℝ) (n : ℕ) (u : List Symbol) (v : V) :
    suffixFunctional (channel q α) mass (List.replicate n (.inl true) ++u) v =
      (q/2)^n * suffixFunctional (channel q α) mass u (rotorPow α n v) := by
  induction n generalizing v with
  | zero => simp [rotorPow]
  | succ n ih =>
    simp only [List.replicate_succ,List.cons_append,suffixFunctional,LinearMap.comp_apply]
    rw [ih]
    change (q/2)^n * suffixFunctional (channel q α) mass u (rotorPow α n ((q/2) • rotor α v)) = _
    rw [map_smul,map_smul,smul_eq_mul,pow_succ,rotorPow]
    simp only [LinearMap.comp_apply]
    ring

theorem macro_prefix (q α : ℝ) (B : ℕ) (j : Fin (B+1)) (u : List Symbol) (v : V) :
    suffixFunctional (channel q α) mass (macroWord B j ++u) v =
      (q/2)^B * suffixFunctional (channel q α) mass u (rotorPow α j.val v) := by
  unfold macroWord
  rw [List.append_assoc,I_prefix,R_prefix,← mul_assoc,← pow_add]
  have hj : j.val ≤ B := by omega
  rw [Nat.sub_add_cancel hj]

noncomputable def macroState (α : ℝ) {B : ℕ} : List (Fin (B+1)) → V → V
  | [], v => v
  | j::w,v => macroState α w (rotorPow α j.val v)

theorem macroState_mass (α : ℝ) {B : ℕ} :
    ∀ (w : List (Fin (B+1))) (v : V), mass (macroState α w v)=mass v := by
  intro w
  induction w with
  | nil => intro v; rfl
  | cons j w ih => intro v; simp [macroState,ih,rotorPow_mass]

theorem macros_prefix (q α : ℝ) (B : ℕ) (w : List (Fin (B+1))) (u : List Symbol) (v : V) :
    suffixFunctional (channel q α) mass ((w.map (macroWord B)).flatten ++u) v =
      (q/2)^(B*w.length) * suffixFunctional (channel q α) mass u (macroState α w v) := by
  induction w generalizing v with
  | nil => simp [macroState]
  | cons j w ih =>
    simp only [List.map_cons,List.flatten_cons,List.append_assoc,List.length_cons,macroState]
    rw [macro_prefix,ih,← mul_assoc,← pow_add,Nat.mul_succ]
    rw [Nat.add_comm B (B*w.length)]

theorem prep_mass (i : Fin 12) : mass (prep i)=1 := by simp [mass,prep,v3]

/-- Sum out the opening readout mark at a fixed preparation. -/
theorem opening_sum (q α : ℝ) (i : Fin 12) (v : V) :
    (∑ k : Fin 12, channel q α (.inr (k,i)) v) =
      ((1-q)/12 * v 0) • prep i := by
  change (∑ k : Fin 12, ((1-q)/144) • (readout k v • prep i)) = _
  simp_rw [smul_smul,← Finset.sum_smul,← Finset.mul_sum,readout_sum]
  congr 1
  ring

/-- Sum out the closing preparation, retaining the dependent readout. -/
theorem terminal_sum (q α : ℝ) (k : Fin 12) (v : V) :
    (∑ i : Fin 12, suffixFunctional (channel q α) mass [.inr (k,i)] v) =
      (1-q)/12 * readout k v := by
  simp only [suffixFunctional,LinearMap.comp_apply]
  change (∑ i : Fin 12, mass (((1-q)/144) • (readout k v • prep i))) = _
  simp only [map_smul,smul_eq_mul,prep_mass,mul_one,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
  ring

noncomputable def trueSelected (q α : ℝ) (B : ℕ) (i : Fin 12) (w : List (Fin (B+1)))
    (k : Fin 12) (v : V) : ℝ :=
  ∑ k₀ : Fin 12, ∑ i₁ : Fin 12,
    suffixFunctional (channel q α) mass
      (.inr (k₀,i) :: (w.map (macroWord B)).flatten ++ [.inr (k,i₁)]) v

theorem trueSelected_formula (q α : ℝ) (B : ℕ) (i : Fin 12) (w : List (Fin (B+1)))
    (k : Fin 12) (v : V) (hv : mass v=1) :
    trueSelected q α B i w k v =
      ((1-q)^2/144)*(q/2)^(B*w.length) * readout k (macroState α w (prep i)) := by
  unfold trueSelected
  rw [Finset.sum_comm]
  simp only [List.cons_append,suffixFunctional,LinearMap.comp_apply]
  simp_rw [← map_sum,opening_sum]
  have hv0 : v 0 = 1 := hv
  simp only [hv0,mul_one,map_smul,smul_eq_mul]
  rw [← Finset.mul_sum]
  simp_rw [macros_prefix]
  rw [← Finset.mul_sum,terminal_sum]
  ring

theorem trueSelected_word_mass (q α : ℝ) (B : ℕ) (i : Fin 12) (w : List (Fin (B+1)))
    (v : V) (hv : mass v=1) :
    (∑ k, trueSelected q α B i w k v) =
      ((1-q)^2/12)*(q/2)^(B*w.length) := by
  simp_rw [trueSelected_formula q α B i w _ v hv,← Finset.mul_sum,readout_sum]
  have hm : macroState α w (prep i) 0 = 1 := (macroState_mass α w (prep i)).trans (prep_mass i)
  rw [hm]
  ring

theorem trueSelector_mass (q α : ℝ) (B M : ℕ) (i : Fin 12) (v : V) (hv : mass v=1) :
    (∑ w : Fin M → Fin (B+1), ∑ k, trueSelected q α B i (List.ofFn w) k v) =
      ((1-q)^2/12)*(((B+1 : ℕ):ℝ)*(q/2)^B)^M := by
  simp_rw [trueSelected_word_mass q α B i _ v hv, List.length_ofFn]
  simp only [Finset.sum_const,Fintype.card_fun,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_pow]
  push_cast
  rw [mul_pow,pow_mul]
  ring

#print axioms macroWord_injective
#print axioms macroWord_length
#print axioms trueSelected_formula
#print axioms trueSelected_word_mass
#print axioms trueSelector_mass
end ClockworkLiteralSelector
/- Strict stdin replay against ClockworkExactUpper, --trust=0 -DwarningAsError=true -j1: exit 0, five endpoints standard axioms only. -/
