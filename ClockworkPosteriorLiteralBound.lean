module


public import ClockworkPosteriorMacroBound
public import ClockworkPosteriorTightFrame

@[expose] public section
namespace ClockworkPosterior
open scoped BigOperators
/-- Actual selected macro lower bound with the literal twelve directions
and the original reset preparation x0=(2/5,0). No terminal-energy or
geometric hypothesis on the competing generator is present. -/
theorem literal_selected_macro_bound (α γ : ℝ) (m N:ℕ) (hm:0<m)
    (hγ:0<γ) (hBA:∀ n:ℕ,0<n→∀ k:ℤ,γ/(n:ℝ)≤|(n:ℝ)*α-(k:ℝ)|)
    (μ:Fin m→ℝ) (K:ℕ→Fin m→Fin (24*m+1)→Fin m→ℝ)
    (T:Fin m→Fin 12→ℝ)
    (hμ:∀ s,0≤μ s) (hμ1:∑ s,μ s=1)
    (hK:∀ t s j u,0≤K t s j u) (hK1:∀ t s,∑ j,∑ u,K t s j u=1)
    (hT:∀ s a,0≤T s a) (hT1:∀ s,∑ a,T s a=1)
    (hTV:(1/2:ℝ)*(∑ w:Fin N→Fin (24*m+1),∑ a,
       |idealMarked literalX0 (macroRotation α) literalReadoutY N w a-markedObs μ K T N w a|)≤1/800) :
    (N:ℝ)≤1000000*(12+(48/γ)^2)*(m:ℝ)^2 :=
  selected_marked_macro_bound α γ m N hm hγ hBA μ K T literalX0 literalReadoutY 
    hμ hμ1 hK hK1 hT hT1 literalX0_sq literalReadoutY_sq literalReadoutY_zero literalReadoutY_tight hTV
end ClockworkPosterior
#print axioms ClockworkPosterior.literal_selected_macro_bound



namespace ClockworkPosterior
/-- Converts the quadratic selected macro obstruction into the cubic raw horizon bound. -/
theorem exact_horizon_cubic (C:ℝ) (N m:ℕ) (hm:0<m)
    (hMacro: ((N-2)/(24*m):ℕ) ≤ C*(m:ℝ)^2) : 
    (N:ℝ)≤(24*C+26)*(m:ℝ)^3 := by
  have hmR : (1:ℝ)≤(m:ℝ) := by exact_mod_cast hm
  have hmSq : (1:ℝ)≤(m:ℝ)^2 := one_le_pow₀ hmR
  have hmCu : (1:ℝ)≤(m:ℝ)^3 := one_le_pow₀ hmR
  let M := (N-2)/(24*m)
  have hNat : N≤24*m*(M+1)+2 := by
    have hmod := Nat.mod_lt (N-2) (show 0<24*m by positivity)
    have hdiv := Nat.mod_add_div (N-2) (24*m)
    dsimp [M]
    rw [Nat.mul_add,Nat.mul_one]
    omega
  have hN : (N:ℝ)≤24*(m:ℝ)*((M:ℝ)+1)+2 := by exact_mod_cast hNat
  have hMR : (M:ℝ)≤C*(m:ℝ)^2 := hMacro
  have hM := mul_le_mul_of_nonneg_left hMR (show (0:ℝ)≤24*(m:ℝ) by positivity)
  have hMcu : (m:ℝ)≤(m:ℝ)^3 := by
    simpa [pow_succ,mul_comm] using mul_le_mul_of_nonneg_left hmSq (show (0:ℝ)≤m by positivity)
  nlinarith only [hN,hM,hMcu,hmCu]
#print axioms exact_horizon_cubic
end ClockworkPosterior

