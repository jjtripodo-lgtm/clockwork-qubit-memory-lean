module


public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Ring

@[expose] public section
namespace ClockworkRate
open Real

theorem affinity_block_budget (g ε:ℝ) (b:ℕ) (_hg0:0≤g) (hg1:g≤1)
    (_hε0:0≤ε) (hε1:ε<1)
    (hAff:1-ε≤(Real.sqrt (1-g/640000))^b) :
    (b:ℝ)*g≤1280000*(-Real.log (1-ε)) := by
  have hA:0≤1-g/640000 := by linarith
  have hB:0≤1-g/1280000 := by linarith
  have hS:Real.sqrt (1-g/640000)≤1-g/1280000 := by
    apply (Real.sqrt_le_iff).mpr
    constructor
    · exact hB
    · nlinarith [sq_nonneg (g/1280000)]
  have hExp:1-g/1280000≤Real.exp (-g/1280000) := by
    linarith only [Real.add_one_le_exp (-g/1280000)]
  have hPow:=pow_le_pow_left₀ (Real.sqrt_nonneg _) (hS.trans hExp) b
  rw [←Real.exp_nat_mul] at hPow
  have hLog:=Real.log_le_log (show 0<1-ε by linarith) (hAff.trans hPow)
  rw [Real.log_exp] at hLog
  nlinarith only [hLog]

theorem fixed_error_log_from_affinity (c r g ε A:ℝ) (N L m:ℕ)
    (hc:0<c) (hr:0<r) (hr1:r≤1) (hg1:g≤1) (hg:c*r^L≤g)
    (hε0:0≤ε) (hε1:ε<1)
    (hL:0<L) (_hm:0<m) (_hA:0≤A) (hLen:(L:ℝ)≤A*(m:ℝ)^3)
    (hAff:1-ε≤(Real.sqrt (1-g/640000))^(N/L)) :
    Real.log ((N:ℝ)+2)≤A*((1280000*(-Real.log (1-ε))+3)/c-Real.log r)*(m:ℝ)^3 := by
  let b:=N/L
  let D:=1280000*(-Real.log (1-ε))
  have hD:0≤D := by
    have hlog := Real.log_nonpos (show 0≤1-ε by linarith) (show 1-ε≤1 by linarith)
    dsimp [D]
    linarith
  have hgpos:0<g := (mul_pos hc (pow_pos hr _)).trans_le hg
  have hBg:(b:ℝ)*g≤D := affinity_block_budget g ε b hgpos.le hg1 hε0 hε1 hAff
  have hNat : N≤L*(b+1) := by
    have hmod:=Nat.mod_lt N hL
    have hdiv:=Nat.mod_add_div N L
    dsimp [b]
    rw [Nat.mul_add,Nat.mul_one]
    omega
  have hNR:(N:ℝ)≤(L:ℝ)*((b:ℝ)+1) := by exact_mod_cast hNat
  have hLR:(1:ℝ)≤(L:ℝ) := by exact_mod_cast hL
  have hLpos:0<(L:ℝ) := by linarith
  have hN0:0≤(N:ℝ) := by positivity
  have hfirst:((N:ℝ)+2)*g≤(L:ℝ)*(D+3) := by
    have H1:=mul_le_mul_of_nonneg_right hNR hgpos.le
    have H2:=mul_le_mul_of_nonneg_left (add_le_add hBg hg1) hLpos.le
    nlinarith only [H1,H2,hg1,hLR]
  have hcR:0<r^L := pow_pos hr _
  have hsec: (N:ℝ)+2 ≤ ((L:ℝ)*(D+3)/c)/(r^L) := by
    have H:=mul_le_mul_of_nonneg_left hg (show 0≤(N:ℝ)+2 by positivity)
    apply (le_div_iff₀ hcR).mpr
    apply (le_div_iff₀ hc).mpr
    nlinarith only [H,hfirst]
  have hnum:0<(L:ℝ)*(D+3)/c := by positivity
  have hlog:=Real.log_le_log (show 0<(N:ℝ)+2 by positivity) hsec
  rw [Real.log_div hnum.ne' hcR.ne',Real.log_pow] at hlog
  have hlognum:=Real.log_le_sub_one_of_pos hnum
  have hcoef:0≤(D+3)/c-Real.log r := by
    have hp:0≤(D+3)/c := by positivity
    linarith only [hp,Real.log_nonpos hr.le hr1]
  have hLast:=mul_le_mul_of_nonneg_right hLen hcoef
  change Real.log ((N:ℝ)+2)≤A*((D+3)/c-Real.log r)*(m:ℝ)^3
  calc
    _ ≤ Real.log ((L:ℝ)*(D+3)/c) - (L:ℝ)*Real.log r := hlog
    _ ≤ (L:ℝ)*(D+3)/c - (L:ℝ)*Real.log r := by linarith only [hlognum]
    _ = (L:ℝ)*((D+3)/c-Real.log r) := by ring
    _ ≤ A*(m:ℝ)^3*((D+3)/c-Real.log r) := hLast
    _ = _ := by ring
#print axioms affinity_block_budget
#print axioms fixed_error_log_from_affinity

theorem choose_obstruction_block (C:ℝ) (hC:0≤C) (m:ℕ) (hm:0<m) :
    ∃ M:ℕ, C*(m:ℝ)^2<(M:ℝ) ∧ 0<24*m*M+2 ∧ 
      ((24*m*M+2:ℕ):ℝ)≤(24*C+26)*(m:ℝ)^3 := by
  let M:=⌊C*(m:ℝ)^2⌋₊+1
  have hmR:(1:ℝ)≤(m:ℝ) := by exact_mod_cast hm
  have hmSq:(1:ℝ)≤(m:ℝ)^2 := one_le_pow₀ hmR
  have hmCu:(1:ℝ)≤(m:ℝ)^3 := one_le_pow₀ hmR
  have hmPow:(m:ℝ)≤(m:ℝ)^3 := by
    simpa [pow_succ,mul_comm] using mul_le_mul_of_nonneg_left hmSq (show (0:ℝ)≤m by positivity)
  refine ⟨M,?_,by omega,?_⟩
  · dsimp [M]
    push_cast
    exact Nat.lt_floor_add_one _
  · have hfloor := Nat.floor_le (show 0≤C*(m:ℝ)^2 by positivity)
    have hM : (M:ℝ)≤C*(m:ℝ)^2+1 := by
      dsimp [M]
      push_cast
      linarith only [hfloor]
    have hB:=mul_le_mul_of_nonneg_left hM (show (0:ℝ)≤24*(m:ℝ) by positivity)
    push_cast
    nlinarith only [hB,hmPow,hmCu]
#print axioms choose_obstruction_block


theorem fixed_error_cubic_log_lower (C c r ε:ℝ) (N m:ℕ)
    (hC:0≤C) (hm:0<m) (hc:0<c) (hr:0<r) (hr1:r≤1)
    (hε0:0≤ε) (hε1:ε<1)
    (hBlock:∀ M:ℕ,C*(m:ℝ)^2<(M:ℝ)→
       ∃ g:ℝ, g≤1 ∧ c*r^(24*m*M)≤g ∧
          1-ε≤(Real.sqrt (1-g/640000))^(N/(24*m*M+2))) :
    Real.log ((N:ℝ)+2)≤
      (24*C+26)*((1280000*(-Real.log (1-ε))+3)/c-Real.log r)*(m:ℝ)^3 := by
  obtain ⟨M,hM,hL,hLen⟩:=choose_obstruction_block C hC m hm
  obtain ⟨g,hg1,hg,hAff⟩:=hBlock M hM
  have hgL:c*r^(24*m*M+2)≤g := by
    rw [pow_add]
    calc
      _ ≤ c*r^(24*m*M) := by
        rw [←mul_assoc]
        exact mul_le_of_le_one_right (by positivity) (pow_le_one₀ hr.le hr1)
      _ ≤ _ := hg
  exact fixed_error_log_from_affinity c r g ε (24*C+26) N (24*m*M+2) m 
    hc hr hr1 hg1 hgL hε0 hε1 hL hm (by positivity) hLen hAff
#print axioms fixed_error_cubic_log_lower

end ClockworkRate

