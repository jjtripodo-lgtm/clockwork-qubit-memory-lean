module

public import ClockworkFixedLowerRate

@[expose] public section
namespace ClockworkRate
theorem fixed_error_log_from_finite_tv (c r g ε A:ℝ) (N L m:ℕ)
    (hc:0<c) (hr:0<r) (hr1:r≤1) (hg1:g≤1) (hg:c*r^L≤g)
    (hε0:0≤ε) (hε1:ε<1)
    (hL:0<L) (_hm:0<m) (_hA:0≤A) (hLen:(L:ℝ)≤A*(m:ℝ)^3)
    (hTV:1-1/(1+((N/L:ℕ):ℝ)*g/1280000)≤ε) :
    Real.log ((N:ℝ)+2)≤A*((1280000*ε/(1-ε)+3)/c-Real.log r)*(m:ℝ)^3 := by
  let b:=N/L
  let D:=1280000*ε/(1-ε)
  have hD:0≤D := by
    dsimp [D]
    exact div_nonneg (mul_nonneg (by norm_num) hε0) (by linarith)
  have hgpos:0<g := (mul_pos hc (pow_pos hr _)).trans_le hg
  have hBg:(b:ℝ)*g≤D := by
    have hd:0<1-ε := by linarith
    have hden:0<1+(b:ℝ)*g/1280000 := by positivity
    have hs : 1-ε≤1/(1+(b:ℝ)*g/1280000) := by
      change 1-1/(1+(b:ℝ)*g/1280000)≤ε at hTV
      linarith
    have hh: (1-ε)*(1+(b:ℝ)*g/1280000)≤1 := (le_div_iff₀ hden).mp hs
    dsimp [D]
    apply (le_div_iff₀ hd).mpr
    nlinarith only [hh]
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


theorem fixed_error_cubic_log_lower_finite_tv (C c r ε:ℝ) (N m:ℕ)
    (hC:0≤C) (hm:0<m) (hc:0<c) (hr:0<r) (hr1:r≤1)
    (hε0:0≤ε) (hε1:ε<1)
    (hBlock:∀ M:ℕ,C*(m:ℝ)^2<(M:ℝ)→
       ∃ g:ℝ, g≤1 ∧ c*r^(24*m*M)≤g ∧
          1-1/(1+((N/(24*m*M+2):ℕ):ℝ)*g/1280000)≤ε) :
    Real.log ((N:ℝ)+2)≤
      (24*C+26)*((1280000*ε/(1-ε)+3)/c-Real.log r)*(m:ℝ)^3 := by
  obtain ⟨M,hM,hL,hLen⟩:=choose_obstruction_block C hC m hm
  obtain ⟨g,hg1,hg,hAff⟩:=hBlock M hM
  have hgL:c*r^(24*m*M+2)≤g := by
    rw [pow_add]
    calc
      _ ≤ c*r^(24*m*M) := by
        rw [←mul_assoc]
        exact mul_le_of_le_one_right (by positivity) (pow_le_one₀ hr.le hr1)
      _ ≤ _ := hg
  exact fixed_error_log_from_finite_tv c r g ε (24*C+26) N (24*m*M+2) m 
    hc hr hr1 hg1 hgL hε0 hε1 hL hm (by positivity) hLen hAff
#print axioms fixed_error_cubic_log_lower_finite_tv

#print axioms fixed_error_log_from_finite_tv
end ClockworkRate
