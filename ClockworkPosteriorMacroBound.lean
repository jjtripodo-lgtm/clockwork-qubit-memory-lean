module


public import ClockworkArcRow
public import ClockworkPosteriorSmallDrop
public import ClockworkPosteriorTV
public import ClockworkPosteriorMarked

@[expose] public section

namespace ClockworkPosterior
open scoped BigOperators

theorem selected_uniform_macro_obstruction (α γ : ℝ) (m M h:ℕ) (hm:0<m)
    (hγ:0<γ) (hBA:∀ n:ℕ,0<n→∀ k:ℤ,γ/(n:ℝ)≤|(n:ℝ)*α-(k:ℝ)|)
    (μ:Fin m→ℝ) (K:ℕ→Fin m→Fin (24*m+1)→Fin m→ℝ)
    (x0:Plane)
    (hμ:∀ s,0≤μ s) (hμ1:∑ s,μ s=1)
    (hK:∀ n s j t,0≤K n s j t) (hK1:∀ n s,∑ j,∑ t,K n s j t=1)
    (hr:sq x0≤4/25)
    (hFinal:1/625≤energyAt μ K (macroRotation α) x0 M)
    (hTV:uniformTV μ K 0 M≤1/800)
    (hM:1000000*h≤M) (hLarge:m+10≤h) (hLong:(48*(m:ℝ)/γ)^2≤(h:ℝ)) : False := by
  let R : Fin (24*m+1)→Plane→ₗ[ℝ]Plane := macroRotation α
  have hR : ∀ j v,sq (R j v)=sq v := macroRotation_sq α
  let a := Real.sqrt (1/5000:ℝ)
  have ha : 0<a := Real.sqrt_pos.2 (by norm_num)
  have ha2 : a^2=1/5000 := Real.sq_sqrt (by norm_num)
  let rho := a*γ/(48*(m:ℝ))
  have hmR:0<(m:ℝ) := by exact_mod_cast hm
  have hρ:0<rho := div_pos (mul_pos ha hγ) (by positivity)
  obtain ⟨i,hi,he,hd⟩:=actual_small_drop μ K R x0 h M hμ hμ1 hK hK1 hR hr hM hFinal
  have ht:uniformTV μ K i h≤1/800 := (uniformTV_interval μ K hK1 i h M hi).trans hTV
  have hrow:=actual_reverse_rows α γ a m hm hγ ha hBA μ K x0 i h
  change ∀ t cur, (∑ prev,ClockworkPathWeight.averaged (reverseEdgeWeight μ K R x0 i h (a^2) (rho^2)) t cur prev)≤1/4 at hrow
  rw [ha2] at hrow
  have hLen:(1/5000:ℝ)≤rho^2*(h:ℝ) := by
    have hh:=mul_le_mul_of_nonneg_left hLong (by positivity : 0≤rho^2)
    have hEq : rho^2*(48*(m:ℝ)/γ)^2=1/5000 := by
      dsimp [rho]
      field_simp
      nlinarith only [ha2]
    rwa [hEq] at hh
  exact conditional_interval_obstruction μ K R x0 i h (rho^2) (by positivity) hμ hμ1 hK hK1 hR hr he hd ht hrow hLen (by simpa using hLarge)
end ClockworkPosterior
#print axioms ClockworkPosterior.selected_uniform_macro_obstruction

namespace ClockworkPosterior
open scoped BigOperators

theorem selected_marked_macro_bound (α γ : ℝ) (m N:ℕ) (hm:0<m)
    (hγ:0<γ) (hBA:∀ n:ℕ,0<n→∀ k:ℤ,γ/(n:ℝ)≤|(n:ℝ)*α-(k:ℝ)|)
    (μ:Fin m→ℝ) (K:ℕ→Fin m→Fin (24*m+1)→Fin m→ℝ)
    {A:Type*} [Fintype A] [Nonempty A]
    (T:Fin m→A→ℝ) (x0:Plane) (y:A→Plane)
    (hμ:∀ s,0≤μ s) (hμ1:∑ s,μ s=1)
    (hK:∀ t s j u,0≤K t s j u) (hK1:∀ t s,∑ j,∑ u,K t s j u=1)
    (hT:∀ s a,0≤T s a) (hT1:∀ s,∑ a,T s a=1)
    (hr:sq x0=4/25)
    (hy:∀ a,sq (y a)=1)
    (hY:∀ x:Plane,∑ a,dot x (y a)=0)
    (hY2:∀ x:Plane,∑ a,(dot x (y a))^2=(Fintype.card A:ℝ)*sq x/2)
    (hTV:(1/2:ℝ)*(∑ w:Fin N→Fin (24*m+1),∑ a,
       |idealMarked x0 (macroRotation α) y N w a-markedObs μ K T N w a|)≤1/800) :
    (N:ℝ)≤1000000*(12+(48/γ)^2)*(m:ℝ)^2 := by
  let R : Fin (24*m+1)→Plane→ₗ[ℝ]Plane := macroRotation α
  let P := idealMarked x0 R y N
  have hR : ∀ j v,sq (R j v)=sq v := macroRotation_sq α
  have hIdeal : (2/25:ℝ)≤∑ w:Fin N→Fin (24*m+1),∑ a,P w a*dot (reverseWordValue x0 R (List.ofFn w)) (y a) := by
    rw [show P=idealMarked x0 R y N from rfl,idealMarked_expectation x0 R y N hR hY hY2,hr]
    norm_num
  have hE:=marked_energy_from_TV μ K R T x0 y N P hμ hμ1 hK hK1 hT hT1 hR hr.le hy hIdeal hTV
  have hU:=marked_TV_implies_uniformTV μ K T x0 R y N hμ hK hT1 hY hTV
  by_contra hh
  push Not at hh
  let h := m+10+⌈(48*(m:ℝ)/γ)^2⌉₊
  have hLarge:m+10≤h := by dsimp [h]; omega
  have hLong:(48*(m:ℝ)/γ)^2≤(h:ℝ) := by
    have hC:=Nat.le_ceil ((48*(m:ℝ)/γ)^2)
    dsimp [h]
    push_cast
    linarith
  have hmR:(1:ℝ)≤(m:ℝ):=by exact_mod_cast hm
  have hmSq:(m:ℝ)+11≤12*(m:ℝ)^2 := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hmR) (show 0≤(m:ℝ) by positivity)]
  have hB:(h:ℝ)≤(12+(48/γ)^2)*(m:ℝ)^2 := by
    have hC:=Nat.ceil_lt_add_one (show 0≤(48*(m:ℝ)/γ)^2 by positivity)
    dsimp [h]
    push_cast
    have hEq:(48*(m:ℝ)/γ)^2=(48/γ)^2*(m:ℝ)^2 := by ring
    rw [hEq] at hC ⊢
    nlinarith only [hC,hmSq]
  have hM:1000000*h≤N := by
    have hBR := mul_le_mul_of_nonneg_left hB (show (0:ℝ)≤1000000 by norm_num)
    rw [←mul_assoc] at hBR
    exact_mod_cast hBR.trans hh.le
  exact selected_uniform_macro_obstruction α γ m N h hm hγ hBA μ K x0 hμ hμ1 hK hK1 hr.le hE hU hM hLarge hLong
#print axioms selected_marked_macro_bound

end ClockworkPosterior
