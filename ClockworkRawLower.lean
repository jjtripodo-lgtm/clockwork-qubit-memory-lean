module


public import ClockworkPosteriorLiteralBound
public import ClockworkMarkedWeightJoin
public import ClockworkMacroPhysicalJoin
public import ClockworkLiteralRival

@[expose] public section
namespace ClockworkPosterior
open scoped BigOperators
open ClockworkUpper
theorem literal_raw_selector_gap (q α γ:ℝ) (hq:0<q) (hq1:q<1) (hγ:0<γ)
    (hBA:∀ n:ℕ,0<n→∀ k:ℤ,γ/(n:ℝ)≤|(n:ℝ)*α-(k:ℝ)|)
    (m N t:ℕ) (hm:0<m) (hLong:1000000*(12+(48/γ)^2)*(m:ℝ)^2<(N:ℝ))
    (v:V) (hv:mass v=1)
    (μ:Fin m→ℝ) (K:ℕ→Fin m→Symbol→Fin m→ℝ)
    (hμ:∀ s,0≤μ s) (hK:∀ n s a u,0≤K n s a u) :
    let B:=24*m
    let P:=fun (w:Fin N→Fin (B+1)) (a:Fin 12)=>ClockworkLiteralSelector.trueSelected q α B 0 (List.ofFn w) a v
    let Q:=fun (w:Fin N→Fin (B+1)) (a:Fin 12)=>ClockworkDoob.rawSelectorWeight K μ
      (fun k:Fin 12=>.inr (k,0)) (fun k p:Fin 12=>.inr (k,p)) (ClockworkLiteralSelector.macroWord B) t (List.ofFn w) a
    let p:=∑ w,∑ a,P w a
    let z:=∑ w,∑ a,Q w a
    0<z → (1/800:ℝ)<(1/2:ℝ)*(∑ w,∑ a,|P w a/p-Q w a/z|) := by
  intro B P Q p z hz
  let F:=fun k:Fin 12=>(Sum.inr (k,0):Symbol)
  let G:=fun k p:Fin 12=>(Sum.inr (k,p):Symbol)
  let f:=ClockworkLiteralSelector.macroWord B
  let s0:Fin m:=⟨0,hm⟩
  let K' := ClockworkDoob.macroKernel K f B (t+1)
  let H := ClockworkDoob.terminal K G (t+1+B*N)
  let p0 := ClockworkDoob.opening K μ F t
  let g := ClockworkDoob.selectedMass K' H p0 N
  have hgz:z=g := by
    exact ClockworkDoob.raw_selector_total K μ F G f B t N (ClockworkLiteralSelector.macroWord_length B)
  have hSelect:= (ClockworkDoob.raw_selector_cases K μ F G f B t N (ClockworkLiteralSelector.macroWord_length B) hK hμ 0 s0 0).2
  change 0<g→_ at hSelect
  rw [hgz] at hz
  obtain ⟨hμ'0,hμ'1,hK',hT',hLaw⟩:=hSelect hz
  let μ' := ClockworkDoob.initialSelected K' H p0 N
  let A' := ClockworkDoob.clockKernel K' H 0 s0 N
  let T' := ClockworkDoob.normEnd H 0
  have hEqQ (w:Fin N→Fin (B+1)) (a:Fin 12) : markedObs μ' A' T' N w a=Q (reverseWordEquiv (Fin (B+1)) N w) a/z := by
    rw [markedObs_eq_weight μ' A' T' N w a]
    rw [hgz]
    exact hLaw _ _ (by simp)
  have hEqP (w:Fin N→Fin (B+1)) (a:Fin 12) : idealMarked literalX0 (macroRotation α) literalReadoutY N w a=P (reverseWordEquiv (Fin (B+1)) N w) a/p :=
    (trueSelected_normalized_reverse q α hq hq1 B N v hv w a).symm
  by_contra hClose
  push Not at hClose
  have hTV:(1/2:ℝ)*(∑ w:Fin N→Fin (24*m+1),∑ a,
       |idealMarked literalX0 (macroRotation α) literalReadoutY N w a-markedObs μ' A' T' N w a|)≤1/800 := by
    simp_rw [hEqQ,hEqP]
    rw [Equiv.sum_comp (reverseWordEquiv (Fin (B+1)) N) (fun w=>∑ a,|P w a/p-Q w a/z|)]
    exact hClose
  have hBound:=literal_selected_macro_bound α γ m N hm hγ hBA μ' A' T'
    hμ'0 hμ'1 (fun n s j u=>(hK' n s).1 j u) (fun n s=>(hK' n s).2)
    (fun s a=>(hT' s).1 a) (fun s=>(hT' s).2) hTV
  exact (not_lt_of_ge hBound) hLong
#print axioms literal_raw_selector_gap

/-- Full original raw exact replay lower bound. Every stochastic,
time-dependent competitor is allowed, with arbitrary initial law. -/
theorem exact_raw_cubic_lower (q α γ:ℝ) (hq:0<q) (hq1:q<1) (hγ:0<γ)
    (hBA:∀ n:ℕ,0<n→∀ k:ℤ,γ/(n:ℝ)≤|(n:ℝ)*α-(k:ℝ)|)
    (m N:ℕ) (hm:0<m)
    (μ:Fin m→ℝ) (K:ℕ→Fin m→Symbol→Fin m→ℝ)
    (hμ:∀ s,0≤μ s) (hK:∀ n s a u,0≤K n s a u)
    (hReplay:∀ w:List Symbol,w.length≤N →
       (∑ s,μ s*ClockworkTransport.clockedLaw K w 0 s)=
       ClockworkTransport.suffixFunctional (channel q α) mass w (v3 1 0 0)) :
    (N:ℝ)≤(24*(1000000*(12+(48/γ)^2))+26)*(m:ℝ)^3 := by
  let B:=24*m
  let M:=(N-2)/B
  let C:=1000000*(12+(48/γ)^2)
  have hC:0≤C := by dsimp [C];positivity
  have hv : mass (v3 1 0 0)=1 := rfl
  have hBound:(M:ℝ)≤C*(m:ℝ)^2 := by
    by_contra hbad
    push Not at hbad
    have hM0:0<(M:ℝ) := (mul_nonneg hC (by positivity : 0≤(m:ℝ)^2)).trans_lt hbad
    have hN:2≤N := by
      by_contra hN
      have hh:N-2=0 := by omega
      simp [M,hh] at hM0
    have hWin:B*M+2≤N := by
      have hDiv:=Nat.div_mul_le_self (N-2) B
      rw [Nat.mul_comm] at hDiv
      change B*M≤N-2 at hDiv
      omega
    let P (w:Fin M→Fin (B+1)) (a:Fin 12) := ClockworkLiteralSelector.trueSelected q α B 0 (List.ofFn w) a (v3 1 0 0)
    let Q (w:Fin M→Fin (B+1)) (a:Fin 12) := ClockworkDoob.rawSelectorWeight K μ
      (fun k:Fin 12=>.inr (k,0)) (fun k p:Fin 12=>.inr (k,p)) (ClockworkLiteralSelector.macroWord B) 0 (List.ofFn w) a
    have hEq (w:Fin M→Fin (B+1)) (a:Fin 12) : Q w a=P w a := by
      unfold Q P
      rw [ClockworkLiteralSelector.actual_raw_selector_eq]
      unfold ClockworkLiteralSelector.trueSelected
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro k _
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro p _
      have hLen : ((Sum.inr (k,0) :: ((List.ofFn w).map (ClockworkLiteralSelector.macroWord B)).flatten) ++ [Sum.inr (a,p)]).length≤N := by
        simp only [List.length_append,List.length_cons,List.length_nil,
          ClockworkDoob.flattened_macro_length (ClockworkLiteralSelector.macroWord B) B (ClockworkLiteralSelector.macroWord_length B),List.length_ofFn]
        omega
      exact hReplay _ hLen
    have hg:0<∑ w,∑ a,Q w a := by
      simp_rw [hEq]
      exact ClockworkLiteralSelector.trueSelector_mass_pos q α hq hq1 B M 0 (v3 1 0 0) hv
    have hGap:=literal_raw_selector_gap q α γ hq hq1 hγ hBA m M 0 hm hbad (v3 1 0 0) hv μ K hμ hK hg
    change (1/800:ℝ)<(1/2:ℝ)*(∑ w:Fin M→Fin (B+1),∑ a,|P w a/(∑ u,∑ k,P u k)-Q w a/(∑ u,∑ k,Q u k)|) at hGap
    simp_rw [hEq,sub_self,abs_zero,Finset.sum_const_zero,mul_zero] at hGap
    norm_num at hGap
  exact exact_horizon_cubic C N m hm hBound
#print axioms exact_raw_cubic_lower

end ClockworkPosterior

