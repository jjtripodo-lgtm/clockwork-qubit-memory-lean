module

public import ClockworkBlockFlatten
public import ClockworkRawLower
public import ClockworkLiteralRawGap
public import ClockworkSelectorProjection

@[expose] public section
namespace ClockworkPrefix
open ClockworkUpper ClockworkTransport ClockworkLiteralSelector
open scoped BigOperators
theorem repeat_actual_blocks (q α γ : ℝ) (hq : 0<q) (hq1 : q<1) (hγ : 0<γ)
    (hBA : ∀ v : ℕ,0<v → ∀ k : ℤ,γ/(v:ℝ)≤|(v:ℝ)*α-(k:ℝ)|)
    (m M : ℕ) (hm : 0<m)
    (hLong : 1000000*(12+(48/γ)^2)*(m:ℝ)^2<(M:ℝ))
    (μ : Fin m → ℝ) (K : ℕ → Fin m → Symbol → Fin m → ℝ)
    (hμ : ∀ s,0≤μ s) (hμ1 : ∑ s,μ s=1) (hK : ∀ n s a u,0≤K n s a u)
    (hK1 : ∀ t s,∑ a,∑ u,K t s a u=1) :
    let B := 24*m
    let L := B*M+2
    let g := ((1-q)^2/12)*(((B+1:ℕ):ℝ)*(q/2)^B)^M
    ∀ n : ℕ, 1-1/(1+(n:ℝ)*g*(1/800:ℝ)^2/2) ≤
      (∑ w : Fin n → Fin L → Symbol,
        |truePrefix q α (blockFlatten w)-rivalPrefix K μ (blockFlatten w)|)/2 := by
  let B := 24*m
  let L := B*M+2
  let g := ((1-q)^2/12)*(((B+1:ℕ):ℝ)*(q/2)^B)^M
  let A := Fin L → Symbol
  let p : (n : ℕ) → (Fin n → A) → ℝ := fun n w => truePrefix q α (blockFlatten w)
  let r : (n : ℕ) → (Fin n → A) → ℝ := fun n w => rivalPrefix K μ (blockFlatten w)
  let P : (n : ℕ) → (Fin n → A) → A → ℝ := fun n w a =>
    if p n w=0 then 0 else truePrefix q α (blockFlatten w++List.ofFn a)/p n w
  let Q : (n : ℕ) → (Fin n → A) → A → ℝ := fun n w a =>
    if r n w=0 then 0 else rivalPrefix K μ (blockFlatten w++List.ofFn a)/r n w
  have hp (w : List Symbol) : 0≤truePrefix q α w := true_word_nonnegative q α γ hq.le hq1.le hγ hBA w
  have hr (w : List Symbol) : 0≤rivalPrefix K μ w := by
    unfold rivalPrefix
    exact Finset.sum_nonneg (fun s _=>mul_nonneg (hμ s)
      (generator_word_nonnegative w.length K (fun t _=>hK t) w 0 s (by simp)))
  have hpstep : ∀ n w a,p (n+1) (Fin.snoc w a)=p n w*P n w a := by
    intro n w a
    unfold p P
    rw [blockFlatten_snoc]
    split
    next h =>
      have he := true_prefix_consistency q α (blockFlatten w) L
      have hz : truePrefix q α (blockFlatten w)=0 := h
      have hb := Finset.single_le_sum (fun u (_:u∈Finset.univ)=>hp (blockFlatten w++List.ofFn u)) (Finset.mem_univ a)
      rw [he,hz] at hb
      simp only [mul_zero]
      exact le_antisymm hb (hp _)
    next h => field_simp; rfl
  have hqstep : ∀ n w a,r (n+1) (Fin.snoc w a)=r n w*Q n w a := by
    intro n w a
    unfold r Q
    rw [blockFlatten_snoc]
    split
    next h =>
      have he := rival_prefix_consistency K μ hK1 (blockFlatten w) L
      have hz : rivalPrefix K μ (blockFlatten w)=0 := h
      have hb := Finset.single_le_sum (fun u (_:u∈Finset.univ)=>hr (blockFlatten w++List.ofFn u)) (Finset.mem_univ a)
      rw [he,hz] at hb
      simp only [mul_zero]
      exact le_antisymm hb (hr _)
    next h => field_simp; rfl
  have hg : 0<g := by dsimp [g]; positivity
  have hg1 : g≤1 := by
    have htotal := record_mass_sum q α L (v3 1 0 0)
    have hpg : ∑ y,ClockworkGroupedAffinity.grouped (actualSelectorMap B M 0)
      (fun a=>suffixFunctional (channel q α) mass (List.ofFn a) (v3 1 0 0)) (.inl y)=g := by
      rw [Fintype.sum_prod_type]
      simp_rw [actualSelector_true]
      exact trueSelector_mass q α B M 0 _ (by simp [mass,v3])
    have hsum := ClockworkGroupedAffinity.grouped_sum (actualSelectorMap B M 0)
      (fun a=>suffixFunctional (channel q α) mass (List.ofFn a) (v3 1 0 0))
    rw [htotal,Fintype.sum_sum_type,hpg] at hsum
    simp only [Fintype.sum_unique] at hsum
    have hnone : 0≤ClockworkGroupedAffinity.grouped (actualSelectorMap B M 0)
      (fun a=>suffixFunctional (channel q α) mass (List.ofFn a) (v3 1 0 0)) (.inr ()) :=
      Finset.sum_nonneg (fun a _=>hp _)
    have hm0 : mass (v3 1 0 0)=1 := by simp [mass,v3]
    linarith
  let x := g*(1/800:ℝ)^2/2
  have hx0 : 0≤x := by dsimp [x]; positivity
  have hx1 : x≤1 := by dsimp [x]; linarith
  have hc : ∀ n w,p n w*r n w≠0 → ∑ a,Real.sqrt (P n w a*Q n w a)≤1-x := by
    intro n w hn
    let wp := blockFlatten w
    have hp0 : 0<truePrefix q α wp := lt_of_le_of_ne (hp wp) (Ne.symm ((mul_ne_zero_iff.mp hn).1))
    have hr0 : 0<rivalPrefix K μ wp := lt_of_le_of_ne (hr wp) (Ne.symm ((mul_ne_zero_iff.mp hn).2))
    let v := truePost q α wp
    let ν := rivalPost K μ wp
    have hv : mass v=1 := truePost_mass q α wp hp0
    have hν : ∀ s,0≤ν s := rivalPost_nonneg K μ wp hK hμ hr0
    have hPv : ∀ a,P n w a=suffixFunctional (channel q α) mass (List.ofFn a) v := by
      intro a
      unfold P p
      rw [ite_eq_right hp0.ne',truePrefix_factor q α wp (List.ofFn a) hp0]
      change truePrefix q α wp * suffixFunctional (channel q α) mass (List.ofFn a) v / truePrefix q α wp = _
      field_simp
    have hQν : ∀ a,Q n w a=∑ s,ν s*clockedLaw K (List.ofFn a) wp.length s := by
      intro a
      unfold Q r
      rw [ite_eq_right hr0.ne',rivalPrefix_factor K μ wp (List.ofFn a) hr0]
      change rivalPrefix K μ wp * (∑ s,ν s*clockedLaw K (List.ofFn a) wp.length s) / rivalPrefix K μ wp = _
      field_simp
    have hpn : ∀ a,0≤P n w a := by intro a; unfold P p; rw [ite_eq_right hp0.ne']; exact div_nonneg (hp _) hp0.le
    have hqn : ∀ a,0≤Q n w a := by intro a; unfold Q r; rw [ite_eq_right hr0.ne']; exact div_nonneg (hr _) hr0.le
    have hp1 : ∑ a,P n w a=1 := by simp_rw [hPv]; exact (record_mass_sum q α L v).trans hv
    have hq1' : ∑ a,Q n w a=1 := by
      simp_rw [hQν]
      rw [Finset.sum_comm]
      calc
        _ = ∑ s,ν s := by
          apply Finset.sum_congr rfl; intro s _
          rw [←Finset.mul_sum,rival_word_sum K hK1 L wp.length s,mul_one]
        _ = 1 := rivalPost_sum K μ wp hr0
    apply actual_raw_block_gap B M 0 q α (1/800) hq hq1 (by norm_num) (by norm_num) v hv K ν wp.length
      (P n w) (Q n w) hPv hQν hpn hqn hp1 hq1'
    dsimp only
    intro hz
    have hgap := ClockworkPosterior.literal_raw_selector_gap q α γ hq hq1 hγ hBA m M wp.length hm hLong v hv ν K hν hK hz
    linarith
  have hp0 : ∀ w,p 0 w=1 := by intro w; simp [p,blockFlatten,truePrefix,suffixFunctional,mass,v3]
  have hr0 : ∀ w,r 0 w=1 := by intro w; simpa [r,blockFlatten,rivalPrefix,clockedLaw] using hμ1
  change ∀ n : ℕ,1-1/(1+(n:ℝ)*g*(1/800:ℝ)^2/2) ≤ (∑ w,|p n w-r n w|)/2
  intro n
  have hA := ClockworkAffinity.iterate_affinity p r P Q (1-x) (by linarith) (fun n w=>hp _) (fun n w=>hr _)
    hp0 hr0 hpstep hqstep hc n
  have hpow := ClockworkGroupedAffinity.pow_one_sub_le_inv x hx0 hx1 n
  have ht := (ClockworkAffinity.tv_affinity (p n) (r n) (fun w=>hp _) (fun w=>hr _)
    (true_block_sum q α L n) (rival_block_sum K μ hK1 hμ1 L n)).1
  have he : (n:ℝ)*x=(n:ℝ)*g*(1/800:ℝ)^2/2 := by dsimp [x]; ring
  rw [he] at hpow
  change 1-1/(1+(n:ℝ)*g*(1/800:ℝ)^2/2) ≤ (∑ w,|p n w-r n w|)/2
  linarith

#print axioms repeat_actual_blocks
end ClockworkPrefix
/- Strict combined stdin replay exit0, true/rival literal lower gap actually discharged by ClockworkPosterior.literal_raw_selector_gap; all printed axioms standard-only. -/

