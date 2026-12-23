module

public import ClockworkFullRecord
public import ClockworkFiniteKernel
public import ClockworkFiniteTVRate
public import ClockworkLiteralSelectorNormalized

@[expose] public section
namespace ClockworkPrefix
open ClockworkUpper ClockworkTransport ClockworkLiteralSelector
open scoped BigOperators
theorem selector_mass_bounds (q α γ : ℝ) (hq : 0<q) (hq1 : q<1) (hγ : 0<γ)
    (hBA : ∀ v : ℕ,0<v → ∀ k : ℤ,γ/(v:ℝ)≤|(v:ℝ)*α-(k:ℝ)|)
    (B M : ℕ) :
    let g := ((1-q)^2/12)*(((B+1:ℕ):ℝ)*(q/2)^B)^M
    g≤1 ∧ ((1-q)^2/12)*(q/2)^(B*M)≤g := by
  dsimp only
  let g := ((1-q)^2/12)*(((B+1:ℕ):ℝ)*(q/2)^B)^M
  have hv : mass (v3 1 0 0)=1 := by simp [mass,v3]
  have htotal := record_mass_sum q α (B*M+2) (v3 1 0 0)
  have hpg : ∑ y,ClockworkGroupedAffinity.grouped (actualSelectorMap B M 0)
    (fun a=>suffixFunctional (channel q α) mass (List.ofFn a) (v3 1 0 0)) (.inl y)=g := by
    rw [Fintype.sum_prod_type]
    simp_rw [actualSelector_true]
    exact trueSelector_mass q α B M 0 _ hv
  have hsum := ClockworkGroupedAffinity.grouped_sum (actualSelectorMap B M 0)
    (fun a=>suffixFunctional (channel q α) mass (List.ofFn a) (v3 1 0 0))
  rw [htotal,Fintype.sum_sum_type,hpg] at hsum
  simp only [Fintype.sum_unique] at hsum
  have hnone : 0≤ClockworkGroupedAffinity.grouped (actualSelectorMap B M 0)
    (fun a=>suffixFunctional (channel q α) mass (List.ofFn a) (v3 1 0 0)) (.inr ()) :=
    Finset.sum_nonneg (fun a _=>true_word_nonnegative q α γ hq.le hq1.le hγ hBA _)
  have hl := trueSelector_mass_lower q α hq hq1 B M 0 (v3 1 0 0) hv
  rw [trueSelector_mass q α B M 0 _ hv] at hl
  refine ⟨?_,hl⟩
  change g≤1
  rw [hv] at hsum
  linarith

/-- Actual finite-horizon free-clock lower bound; no laws are assumed beyond
the original stochastic generator, exact physical source and TV error. -/
theorem fixed_error_actual_lower (q α γ ε : ℝ) (hq : 0<q) (hq1 : q<1) (hγ : 0<γ)
    (hBA : ∀ v : ℕ,0<v → ∀ k : ℤ,γ/(v:ℝ)≤|(v:ℝ)*α-(k:ℝ)|)
    (hε : 0≤ε) (hε1 : ε<1) (N m : ℕ) (hm : 0<m)
    (μ : Fin m → ℝ) (K : ℕ → Fin m → Symbol → Fin m → ℝ)
    (hμ : ∀ s,0≤μ s) (hμ1 : ∑ s,μ s=1)
    (hK : ∀ t<N,∀ s a u,0≤K t s a u) (hK1 : ∀ t<N,∀ s,∑ a,∑ u,K t s a u=1)
    (hTV : (∑ w : Fin N → Symbol, |truePrefix q α (List.ofFn w)-rivalPrefix K μ (List.ofFn w)|)/2≤ε) :
    Real.log ((N:ℝ)+2) ≤
      (24*(1000000*(12+(48/γ)^2))+26) *
      ((1280000*ε/(1-ε)+3)/((1-q)^2/12)-Real.log (q/2))*(m:ℝ)^3 := by
  let K' := extendKernel N K
  have hK' := extendKernel_nonneg N K hK
  have hK1' := extendKernel_sum N K hK1
  have hObs (w : Fin N → Symbol) : rivalPrefix K' μ (List.ofFn w)=rivalPrefix K μ (List.ofFn w) := by
    unfold rivalPrefix
    apply Finset.sum_congr rfl; intro s _
    rw [extendKernel_word N K _ 0 s (by simp)]
  have hTV' : (∑ w : Fin N → Symbol, |truePrefix q α (List.ofFn w)-rivalPrefix K' μ (List.ofFn w)|)/2≤ε := by
    simpa only [hObs] using hTV
  apply ClockworkRate.fixed_error_cubic_log_lower_finite_tv (1000000*(12+(48/γ)^2))
    ((1-q)^2/12) (q/2) ε N m (by positivity) hm (by positivity) (by positivity) (by linarith) hε hε1
  intro M hLong
  let g := ((1-q)^2/12)*(((24*m+1:ℕ):ℝ)*(q/2)^(24*m))^M
  have hb := selector_mass_bounds q α γ hq hq1 hγ hBA (24*m) M
  refine ⟨g,hb.1,hb.2,?_⟩
  have h := actual_full_record_tv q α γ hq hq1 hγ hBA m M N hm hLong μ K' hμ hμ1 hK' hK1'
  have hN := h.trans hTV'
  convert hN using 1; ring

#print axioms fixed_error_actual_lower
end ClockworkPrefix
/- Strict combined stdin replay from ClockworkActualRepeat, ClockworkTail, ClockworkFiniteTVRate, ClockworkLiteralSelectorNormalized oleans: exit0, all five printed axiom receipts standard-only. No assumed raw-block gap or conditional selector obstruction. -/

