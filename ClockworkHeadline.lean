module

public import ClockworkHeadlinePhysical
public import ClockworkFixedActualLower
public import ClockworkStatement

@[expose] public section

namespace ClockworkHeadline
open ClockworkUpper ClockworkTransport ClockworkCohorts
open scoped BigOperators

theorem approx_width_lower (ε:ℝ) (hε:0<ε) (hε1:ε<1) :
    ∃ C:ℝ,0<C ∧ ∀ m N:ℕ,ApproxWidth ε m N→Real.log ((N:ℝ)+2)≤C*(m:ℝ)^3 := by
  let C := (24*(1000000*(12+(48/(1/3:ℝ))^2))+26) *
    ((1280000*ε/(1-ε)+3)/((1-q)^2/12)-Real.log (q/2))
  have hq0 : 0<q := by unfold q; norm_num
  have hq1 : q<1 := by unfold q; norm_num
  have hC : 0<C := by
    have hA : 0<(24*(1000000*(12+(48/(1/3:ℝ))^2))+26) := by norm_num
    have hB : 0<(1280000*ε/(1-ε)+3)/((1-q)^2/12) := by positivity
    have hL : Real.log (q/2)≤0 := Real.log_nonpos (by positivity) (by linarith)
    exact mul_pos hA (by linarith)
  refine ⟨C,hC,?_⟩
  intro m N H
  obtain ⟨K,μ,h,hTV⟩:=H
  have hm:0<m := by
    by_contra hm
    have : m=0 := by omega
    subst m
    simpa using h.2.2.2
  apply ClockworkPrefix.fixed_error_actual_lower q α (1/3) ε hq0 hq1 (by norm_num) bad_approx hε.le hε1 N m hm μ K h.2.2.1 h.2.2.2 (fun t _=>h.1 t) (fun t _=>h.2.1 t)
  change (∑ w : Fin N→Symbol, |P N w-mixtureLaw K μ N w|)/2≤ε
  linarith


theorem fixed_rate : FixedRate :=
  fun ε hε hε1=> ⟨approx_width_upper ε hε hε1,approx_width_lower ε hε hε1⟩

/-- All internal cuts have nonnegative rank three, yet the same stationary
record has sharp growing exact and fixed-total-variation clocked widths. -/
theorem sharp_clocked_memory : CutRankThree ∧ ExactRate ∧ FixedRate := by
  exact ⟨cut_rank_three,exact_rate,fixed_rate⟩

#print axioms approx_width_lower
#print axioms fixed_rate
#print axioms sharp_clocked_memory
end ClockworkHeadline
