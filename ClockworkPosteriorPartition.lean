module

public import ClockworkPosteriorObservable
public import ClockworkPathWeight

@[expose] public section

namespace ClockworkPosterior
open scoped BigOperators

section WeightBridge
variable {S J:Type*} [Fintype S] [Fintype J]

noncomputable def reverseEdgeWeight (μ:S→ℝ) (K:ℕ→S→J→S→ℝ) (R:J→Plane→ₗ[ℝ]Plane)
    (x0:Plane) (i h:ℕ) (a2 rho2:ℝ) (t:ℕ) (j:J) (cur prev:S) : ℝ := by
  classical
  let z := pCenter μ K R x0 (i+h-t) cur
  let z' := pCenter μ K R x0 (i+h-(t+1)) prev
  exact if a2≤sq z ∧ a2≤sq z' then (1+sq (R j z'-z)/rho2)⁻¹ else 0

theorem reverseEdgeWeight_nonneg (μ:S→ℝ) (K:ℕ→S→J→S→ℝ) (R:J→Plane→ₗ[ℝ]Plane)
    (x0:Plane) (i h:ℕ) (a2 rho2:ℝ) (hρ:0<rho2) :
    ∀ t j cur prev,0≤reverseEdgeWeight μ K R x0 i h a2 rho2 t j cur prev := by
  intro t j cur prev
  unfold reverseEdgeWeight
  dsimp only
  split_ifs
  · exact inv_nonneg.mpr (add_nonneg zero_le_one (div_nonneg (sq_nonneg _) hρ.le))
  · norm_num

noncomputable def reverseDriftArray (μ:S→ℝ) (K:ℕ→S→J→S→ℝ) (R:J→Plane→ₗ[ℝ]Plane)
    (x0:Plane) (i:ℕ) :
    (n:ℕ)→S→(Fin n→S×J)→Fin n→ℝ
  | 0,_,_=>fun k=>Fin.elim0 k
  | n+1,t,w=>Fin.cons
      (sq (R (w 0).2 (pCenter μ K R x0 (i+n) (w 0).1)-pCenter μ K R x0 (i+n+1) t))
      (reverseDriftArray μ K R x0 i n (w 0).1 (Fin.tail w))

theorem reverseDriftArray_nonneg (μ:S→ℝ) (K:ℕ→S→J→S→ℝ) (R:J→Plane→ₗ[ℝ]Plane)
    (x0:Plane) (i:ℕ) : ∀ n t w k,0≤reverseDriftArray μ K R x0 i n t w k := by
  intro n
  induction n with
  | zero=>intro t w k; exact Fin.elim0 k
  | succ n ih=>
    intro t w k
    refine Fin.cases ?_ (fun k=>?_) k
    · exact sq_nonneg _
    · exact ih _ _ _

theorem reverseDriftArray_sum (μ:S→ℝ) (K:ℕ→S→J→S→ℝ) (R:J→Plane→ₗ[ℝ]Plane)
    (x0:Plane) (i:ℕ) :
    ∀ n t w,∑ k,reverseDriftArray μ K R x0 i n t w k=reverseDriftTotal μ K R x0 i n t w := by
  intro n
  induction n with
  | zero=>intro t w; simp [reverseDriftTotal]
  | succ n ih=>
    intro t w
    rw [Fin.sum_univ_succ]
    simp [reverseDriftArray,reverseDriftTotal,ih]

theorem reverseLarge_head (μ:S→ℝ) (K:ℕ→S→J→S→ℝ) (R:J→Plane→ₗ[ℝ]Plane)
    (x0:Plane) (i n:ℕ) (a2:ℝ) (t:S) (w:Fin n→S×J) :
    reverseLarge μ K R x0 i a2 n t w→a2≤sq (pCenter μ K R x0 (i+n) t) := by
  intro hh
  cases n with
  | zero=>exact hh
  | succ n=>simpa [Nat.add_assoc] using hh.1

/-- Reverse-order path weighting, joined to the literal posterior
center lists. Each retained edge uses exactly the physical squared drift. -/
theorem reverse_rawWeight_eq (μ:S→ℝ) (K:ℕ→S→J→S→ℝ) (R:J→Plane→ₗ[ℝ]Plane)
    (x0:Plane) (i h:ℕ) (a2 rho2:ℝ) :
    ∀ n t cur (w:Fin n→S×J),t+n=h → reverseLarge μ K R x0 i a2 n cur w →
      ClockworkPathWeight.rawWeight (reverseEdgeWeight μ K R x0 i h a2 rho2)
        n t cur (fun k=>((w k).2,(w k).1)) =
      ∏ k,(1+reverseDriftArray μ K R x0 i n cur w k/rho2)⁻¹ := by
  intro n
  induction n with
  | zero=>intro t cur w _ _; simp [ClockworkPathWeight.rawWeight]
  | succ n ih=>
    intro t cur w htn hLarge
    rw [ClockworkPathWeight.rawWeight,Fin.prod_univ_succ]
    have hNow := reverseLarge_head μ K R x0 i (n+1) a2 cur w hLarge
    have hPrev := reverseLarge_head μ K R x0 i n a2 (w 0).1 (Fin.tail w) hLarge.2
    have ht1:i+h-t=i+n+1 := by omega
    have ht2:i+h-(t+1)=i+n := by omega
    have hE : reverseEdgeWeight μ K R x0 i h a2 rho2 t (w 0).2 cur (w 0).1 =
        (1+sq (R (w 0).2 (pCenter μ K R x0 (i+n) (w 0).1)-pCenter μ K R x0 (i+n+1) cur)/rho2)⁻¹ := by
      unfold reverseEdgeWeight
      dsimp only
      rw [ht1,ht2]
      simp [show a2≤sq (pCenter μ K R x0 (i+n+1) cur) by simpa [Nat.add_assoc] using hNow,hPrev]
    change reverseEdgeWeight μ K R x0 i h a2 rho2 t (w 0).2 cur (w 0).1*
      ClockworkPathWeight.rawWeight (reverseEdgeWeight μ K R x0 i h a2 rho2) n (t+1) (w 0).1
        (fun k=>((Fin.tail w k).2,(Fin.tail w k).1)) = _
    rw [hE,ih (t+1) (w 0).1 (Fin.tail w) (by omega) hLarge.2]
    simp [reverseDriftArray]

theorem reverse_success_raw_weight (μ:S→ℝ) (K:ℕ→S→J→S→ℝ) (R:J→Plane→ₗ[ℝ]Plane)
    (x0:Plane) (i h:ℕ) (a2 rho2:ℝ) (hh:0<h) (hρ:0<rho2)
    (hLong:a2≤rho2*(h:ℝ)) (w:Fin h→J)
    (hs:reverseSuccess μ K R x0 i h a2 w) :
    ∃ cur:S,∃ p:Fin h→S,(2:ℝ)⁻¹^h≤
      ClockworkPathWeight.rawWeight (reverseEdgeWeight μ K R x0 i h a2 rho2)
        h 0 cur (ClockworkPathWeight.pairWords (w,p)) := by
  obtain ⟨cur,p,hLarge,hDrift⟩:=hs
  let path := reversePairs (w,p)
  let d (k:Fin h) := reverseDriftArray μ K R x0 i h cur path k/rho2
  have hd (k:Fin h) : 0≤d k := div_nonneg (reverseDriftArray_nonneg μ K R x0 i _ _ _ _) hρ.le
  have hsum:∑ k,d k≤(h:ℝ) := by
    dsimp [d]
    simp_rw [div_eq_mul_inv,←Finset.sum_mul,reverseDriftArray_sum]
    change reverseDriftTotal μ K R x0 i h cur path/rho2≤(h:ℝ)
    exact (div_le_iff₀ hρ).mpr (by linarith only [hDrift,hLong])
  refine ⟨cur,p,?_⟩
  have hWeight := ClockworkPathWeight.successful_path_weight hh d hd hsum
  have hEq:=reverse_rawWeight_eq μ K R x0 i h a2 rho2 h 0 cur path (by simp) hLarge
  change ClockworkPathWeight.rawWeight (reverseEdgeWeight μ K R x0 i h a2 rho2)
    h 0 cur (ClockworkPathWeight.pairWords (w,p)) = ∏ k,(1+d k)⁻¹ at hEq
  rw [hEq]
  exact hWeight

end WeightBridge
end ClockworkPosterior
#print axioms ClockworkPosterior.reverse_success_raw_weight


namespace ClockworkPosterior
open scoped BigOperators
theorem card_exp_small (m h:ℕ) (hh:m+10≤h) : 
    (m:ℝ)*(2:ℝ)⁻¹^h≤1/1024 := by
  have hm : (m:ℝ)≤(2:ℝ)^m := by
    induction m with
    | zero=>norm_num
    | succ m ih=>
      push_cast
      rw [pow_succ]
      have hOne: (1:ℝ)≤2^m := one_le_pow₀ (by norm_num)
      linarith [ih (by omega)]
  have hpow : (2:ℝ)⁻¹^h≤(2:ℝ)⁻¹^(m+10) := by
    obtain ⟨k,hk⟩:=Nat.exists_eq_add_of_le hh
    rw [hk,pow_add]
    exact mul_le_of_le_one_right (pow_nonneg (by norm_num) _) (pow_le_one₀ (by norm_num) (by norm_num))
  calc
    _ ≤ (2:ℝ)^m * (2:ℝ)⁻¹^(m+10) := by
      exact mul_le_mul hm hpow (pow_nonneg (by norm_num) _) (pow_nonneg (by norm_num) _)
    _ = _ := by rw [pow_add, ←mul_assoc, ←mul_pow]; norm_num

section IntervalObstruction
variable {S J:Type*} [Fintype S] [Fintype J] [Nonempty J]
theorem conditional_interval_obstruction (μ:S→ℝ) (K:ℕ→S→J→S→ℝ) (R:J→Plane→ₗ[ℝ]Plane)
    (x0:Plane) (i h:ℕ) (rho2:ℝ) (hρ:0<rho2)
    (hμ:∀ s,0≤μ s) (hμ1:∑ s,μ s=1)
    (hK:∀ n s j t,0≤K n s j t) (hK1:∀ n s,∑ j,∑ t,K n s j t=1)
    (hR:∀ j v,sq (R j v)=sq v) (hr:sq x0≤4/25)
    (hE:1/625≤energyAt μ K R x0 (i+h))
    (hDrop:energyAt μ K R x0 i-energyAt μ K R x0 (i+h)≤(4/25)/1000000)
    (hTV:(1/2:ℝ)*(∑ w:Fin h→J,|forwardObs μ K i h w-1/(Fintype.card J:ℝ)^h|)≤1/800)
    (hrow:∀ t cur, (∑ prev,ClockworkPathWeight.averaged (reverseEdgeWeight μ K R x0 i h (1/5000) rho2) t cur prev)≤1/4)
    (hLong:(1/5000:ℝ)≤rho2*(h:ℝ)) (hLarge:Fintype.card S+10≤h) :
    False := by
  classical
  let good := Finset.univ.filter (reverseSuccess μ K R x0 i h (1/5000))
  have hl:=uniform_success_lower μ K R x0 i h hμ hμ1 hK hK1 hR hr hE hDrop hTV
  rw [uniform_success_mass_eq_card] at hl
  change (1/800:ℝ)≤(good.card:ℝ)/(Fintype.card J:ℝ)^h at hl
  have hu:=ClockworkPathWeight.uniform_success_bound 
    (reverseEdgeWeight μ K R x0 i h (1/5000) rho2)
    (reverseEdgeWeight_nonneg μ K R x0 i h (1/5000) rho2 hρ) hrow good
    (fun w hw=>reverse_success_raw_weight μ K R x0 i h (1/5000) rho2 (by omega) hρ hLong w ((Finset.mem_filter.mp hw).2))
  have hh:=card_exp_small (Fintype.card S) h hLarge
  linarith only [hl,hu,hh]
end IntervalObstruction
end ClockworkPosterior
#print axioms ClockworkPosterior.conditional_interval_obstruction
