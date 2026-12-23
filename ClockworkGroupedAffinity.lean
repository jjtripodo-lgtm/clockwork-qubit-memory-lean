module

public import ClockworkAffinity

@[expose] public section
namespace ClockworkGroupedAffinity
open scoped BigOperators
noncomputable def grouped {X Y : Type*} [Fintype X] [DecidableEq Y] 
    (f : X → Y) (p : X → ℝ) (y : Y) : ℝ :=
  ∑ x ∈ Finset.univ.filter (fun x => f x = y), p x

theorem grouped_sum {X Y : Type*} [Fintype X] [Fintype Y] [DecidableEq Y]
    (f : X → Y) (p : X → ℝ) : ∑ y, grouped f p y = ∑ x, p x := by
  classical
  unfold grouped
  exact Finset.sum_fiberwise_of_maps_to (fun x _ => Finset.mem_univ (f x)) p

theorem grouped_affinity {X Y : Type*} [Fintype X] [Fintype Y] [DecidableEq Y]
    (f : X → Y) (p q : X → ℝ) (hp : ∀ i, 0 ≤ p i) (hq : ∀ i, 0 ≤ q i) :
    (∑ i, Real.sqrt (p i*q i)) ≤ ∑ y, Real.sqrt (grouped f p y*grouped f q y) := by
  classical
  rw [← grouped_sum f (fun i => Real.sqrt (p i*q i))]
  apply Finset.sum_le_sum
  intro y _
  unfold grouped
  simp only [Real.sqrt_mul (hp _)]
  have h := Real.sum_sqrt_mul_sqrt_le (Finset.univ.filter (fun x => f x = y)) hp hq
  rw [← Real.sqrt_mul (Finset.sum_nonneg (fun x _ => hp x))] at h
  exact h

theorem selected_gap {Y : Type*} [Fintype Y] (P Q : Y → ℝ)
    (hp : ∀ i, 0 ≤ P i) (hq : ∀ i, 0 ≤ Q i)
    (g h η : ℝ) (hg : 0 < g) (hg1 : g ≤ 1) (hh : 0 ≤ h) (hh1 : h ≤ 1)
    (hη : 0 ≤ η) (hη1 : η ≤ 1) (hP : ∑ i,P i=g) (hQ : ∑ i,Q i=h)
    (hTV : 0 < h → η ≤ (∑ i, |P i/g - Q i/h|)/2) :
    Real.sqrt ((1-g)*(1-h)) + (∑ i, Real.sqrt (P i*Q i)) ≤ 1-g*η^2/2 := by
  have hηsq : η^2 ≤ 1 := by nlinarith
  let a := Real.sqrt (1-η^2)
  have ha : 0 ≤ a := Real.sqrt_nonneg _
  have ha2 : a^2 = 1-η^2 := Real.sq_sqrt (by linarith)
  have ha1 : a ≤ 1 := by nlinarith
  have hs : (∑ i, Real.sqrt (P i*Q i)) ≤ Real.sqrt (g*h)*a := by
    by_cases hz : h=0
    · have hzero : ∀ i, Q i=0 := by
        intro i
        have hb := Finset.single_le_sum (fun j _ => hq j) (Finset.mem_univ i)
        rw [hQ,hz] at hb
        linarith [hq i]
      simp [hzero,hz]
    have hhpos : 0<h := lt_of_le_of_ne hh (Ne.symm hz)
    have hpN : ∑ i,P i/g=1 := by simp_rw [div_eq_mul_inv]; rw [← Finset.sum_mul,hP,mul_inv_cancel₀ hg.ne']
    have hqN : ∑ i,Q i/h=1 := by simp_rw [div_eq_mul_inv]; rw [← Finset.sum_mul,hQ,mul_inv_cancel₀ hz]
    have hpn : ∀ i, 0 ≤ P i/g := fun i => div_nonneg (hp i) hg.le
    have hqn : ∀ i, 0 ≤ Q i/h := fun i => div_nonneg (hq i) hh
    let s := ∑ i,Real.sqrt ((P i/g)*(Q i/h))
    have hs0 : 0 ≤ s := Finset.sum_nonneg (fun _ _ => Real.sqrt_nonneg _)
    have hsv := (ClockworkAffinity.tv_affinity (fun i=>P i/g) (fun i=>Q i/h) hpn hqn hpN hqN).2
    have hsqroot : η ≤ Real.sqrt (1-s^2) := (hTV hhpos).trans hsv
    have hsqnon : 0 ≤ 1-s^2 := by
      by_contra hn
      have hss : 1 < s := by push Not at hn; nlinarith
      have hbound := Real.sum_sqrt_mul_sqrt_le (Finset.univ : Finset Y) hpn hqn
      rw [hpN,hqN,Real.sqrt_one,mul_one] at hbound
      have hsame : s = ∑ i, Real.sqrt (P i/g)*Real.sqrt (Q i/h) := by
        simp [s,Real.sqrt_mul (hpn _)]
      rw [← hsame] at hbound
      linarith
    have hs2 : s^2 ≤ 1-η^2 := by
      have hh2 := Real.sq_sqrt hsqnon
      nlinarith [mul_nonneg hη (Real.sqrt_nonneg (1-s^2)), sq_nonneg (Real.sqrt (1-s^2)-η)]
    have hsa : s ≤ a := by nlinarith
    have he (i : Y) : Real.sqrt (P i*Q i) =
        Real.sqrt (g*h)*Real.sqrt ((P i/g)*(Q i/h)) := by
      rw [← Real.sqrt_mul (mul_nonneg hg.le hh)]
      congr 1
      field_simp
    simp only [he,← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left hsa (Real.sqrt_nonneg _)
  calc
    _ ≤ Real.sqrt ((1-g)*(1-h)) + Real.sqrt (g*h)*a := add_le_add_right hs _
    _ ≤ Real.sqrt (1-g*(1-a^2)) := by
      rw [add_comm]; exact ClockworkAffinity.selector_affinity_bound g h a hg.le hg1 hh hh1 ha ha1
    _ = Real.sqrt (1-g*η^2) := by rw [ha2]; ring_nf
    _ ≤ _ := by
      have hc : 0≤1-g*η^2 := by nlinarith [mul_le_mul_of_nonneg_right hg1 (sq_nonneg η)]
      have he := Real.sq_sqrt hc
      nlinarith [sq_nonneg (1-Real.sqrt (1-g*η^2))]

#print axioms grouped_sum
#print axioms grouped_affinity
#print axioms selected_gap
end ClockworkGroupedAffinity
namespace ClockworkGroupedAffinity
open scoped BigOperators
theorem raw_selected_gap {X Y : Type*} [Fintype X] [Fintype Y] [DecidableEq Y]
    (f : X → Y ⊕ Unit) (p q : X → ℝ) (hp : ∀ x,0 ≤ p x) (hq : ∀ x,0 ≤ q x)
    (hp1 : ∑ x,p x=1) (hq1 : ∑ x,q x=1) (η : ℝ) (hη : 0 ≤ η) (hη1 : η ≤ 1)
    (g : ℝ) (hg : 0 < g)
    (hG : ∑ y, grouped f p (.inl y)=g)
    (hTV : let h := ∑ y,grouped f q (.inl y)
      0 < h → η ≤ (∑ y, |grouped f p (.inl y)/g-grouped f q (.inl y)/h|)/2) :
    (∑ x,Real.sqrt (p x*q x)) ≤ 1-g*η^2/2 := by
  classical
  let P := fun y => grouped f p (.inl y)
  let Q := fun y => grouped f q (.inl y)
  let h := ∑ y,Q y
  have hnP : ∀ y,0≤grouped f p y := fun y => Finset.sum_nonneg (fun x _ => hp x)
  have hnQ : ∀ y,0≤grouped f q y := fun y => Finset.sum_nonneg (fun x _ => hq x)
  have hpg := grouped_sum f p
  have hqg := grouped_sum f q
  rw [hp1,Fintype.sum_sum_type] at hpg
  rw [hq1,Fintype.sum_sum_type] at hqg
  simp only [Fintype.sum_unique] at hpg hqg
  have hpc : grouped f p (.inr ()) = 1-g := by rw [hG] at hpg; simpa using (eq_sub_of_add_eq' hpg)
  have hqc : grouped f q (.inr ()) = 1-h := by simpa [h,Q] using (eq_sub_of_add_eq' hqg)
  have hg1 : g≤1 := by linarith [hnP (.inr ())]
  have hh1 : h≤1 := by linarith [hnQ (.inr ())]
  have hh0 : 0≤h := Finset.sum_nonneg (fun y _ => hnQ (.inl y))
  calc
    _ ≤ ∑ y,Real.sqrt (grouped f p y*grouped f q y) := grouped_affinity f p q hp hq
    _ = Real.sqrt ((1-g)*(1-h))+(∑ y,Real.sqrt (P y*Q y)) := by
      rw [Fintype.sum_sum_type]; simp [P,Q,hpc,hqc,add_comm]
    _ ≤ _ := selected_gap P Q (fun y=>hnP (.inl y)) (fun y=>hnQ (.inl y)) g h η hg hg1 hh0 hh1 hη hη1 hG rfl hTV


#print axioms raw_selected_gap
end ClockworkGroupedAffinity
/- Combined strict test isolated the only failed proof in the later amplification lemma; this file's four declarations printed only standard axioms and had no diagnostics. Full strict combined rerun in progress. -/
