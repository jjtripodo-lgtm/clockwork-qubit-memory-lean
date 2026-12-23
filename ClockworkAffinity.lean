module

public import Mathlib.Analysis.Matrix.PosDef

@[expose] public section

namespace ClockworkAffinity

/-- One block's Hellinger affinity after retaining an event of true mass g.
The rival event mass h is arbitrary: no assumption of matching selection. -/
theorem selector_affinity_bound (g h a : ℝ)
    (hg : 0 ≤ g) (hg1 : g ≤ 1) (hh : 0 ≤ h) (hh1 : h ≤ 1)
    (ha : 0 ≤ a) (_ha1 : a ≤ 1) :
    Real.sqrt (g*h) * a + Real.sqrt ((1-g)*(1-h)) ≤ Real.sqrt (1-g*(1-a^2)) := by
  let x := Real.sqrt g
  let y := Real.sqrt (1-g)
  let u := Real.sqrt h
  let v := Real.sqrt (1-h)
  have hx : x^2 = g := Real.sq_sqrt hg
  have hy : y^2 = 1-g := Real.sq_sqrt (sub_nonneg.mpr hg1)
  have hu : u^2 = h := Real.sq_sqrt hh
  have hv : v^2 = 1-h := Real.sq_sqrt (sub_nonneg.mpr hh1)
  rw [Real.sqrt_mul hg, Real.sqrt_mul (sub_nonneg.mpr hg1)]
  change x*u*a+y*v ≤ _
  have hnonneg : 0 ≤ x*u*a+y*v := by dsimp [x,y,u,v]; positivity
  have hsq : (x*u*a+y*v)^2 ≤ 1-g*(1-a^2) := calc
    _ ≤ (x*a)^2*(u^2+v^2)+y^2*(u^2+v^2) := by
      nlinarith [sq_nonneg (x*a*v-y*u)]
    _ = _ := by rw [mul_pow, hx,hy,hu,hv]; ring
  exact (Real.le_sqrt hnonneg (hsq.trans' (sq_nonneg _))).2 hsq

#print axioms selector_affinity_bound


open scoped BigOperators

/-- Sharp finite-law total variation/affinity inequalities, with no
label conditioning or independent-copy premise. -/
theorem tv_affinity {Ω : Type*} [Fintype Ω] (p q : Ω → ℝ)
    (hp : ∀ i, 0 ≤ p i) (hq : ∀ i, 0 ≤ q i)
    (hpn : ∑ i, p i = 1) (hqn : ∑ i, q i = 1) :
    let tv := (∑ i, |p i - q i|)/2
    let aff := ∑ i, Real.sqrt (p i*q i)
    1-tv ≤ aff ∧ tv ≤ Real.sqrt (1-aff^2) := by
  classical
  dsimp
  let x : Ω → ℝ := fun i => Real.sqrt (p i)
  let y : Ω → ℝ := fun i => Real.sqrt (q i)
  let a : ℝ := ∑ i, x i*y i
  let t : ℝ := (∑ i, |p i-q i|)/2
  have hx (i) : (x i)^2 = p i := Real.sq_sqrt (hp i)
  have hy (i) : (y i)^2 = q i := Real.sq_sqrt (hq i)
  have hxp (i) : 0 ≤ x i := Real.sqrt_nonneg _
  have hyp (i) : 0 ≤ y i := Real.sqrt_nonneg _
  have ha : ∑ i, Real.sqrt (p i*q i) = a := by
    apply Finset.sum_congr rfl
    intro i hi
    exact Real.sqrt_mul (hp i) _
  rw [ha]
  change 1-t ≤ a ∧ t ≤ Real.sqrt (1-a^2)
  have hminus : (∑ i, (x i-y i)^2) = 2-2*a := calc
    _ = ∑ i, (p i+q i-2*(x i*y i)) := by
      apply Finset.sum_congr rfl
      intro i hi
      rw [← hx,← hy]; ring
    _ = _ := by
      rw [Finset.sum_sub_distrib,Finset.sum_add_distrib,hpn,hqn,← Finset.mul_sum]
      dsimp [a]; ring
  have hplus : (∑ i, (x i+y i)^2) = 2+2*a := calc
    _ = ∑ i, (p i+q i+2*(x i*y i)) := by
      apply Finset.sum_congr rfl
      intro i hi
      rw [← hx,← hy]; ring
    _ = _ := by
      rw [Finset.sum_add_distrib,Finset.sum_add_distrib,hpn,hqn,← Finset.mul_sum]
      dsimp [a]; ring
  have hi (i) : |p i-q i| = |x i-y i| *(x i+y i) := by
    rw [← hx, ← hy, ← abs_of_nonneg (add_nonneg (hxp i) (hyp i)), ← abs_mul]
    congr 1
    ring
  have hsmall : ∀ i, (x i-y i)^2 ≤ |p i-q i| := by
    intro i
    rw [hi]
    have hle : |x i-y i| ≤ x i+y i := abs_le.mpr ⟨by linarith [hxp i],by linarith [hyp i]⟩
    calc
      _ = |x i-y i| *|x i-y i| := by rw [← sq_abs]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hle (abs_nonneg _)
  have hl := Finset.sum_le_sum (fun i _ => hsmall i) (s := Finset.univ)
  rw [hminus] at hl
  have hlow : 1-t ≤ a := by dsimp [t]; linarith
  have ht : 0 ≤ t := by dsimp [t]; positivity
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (R := ℝ) Finset.univ
    (fun i => |x i-y i|) (fun i => x i+y i)
  simp only [← hi, sq_abs] at hcs
  rw [hminus,hplus] at hcs
  have hbound : t^2 ≤ 1-a^2 := by dsimp [t]; nlinarith
  exact ⟨hlow,(Real.le_sqrt ht (hbound.trans' (sq_nonneg _))).2 hbound⟩

#print axioms tv_affinity


/-- Conditional affinity multiplies along the actual joint-record law.
No block independence is assumed; the conditional factor can vary by prefix. -/
theorem joint_affinity_bound {α β : Type*} [Fintype α] [Fintype β]
    (p q : α → ℝ) (P Q : α → β → ℝ) (c : ℝ)
    (hp : ∀ i, 0 ≤ p i) (hq : ∀ i, 0 ≤ q i)
    (hc : ∀ i, p i * q i ≠ 0 → ∑ j, Real.sqrt (P i j * Q i j) ≤ c) :
    (∑ ij : α × β, Real.sqrt ((p ij.1 * P ij.1 ij.2)*(q ij.1 * Q ij.1 ij.2))) ≤
      c * (∑ i, Real.sqrt (p i*q i)) := by
  classical
  rw [Fintype.sum_prod_type, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i hi
  have he (j : β) : Real.sqrt ((p i*P i j)*(q i*Q i j)) =
      Real.sqrt (p i*q i) * Real.sqrt (P i j*Q i j) := by
    rw [mul_mul_mul_comm, Real.sqrt_mul (mul_nonneg (hp i) (hq i))]
  simp only [he,← Finset.mul_sum]
  by_cases hzero : p i*q i = 0
  · simp [hzero]
  · rw [mul_comm c]
    exact mul_le_mul_of_nonneg_left (hc i hzero) (Real.sqrt_nonneg _)

#print axioms joint_affinity_bound


/-- Uniform conditional block contraction iterates for every prefix, even
when neither law is a product law.  `Fin.snoc` appends the next block. -/
theorem iterate_affinity {α : Type*} [Fintype α]
    (p q : (n : ℕ) → (Fin n → α) → ℝ)
    (P Q : (n : ℕ) → (Fin n → α) → α → ℝ)
    (c : ℝ) (hc0 : 0 ≤ c)
    (hp : ∀ n w, 0 ≤ p n w) (hq : ∀ n w, 0 ≤ q n w)
    (hp0 : ∀ w, p 0 w = 1) (hq0 : ∀ w, q 0 w = 1)
    (hP : ∀ n w x, p (n+1) (Fin.snoc w x) = p n w * P n w x)
    (hQ : ∀ n w x, q (n+1) (Fin.snoc w x) = q n w * Q n w x)
    (hcond : ∀ n w, p n w*q n w ≠ 0 → ∑ x, Real.sqrt (P n w x*Q n w x) ≤ c) :
    ∀ n, (∑ w : Fin n → α, Real.sqrt (p n w*q n w)) ≤ c^n := by
  classical
  intro n
  induction n with
  | zero => simp [hp0,hq0]
  | succ n ih =>
    let e : ((Fin n → α) × α) ≃ (Fin (n+1) → α) :=
      (Equiv.prodComm _ _).trans (Fin.snocEquiv (fun _ => α))
    have he (wx : (Fin n → α) × α) : e wx = Fin.snoc wx.1 wx.2 := by rfl
    calc
      _ = ∑ wx : (Fin n → α) × α,
          Real.sqrt ((p n wx.1 * P n wx.1 wx.2)*(q n wx.1 * Q n wx.1 wx.2)) := by
        rw [← Equiv.sum_comp e (fun w => Real.sqrt (p (n+1) w*q (n+1) w))]
        simp only [he,hP,hQ]
      _ ≤ c * (∑ w, Real.sqrt (p n w*q n w)) :=
        joint_affinity_bound _ _ _ _ _ (hp n) (hq n) (hcond n)
      _ ≤ c^n*c := by rw [mul_comm c]; exact mul_le_mul_of_nonneg_right ih hc0
      _ = c^(n+1) := (pow_succ c n).symm

#print axioms iterate_affinity


/-- Exact finite selector split. The selected-event inequality is scaled by
both actual event masses. The rival mass can be zero, and no conditioning on
an unobserved label occurs in this statement. -/
theorem split_affinity_bound {Ω : Type*} [Fintype Ω] [DecidableEq Ω]
    (p q : Ω → ℝ) (A : Finset Ω) (a : ℝ)
    (hp : ∀ i, 0 ≤ p i) (hq : ∀ i, 0 ≤ q i)
    (hpn : ∑ i, p i = 1) (hqn : ∑ i, q i = 1)
    (ha : 0 ≤ a) (ha1 : a ≤ 1)
    (hselected : (∑ i ∈ A, Real.sqrt (p i*q i)) ≤
      Real.sqrt ((∑ i ∈ A, p i)*(∑ i ∈ A, q i))*a) :
    (∑ i, Real.sqrt (p i*q i)) ≤
      Real.sqrt (1-(∑ i ∈ A, p i)*(1-a^2)) := by
  let g : ℝ := ∑ i ∈ A, p i
  let h : ℝ := ∑ i ∈ A, q i
  let C : Finset Ω := Finset.univ \ A
  have hg : 0 ≤ g := Finset.sum_nonneg (fun i _ => hp i)
  have hh : 0 ≤ h := Finset.sum_nonneg (fun i _ => hq i)
  have hpc : (∑ i ∈ C, p i) = 1-g := by
    have eq := Finset.sum_sdiff (f := p) (Finset.subset_univ A)
    change (∑ i ∈ C, p i) + g = ∑ i, p i at eq
    rw [hpn] at eq
    linarith
  have hqc : (∑ i ∈ C, q i) = 1-h := by
    have eq := Finset.sum_sdiff (f := q) (Finset.subset_univ A)
    change (∑ i ∈ C, q i) + h = ∑ i, q i at eq
    rw [hqn] at eq
    linarith
  have hg1 : g ≤ 1 := by have hn := Finset.sum_nonneg (s := C) (fun i _ => hp i); rw [hpc] at hn; linarith
  have hh1 : h ≤ 1 := by have hn := Finset.sum_nonneg (s := C) (fun i _ => hq i); rw [hqc] at hn; linarith
  have hrest : (∑ i ∈ C, Real.sqrt (p i*q i)) ≤ Real.sqrt ((1-g)*(1-h)) := by
    simp only [Real.sqrt_mul (hp _)]
    have hb := Real.sum_sqrt_mul_sqrt_le C hp hq
    rw [hpc,hqc,← Real.sqrt_mul (sub_nonneg.mpr hg1)] at hb
    exact hb
  change (∑ i, Real.sqrt (p i*q i)) ≤ Real.sqrt (1-g*(1-a^2))
  calc
    _ = (∑ i ∈ C, Real.sqrt (p i*q i))+(∑ i ∈ A, Real.sqrt (p i*q i)) :=
      (Finset.sum_sdiff (f := fun i => Real.sqrt (p i*q i)) (Finset.subset_univ A)).symm
    _ ≤ Real.sqrt ((1-g)*(1-h))+Real.sqrt (g*h)*a := add_le_add hrest hselected
    _ = Real.sqrt (g*h)*a + Real.sqrt ((1-g)*(1-h)) := add_comm _ _
    _ ≤ _ := selector_affinity_bound g h a hg hg1 hh hh1 ha ha1

#print axioms split_affinity_bound
end ClockworkAffinity
