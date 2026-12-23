module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
public import Mathlib.Algebra.Order.Floor.Ring
public import Mathlib.Data.Finset.Max
public import Mathlib.Tactic.Linarith

@[expose] public section

namespace ClockworkArc
open scoped BigOperators
open Real

/-- For any finite collection of real representatives separated by δ, the
number in an interval of length H is at most 1+H/δ. -/
theorem spaced_count {I : Type*} [DecidableEq I] (s : Finset I) (x : I → ℝ)
    (δ : ℝ) (hδ : 0 < δ)
    (hsep : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → δ ≤ |x i-x j|) :
    ∀ l u, l ≤ u → (∀ i ∈ s, l ≤ x i ∧ x i ≤ u) →
      ((s.card:ℝ)-1)*δ ≤ u-l := by
  induction s using Finset.strongInductionOn
  rename_i s ih
  intro l u hlu hbox
  by_cases hempty : s = ∅
  · subst s; simp; linarith
  obtain ⟨i,hi,hmin⟩ := s.exists_min_image x (Finset.nonempty_iff_ne_empty.mpr hempty)
  by_cases hs' : (s.erase i).Nonempty
  · obtain ⟨j,hj⟩ := hs'
    have hbox' (j : I) (hj : j ∈ s.erase i) : l+δ ≤ x j ∧ x j ≤ u := by
      have hjS := Finset.mem_of_mem_erase hj
      have hne : j ≠ i := (Finset.mem_erase.mp hj).1
      have h := hsep j hjS i hi hne
      rw [abs_of_nonneg (sub_nonneg.mpr (hmin j hjS))] at h
      exact ⟨by linarith [(hbox i hi).1],(hbox j hjS).2⟩
    have H := ih (s.erase i) (Finset.erase_ssubset hi)
      (fun a ha b hb hab => hsep a (Finset.mem_of_mem_erase ha) b (Finset.mem_of_mem_erase hb) hab)
      (l+δ) u ((hbox' j hj).1.trans (hbox' j hj).2) hbox'
    have hc : ((s.erase i).card:ℝ)+1 = (s.card:ℝ) := by
      exact_mod_cast Finset.card_erase_add_one hi
    nlinarith
  · have hs0 : s.erase i = ∅ := Finset.not_nonempty_iff_eq_empty.mp hs'
    have hc := Finset.card_erase_add_one hi
    rw [hs0,Finset.card_empty,zero_add] at hc
    rw [← hc]
    simp [sub_nonneg.mpr hlu]


/-- Rotation of one unnormalized planar vector. -/
noncomputable def rotX (θ x y : ℝ) := cos θ*x-sin θ*y
noncomputable def rotY (θ x y : ℝ) := sin θ*x+cos θ*y

theorem rot_difference_sq (θ φ x y : ℝ) :
    (rotX θ x y-rotX φ x y)^2+(rotY θ x y-rotY φ x y)^2 =
      2*(x^2+y^2)*(1-cos (θ-φ)) := by
  unfold rotX rotY
  rw [cos_sub]
  calc
    _ = (x^2+y^2)*((cos θ)^2+(sin θ)^2+((cos φ)^2+(sin φ)^2)-
        2*(cos θ*cos φ+sin θ*sin φ)) := by ring
    _ = _ := by rw [cos_sq_add_sin_sq,cos_sq_add_sin_sq]; ring

noncomputable def rep (t : ℝ) : ℝ := t - (⌊t+1/2⌋:ℤ)
theorem abs_rep_le (t : ℝ) : |rep t| ≤ 1/2 := by
  have h := Int.floor_le (t+1/2)
  have h' := Int.lt_floor_add_one (t+1/2)
  exact abs_le.mpr ⟨by unfold rep; linarith,by unfold rep; linarith⟩

theorem cos_rep (t : ℝ) : cos (2*π*t) = cos (2*π*(rep t)) := by
  symm
  unfold rep
  rw [show 2*π*(t-(⌊t+1/2⌋:ℤ)) = 2*π*t-(⌊t+1/2⌋:ℤ)*(2*π) by ring]
  exact cos_sub_int_mul_two_pi _ _

/-- Chord lower bound for any pairwise circular turn difference t;
the representative is chosen algebraically via integer floor. -/
theorem chord_lower (θ φ x y a : ℝ) (_ha : 0 ≤ a) (hxy : a^2 ≤ x^2+y^2) :
    16*a^2*(rep ((θ-φ)/(2*π)))^2 ≤
      (rotX θ x y-rotX φ x y)^2+(rotY θ x y-rotY φ x y)^2 := by
  let d := rep ((θ-φ)/(2*π))
  have hd := abs_rep_le ((θ-φ)/(2*π))
  have hcos : cos (θ-φ) = cos (2*π*d) := by
    have h := cos_rep ((θ-φ)/(2*π))
    rw [show 2*π*((θ-φ)/(2*π)) = θ-φ by field_simp [Real.pi_ne_zero]] at h
    exact h
  have harg : |2*π*d| ≤ π := by
    rw [abs_mul,abs_of_nonneg (by positivity : 0 ≤ 2*π)]
    nlinarith [show |d|≤1/2 from hd,Real.pi_pos,
      mul_le_mul_of_nonneg_left (show |d|≤1/2 from hd) (show 0≤2*π by positivity)]
  have hb := Real.cos_le_one_sub_mul_cos_sq harg
  have hcon : cos (θ-φ) ≤ 1-8*d^2 := by
    rw [hcos]
    convert hb using 1
    field_simp [Real.pi_ne_zero]
    ring
  rw [rot_difference_sq]
  have H : 0 ≤ 1-cos (θ-φ) := by linarith [cos_le_one (θ-φ)]
  have hm := mul_le_mul_of_nonneg_left (show 8*d^2 ≤ 1-cos (θ-φ) by linarith) (show 0≤2*a^2 by positivity)
  have h2 := mul_le_mul_of_nonneg_right (show 2*a^2 ≤ 2*(x^2+y^2) by linarith) H
  nlinarith

#print axioms spaced_count
#print axioms chord_lower

theorem rep_sep (α γ : ℝ) (B : ℕ) (hγ : 0 < γ) (_hB : 0 < B)
    (hBA : ∀ n : ℕ, 0 < n → ∀ k : ℤ, γ/(n:ℝ) ≤ |(n:ℝ)*α-(k:ℝ)|)
    (j l j0 : Fin (B+1)) (hne : j ≠ l) :
    γ/(B:ℝ) ≤ |rep (((j.val:ℝ)-(j0.val:ℝ))*α)-
      rep (((l.val:ℝ)-(j0.val:ℝ))*α)| := by
  wlog hlt : l < j generalizing j l
  · have hh := this l j (Ne.symm hne) (lt_of_le_of_ne (le_of_not_gt hlt) hne)
    simpa [abs_sub_comm] using hh
  let n := j.val-l.val
  have hn : 0 < n := by dsimp [n]; omega
  have hnB : n ≤ B := by dsimp [n]; omega
  have hcast : (n:ℝ) = (j.val:ℝ)-(l.val:ℝ) := by
    dsimp [n]; exact Nat.cast_sub (Nat.le_of_lt hlt)
  let t := ((j.val:ℝ)-(j0.val:ℝ))*α
  let u := ((l.val:ℝ)-(j0.val:ℝ))*α
  let k : ℤ := ⌊t+1/2⌋-⌊u+1/2⌋
  have ht : (n:ℝ)*α-(k:ℝ) = rep t-rep u := by
    rw [hcast]
    dsimp [k,rep,t,u]
    push_cast
    ring
  have hh := hBA n hn k
  rw [ht] at hh
  exact (div_le_div_of_nonneg_left hγ.le (by exact_mod_cast hn) (by exact_mod_cast hnB)).trans hh

/-- The exact arc-count inequality for B+1 literal rotations acting on a
point of radius at least a. All radii and centers are arbitrary real values. -/
theorem rotation_ball_count (α γ a u x y X Y : ℝ) (B : ℕ)
    (hγ : 0 < γ) (hB : 0 < B) (ha : 0 < a) (hu : 0 ≤ u)
    (hxy : a^2 ≤ x^2+y^2)
    (hBA : ∀ n : ℕ, 0 < n → ∀ k : ℤ, γ/(n:ℝ) ≤ |(n:ℝ)*α-(k:ℝ)|) :
    let good := (Finset.univ : Finset (Fin (B+1))).filter (fun j =>
      (rotX (2*π*((j.val:ℝ)*α)) x y-X)^2+
      (rotY (2*π*((j.val:ℝ)*α)) x y-Y)^2 ≤ u^2)
    (good.card:ℝ)/((B+1:ℕ):ℝ) ≤ 1/(B:ℝ)+u/(a*γ) := by
  classical
  dsimp only
  let good := (Finset.univ : Finset (Fin (B+1))).filter (fun j =>
      (rotX (2*π*((j.val:ℝ)*α)) x y-X)^2+
      (rotY (2*π*((j.val:ℝ)*α)) x y-Y)^2 ≤ u^2)
  change (good.card:ℝ)/((B+1:ℕ):ℝ) ≤ _
  have hBR : 0 < (B:ℝ) := by exact_mod_cast hB
  by_cases he : good = ∅
  · rw [he]; simp; positivity
  obtain ⟨j0,hj0⟩ := Finset.nonempty_iff_ne_empty.mpr he
  have h0 := (Finset.mem_filter.mp hj0).2
  let f := fun j : Fin (B+1) => rep (((j.val:ℝ)-(j0.val:ℝ))*α)
  have hbound (j : Fin (B+1)) (hj : j ∈ good) : |f j| ≤ u/(2*a) := by
    let θ := 2*π*((j.val:ℝ)*α)
    let φ := 2*π*((j0.val:ℝ)*α)
    have h1 := (Finset.mem_filter.mp hj).2
    change (rotX θ x y-X)^2+(rotY θ x y-Y)^2 ≤ u^2 at h1
    change (rotX φ x y-X)^2+(rotY φ x y-Y)^2 ≤ u^2 at h0
    have hupper : (rotX θ x y-rotX φ x y)^2+(rotY θ x y-rotY φ x y)^2 ≤ 4*u^2 := by
      nlinarith [sq_nonneg (rotX θ x y+rotX φ x y-2*X),
        sq_nonneg (rotY θ x y+rotY φ x y-2*Y)]
    have hl := chord_lower θ φ x y a ha.le hxy
    have htheta : (θ-φ)/(2*π) = ((j.val:ℝ)-(j0.val:ℝ))*α := by
      dsimp [θ,φ]; field_simp [Real.pi_ne_zero]
    rw [htheta] at hl
    change 16*a^2*(f j)^2 ≤ _ at hl
    have hs : (2*a*|f j|)^2 ≤ u^2 := by
      rw [mul_pow,sq_abs]; nlinarith
    have hv : 2*a*|f j| ≤ u := by
      exact le_of_pow_le_pow_left₀ two_ne_zero hu hs
    exact (le_div_iff₀ (by positivity : 0 < 2*a)).mpr (by linarith)
  have hinterval : ∀ j ∈ good, -(u/(2*a)) ≤ f j ∧ f j ≤ u/(2*a) :=
    fun j hj => abs_le.mp (hbound j hj)
  have hsep : ∀ j ∈ good, ∀ l ∈ good, j ≠ l → γ/(B:ℝ) ≤ |f j-f l| :=
    fun j _ l _ h => rep_sep α γ B hγ hB hBA j l j0 h
  have H := spaced_count good f (γ/(B:ℝ)) (div_pos hγ hBR) hsep
    (-(u/(2*a))) (u/(2*a)) (by linarith [div_nonneg hu (show 0 ≤ 2*a by positivity)]) hinterval
  have H' : ((good.card:ℝ)-1) * (γ/(B:ℝ)) ≤ u/a := by
    calc
      _ ≤ u/(2*a) - -(u/(2*a)) := H
      _ = _ := by field_simp; ring
  have Hb : ((good.card:ℝ)-1)*γ ≤ (u/a)*(B:ℝ) := by
    have h := mul_le_mul_of_nonneg_right H' hBR.le
    simpa [div_mul_cancel₀ _ hBR.ne',mul_assoc] using h
  have Hc : (good.card:ℝ) * γ ≤ γ+(u/a)*(B:ℝ) := by nlinarith
  have hC : (good.card:ℝ) ≤ 1+(u/a)*(B:ℝ)/γ := by
    have h := (le_div_iff₀ hγ).mpr Hc
    rw [add_div,div_self hγ.ne'] at h
    exact h
  calc
    _ ≤ (good.card:ℝ)/(B:ℝ) := by
      apply div_le_div_of_nonneg_left (by positivity) hBR
      exact_mod_cast (Nat.le_succ B)
    _ ≤ (1+(u/a)*(B:ℝ)/γ)/(B:ℝ) := div_le_div_of_nonneg_right hC hBR.le
    _ = _ := by field_simp

#print axioms rep_sep
#print axioms rotation_ball_count
end ClockworkArc
