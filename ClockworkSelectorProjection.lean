module

public import ClockworkGroupedAffinity

@[expose] public section
namespace ClockworkGroupedAffinity
open scoped BigOperators
/-- Elementary finite amplification replaces asymptotic exponential estimates. -/
theorem pow_one_sub_le_inv (x : ℝ) (hx : 0 ≤ x) (hx1 : x ≤ 1) (n : ℕ) :
    (1-x)^n ≤ 1/(1+n*x) := by
  have hden : 0 < 1+(n:ℝ)*x := by positivity
  apply (le_div_iff₀ hden).2
  induction n with
  | zero => norm_num
  | succ n ih =>
    rw [pow_succ, Nat.cast_succ]
    have he : (1-x)*(1+((n:ℝ)+1)*x) ≤ 1+(n:ℝ)*x := by nlinarith [mul_nonneg (Nat.cast_nonneg n : 0≤(n:ℝ)) (sq_nonneg x)]
    calc
      _ = (1-x)^n*((1-x)*(1+((n:ℝ)+1)*x)) := by ring
      _ ≤ (1-x)^n*(1+(n:ℝ)*x) := mul_le_mul_of_nonneg_left he (pow_nonneg (sub_nonneg.mpr hx1) _)
      _ ≤ 1 := ih (by positivity)

#print axioms pow_one_sub_le_inv
end ClockworkGroupedAffinity
namespace ClockworkGroupedAffinity
open scoped BigOperators
noncomputable def selectAndGroup {X Ω Y : Type*} (e : X → Ω) (g : X → Y) (u : Ω) : Y ⊕ Unit := by
  classical
  exact if h : ∃ x,e x=u then .inl (g (Classical.choose h)) else .inr ()

theorem grouped_selected_exact {X Ω Y : Type*} [Fintype X] [Fintype Ω] [DecidableEq Y]
    (e : X → Ω) (he : Function.Injective e) (g : X → Y) (p : Ω → ℝ) (y : Y) :
    grouped (selectAndGroup e g) p (.inl y) = ∑ x ∈ Finset.univ.filter (fun x => g x=y), p (e x) := by
  classical
  unfold grouped
  have hs : Finset.univ.filter (fun u => selectAndGroup e g u = .inl y) =
      (Finset.univ.filter (fun x => g x=y)).image e := by
    ext u
    simp only [Finset.mem_filter,Finset.mem_univ,true_and,Finset.mem_image]
    constructor
    · intro h
      unfold selectAndGroup at h
      split at h
      next hx =>
        exact ⟨Classical.choose hx,Sum.inl.inj h,Classical.choose_spec hx⟩
      next hx => contradiction
    · rintro ⟨x,hx,rfl⟩
      unfold selectAndGroup
      split
      next h =>
        have hx' : Classical.choose h=x := he (Classical.choose_spec h)
        rw [hx',hx]
      next h => exact False.elim (h ⟨x,rfl⟩)
  rw [hs,Finset.sum_image]
  intro a _ b _ h; exact he h
#print axioms grouped_selected_exact
end ClockworkGroupedAffinity
/- Combined strict stdin replay exit 0, six new endpoints standard axioms only. -/

