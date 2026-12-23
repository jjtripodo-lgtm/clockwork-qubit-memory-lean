module

public import ClockworkCutRank

@[expose] public section

namespace ClockworkUpper
open Real
open scoped BigOperators

/-- Mass-weighted disk of radius r; at zero mass only the zero state remains. -/
def diskCone (r : ℝ) (v : V) : Prop :=
  0 ≤ v 0 ∧ (v 1)^2 + (v 2)^2 ≤ (r * v 0)^2

theorem cone_smul {r : ℝ} {v : V} (hv : diskCone r v) {a : ℝ} (ha : 0 ≤ a) :
    diskCone r (a • v) := by
  change 0 ≤ a*v 0 ∧ (a*v 1)^2 + (a*v 2)^2 ≤ (r*(a*v 0))^2
  refine ⟨mul_nonneg ha hv.1,?_⟩
  calc
    _ = a^2 * ((v 1)^2+(v 2)^2) := by ring
    _ ≤ a^2 * (r*v 0)^2 := mul_le_mul_of_nonneg_left hv.2 (sq_nonneg _)
    _ = _ := by ring

theorem cone_readout_nonneg {r : ℝ} {v : V} (hv : diskCone r v)
    (hr : 0 ≤ r) (hr1 : r ≤ 1) (k : Fin 12) : 0 ≤ readout k v := by
  let c := cos (prepareAngle k)
  let s := sin (prepareAngle k)
  have hc : c^2+s^2=1 := cos_sq_add_sin_sq _
  have hi : (c*v 1+s*v 2)^2+(s*v 1-c*v 2)^2 = (v 1)^2+(v 2)^2 := by
    calc
      _ = (c^2+s^2)*((v 1)^2+(v 2)^2) := by ring
      _ = _ := by rw [hc,one_mul]
  have hb : (r*v 0)^2 ≤ (v 0)^2 := by
    have h := mul_le_mul_of_nonneg_right hr1 hv.1
    rw [one_mul] at h
    exact pow_le_pow_left₀ (mul_nonneg hr hv.1) h 2
  have hsq : (c*v 1+s*v 2)^2 ≤ (v 0)^2 := by nlinarith [hv.2,hb,hi,sq_nonneg (s*v 1-c*v 2)]
  have hbound : c*v 1+s*v 2 ≤ v 0 := by nlinarith [hv.1,hsq]
  change 0 ≤ v 0-c*v 1-s*v 2
  linarith

theorem prep_cone (r : ℝ) (hr : (2/5:ℝ) ≤ r) (i : Fin 12) : diskCone r (prep i) := by
  change 0 ≤ (1:ℝ) ∧ ((2/5:ℝ)*cos (prepareAngle i))^2+
    ((2/5:ℝ)*sin (prepareAngle i))^2 ≤ (r*1)^2
  refine ⟨by norm_num,?_⟩
  calc
    _ = (2/5:ℝ)^2 := by
      rw [mul_pow,mul_pow,← mul_add,cos_sq_add_sin_sq,mul_one]
    _ ≤ _ := by rw [mul_one]; exact pow_le_pow_left₀ (by norm_num) hr 2

theorem rotor_cone {r : ℝ} {v : V} (hv : diskCone r v) (α : ℝ) :
    diskCone r (rotor α v) := by
  let c := cos (2*π*α)
  let s := sin (2*π*α)
  change 0 ≤ v 0 ∧ (c*v 1-s*v 2)^2+(s*v 1+c*v 2)^2 ≤ (r*v 0)^2
  refine ⟨hv.1,?_⟩
  calc
    _ = (c^2+s^2)*((v 1)^2+(v 2)^2) := by ring
    _ = (v 1)^2+(v 2)^2 := by rw [show c^2+s^2=1 from cos_sq_add_sin_sq _,one_mul]
    _ ≤ _ := hv.2

theorem channel_cone (q α r : ℝ) (hq0 : 0 ≤ q) (hq1 : q ≤ 1)
    (hr0 : (2/5:ℝ) ≤ r) (hr1 : r ≤ 1) (v : V) (hv : diskCone r v)
    (a : Symbol) : diskCone r (channel q α a v) := by
  rcases a with b | ⟨k,i⟩
  · cases b
    · exact cone_smul hv (by positivity)
    · exact cone_smul (rotor_cone hv α) (by positivity)
  · change diskCone r (((1-q)/144) • (readout k v • prep i))
    apply cone_smul
    · exact cone_smul (prep_cone r hr0 i) (cone_readout_nonneg hv (by linarith) hr1 k)
    · positivity

theorem prefix_cone (q α r : ℝ) (hq0 : 0 ≤ q) (hq1 : q ≤ 1)
    (hr0 : (2/5:ℝ) ≤ r) (hr1 : r ≤ 1) :
    ∀ w v, diskCone r v → diskCone r (prefixState q α w v) := by
  intro w
  induction w with
  | nil => exact fun _ h => h
  | cons a w ih =>
    intro v hv
    exact ih _ (channel_cone q α r hq0 hq1 hr0 hr1 v hv a)

theorem suffix_nonnegative_on_cone (q α r : ℝ) (hq0 : 0 ≤ q) (hq1 : q ≤ 1)
    (hr0 : (2/5:ℝ) ≤ r) (hr1 : r ≤ 1) :
    ∀ w v, diskCone r v → 0 ≤ ClockworkTransport.suffixFunctional (channel q α) mass w v := by
  intro w
  induction w with
  | nil => intro v hv; exact hv.1
  | cons a w ih =>
    intro v hv
    exact ih _ (channel_cone q α r hq0 hq1 hr0 hr1 v hv a)

#print axioms channel_cone
#print axioms prefix_cone
#print axioms suffix_nonnegative_on_cone
end ClockworkUpper
