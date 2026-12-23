module


public import ClockworkArcRow
public import ClockworkPosteriorTightFrame
public import ClockworkLiteralSelectorNormalized

@[expose] public section
namespace ClockworkPosterior
open scoped BigOperators
open Real ClockworkUpper
noncomputable def embedPlane (z:Plane) : V := v3 1 (z 0) (z 1)
theorem embedPlane_mass (z:Plane) : mass (embedPlane z)=1 := rfl
theorem embedPlane_x0 : embedPlane literalX0=prep 0 := by
  funext i; fin_cases i <;> norm_num [embedPlane,literalX0,prep,v3,prepareAngle]
theorem readout_embed (z:Plane) (k:Fin 12) :
    readout k (embedPlane z)=1+dot z (literalReadoutY k) := by
  simp [readout,embedPlane,v3,dot,literalReadoutY]
  ring
noncomputable def angularRotation (α:ℝ) (n:ℕ) (z:Plane) : Plane :=
  ![cos (2*π*((n:ℝ)*α))*z 0-sin (2*π*((n:ℝ)*α))*z 1,
    sin (2*π*((n:ℝ)*α))*z 0+cos (2*π*((n:ℝ)*α))*z 1]
theorem angularRotation_zero (α:ℝ) (z:Plane) : angularRotation α 0 z=z := by
  funext i;fin_cases i <;> simp [angularRotation]
theorem rotor_embed (α:ℝ) (z:Plane) :
    rotor α (embedPlane z)=embedPlane (angularRotation α 1 z) := by
  funext i;fin_cases i <;> simp [rotor,embedPlane,v3,angularRotation]
theorem angularRotation_step (α:ℝ) (n:ℕ) (z:Plane) :
    angularRotation α n (angularRotation α 1 z)=angularRotation α (n+1) z := by
  have h : 2*π*((↑(n+1):ℝ)*α)=2*π*((n:ℝ)*α)+2*π*α := by push_cast;ring
  funext i;fin_cases i <;> simp only [angularRotation,Matrix.cons_val_zero,Matrix.cons_val_one,h,Nat.cast_one,one_mul,cos_add,sin_add] <;> ring
theorem angularRotation_macro (α:ℝ) {B:ℕ} (j:Fin (B+1)) (z:Plane) :
    angularRotation α j.val z=macroRotation α j z := rfl


theorem rotorPow_embed (α:ℝ) : ∀ n z,
    ClockworkLiteralSelector.rotorPow α n (embedPlane z)=embedPlane (angularRotation α n z) := by
  intro n
  induction n with
  | zero=>intro z;simp [ClockworkLiteralSelector.rotorPow,angularRotation_zero]
  | succ n ih=>intro z;simp only [ClockworkLiteralSelector.rotorPow,LinearMap.comp_apply,rotor_embed,ih,angularRotation_step]
theorem macroState_append (α:ℝ) {B:ℕ} :
    ∀ (w u:List (Fin (B+1))) x,
      ClockworkLiteralSelector.macroState α (w++u) x=
      ClockworkLiteralSelector.macroState α u (ClockworkLiteralSelector.macroState α w x) := by
  intro w
  induction w with
  | nil=>intro u x;rfl
  | cons j w ih=>intro u x;simpa only [List.cons_append,ClockworkLiteralSelector.macroState] using ih u (ClockworkLiteralSelector.rotorPow α j.val x)
theorem actual_macroState_reverse (α:ℝ) {B:ℕ} :
    ∀ (w:List (Fin (B+1))) z,
      ClockworkLiteralSelector.macroState α w.reverse (embedPlane z)=
      embedPlane (reverseWordValue z (macroRotation α) w) := by
  intro w
  induction w with
  | nil=>intro z;rfl
  | cons j w ih=>
    intro z
    rw [List.reverse_cons,macroState_append,ih,ClockworkLiteralSelector.macroState,ClockworkLiteralSelector.macroState,rotorPow_embed,angularRotation_macro,reverseWordValue]
theorem trueSelected_normalized_reverse (q α:ℝ) (hq:0<q) (hq1:q<1)
    (B n:ℕ) (v:V) (hv:mass v=1) (w:Fin n→Fin (B+1)) (a:Fin 12) :
    ClockworkLiteralSelector.trueSelected q α B 0 (List.ofFn (reverseWordEquiv (Fin (B+1)) n w)) a v /
      (∑ u:Fin n→Fin (B+1),∑ k,ClockworkLiteralSelector.trueSelected q α B 0 (List.ofFn u) k v)
      = idealMarked literalX0 (macroRotation α) literalReadoutY n w a := by
  rw [ClockworkLiteralSelector.trueSelected_normalized_formula q α hq hq1 B n 0 v hv,
    ofFn_reverseWord,←embedPlane_x0,actual_macroState_reverse,readout_embed]
  unfold idealMarked
  simp [Fintype.card_fin,one_div,inv_pow]
#print axioms trueSelected_normalized_reverse
end ClockworkPosterior

