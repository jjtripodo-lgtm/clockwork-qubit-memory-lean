module

public import ClockworkDoob

@[expose] public section
namespace ClockworkDoob
open scoped BigOperators
variable {S A Z : Type*} [Fintype S] [Fintype A] [Fintype Z]
/-- Raw-word transfer matrix with terminal hidden label recorded. -/
noncomputable def block (K : ℕ → S → A → S → ℝ) (w : List A) (t : ℕ) (i j : S) : ℝ := by
  classical
  exact weight K (fun u v : S => if u=v then 1 else 0) w t i j

theorem block_nonneg (K : ℕ → S → A → S → ℝ) (hK : ∀ t i a j, 0 ≤ K t i a j)
    (w : List A) (t : ℕ) (i j : S) : 0 ≤ block K w t i j := by
  classical
  exact (weight_bounds K (fun u v : S => if u=v then 1 else 0) hK
    (fun u v => by split <;> norm_num) w t i j).1

omit [Fintype A] [Fintype Z] in
theorem weight_append (K : ℕ → S → A → S → ℝ) (H : S → Z → ℝ) :
    ∀ w u t i z, weight K H (w++u) t i z =
      ∑ j, block K w t i j * weight K H u (t+w.length) j z := by
  classical
  intro w
  induction w with
  | nil => intro u t i z; simp [block,weight]
  | cons a w ih =>
    intro u t i z
    have ht : t+(w.length+1)=t+1+w.length := by omega
    simp only [List.cons_append,weight,List.length_cons,ht]
    simp_rw [ih]
    simp only [block,weight]
    simp_rw [Finset.mul_sum,Finset.sum_mul]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl; intro j _
    apply Finset.sum_congr rfl; intro l _
    ring

variable {J : Type*} [Fintype J]
/-- Collapse a fixed-length raw-word macro, using the same hidden state
types at every cut. All choices permitted in the raw generator are retained. -/
noncomputable def macroKernel (K : ℕ → S → A → S → ℝ) (f : J → List A)
    (B start : ℕ) (t : ℕ) (i : S) (a : J) (j : S) : ℝ :=
  block K (f a) (start+t*B) i j

omit [Fintype J] in
theorem macroKernel_nonneg (K : ℕ → S → A → S → ℝ) (hK : ∀ t i a j, 0 ≤ K t i a j)
    (f : J → List A) (B start t : ℕ) (i : S) (a : J) (j : S) :
    0 ≤ macroKernel K f B start t i a j := block_nonneg K hK _ _ _ _

omit [Fintype J] [Fintype A] [Fintype Z] in
theorem macro_collapse (K : ℕ → S → A → S → ℝ) (H : S → Z → ℝ)
    (f : J → List A) (B start : ℕ) (hlen : ∀ a, (f a).length=B) :
    ∀ w t i z, weight K H (w.map f).flatten (start+t*B) i z =
      weight (macroKernel K f B start) H w t i z := by
  intro w
  induction w with
  | nil => intro t i z; rfl
  | cons a w ih =>
    intro t i z
    simp only [List.map_cons,List.flatten_cons,weight]
    rw [weight_append]
    have ht : start+t*B+(f a).length = start+(t+1)*B := by rw [hlen]; ring
    simp_rw [ht,ih,macroKernel]

/-- Selected first-symbol preparation, summing out the opening mark. -/
noncomputable def opening (K : ℕ → S → A → S → ℝ) (μ : S → ℝ)
    (F : Z → A) (t : ℕ) (j : S) : ℝ :=
  ∑ i, ∑ z, μ i * K t i (F z) j

omit [Fintype A] in
theorem opening_nonneg (K : ℕ → S → A → S → ℝ) (μ : S → ℝ)
    (hK : ∀ t i a j, 0 ≤ K t i a j) (hμ : ∀ i, 0 ≤ μ i)
    (F : Z → A) (t : ℕ) (j : S) : 0 ≤ opening K μ F t j :=
  Finset.sum_nonneg (fun i _ => Finset.sum_nonneg (fun z _ => mul_nonneg (hμ i) (hK t i (F z) j)))

omit [Fintype A] in
theorem opening_collapse (K : ℕ → S → A → S → ℝ) (H : S → Z → ℝ) (μ : S → ℝ)
    (F : Z → A) (w : List A) (t : ℕ) (z : Z) :
    (∑ i : S, ∑ k : Z, μ i * weight K H (F k :: w) t i z) =
      ∑ j, opening K μ F t j * weight K H w (t+1) j z := by
  simp only [weight,opening]
  simp_rw [Finset.mul_sum,Finset.sum_mul]
  calc
    _ = ∑ i : S, ∑ j : S, ∑ k : Z, μ i * (K t i (F k) j * weight K H w (t+1) j z) := by
      apply Finset.sum_congr rfl
      intro i _
      rw [Finset.sum_comm]
    _ = ∑ j : S, ∑ i : S, ∑ k : Z, μ i * (K t i (F k) j * weight K H w (t+1) j z) :=
      Finset.sum_comm
    _ = _ := by
      apply Finset.sum_congr rfl; intro j _
      apply Finset.sum_congr rfl; intro i _
      apply Finset.sum_congr rfl; intro k _
      ring

variable {P : Type*} [Fintype P]
/-- Terminal mark, summing out terminal preparation and next hidden state. -/
noncomputable def terminal (K : ℕ → S → A → S → ℝ) (F : Z → P → A)
    (t : ℕ) (i : S) (z : Z) : ℝ :=
  ∑ p, ∑ j, K t i (F z p) j

omit [Fintype A] [Fintype Z] in
theorem terminal_nonneg (K : ℕ → S → A → S → ℝ) (hK : ∀ t i a j, 0 ≤ K t i a j)
    (F : Z → P → A) (t : ℕ) (i : S) (z : Z) : 0 ≤ terminal K F t i z :=
  Finset.sum_nonneg (fun p _ => Finset.sum_nonneg (fun j _ => hK t i (F z p) j))

#print axioms block_nonneg
#print axioms weight_append
#print axioms macroKernel_nonneg
#print axioms macro_collapse
#print axioms opening_collapse
#print axioms terminal_nonneg

omit [Fintype A] [Fintype Z] in
theorem terminal_collapse (K : ℕ → S → A → S → ℝ) (F : Z → P → A) :
    ∀ w t i z, (∑ p, weight K (fun _ (_ : Unit) => 1) (w++[F z p]) t i ()) =
      weight K (terminal K F (t+w.length)) w t i z := by
  intro w
  induction w with
  | nil => intro t i z; simp [weight,terminal]
  | cons a w ih =>
    intro t i z
    have ht : t+(w.length+1)=t+1+w.length := by omega
    simp only [List.cons_append,weight,List.length_cons,ht]
    rw [Finset.sum_comm]
    simp_rw [← Finset.mul_sum,ih]

omit [Fintype J] [Fintype A] in
theorem flattened_macro_length (f : J → List A) (B : ℕ) (hlen : ∀ a, (f a).length=B) :
    ∀ w : List J, (w.map f).flatten.length = B*w.length := by
  intro w
  induction w with
  | nil => simp
  | cons a w ih =>
    simp only [List.map_cons,List.flatten_cons,List.length_append,List.length_cons,hlen,ih]
    ring

omit [Fintype A] [Fintype J] in
/-- The physical selection summing out both unused marks is exactly the
macro generator, before conditioning. The kernels at macro time t depend
only on t and the fixed raw offset. -/
theorem full_selector_collapse (K : ℕ → S → A → S → ℝ) (μ : S → ℝ)
    (F : Z → A) (G : Z → P → A) (f : J → List A) (B t : ℕ)
    (hlen : ∀ a, (f a).length=B) (w : List J) (z : Z) :
    (∑ i : S, ∑ k : Z, ∑ p : P, μ i *
      weight K (fun _ (_ : Unit) => 1) ((F k :: (w.map f).flatten)++[G z p]) t i ()) =
    rawSelected (macroKernel K f B (t+1))
      (terminal K G (t+1+B*w.length)) (opening K μ F t) w z := by
  simp_rw [← Finset.mul_sum,terminal_collapse]
  have ht (k : Z) : t+(F k :: (w.map f).flatten).length=t+1+B*w.length := by
    simp only [List.length_cons,flattened_macro_length f B hlen]
    omega
  simp_rw [ht,Finset.mul_sum]
  rw [opening_collapse]
  unfold rawSelected
  apply Finset.sum_congr rfl
  intro i _
  rw [← macro_collapse K _ f B (t+1) hlen w 0 i z]
  simp

#print axioms terminal_collapse
#print axioms full_selector_collapse

/-- Raw selection weight for one visible macro word and terminal mark. -/
noncomputable def rawSelectorWeight (K : ℕ → S → A → S → ℝ) (μ : S → ℝ)
    (F : Z → A) (G : Z → P → A) (f : J → List A) (t : ℕ) (w : List J) (z : Z) : ℝ :=
  ∑ i : S, ∑ k : Z, ∑ p : P, μ i *
      weight K (fun _ (_ : Unit) => 1) ((F k :: (w.map f).flatten)++[G z p]) t i ()

omit [Fintype A] in
theorem raw_selector_total (K : ℕ → S → A → S → ℝ) (μ : S → ℝ)
    (F : Z → A) (G : Z → P → A) (f : J → List A) (B t N : ℕ)
    (hlen : ∀ a, (f a).length=B) :
    (∑ w : Fin N → J, ∑ z, rawSelectorWeight K μ F G f t (List.ofFn w) z) =
       selectedMass (macroKernel K f B (t+1)) (terminal K G (t+1+B*N)) (opening K μ F t) N := by
  simp only [selectedMass_eq_sum,rawSelectorWeight]
  apply Finset.sum_congr rfl; intro w _
  apply Finset.sum_congr rfl; intro z _
  rw [full_selector_collapse K μ F G f B t hlen,List.length_ofFn]

/-- No selector mass lower bound is assumed. If positive, the selected
visible law is realized with the same S labels and the free macro clock;
if zero, every raw selected word receives zero mass. -/
theorem raw_selector_cases (K : ℕ → S → A → S → ℝ) (μ : S → ℝ)
    (F : Z → A) (G : Z → P → A) (f : J → List A) (B t N : ℕ)
    (hlen : ∀ a, (f a).length=B)
    (hK : ∀ t i a j, 0 ≤ K t i a j) (hμ : ∀ i, 0 ≤ μ i)
    (a₀ : J) (s₀ : S) (z₀ : Z) :
    let K' := macroKernel K f B (t+1)
    let H := terminal K G (t+1+B*N)
    let p := opening K μ F t
    let g := selectedMass K' H p N
    (g=0 → ∀ w z, w.length=N → rawSelectorWeight K μ F G f t w z = 0) ∧
    (0<g →
      (∀ i, 0 ≤ initialSelected K' H p N i) ∧ (∑ i, initialSelected K' H p N i)=1 ∧
      (∀ t' i, (∀ a j, 0 ≤ clockKernel K' H a₀ s₀ N t' i a j) ∧
        (∑ a, ∑ j, clockKernel K' H a₀ s₀ N t' i a j)=1) ∧
      (∀ i, (∀ z, 0 ≤ normEnd H z₀ i z) ∧ (∑ z, normEnd H z₀ i z)=1) ∧
      ∀ w z, w.length=N →
        (∑ i, initialSelected K' H p N i *
          weight (clockKernel K' H a₀ s₀ N) (normEnd H z₀) w 0 i z) =
            rawSelectorWeight K μ F G f t w z / g) := by
  let K' := macroKernel K f B (t+1)
  let H := terminal K G (t+1+B*N)
  let p := opening K μ F t
  have hKn : ∀ t i a j, 0 ≤ K' t i a j := fun _ _ _ _ => macroKernel_nonneg K hK _ _ _ _ _ _ _
  have hHn : ∀ i z, 0 ≤ H i z := terminal_nonneg K hK _ _
  have hpn : ∀ i, 0 ≤ p i := opening_nonneg K μ hK hμ _ _
  have hcol (w : List J) (z : Z) (hw : w.length=N) :
      rawSelectorWeight K μ F G f t w z = rawSelected K' H p w z := by
    unfold rawSelectorWeight
    rw [full_selector_collapse K μ F G f B t hlen,hw]
  constructor
  · intro hg w z hw
    rw [hcol w z hw]
    exact selectedMass_zero K' H p hKn hHn hpn w z (by rw [hw]; exact hg)
  · intro hg
    obtain ⟨hn,hs,h⟩ := selected_normalized K' H p hKn hHn hpn a₀ s₀ z₀ N hg
    refine ⟨hn,hs,clockKernel_stochastic K' H hKn hHn a₀ s₀ N,
      normEnd_stochastic H hHn z₀,?_⟩
    intro w z hw
    rw [hcol w z hw]
    exact h w z hw

#print axioms raw_selector_total
#print axioms raw_selector_cases
end ClockworkDoob
/- Combined strict stdin replay with ClockworkDoob exited 0 under --trust=0 -DwarningAsError=true -j1. All ten endpoints print only propext, Classical.choice, Quot.sound. Incremental olean replay remains to be checked. -/
