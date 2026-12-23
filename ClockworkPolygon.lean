module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Ring
public import Mathlib.Data.Fintype.Pigeonhole
public import Mathlib.Algebra.BigOperators.Fin

@[expose] public section

namespace ClockworkPolygon

open Real

/-- The exact adjacent-vertex weights for residual angle φ and mesh h. -/
theorem adjacent_weights (h φ : ℝ)
    (hh : 0 < h) (hhπ : h < π) (hφ : 0 ≤ φ) (hφh : φ ≤ h) :
    ∃ a b : ℝ, 0 ≤ a ∧ 0 ≤ b ∧
      a + b = cos (h/2-φ) / cos (h/2) ∧
      cos φ = a + b * cos h ∧ sin φ = b * sin h := by
  let a := sin (h-φ) / sin h
  let b := sin φ / sin h
  have hsh : 0 < sin h := sin_pos_of_pos_of_lt_pi hh hhπ
  have hch : 0 < cos (h/2) := cos_pos_of_mem_Ioo ⟨by linarith [pi_pos], by linarith⟩
  refine ⟨a, b, div_nonneg (sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith)) hsh.le,
    div_nonneg (sin_nonneg_of_nonneg_of_le_pi hφ (by linarith)) hsh.le, ?_, ?_, ?_⟩
  · dsimp [a,b]
    rw [← add_div, sin_add_sin]
    rw [show (h-φ+φ)/2 = h/2 by ring, show (h-φ-φ)/2 = h/2-φ by ring]
    rw [show sin h = 2 * sin (h/2) * cos (h/2) by
      conv_lhs => rw [show h = 2*(h/2) by ring, sin_two_mul]]
    have hhalf : 0 < sin (h/2) := sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
    field_simp
  · dsimp [a,b]
    rw [sin_sub]
    field_simp
    ring
  · dsimp [b]
    field_simp

/-- Cubic scaling: c≤1+hφ for mesh h≤2π/3 and residual φ≤h/2.
No calculus or limit passage is needed. -/
theorem dilation_bounds (h φ : ℝ) (hh : 0 < h) (hhπ : h ≤ 2 * π/3)
    (hφ : 0 ≤ φ) (hφh : φ ≤ h/2) :
    1 ≤ cos (h/2-φ) / cos (h/2) ∧
      cos (h/2-φ) / cos (h/2) ≤ 1 + h*φ := by
  have hc : (1/2 : ℝ) ≤ cos (h/2) := by
    rw [← cos_pi_div_three]
    exact cos_le_cos_of_nonneg_of_le_pi (by linarith) (by linarith [pi_pos]) (by linarith)
  have hcpos : 0 < cos (h/2) := by linarith
  constructor
  · apply (le_div_iff₀ hcpos).mpr
    rw [one_mul]
    exact cos_le_cos_of_nonneg_of_le_pi (by linarith) (by linarith [pi_pos]) (by linarith)
  · have heq : cos (h/2-φ) - cos (h/2) =
        2 * sin (h/2-φ/2) * sin (φ/2) := by
      rw [cos_sub_cos]
      rw [show (h/2-φ+h/2)/2 = h/2-φ/2 by ring,
        show (h/2-φ-h/2)/2 = -(φ/2) by ring, sin_neg]
      ring
    have hsa : 0 ≤ sin (h/2-φ/2) :=
      sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith [pi_pos])
    have hsb : 0 ≤ sin (φ/2) :=
      sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith [pi_pos])
    have hsa' : sin (h/2-φ/2) ≤ h/2 := (sin_le (by linarith)).trans (by linarith)
    have hsb' := sin_le (show 0 ≤ φ/2 by linarith)
    have hprod := mul_le_mul hsa' hsb' hsb (show 0 ≤ h/2 by linarith)
    have hnonneg : 0 ≤ h*φ := mul_nonneg hh.le hφ
    have hcost := mul_le_mul_of_nonneg_left hc hnonneg
    apply (div_le_iff₀ hcpos).mpr
    nlinarith only [heq, hprod, hcost]

/-- Exact convex coefficients for every base angle θ, for both
orientations of the residual rotation. -/
theorem rotating_vertex (h φ θ : ℝ) (hh : 0 < h) (hhπ : h ≤ 2 * π/3)
    (hφ : 0 ≤ φ) (hφh : φ ≤ h/2) :
    let c := cos (h/2-φ) / cos (h/2)
    ∃ u v : ℝ, 0 ≤ u ∧ 0 ≤ v ∧ u+v=1 ∧
      cos (θ+φ) = c*(u*cos θ+v*cos (θ+h)) ∧
      sin (θ+φ) = c*(u*sin θ+v*sin (θ+h)) ∧
      cos (θ-φ) = c*(u*cos θ+v*cos (θ-h)) ∧
      sin (θ-φ) = c*(u*sin θ+v*sin (θ-h)) := by
  dsimp
  let c := cos (h/2-φ) / cos (h/2)
  have hc : 0 < c := lt_of_lt_of_le zero_lt_one (dilation_bounds h φ hh hhπ hφ hφh).1
  obtain ⟨a,b,ha,hb,hs,hcos,hsin⟩ :=
    adjacent_weights h φ hh (by linarith [pi_pos]) hφ (by linarith)
  change a+b=c at hs
  refine ⟨a/c,b/c,div_nonneg ha hc.le,div_nonneg hb hc.le,?_,?_,?_,?_,?_⟩
  · rw [← add_div, hs, div_self (ne_of_gt hc)]
  · change cos (θ+φ) = c*(a/c*cos θ+b/c*cos (θ+h))
    rw [cos_add, hcos, hsin, cos_add]
    field_simp
    ring
  · change sin (θ+φ) = c*(a/c*sin θ+b/c*sin (θ+h))
    rw [sin_add, hcos, hsin, sin_add]
    field_simp
    ring
  · change cos (θ-φ) = c*(a/c*cos θ+b/c*cos (θ-h))
    rw [cos_sub, hcos, hsin, cos_sub]
    field_simp
    ring
  · change sin (θ-φ) = c*(a/c*sin θ+b/c*sin (θ-h))
    rw [sin_sub, hcos, hsin, sin_sub]
    field_simp
    ring


noncomputable def mesh (v : ℕ) : ℝ := 2*π/v

theorem mesh_pos (v : ℕ) (hv : 0 < v) : 0 < mesh v :=
  div_pos (mul_pos (by norm_num) pi_pos) (by exact_mod_cast hv)

theorem mesh_le (v : ℕ) (hv : 3 ≤ v) : mesh v ≤ 2*π/3 := by
  exact div_le_div_of_nonneg_left (by positivity) (by norm_num) (by exact_mod_cast hv)

theorem periodic_mesh (v : ℕ) (hv : 0 < v) (i : ℤ) :
    ∃ j : Fin v, cos ((i:ℝ)*mesh v) = cos ((j.val:ℝ)*mesh v) ∧
      sin ((i:ℝ)*mesh v) = sin ((j.val:ℝ)*mesh v) := by
  let jnat := (i % (v:ℤ)).toNat
  have hvI : 0 < (v:ℤ) := by exact_mod_cast hv
  have hjcast : (jnat:ℤ) = i % (v:ℤ) :=
    Int.toNat_of_nonneg (Int.emod_nonneg _ (ne_of_gt hvI))
  have hjlt : jnat < v := by
    have h := Int.emod_lt_of_pos i hvI
    omega
  let j : Fin v := ⟨jnat, hjlt⟩
  have hi : i = (j.val:ℤ) + (i/(v:ℤ))*(v:ℤ) := by
    change i = (jnat:ℤ) + (i/(v:ℤ))*(v:ℤ)
    rw [hjcast, Int.emod_add_ediv_mul]
  have hR : (i:ℝ) = (j.val:ℝ) + (↑(i/(v:ℤ)):ℝ)*(v:ℝ) := by exact_mod_cast hi
  have he : (i:ℝ)*mesh v = (j.val:ℝ)*mesh v + (↑(i/(v:ℤ)):ℝ)*(2*π) := by
    unfold mesh
    rw [hR]
    have hvR : (v:ℝ) ≠ 0 := by exact_mod_cast (ne_of_gt hv)
    field_simp
  refine ⟨j, ?_, ?_⟩
  · rw [he, cos_add_int_mul_two_pi]
  · rw [he, sin_add_int_mul_two_pi]

/-- Exact finite polygon containment on the literal v vertices, for a
rotation whose angle is integer mesh shift plus signed residual r. -/
theorem finite_mesh_vertex (v : ℕ) (hv : 3 ≤ v) (j : Fin v) (k : ℤ) (r : ℝ)
    (hr : |r| ≤ mesh v / 2) :
    let h := mesh v
    let c := cos (h/2-|r|) / cos (h/2)
    ∃ lo hi : Fin v, ∃ a b : ℝ, 0 ≤ a ∧ 0 ≤ b ∧ a+b=1 ∧
      cos ((j.val:ℝ)*h + (k:ℝ)*h + r) =
        c*(a*cos ((lo.val:ℝ)*h)+b*cos ((hi.val:ℝ)*h)) ∧
      sin ((j.val:ℝ)*h + (k:ℝ)*h + r) =
        c*(a*sin ((lo.val:ℝ)*h)+b*sin ((hi.val:ℝ)*h)) := by
  let h := mesh v
  let θ := (j.val:ℝ)*h + (k:ℝ)*h
  let i : ℤ := (j.val:ℤ)+k
  let c := cos (h/2-|r|) / cos (h/2)
  have hθ : θ = (i:ℝ)*h := by dsimp [θ, i]; push_cast; ring
  have hθp : θ+h = (↑(i+1):ℝ)*h := by rw [hθ]; push_cast; ring
  have hθm : θ-h = (↑(i-1):ℝ)*h := by rw [hθ]; push_cast; ring
  obtain ⟨lo,hloC,hloS⟩ := periodic_mesh v (by omega) i
  obtain ⟨a,b,ha,hb,hs,hcp,hsp,hcm,hsm⟩ :=
    rotating_vertex h |r| θ (mesh_pos v (by omega)) (mesh_le v hv) (abs_nonneg _) hr
  dsimp
  by_cases hsgn : 0 ≤ r
  · obtain ⟨hi,hhiC,hhiS⟩ := periodic_mesh v (by omega) (i+1)
    refine ⟨lo,hi,a,b,ha,hb,hs,?_,?_⟩
    · change cos (θ+r) = c*(a*cos ((lo.val:ℝ)*h)+b*cos ((hi.val:ℝ)*h))
      have hcpr : cos (θ+r) = c*(a*cos θ+b*cos (θ+h)) := by simpa [abs_of_nonneg hsgn, c] using hcp
      rw [hcpr, hθp, hθ, hloC,hhiC]
    · change sin (θ+r) = c*(a*sin ((lo.val:ℝ)*h)+b*sin ((hi.val:ℝ)*h))
      have hspr : sin (θ+r) = c*(a*sin θ+b*sin (θ+h)) := by simpa [abs_of_nonneg hsgn, c] using hsp
      rw [hspr, hθp, hθ,hloS,hhiS]
  · obtain ⟨hi,hhiC,hhiS⟩ := periodic_mesh v (by omega) (i-1)
    have hn : r ≤ 0 := le_of_not_ge hsgn
    refine ⟨lo,hi,a,b,ha,hb,hs,?_,?_⟩
    · change cos (θ+r) = c*(a*cos ((lo.val:ℝ)*h)+b*cos ((hi.val:ℝ)*h))
      have hcmr : cos (θ+r) = c*(a*cos θ+b*cos (θ-h)) := by simpa [abs_of_nonpos hn, c, sub_neg_eq_add] using hcm
      rw [hcmr, hθm, hθ,hloC,hhiC]
    · change sin (θ+r) = c*(a*sin ((lo.val:ℝ)*h)+b*sin ((hi.val:ℝ)*h))
      have hsmr : sin (θ+r) = c*(a*sin θ+b*sin (θ-h)) := by simpa [abs_of_nonpos hn, c, sub_neg_eq_add] using hsm
      rw [hsmr, hθm, hθ,hloS,hhiS]

/-- Exact cubic mesh expansion bound under the two Dirichlet interval
inequalities. All quantities except the mesh size v are real scalars. -/
theorem cubic_dilation (v : ℕ) (hv : 3 ≤ v) (Q γ δ : ℝ)
    (hQ : 0 < Q) (hγ : 0 < γ) (hδ : 0 ≤ δ) (hδ2 : δ ≤ 1/2)
    (hδQ : δ ≤ 1/Q) (hvQ : γ*Q ≤ (v:ℝ)) :
    let h := mesh v
    let c := cos (h/2-h*δ) / cos (h/2)
    1 ≤ c ∧ c ≤ 1 + 4*π^2/(γ^2*Q^3) := by
  let h := mesh v
  have hh := mesh_pos v (by omega)
  have hφ : 0 ≤ h*δ := mul_nonneg hh.le hδ
  have hφh : h*δ ≤ h/2 := by nlinarith only [mul_le_mul_of_nonneg_left hδ2 hh.le]
  obtain ⟨h0,h1⟩ := dilation_bounds h (h*δ) hh (mesh_le v hv) hφ hφh
  dsimp
  refine ⟨h0, h1.trans ?_⟩
  have hvR : 0 < (v:ℝ) := by exact_mod_cast (show 0 < v by omega)
  have hsquares : (γ*Q)^2 ≤ (v:ℝ)^2 := by
    nlinarith only [mul_self_le_mul_self (show 0 ≤ γ*Q by positivity) hvQ]
  have hratio : δ / (v:ℝ)^2 ≤ 1/(γ^2*Q^3) := calc
    _ ≤ (1/Q)/(v:ℝ)^2 := div_le_div_of_nonneg_right hδQ (by positivity)
    _ ≤ (1/Q)/(γ*Q)^2 := div_le_div_of_nonneg_left (by positivity) (by positivity) hsquares
    _ = _ := by field_simp
  have heq : h*(h*δ) = 4*π^2*(δ/(v:ℝ)^2) := by dsimp [h,mesh]; ring
  rw [heq]
  calc
    _ ≤ 1 + 4*π^2*(1/(γ^2*Q^3)) := add_le_add le_rfl (mul_le_mul_of_nonneg_left hratio (show 0 ≤ 4*π^2 by positivity))
    _ = _ := by ring



/-- Elementary pigeonhole Dirichlet approximation; no continued fractions
or irrationality assumptions are needed. -/
theorem dirichlet_mesh (α : ℝ) (Q : ℕ) (hQ : 0 < Q) :
    ∃ v : ℕ, ∃ k : ℤ, 0 < v ∧ v ≤ Q ∧
      |(v:ℝ)*α-(k:ℝ)| ≤ 1/(Q:ℝ) := by
  classical
  let g (i : Fin (Q+1)) := Int.fract (α*(i.val:ℝ))*(Q:ℝ)
  have hQR : 0 < (Q:ℝ) := by exact_mod_cast hQ
  have hg0 (i : Fin (Q+1)) : 0 ≤ ⌊g i⌋ :=
    Int.floor_nonneg.mpr (mul_nonneg (Int.fract_nonneg _) hQR.le)
  have hg1 (i : Fin (Q+1)) : ⌊g i⌋ < (Q:ℤ) := by
    apply Int.floor_lt.mpr
    push_cast
    exact mul_lt_of_lt_one_left hQR (Int.fract_lt_one _)
  let f (i : Fin (Q+1)) : Fin Q := ⟨(⌊g i⌋).toNat, by have := hg0 i; have := hg1 i; omega⟩
  obtain ⟨i,j,hne,hf⟩ := Fintype.exists_ne_map_eq_of_card_lt f (by simp)
  have hne' : i.val ≠ j.val := by exact fun h => hne (Fin.ext h)
  have heq : ∃ i j : Fin (Q+1), i.val < j.val ∧ ⌊g i⌋ = ⌊g j⌋ := by
    have hh := congrArg Fin.val hf
    change (⌊g i⌋).toNat = (⌊g j⌋).toNat at hh
    have hfloor : ⌊g i⌋ = ⌊g j⌋ := by have := hg0 i; have := hg0 j; omega
    rcases lt_or_gt_of_ne hne' with h|h
    · exact ⟨i,j,h,hfloor⟩
    · exact ⟨j,i,h,hfloor.symm⟩
  obtain ⟨i,j,hij,hf⟩ := heq
  let v := j.val-i.val
  let k := ⌊α*(j.val:ℝ)⌋-⌊α*(i.val:ℝ)⌋
  have hdiff : |g j - g i| < 1 := Int.abs_sub_lt_one_of_floor_eq_floor hf.symm
  have he : g j-g i = ((v:ℝ)*α-(k:ℝ))*(Q:ℝ) := by
    dsimp [g,v,k]
    rw [Nat.cast_sub (Nat.le_of_lt hij)]
    push_cast
    simp only [Int.fract]
    ring
  rw [he, abs_mul, abs_of_pos hQR] at hdiff
  refine ⟨v,k,by dsimp [v]; omega,by dsimp [v]; have := j.isLt; omega,?_⟩
  exact (le_div_iff₀ hQR).mpr hdiff.le

theorem exists_cubic_mesh (α γ : ℝ) (Q : ℕ)
    (hQ : 2 ≤ Q) (hγ : 0 < γ) (hQγ : 3 ≤ γ*(Q:ℝ))
    (hBA : ∀ v : ℕ, 0 < v → ∀ k : ℤ, γ/(v:ℝ) ≤ |(v:ℝ)*α-(k:ℝ)|) :
    ∃ v : ℕ, ∃ k : ℤ, 3 ≤ v ∧ v ≤ Q ∧
      γ*(Q:ℝ) ≤ (v:ℝ) ∧ |(v:ℝ)*α-(k:ℝ)| ≤ 1/(Q:ℝ) ∧
      let h := mesh v
      let r := h*((v:ℝ)*α-(k:ℝ))
      let c := cos (h/2-|r|) / cos (h/2)
      |r| ≤ h/2 ∧ 1 ≤ c ∧ c ≤ 1+4*π^2/(γ^2*(Q:ℝ)^3) := by
  obtain ⟨v,k,hv,hvQ,hδQ⟩ := dirichlet_mesh α Q (by omega)
  have hvR : 0 < (v:ℝ) := by exact_mod_cast hv
  have hQR : 0 < (Q:ℝ) := by exact_mod_cast (show 0 < Q by omega)
  have hLOW := (hBA v hv k).trans hδQ
  have hLOW' : γ*(Q:ℝ) ≤ (v:ℝ) := by
    simpa using (div_le_div_iff₀ hvR hQR).mp hLOW
  have hv3 : 3 ≤ v := by
    exact_mod_cast (hQγ.trans hLOW')
  let h := mesh v
  let δ := |(v:ℝ)*α-(k:ℝ)|
  have hh : 0 < h := mesh_pos v hv
  have hδ2 : δ ≤ 1/2 := hδQ.trans (div_le_div_of_nonneg_left (by norm_num) (by norm_num) (by exact_mod_cast hQ))
  have hr : |h*((v:ℝ)*α-(k:ℝ))| = h*δ := by rw [abs_mul,abs_of_pos hh]
  obtain ⟨hc0,hc1⟩ := cubic_dilation v hv3 Q γ δ hQR hγ (abs_nonneg _) hδ2 hδQ hLOW'
  refine ⟨v,k,hv3,hvQ,hLOW',hδQ,?_⟩
  dsimp
  rw [hr]
  exact ⟨by linarith only [mul_le_mul_of_nonneg_left hδ2 hh.le],hc0,hc1⟩



/-- The exact rotor with angular increment 2πα admits a mesh of at most Q
vertices with cubic dilation, and every rotated vertex has a two-vertex
convex expansion in that same mesh after dilation. -/
theorem exists_cubic_mesh_transport (α γ : ℝ) (Q : ℕ)
    (hQ : 2 ≤ Q) (hγ : 0 < γ) (hQγ : 3 ≤ γ*(Q:ℝ))
    (hBA : ∀ v : ℕ, 0 < v → ∀ k : ℤ, γ/(v:ℝ) ≤ |(v:ℝ)*α-(k:ℝ)|) :
    ∃ v : ℕ, 3 ≤ v ∧ v ≤ Q ∧ ∃ c : ℝ, 1 ≤ c ∧ c ≤ 1+4*π^2/(γ^2*(Q:ℝ)^3) ∧
      ∀ j : Fin v, ∃ lo hi : Fin v, ∃ a b : ℝ, 0 ≤ a ∧ 0 ≤ b ∧ a+b=1 ∧
        cos ((j.val:ℝ)*mesh v + 2*π*α) =
          c*(a*cos ((lo.val:ℝ)*mesh v)+b*cos ((hi.val:ℝ)*mesh v)) ∧
        sin ((j.val:ℝ)*mesh v + 2*π*α) =
          c*(a*sin ((lo.val:ℝ)*mesh v)+b*sin ((hi.val:ℝ)*mesh v)) := by
  obtain ⟨v,k,hv,hvQ,_,_,hr,hc0,hc1⟩ := exists_cubic_mesh α γ Q hQ hγ hQγ hBA
  let h := mesh v
  let r := h*((v:ℝ)*α-(k:ℝ))
  let c := cos (h/2-|r|)/cos (h/2)
  refine ⟨v,hv,hvQ,c,hc0,hc1,fun j => ?_⟩
  obtain ⟨lo,hi,a,b,ha,hb,hs,hcos,hsin⟩ := finite_mesh_vertex v hv j k r hr
  have heq : 2*π*α = (k:ℝ)*h+r := by
    dsimp [h,r,mesh]
    have hvR : (v:ℝ) ≠ 0 := by exact_mod_cast (show v ≠ 0 by omega)
    field_simp
    ring
  refine ⟨lo,hi,a,b,ha,hb,hs,?_,?_⟩
  · rw [heq, ← add_assoc]
    exact hcos
  · rw [heq, ← add_assoc]
    exact hsin



/-- Exact stochastic reset onto an even polygon. A target of relative
radius ≤4/5 lies in the polygon; the proof uses only two adjacent vertices
and the zero midpoint of an opposite pair. -/
theorem even_mesh_reset (m : ℕ) (hm : 3 ≤ m) (t θ : ℝ)
    (ht0 : 0 ≤ t) (ht1 : t ≤ 4/5) :
    ∃ w : Fin (2*m) → ℝ, (∀ j, 0 ≤ w j) ∧ (∑ j, w j)=1 ∧
      (∑ j, w j*cos ((j.val:ℝ)*mesh (2*m))) = t*cos θ ∧
      (∑ j, w j*sin ((j.val:ℝ)*mesh (2*m))) = t*sin θ := by
  classical
  let v := 2*m
  let h := mesh v
  have hv : 6 ≤ v := by dsimp [v]; omega
  have hh : 0 < h := mesh_pos v (by omega)
  have hhalf : h/2 ≤ π/6 := by
    have h := div_le_div_of_nonneg_left (show 0 ≤ 2*π by positivity) (show (0:ℝ)<6 by norm_num)
      (show (6:ℝ) ≤ (v:ℝ) by exact_mod_cast hv)
    change mesh v ≤ 2*π/6 at h
    linarith
  have hcoslo : (4/5:ℝ) ≤ cos (h/2) := by
    have hc := cos_le_cos_of_nonneg_of_le_pi (show 0 ≤ h/2 by positivity)
      (show π/6 ≤ π by linarith [pi_pos]) hhalf
    rw [cos_pi_div_six] at hc
    have hsq : (√(3:ℝ))^2 = 3 := sq_sqrt (by norm_num)
    have hnn := sqrt_nonneg (3:ℝ)
    nlinarith only [hc,hsq,hnn]
  have hcp : 0 < cos (h/2) := by linarith
  let k : ℤ := ⌊θ/h⌋
  let φ := θ-(k:ℝ)*h
  have hφ : 0 ≤ φ := sub_nonneg.mpr ((le_div_iff₀ hh).mp (Int.floor_le _))
  have hφh : φ ≤ h := by
    have hk := (div_lt_iff₀ hh).mp (Int.lt_floor_add_one (θ/h))
    dsimp [φ,k] at *
    linarith
  obtain ⟨a,b,ha,hb,hab,hcos,hsin⟩ :=
    adjacent_weights h φ hh (by linarith [pi_pos]) hφ hφh
  have hθ : θ = (k:ℝ)*h+φ := by dsimp [φ]; ring
  have hθp : (k:ℝ)*h+h = (↑(k+1):ℝ)*h := by push_cast; ring
  obtain ⟨lo,hloC,hloS⟩ := periodic_mesh v (by omega) k
  obtain ⟨hi,hhiC,hhiS⟩ := periodic_mesh v (by omega) (k+1)
  have hC : cos θ = a*cos ((lo.val:ℝ)*h)+b*cos ((hi.val:ℝ)*h) := by
    rw [← hloC, ← hhiC, ← hθp, hθ, cos_add, hcos, hsin, cos_add]
    ring
  have hS : sin θ = a*sin ((lo.val:ℝ)*h)+b*sin ((hi.val:ℝ)*h) := by
    rw [← hloS, ← hhiS, ← hθp, hθ, sin_add, hcos, hsin, sin_add]
    ring
  have hsumab : a+b ≤ 1/cos (h/2) := by
    rw [hab]
    exact div_le_div_of_nonneg_right (cos_le_one _) hcp.le
  let A := t*a
  let B := t*b
  have hA : 0 ≤ A := mul_nonneg ht0 ha
  have hB : 0 ≤ B := mul_nonneg ht0 hb
  have hAB : A+B ≤ 1 := calc
    _ = t*(a+b) := by dsimp [A,B]; ring
    _ ≤ t*(1/cos (h/2)) := mul_le_mul_of_nonneg_left hsumab ht0
    _ = t/cos (h/2) := by ring
    _ ≤ 1 := (div_le_one hcp).mpr (ht1.trans hcoslo)
  let d := (1-A-B)/2
  have hd : 0 ≤ d := by dsimp [d]; linarith
  obtain ⟨z0,hz0C,hz0S⟩ := periodic_mesh v (by omega) 0
  obtain ⟨z1,hz1C,hz1S⟩ := periodic_mesh v (by omega) (m:ℤ)
  have hangle : (m:ℝ)*h=π := by
    dsimp [h,mesh,v]
    push_cast
    have hmR : (m:ℝ)≠0 := by exact_mod_cast (show m≠0 by omega)
    field_simp
  have hz0C' : cos ((z0.val:ℝ)*h)=1 := by rw [← hz0C]; simp
  have hz0S' : sin ((z0.val:ℝ)*h)=0 := by rw [← hz0S]; simp
  have hz1C' : cos ((z1.val:ℝ)*h)= -1 := by rw [← hz1C, Int.cast_natCast, hangle, cos_pi]
  have hz1S' : sin ((z1.val:ℝ)*h)=0 := by rw [← hz1S, Int.cast_natCast, hangle, sin_pi]
  let w : Fin v → ℝ := fun j =>
    (if j=lo then A else 0)+(if j=hi then B else 0)+
    (if j=z0 then d else 0)+(if j=z1 then d else 0)
  have hpos (j : Fin v) : 0 ≤ w j := by
    dsimp [w]
    split_ifs <;> linarith
  have hwF (F : Fin v → ℝ) : (∑ j, w j*F j)=A*F lo+B*F hi+d*F z0+d*F z1 := by
    simp [w, add_mul, ite_mul, Finset.sum_add_distrib]
  refine ⟨w,hpos,?_,?_,?_⟩
  · have hhF := hwF (fun _ => 1)
    simp at hhF
    rw [hhF]
    dsimp [d]
    ring
  · rw [hwF]
    change A*cos ((lo.val:ℝ)*h)+B*cos ((hi.val:ℝ)*h)+d*cos ((z0.val:ℝ)*h)+d*cos ((z1.val:ℝ)*h)=t*cos θ
    simp only [hz0C', hz1C']
    rw [hC]
    dsimp [A,B]
    ring
  · rw [hwF]
    change A*sin ((lo.val:ℝ)*h)+B*sin ((hi.val:ℝ)*h)+d*sin ((z0.val:ℝ)*h)+d*sin ((z1.val:ℝ)*h)=t*sin θ
    simp only [hz0S', hz1S']
    rw [hS]
    dsimp [A,B]
    ring



/-- The complete one-step geometric input to CLOCKWORK's exact upper
construction: one even finite mesh selected by Dirichlet, cubic dilation,
a literal stochastic rotor, and exact stochastic resets. -/
theorem even_mesh_rotor_and_reset (α γ : ℝ) (Q : ℕ)
    (hQ : 2 ≤ Q) (hγ : 0 < γ) (hQγ : 6 ≤ γ*(Q:ℝ))
    (hBA : ∀ v : ℕ, 0 < v → ∀ k : ℤ, γ/(v:ℝ) ≤ |(v:ℝ)*α-(k:ℝ)|) :
    ∃ m : ℕ, 3 ≤ m ∧ m ≤ Q ∧ ∃ c : ℝ, 1 ≤ c ∧ c ≤ 1+4*π^2/(γ^2*(Q:ℝ)^3) ∧
      (∃ W : Fin (2*m) → Fin (2*m) → ℝ,
        (∀ j k, 0 ≤ W j k) ∧ (∀ j, ∑ k, W j k = 1) ∧
        (∀ j, cos ((j.val:ℝ)*mesh (2*m) + 2*π*α) =
          c * (∑ k, W j k * cos ((k.val:ℝ)*mesh (2*m)))) ∧
        (∀ j, sin ((j.val:ℝ)*mesh (2*m) + 2*π*α) =
          c * (∑ k, W j k * sin ((k.val:ℝ)*mesh (2*m))))) ∧
      ∀ t θ : ℝ, 0 ≤ t → t ≤ 4/5 →
        ∃ w : Fin (2*m) → ℝ, (∀ j, 0 ≤ w j) ∧ (∑ j, w j)=1 ∧
          (∑ j, w j*cos ((j.val:ℝ)*mesh (2*m))) = t*cos θ ∧
          (∑ j, w j*sin ((j.val:ℝ)*mesh (2*m))) = t*sin θ := by
  classical
  obtain ⟨m,k,hm,hmQ,hδm⟩ := dirichlet_mesh (2*α) Q (by omega)
  let v := 2*m
  have hv : 0 < v := by dsimp [v]; omega
  have hvR : 0 < (v:ℝ) := by exact_mod_cast hv
  have hQR : 0 < (Q:ℝ) := by exact_mod_cast (show 0 < Q by omega)
  have hδ : |(v:ℝ)*α-(k:ℝ)| ≤ 1/(Q:ℝ) := by
    dsimp [v]
    push_cast
    convert hδm using 2; ring
  have hLOW : γ*(Q:ℝ) ≤ (v:ℝ) := by
    simpa using (div_le_div_iff₀ hvR hQR).mp ((hBA v hv k).trans hδ)
  have hv6 : 6 ≤ v := by exact_mod_cast (hQγ.trans hLOW)
  have hm3 : 3 ≤ m := by dsimp [v] at hv6; omega
  let h := mesh v
  let r := h*((v:ℝ)*α-(k:ℝ))
  let δ := |(v:ℝ)*α-(k:ℝ)|
  have hh : 0 < h := mesh_pos v hv
  have hδ2 : δ ≤ 1/2 := hδ.trans (div_le_div_of_nonneg_left (by norm_num) (by norm_num) (by exact_mod_cast hQ))
  have heqr : |r| = h*δ := by dsimp [r,δ]; rw [abs_mul,abs_of_pos hh]
  have hr : |r| ≤ h/2 := by rw [heqr]; linarith only [mul_le_mul_of_nonneg_left hδ2 hh.le]
  let c := cos (h/2-|r|)/cos (h/2)
  have hc : 1 ≤ c ∧ c ≤ 1+4*π^2/(γ^2*(Q:ℝ)^3) := by
    dsimp [c]
    rw [heqr]
    exact cubic_dilation v (by omega) Q γ δ hQR hγ (abs_nonneg _) hδ2 hδ hLOW
  have hangle : 2*π*α = (k:ℝ)*h+r := by
    dsimp [h,r,mesh]
    field_simp [ne_of_gt hvR]
    ring
  have hrotate : ∀ j : Fin v, ∃ lo hi : Fin v, ∃ a b : ℝ, 0 ≤ a ∧ 0 ≤ b ∧ a+b=1 ∧
        cos ((j.val:ℝ)*h + 2*π*α) =
          c*(a*cos ((lo.val:ℝ)*h)+b*cos ((hi.val:ℝ)*h)) ∧
        sin ((j.val:ℝ)*h + 2*π*α) =
          c*(a*sin ((lo.val:ℝ)*h)+b*sin ((hi.val:ℝ)*h)) := by
    intro j
    obtain ⟨lo,hi,a,b,ha,hb,hs,hcos,hsin⟩ := finite_mesh_vertex v (by omega) j k r hr
    rw [hangle, ← add_assoc]
    exact ⟨lo,hi,a,b,ha,hb,hs,hcos,hsin⟩
  choose lo hi a b ha hb hs hcos hsin using hrotate
  let W : Fin v → Fin v → ℝ := fun j k =>
    (if k=lo j then a j else 0)+(if k=hi j then b j else 0)
  have hWsum (j : Fin v) (F : Fin v → ℝ) :
      (∑ k, W j k*F k) = a j*F (lo j)+b j*F (hi j) := by
    simp [W,add_mul,ite_mul,Finset.sum_add_distrib]
  refine ⟨m,hm3,hmQ,c,hc.1,hc.2,⟨W,?_,?_,?_,?_⟩,fun t θ ht0 ht1 =>
    even_mesh_reset m hm3 t θ ht0 ht1⟩
  · intro j k
    dsimp [W]
    split_ifs <;> linarith [ha j,hb j]
  · intro j
    have hF := hWsum j (fun _ => 1)
    simp at hF
    rw [hF,hs]
  · intro j
    rw [hWsum]
    exact hcos j
  · intro j
    rw [hWsum]
    exact hsin j


end ClockworkPolygon
#print axioms ClockworkPolygon.adjacent_weights
#print axioms ClockworkPolygon.dilation_bounds
#print axioms ClockworkPolygon.rotating_vertex
#print axioms ClockworkPolygon.finite_mesh_vertex
#print axioms ClockworkPolygon.cubic_dilation
#print axioms ClockworkPolygon.dirichlet_mesh
#print axioms ClockworkPolygon.exists_cubic_mesh
#print axioms ClockworkPolygon.exists_cubic_mesh_transport
#print axioms ClockworkPolygon.even_mesh_reset
#print axioms ClockworkPolygon.even_mesh_rotor_and_reset
