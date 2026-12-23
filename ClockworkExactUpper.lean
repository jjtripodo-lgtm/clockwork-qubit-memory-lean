module

public import ClockworkPolygon
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import ClockworkStatement

@[expose] public section

namespace ClockworkTransport

open scoped BigOperators

variable {A I V : Type*} [Fintype I] [AddCommGroup V] [Module ℝ V]



/-- Exact finite-horizon replay via vertex transport, without hypotheses
on the competitor or numerical approximation. -/
theorem suffix_transport
    (N : ℕ)
    (M : A → V →ₗ[ℝ] V) (mass : V →ₗ[ℝ] ℝ)
    (state : ℕ → I → V) (K : ℕ → I → A → I → ℝ)
    (hnorm : ∀ t ≤ N, ∀ i, mass (state t i) = 1)
    (htransport : ∀ t < N, ∀ i a,
      ∑ j, K t i a j • state (t+1) j = M a (state t i)) :
    ∀ w t i, t+w.length ≤ N →
      clockedLaw K w t i = suffixFunctional M mass w (state t i) := by
  intro w
  induction w with
  | nil =>
    intro t i ht
    simp [clockedLaw, suffixFunctional, hnorm t (by simpa using ht) i]
  | cons a w ih =>
    intro t i ht
    have hT : t < N := by simp at ht; omega
    have hW : t+1+w.length ≤ N := by simp at ht; omega
    rw [clockedLaw]
    simp_rw [ih (t+1) _ hW]
    change (∑ j, K t i a j * suffixFunctional M mass w (state (t+1) j)) =
      suffixFunctional M mass w (M a (state t i))
    simp_rw [← smul_eq_mul, ← map_smul]
    rw [← map_sum, htransport t hT]

theorem finite_record_transport
    (N : ℕ)
    (M : A → V →ₗ[ℝ] V) (mass : V →ₗ[ℝ] ℝ)
    (state : ℕ → I → V) (K : ℕ → I → A → I → ℝ)
    (μ : I → ℝ) (initial : V)
    (hnorm : ∀ t ≤ N, ∀ i, mass (state t i) = 1)
    (htransport : ∀ t < N, ∀ i a,
      ∑ j, K t i a j • state (t+1) j = M a (state t i))
    (hinit : ∑ j, μ j • state 0 j = initial) :
    ∀ w, w.length ≤ N →
      (∑ i, μ i * clockedLaw K w 0 i) = suffixFunctional M mass w initial := by
  intro w hw
  simp_rw [suffix_transport N M mass state K hnorm htransport w 0 _ (by simpa)]
  simp_rw [← smul_eq_mul, ← map_smul]
  rw [← map_sum, hinit]

end ClockworkTransport
#print axioms ClockworkTransport.finite_record_transport

namespace ClockworkUpper
open scoped BigOperators
open Real

theorem prepare_cos_sum : ∑ k : Fin 12, cos (prepareAngle k) = 0 := by
  change (∑ k : Fin (6+6), cos (prepareAngle k)) = 0
  rw [Fin.sum_univ_add]
  -- The second half is obtained by adding π to the first.
  have h (i : Fin 6) : prepareAngle (Fin.natAdd 6 i) = prepareAngle (Fin.castAdd 6 i)+π := by
    simp [prepareAngle]
    ring
  simp_rw [h, cos_add_pi]
  rw [Finset.sum_neg_distrib]
  ring

theorem prepare_sin_sum : ∑ k : Fin 12, sin (prepareAngle k) = 0 := by
  change (∑ k : Fin (6+6), sin (prepareAngle k)) = 0
  rw [Fin.sum_univ_add]
  have h (i : Fin 6) : prepareAngle (Fin.natAdd 6 i) = prepareAngle (Fin.castAdd 6 i)+π := by
    simp [prepareAngle]
    ring
  simp_rw [h, sin_add_pi]
  rw [Finset.sum_neg_distrib]
  ring

noncomputable def radius (c : ℝ) (t : ℕ) : ℝ := c^t / 2
noncomputable def vertex (m : ℕ) (c : ℝ) (t : ℕ) (j : Fin (2*m)) : V :=
  v3 1 (radius c t * cos ((j.val:ℝ)*ClockworkPolygon.mesh (2*m)))
    (radius c t * sin ((j.val:ℝ)*ClockworkPolygon.mesh (2*m)))

theorem radius_succ (c : ℝ) (t : ℕ) : radius c (t+1)=c*radius c t := by
  simp [radius,pow_succ]
  ring

theorem radius_lower (c : ℝ) (hc : 1 ≤ c) (t : ℕ) : 1/2 ≤ radius c t := by
  unfold radius
  have h := one_le_pow₀ hc (n := t)
  linarith

theorem radius_upper (c : ℝ) (hc : 1 ≤ c) (N t : ℕ) (ht : t≤N) (hpow : c^N ≤ 2) :
    radius c t ≤ 1 := by
  unfold radius
  have hh := (pow_le_pow_right₀ hc ht).trans hpow
  linarith

theorem vertex_readout (m : ℕ) (c : ℝ) (t : ℕ) (j : Fin (2*m)) (k : Fin 12) :
    readout k (vertex m c t j) =
    1-radius c t*cos ((j.val:ℝ)*ClockworkPolygon.mesh (2*m)-prepareAngle k) := by
  simp [readout,vertex,v3,cos_sub]
  ring

theorem vertex_readout_nonneg (m : ℕ) (c : ℝ) (t : ℕ) (j : Fin (2*m)) (k : Fin 12)
    (hr0 : 0 ≤ radius c t) (hr1 : radius c t ≤ 1) :
    0 ≤ readout k (vertex m c t j) := by
  rw [vertex_readout]
  have h := mul_le_mul_of_nonneg_left (cos_le_one ((j.val:ℝ)*ClockworkPolygon.mesh (2*m)-prepareAngle k)) hr0
  linarith

theorem vertex_readout_sum (m : ℕ) (c : ℝ) (t : ℕ) (j : Fin (2*m)) :
    ∑ k : Fin 12, readout k (vertex m c t j) = 12 := by
  simp only [readout,LinearMap.sub_apply,LinearMap.smul_apply,smul_eq_mul,
    LinearMap.proj_apply,vertex,v3,Matrix.cons_val_zero,Matrix.cons_val_one,
    Matrix.cons_val_two]
  rw [Finset.sum_sub_distrib,Finset.sum_sub_distrib,← Finset.sum_mul,← Finset.sum_mul,
    prepare_cos_sum,prepare_sin_sum]
  simp

end ClockworkUpper

namespace ClockworkUpper
open Real
open scoped BigOperators

theorem weighted_vertex (m : ℕ) (c : ℝ) (t : ℕ) (w : Fin (2*m) → ℝ) :
    (∑ j, w j • vertex m c t j) =
      v3 (∑ j,w j)
        (radius c t * ∑ j,w j*cos ((j.val:ℝ)*ClockworkPolygon.mesh (2*m)))
        (radius c t * ∑ j,w j*sin ((j.val:ℝ)*ClockworkPolygon.mesh (2*m))) := by
  funext i
  fin_cases i
  · simp [vertex,v3,Finset.sum_apply,smul_eq_mul]
  · simp [vertex,v3,Finset.sum_apply,smul_eq_mul,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    ring
  · simp [vertex,v3,Finset.sum_apply,smul_eq_mul,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    ring

theorem scale_weights (m : ℕ) (c : ℝ) (t : ℕ) (e : ℝ) (w : Fin (2*m) → ℝ) :
    (∑ j,(e*w j) • vertex m c t j) = e • ∑ j,w j • vertex m c t j := by
  simp [Finset.smul_sum,smul_smul]

theorem exact_upper_from_geometry
    (q α c : ℝ) (N m : ℕ)
    (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (hc : 1 ≤ c) (hpow : c^N ≤ 2)
    (W : Fin (2*m) → Fin (2*m) → ℝ)
    (hW0 : ∀ j k, 0 ≤ W j k) (hW1 : ∀ j, ∑ k,W j k=1)
    (hWC : ∀ j, cos ((j.val:ℝ)*ClockworkPolygon.mesh (2*m)+2*π*α) =
      c*(∑ k,W j k*cos ((k.val:ℝ)*ClockworkPolygon.mesh (2*m))))
    (hWS : ∀ j, sin ((j.val:ℝ)*ClockworkPolygon.mesh (2*m)+2*π*α) =
      c*(∑ k,W j k*sin ((k.val:ℝ)*ClockworkPolygon.mesh (2*m))))
    (hReset : ∀ t θ : ℝ, 0 ≤ t → t ≤ 4/5 →
        ∃ w : Fin (2*m) → ℝ, (∀ j, 0 ≤ w j) ∧ (∑ j, w j)=1 ∧
          (∑ j,w j*cos ((j.val:ℝ)*ClockworkPolygon.mesh (2*m)))=t*cos θ ∧
          (∑ j,w j*sin ((j.val:ℝ)*ClockworkPolygon.mesh (2*m)))=t*sin θ) :
    ∃ K : ℕ → Fin (2*m) → Symbol → Fin (2*m) → ℝ, ∃ μ : Fin (2*m) → ℝ,
      (∀ t<N, ∀ j a k, 0 ≤ K t j a k) ∧
      (∀ t<N, ∀ j, ∑ a, ∑ k, K t j a k=1) ∧
      (∀ j, 0 ≤ μ j) ∧ (∑ j, μ j=1) ∧
      ∀ w : List Symbol, w.length ≤ N →
        (∑ j, μ j * ClockworkTransport.clockedLaw K w 0 j) =
          ClockworkTransport.suffixFunctional (channel q α) mass w (v3 1 0 0) := by
  classical
  have hcpos : 0 < c := by linarith
  obtain ⟨z,hz0,hz1,hzC,hzS⟩ := hReset 0 0 (by norm_num) (by norm_num)
  simp at hzC hzS
  have hrel (t : ℕ) : 0 ≤ (2/5)/radius c (t+1) ∧ (2/5)/radius c (t+1) ≤ 4/5 := by
    have hR := radius_lower c hc (t+1)
    have hR0 : 0 < radius c (t+1) := by linarith
    refine ⟨by positivity,(div_le_iff₀ hR0).mpr ?_⟩
    linarith
  choose rwgt hr0 hr1 hrC hrS using fun t : ℕ => fun i : Fin 12 =>
    hReset ((2/5)/radius c (t+1)) (prepareAngle i) (hrel t).1 (hrel t).2
  let IW : Fin (2*m) → Fin (2*m) → ℝ :=
    fun i j => (if j=i then 1/c else 0)+(1-1/c)*z j
  have hIc : 1/c ≤ 1 := (div_le_one hcpos).mpr hc
  have hI0 (i j : Fin (2*m)) : 0 ≤ IW i j := by
    dsimp [IW]
    split_ifs
    · exact add_nonneg (by positivity) (mul_nonneg (sub_nonneg.mpr hIc) (hz0 j))
    · exact add_nonneg (by norm_num) (mul_nonneg (sub_nonneg.mpr hIc) (hz0 j))
  have hIweighted (i : Fin (2*m)) (F : Fin (2*m)→ℝ) :
      (∑ j,IW i j*F j)=1/c*F i+(1-1/c)*(∑ j,z j*F j) := by
    simp [IW,add_mul,ite_mul,Finset.sum_add_distrib,mul_assoc,Finset.mul_sum]
  have hI1 (i : Fin (2*m)) : ∑ j,IW i j=1 := by
    have h := hIweighted i (fun _ => 1)
    simp [hz1] at h
    linarith
  have hIC (i : Fin (2*m)) :
      ∑ j,IW i j*cos ((j.val:ℝ)*ClockworkPolygon.mesh (2*m)) =
        cos ((i.val:ℝ)*ClockworkPolygon.mesh (2*m))/c := by
    rw [hIweighted,hzC]
    ring
  have hIS (i : Fin (2*m)) :
      ∑ j,IW i j*sin ((j.val:ℝ)*ClockworkPolygon.mesh (2*m)) =
        sin ((i.val:ℝ)*ClockworkPolygon.mesh (2*m))/c := by
    rw [hIweighted,hzS]
    ring
  have hIdle (t : ℕ) (i : Fin (2*m)) :
      ∑ j,IW i j • vertex m c (t+1) j = vertex m c t i := by
    rw [weighted_vertex,hI1,hIC,hIS,radius_succ]
    unfold vertex
    congr 1 <;> field_simp
  have hRotor (t : ℕ) (i : Fin (2*m)) :
      ∑ j,W i j • vertex m c (t+1) j = rotor α (vertex m c t i) := by
    rw [weighted_vertex,hW1,radius_succ]
    have hC : c * radius c t * (∑ k,W i k*cos ((k.val:ℝ)*ClockworkPolygon.mesh (2*m))) =
        radius c t*cos ((i.val:ℝ)*ClockworkPolygon.mesh (2*m)+2*π*α) := by
      rw [hWC i]
      ring
    have hS : c * radius c t * (∑ k,W i k*sin ((k.val:ℝ)*ClockworkPolygon.mesh (2*m))) =
        radius c t*sin ((i.val:ℝ)*ClockworkPolygon.mesh (2*m)+2*π*α) := by
      rw [hWS i]
      ring
    rw [hC,hS]
    funext d
    fin_cases d <;> simp [rotor,vertex,v3,cos_add,sin_add] <;> ring
  have hRst (t : ℕ) (i : Fin 12) :
      ∑ j,rwgt t i j • vertex m c (t+1) j = prep i := by
    rw [weighted_vertex,hr1,hrC,hrS]
    unfold prep
    have hR0 : radius c (t+1) ≠ 0 := by
      have := radius_lower c hc (t+1)
      linarith
    congr 1 <;> field_simp
  let K : ℕ → Fin (2*m) → Symbol → Fin (2*m) → ℝ := fun t i a j =>
    match a with
    | .inl false => q/2*IW i j
    | .inl true => q/2*W i j
    | .inr (k,r) => ((1-q)/144*readout k (vertex m c t i))*rwgt t r j
  have hK0 (t : ℕ) (ht : t<N) (i : Fin (2*m)) (a : Symbol) (j : Fin (2*m)) :
      0 ≤ K t i a j := by
    rcases a with b|⟨k,r⟩
    · cases b
      · exact mul_nonneg (by positivity) (hI0 i j)
      · exact mul_nonneg (by positivity) (hW0 i j)
    · have hR0 : 0 ≤ radius c t := by have := radius_lower c hc t; linarith
      have hR1 := radius_upper c hc N t (by omega) hpow
      exact mul_nonneg (mul_nonneg (by linarith) (vertex_readout_nonneg m c t i k hR0 hR1)) (hr0 t r j)
  have hKIdle (t : ℕ) (i : Fin (2*m)) : (∑ j, K t i (.inl false) j) = q/2 := by
    simp [K,← Finset.mul_sum,hI1]
  have hKTurn (t : ℕ) (i : Fin (2*m)) : (∑ j, K t i (.inl true) j) = q/2 := by
    simp [K,← Finset.mul_sum,hW1]
  have hKRst (t : ℕ) (i : Fin (2*m)) (k r : Fin 12) :
      (∑ j, K t i (.inr (k,r)) j) = (1-q)/144*readout k (vertex m c t i) := by
    simp [K,← Finset.mul_sum,hr1]
  have hK1 (t : ℕ) (i : Fin (2*m)) : ∑ a,∑ j,K t i a j=1 := by
    rw [Fintype.sum_sum_type,Fintype.sum_prod_type]
    simp_rw [hKRst]
    have h : (∑ b : Bool, ∑ j, K t i (.inl b) j)=q := by
      rw [Fintype.sum_bool,hKIdle t i,hKTurn t i]
      ring
    rw [h]
    simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
    simp_rw [← mul_assoc]
    rw [← Finset.mul_sum,vertex_readout_sum]
    ring
  have hTrans (t : ℕ) (_ : t<N) (i : Fin (2*m)) (a : Symbol) :
      ∑ j, K t i a j • vertex m c (t+1) j = channel q α a (vertex m c t i) := by
    rcases a with b|⟨k,r⟩
    · cases b
      · change (∑ j,(q/2*IW i j) • vertex m c (t+1) j)=_
        rw [scale_weights,hIdle]
        simp [channel]
      · change (∑ j,(q/2*W i j) • vertex m c (t+1) j)=_
        rw [scale_weights,hRotor]
        simp [channel]
    · change (∑ j,((1-q)/144*readout k (vertex m c t i)*rwgt t r j) • vertex m c (t+1) j)=_
      rw [scale_weights,hRst]
      simp [channel,smul_smul]
  have hMass (t : ℕ) (_ : t≤N) (i : Fin (2*m)) : mass (vertex m c t i)=1 := by
    simp [mass,vertex,v3]
  have hInit : (∑ j,z j • vertex m c 0 j)=v3 1 0 0 := by
    rw [weighted_vertex,hz1,hzC,hzS]
    simp
  exact ⟨K,z,hK0,fun t _ i => hK1 t i,hz0,hz1,
    ClockworkTransport.finite_record_transport N (channel q α) mass (vertex m c) K z
      (v3 1 0 0) hMass hTrans hInit⟩

end ClockworkUpper

namespace ClockworkUpper
open Real

theorem dilation_power_aux (d : ℝ) (hd : 0 ≤ d) (N : ℕ) :
    (1+d)^N * (1-(N:ℝ)*d) ≤ 1 := by
  induction N with
  | zero => simp
  | succ n ih =>
    rw [pow_succ,Nat.cast_succ,mul_assoc]
    have h : (1+d)*(1-((n:ℝ)+1)*d) ≤ 1-(n:ℝ)*d := by
      have hsq : 0 ≤ ((n:ℝ)+1)*d^2 := by positivity
      nlinarith only [hsq]
    exact (mul_le_mul_of_nonneg_left h (by positivity)).trans ih

theorem dilation_power (d : ℝ) (hd : 0 ≤ d) (N : ℕ)
    (hN : (N:ℝ)*d ≤ 1/2) : (1+d)^N ≤ 2 := by
  have h := dilation_power_aux d hd N
  have hh : (1/2:ℝ) ≤ 1-(N:ℝ)*d := by linarith
  have hb := (mul_le_mul_of_nonneg_left hh (show 0 ≤ (1+d)^N by positivity)).trans h
  linarith

end ClockworkUpper

namespace ClockworkUpper
open Real
open scoped BigOperators

/-- Literal finite exact generator for the twelve-preparation stationary
planar record, with at most 2Q labels, no postselection and no approximate
retention. All used stochastic rows and every word of length ≤N are checked. -/
theorem exact_upper_with_Q (q α γ : ℝ) (N Q : ℕ)
    (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (hγ : 0 < γ) (hQ : 2 ≤ Q)
    (hQγ : 6 ≤ γ*(Q:ℝ))
    (hbudget : 8*π^2*(N:ℝ) ≤ γ^2*(Q:ℝ)^3)
    (hBA : ∀ v : ℕ, 0 < v → ∀ k : ℤ, γ/(v:ℝ) ≤ |(v:ℝ)*α-(k:ℝ)|) :
    ∃ m : ℕ, 3 ≤ m ∧ m ≤ Q ∧
      ∃ K : ℕ → Fin (2*m) → Symbol → Fin (2*m) → ℝ, ∃ μ : Fin (2*m) → ℝ,
        (∀ t<N, ∀ j a k, 0 ≤ K t j a k) ∧
        (∀ t<N, ∀ j, ∑ a,∑ k,K t j a k=1) ∧
        (∀ j, 0 ≤ μ j) ∧ (∑ j,μ j=1) ∧
        ∀ w : List Symbol, w.length ≤ N →
          (∑ j,μ j * ClockworkTransport.clockedLaw K w 0 j) =
          ClockworkTransport.suffixFunctional (channel q α) mass w (v3 1 0 0) := by
  obtain ⟨m,hm,hmQ,c,hc,hcb,⟨W,hW0,hW1,hWC,hWS⟩,hReset⟩ :=
    ClockworkPolygon.even_mesh_rotor_and_reset α γ Q hQ hγ hQγ hBA
  let d := 4*π^2/(γ^2*(Q:ℝ)^3)
  have hden : 0 < γ^2*(Q:ℝ)^3 := by positivity
  have hd : 0 ≤ d := by positivity
  have hN : (N:ℝ)*d ≤ 1/2 := by
    dsimp [d]
    rw [← mul_div_assoc]
    apply (div_le_iff₀ hden).mpr
    linarith only [hbudget]
  have hp := dilation_power d hd N hN
  have hcN : c^N ≤ 2 := (pow_le_pow_left₀ (by linarith) hcb N).trans hp
  exact ⟨m,hm,hmQ,exact_upper_from_geometry q α c N m hq0 hq1 hc hcN W hW0 hW1 hWC hWS hReset⟩

end ClockworkUpper
#print axioms ClockworkUpper.exact_upper_with_Q

namespace ClockworkUpper
open Real
open scoped BigOperators

/-- Uniform cubic counting version of the exact upper asymptotic rate:
the actual number of labels cubed is at most C N for all N≥1. This avoids
requiring a real cube-root API or identifying an optimal generator. -/
theorem exact_upper_cubic_order (q α γ : ℝ)
    (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (hγ : 0 < γ)
    (hBA : ∀ v : ℕ, 0 < v → ∀ k : ℤ, γ/(v:ℝ) ≤ |(v:ℝ)*α-(k:ℝ)|) :
    ∃ C : ℝ, 0 < C ∧ ∀ N : ℕ, 0 < N →
      ∃ m : ℕ, 3 ≤ m ∧ (2*(m:ℝ))^3 ≤ C*(N:ℝ) ∧
      ∃ K : ℕ → Fin (2*m) → Symbol → Fin (2*m) → ℝ, ∃ μ : Fin (2*m) → ℝ,
        (∀ t<N, ∀ j a k, 0 ≤ K t j a k) ∧
        (∀ t<N, ∀ j, ∑ a,∑ k,K t j a k=1) ∧
        (∀ j, 0 ≤ μ j) ∧ (∑ j,μ j=1) ∧
        ∀ w : List Symbol, w.length ≤ N →
          (∑ j,μ j * ClockworkTransport.clockedLaw K w 0 j) =
          ClockworkTransport.suffixFunctional (channel q α) mass w (v3 1 0 0) := by
  classical
  obtain ⟨B₀,hB₀⟩ := exists_nat_ge (6/γ)
  let B : ℕ := max B₀ 2
  have hB2 : 2 ≤ B := le_max_right _ _
  have hBγ : 6 ≤ γ*(B:ℝ) := by
    have h : 6/γ ≤ (B:ℝ) := hB₀.trans (by exact_mod_cast (le_max_left B₀ 2))
    have hh := (div_le_iff₀ hγ).mp h
    linarith
  let C := max (8*(B:ℝ)^3) (512*π^2/γ^2)
  have hC : 0 < C := lt_of_lt_of_le (by positivity) (le_max_left _ _)
  refine ⟨C,hC,fun N hN => ?_⟩
  have hNR : (1:ℝ) ≤ (N:ℝ) := by exact_mod_cast hN
  obtain ⟨s,hs⟩ := exists_nat_ge (8*π^2*(N:ℝ)/γ^2)
  let S := max s B
  have hS2 : 2 ≤ S := hB2.trans (le_max_right _ _)
  have hS1 : (1:ℝ) ≤ (S:ℝ) := by exact_mod_cast (show 1 ≤ S by omega)
  have hS : 8*π^2*(N:ℝ) ≤ γ^2*(S:ℝ)^3 := by
    have hs' : 8*π^2*(N:ℝ)/γ^2 ≤ (S:ℝ) := hs.trans (by exact_mod_cast (le_max_left s B))
    have h₁ := (div_le_iff₀ (show 0 < γ^2 by positivity)).mp hs'
    have h₂ : (S:ℝ) ≤ (S:ℝ)^3 := by nlinarith only [sq_nonneg ((S:ℝ)-1),mul_le_mul_of_nonneg_left hS1 (show 0 ≤ (S:ℝ)^2 by positivity),mul_le_mul_of_nonneg_left hS1 (show 0 ≤ (S:ℝ) by positivity)]
    have h₃ := mul_le_mul_of_nonneg_left h₂ (show 0 ≤ γ^2 by positivity)
    linarith
  have hEx : ∃ Q : ℕ, B ≤ Q ∧ 8*π^2*(N:ℝ) ≤ γ^2*(Q:ℝ)^3 :=
    ⟨S,le_max_right _ _,hS⟩
  let Q := Nat.find hEx
  have hQB : B ≤ Q := (Nat.find_spec hEx).1
  have hQbudget : 8*π^2*(N:ℝ) ≤ γ^2*(Q:ℝ)^3 := (Nat.find_spec hEx).2
  have hQ2 : 2 ≤ Q := hB2.trans hQB
  have hQγ : 6 ≤ γ*(Q:ℝ) :=
    hBγ.trans (mul_le_mul_of_nonneg_left (by exact_mod_cast hQB) hγ.le)
  have hQbound : 8*(Q:ℝ)^3 ≤ C*(N:ℝ) := by
    by_cases he : Q=B
    · rw [he]
      exact (le_max_left _ _).trans (by nlinarith only [mul_le_mul_of_nonneg_left hNR hC.le])
    · have hQlt : B < Q := lt_of_le_of_ne hQB (Ne.symm he)
      have hprev : B ≤ Q-1 := by omega
      have hnot : ¬ (B ≤ Q-1 ∧ 8*π^2*(N:ℝ) ≤ γ^2*((Q-1:ℕ):ℝ)^3) :=
        Nat.find_min hEx (show Q-1<Q by omega)
      have hstrict : γ^2*((Q-1:ℕ):ℝ)^3 < 8*π^2*(N:ℝ) :=
        lt_of_not_ge (fun h => hnot ⟨hprev,h⟩)
      have hprevR : 0 ≤ ((Q-1:ℕ):ℝ) := by positivity
      have hqR : (Q:ℝ) ≤ 2*((Q-1:ℕ):ℝ) := by
        exact_mod_cast (show Q ≤ 2*(Q-1) by omega)
      have hcube := pow_le_pow_left₀ (show 0 ≤ (Q:ℝ) by positivity) hqR 3
      have hsB : ((Q-1:ℕ):ℝ)^3 ≤ (8*π^2*(N:ℝ))/γ^2 := by
        apply (le_div_iff₀ (show 0 < γ^2 by positivity)).mpr
        linarith
      have h8 := mul_le_mul_of_nonneg_left hsB (show 0 ≤ (64:ℝ) by norm_num)
      calc
        _ ≤ 64*((Q-1:ℕ):ℝ)^3 := by linarith only [hcube]
        _ ≤ (512*π^2/γ^2)*(N:ℝ) := by
          convert h8 using 1; ring
        _ ≤ C*(N:ℝ) := mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)
  obtain ⟨m,hm,hmQ,K,μ,hK0,hK1,hμ0,hμ1,heq⟩ :=
    exact_upper_with_Q q α γ N Q hq0 hq1 hγ hQ2 hQγ hQbudget hBA
  have hmBound := pow_le_pow_left₀ (show 0 ≤ (m:ℝ) by positivity) (show (m:ℝ)≤Q by exact_mod_cast hmQ) 3
  refine ⟨m,hm,?_,K,μ,hK0,hK1,hμ0,hμ1,heq⟩
  have := mul_le_mul_of_nonneg_left hmBound (show 0 ≤ (8:ℝ) by norm_num)
  nlinarith only [this,hQbound]

end ClockworkUpper
#print axioms ClockworkUpper.exact_upper_cubic_order
