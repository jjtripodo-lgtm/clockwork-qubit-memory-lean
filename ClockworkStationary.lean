module

public import ClockworkExactUpper

@[expose] public section

namespace ClockworkUpper
open scoped BigOperators
open Real

theorem prep_sum : (∑ i : Fin 12, prep i) = v3 12 0 0 := by
  funext j
  fin_cases j
  · simp [prep,v3]
  · change (∑ i : Fin 12, (2/5:ℝ) * cos (prepareAngle i)) = 0
    rw [← Finset.mul_sum,prepare_cos_sum,mul_zero]
  · change (∑ i : Fin 12, (2/5:ℝ) * sin (prepareAngle i)) = 0
    rw [← Finset.mul_sum,prepare_sin_sum,mul_zero]

theorem readout_sum (v : V) : (∑ k, readout k v) = 12 * v 0 := by
  simp only [readout,LinearMap.sub_apply,LinearMap.smul_apply,smul_eq_mul,LinearMap.proj_apply]
  rw [Finset.sum_sub_distrib,Finset.sum_sub_distrib,← Finset.sum_mul,← Finset.sum_mul,
    prepare_cos_sum,prepare_sin_sum]
  simp

theorem reset_map_sum (q : ℝ) (v : V) :
    (∑ k : Fin 12, ∑ i : Fin 12, ((1-q)/144) • ((readout k).smulRight (prep i)) v) =
      (1-q) • v3 (v 0) 0 0 := by
  change (∑ k : Fin 12, ∑ i : Fin 12, ((1-q)/144) • (readout k v • prep i)) = _
  simp_rw [smul_smul, ← Finset.smul_sum, prep_sum]
  rw [← Finset.sum_smul,← Finset.mul_sum,readout_sum]
  funext j
  fin_cases j
  · change (((1-q)/144)*(12*v 0))*12 = (1-q)*v 0
    ring
  · simp [v3]
  · simp [v3]

theorem initial_stationary (q α : ℝ) :
    (∑ a : Symbol, channel q α a (v3 1 0 0)) = v3 1 0 0 := by
  rw [Fintype.sum_sum_type,Fintype.sum_prod_type]
  change (∑ a : Bool, channel q α (.inl a) (v3 1 0 0)) +
     (∑ k : Fin 12, ∑ i : Fin 12, ((1-q)/144) • ((readout k).smulRight (prep i)) (v3 1 0 0)) = _
  rw [reset_map_sum,Fintype.sum_bool]
  funext j
  fin_cases j <;> simp [channel,rotor,v3]

#print axioms initial_stationary

theorem mass_preserve (q α : ℝ) (v : V) :
    (∑ a : Symbol, mass (channel q α a v)) = mass v := by
  rw [← map_sum, Fintype.sum_sum_type,Fintype.sum_prod_type]
  change mass ((∑ a : Bool, channel q α (.inl a) v) +
     (∑ k : Fin 12, ∑ i : Fin 12, ((1-q)/144) • ((readout k).smulRight (prep i)) v)) = _
  rw [reset_map_sum,Fintype.sum_bool]
  simp [mass,channel,rotor,v3,Matrix.vecHead,Pi.smul_apply,smul_eq_mul]
  ring

/-- Summing over an unobserved first symbol gives the stationary suffix law. -/
theorem stationary_prefix (q α : ℝ) (w : List Symbol) :
    (∑ a : Symbol, ClockworkTransport.suffixFunctional (channel q α) mass (a::w) (v3 1 0 0)) =
      ClockworkTransport.suffixFunctional (channel q α) mass w (v3 1 0 0) := by
  simp only [ClockworkTransport.suffixFunctional,LinearMap.comp_apply]
  rw [← map_sum,initial_stationary]

/-- Summing over the last letter gives the exact shorter record law. -/
theorem last_symbol_consistency (q α : ℝ) :
    ∀ (w : List Symbol) (v : V),
      (∑ a : Symbol, ClockworkTransport.suffixFunctional (channel q α) mass (w++[a]) v) =
      ClockworkTransport.suffixFunctional (channel q α) mass w v := by
  intro w
  induction w with
  | nil => intro v; simpa [ClockworkTransport.suffixFunctional] using mass_preserve q α v
  | cons b w ih =>
    intro v
    simpa only [List.cons_append, ClockworkTransport.suffixFunctional,LinearMap.comp_apply] using ih ((channel q α b) v)

#print axioms mass_preserve
#print axioms stationary_prefix
#print axioms last_symbol_consistency

theorem record_mass_sum (q α : ℝ) :
    ∀ (n : ℕ) (v : V),
      (∑ w : Fin n → Symbol, ClockworkTransport.suffixFunctional
          (channel q α) mass (List.ofFn w) v) = mass v := by
  intro n
  induction n with
  | zero => intro v; simp [ClockworkTransport.suffixFunctional]
  | succ n ih =>
    intro v
    rw [← Equiv.sum_comp (Fin.consEquiv (fun _ : Fin (n+1) => Symbol)), Fintype.sum_prod_type]
    simp only [Fin.consEquiv_apply, List.ofFn_succ, Fin.cons_zero, Fin.cons_succ,
      ClockworkTransport.suffixFunctional,LinearMap.comp_apply]
    simp_rw [ih]
    exact mass_preserve q α v

theorem generator_word_nonnegative {I : Type*} [Fintype I] (N : ℕ)
    (K : ℕ → I → Symbol → I → ℝ)
    (hK : ∀ t<N, ∀ i a j, 0 ≤ K t i a j) :
    ∀ (w : List Symbol) (t : ℕ) (i : I), t+w.length ≤ N →
      0 ≤ ClockworkTransport.clockedLaw K w t i := by
  intro w
  induction w with
  | nil => intro t i _; norm_num [ClockworkTransport.clockedLaw]
  | cons a w ih =>
    intro t i h
    simp only [ClockworkTransport.clockedLaw]
    exact Finset.sum_nonneg (fun j _ => mul_nonneg (hK t (by simp at h; omega) i a j)
      (ih _ _ (by simp at h; omega)))

theorem true_word_nonnegative (q α γ : ℝ)
    (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (hγ : 0 < γ)
    (hBA : ∀ v : ℕ, 0 < v → ∀ k : ℤ, γ/(v:ℝ) ≤ |(v:ℝ)*α-(k:ℝ)|)
    (w : List Symbol) :
    0 ≤ ClockworkTransport.suffixFunctional (channel q α) mass w (v3 1 0 0) := by
  obtain ⟨C,_,hC⟩ := exact_upper_cubic_order q α γ hq0 hq1 hγ hBA
  let N := max w.length 1
  obtain ⟨m,_,_,K,μ,hK,_,hμ,_,hLaw⟩ := hC N (by dsimp [N]; omega)
  rw [← hLaw w (le_max_left _ _)]
  exact Finset.sum_nonneg (fun j _ => mul_nonneg (hμ j)
    (generator_word_nonnegative N K hK w 0 j (by simp [N])))

#print axioms record_mass_sum
#print axioms true_word_nonnegative
end ClockworkUpper
