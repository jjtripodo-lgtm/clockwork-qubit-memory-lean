module

public import ClockworkExactRecordLower
public import ClockworkFixedUpper
public import ClockworkAllCuts
public import ClockworkInstrumentValidation
public import ClockworkGolden
public import ClockworkStatement

@[expose] public section

namespace ClockworkHeadline
open ClockworkUpper ClockworkTransport ClockworkCohorts
open scoped BigOperators



noncomputable def extendK {I : Type*} [DecidableEq I]
    (N : ℕ) (K : ℕ → I → Symbol → I → ℝ) : ℕ → I → Symbol → I → ℝ :=
  fun t i a j => if t<N then K t i a j else if a=(Sum.inl false : Symbol) ∧ j=i then 1 else 0

theorem extendK_generator {I : Type*} [Fintype I] [DecidableEq I]
    (N : ℕ) (K : ℕ → I → Symbol → I → ℝ) (μ : I → ℝ)
    (h0 : ∀ t<N,∀ i a j,0≤K t i a j) (h1 : ∀ t<N,∀ i,∑ a,∑ j,K t i a j=1)
    (hμ : ∀ i,0≤μ i) (hm : ∑ i,μ i=1) : IsGenerator (extendK N K) μ := by
  refine ⟨?_,?_,hμ,hm⟩
  · intro t i a j
    by_cases h:t<N
    · simpa [extendK,h] using h0 t h i a j
    · simp [extendK,h]
      split <;> norm_num
  · intro t i
    by_cases h:t<N
    · simpa [extendK,h] using h1 t h i
    · simp [extendK,h,ite_and]

theorem extendK_law {I : Type*} [Fintype I] [DecidableEq I]
    (N : ℕ) (K : ℕ → I → Symbol → I → ℝ) (w : List Symbol) (t : ℕ) (i : I)
    (h : t+w.length≤N) : clockedLaw (extendK N K) w t i=clockedLaw K w t i := by
  induction w generalizing t i with
  | nil => rfl
  | cons a w ih =>
    simp only [clockedLaw]
    apply Finset.sum_congr rfl
    intro j _
    rw [show extendK N K t i a j=K t i a j by
      have ht:t<N := by simp at h; omega
      simp [extendK,ht]]
    rw [ih (t+1) j (by simp at h; omega)]

theorem law_relabel {I J : Type*} [Fintype I] [Fintype J] (e : I ≃ J)
    (K : ℕ → I → Symbol → I → ℝ) (w : List Symbol) (t : ℕ) (i : I) :
    clockedLaw (fun t j a k => K t (e.symm j) a (e.symm k)) w t (e i) = clockedLaw K w t i := by
  induction w generalizing t i with
  | nil => rfl
  | cons a w ih =>
    simp only [clockedLaw,Equiv.symm_apply_apply]
    rw [← e.sum_comp]
    apply Finset.sum_congr rfl
    intro j _
    rw [Equiv.symm_apply_apply,ih]

theorem mixture_relabel {I J : Type*} [Fintype I] [Fintype J] (e : I ≃ J)
    (K : ℕ → I → Symbol → I → ℝ) (μ : I→ℝ) (N : ℕ) (w : Fin N→Symbol) :
    mixtureLaw (fun t j a k => K t (e.symm j) a (e.symm k)) (fun j=>μ (e.symm j)) N w =
    mixtureLaw K μ N w := by
  unfold mixtureLaw
  rw [← e.sum_comp]
  apply Finset.sum_congr rfl
  intro j _
  simp only [Equiv.symm_apply_apply,law_relabel]

theorem generator_relabel {I J : Type*} [Fintype I] [Fintype J] (e : I ≃ J)
    (K : ℕ → I → Symbol → I → ℝ) (μ : I→ℝ) (h : IsGenerator K μ) :
    IsGenerator (fun t j a k=>K t (e.symm j) a (e.symm k)) (fun j=>μ (e.symm j)) := by
  refine ⟨fun t i a j => h.1 _ _ _ _,?_,fun i=>h.2.2.1 _,?_⟩
  · intro t i
    simp_rw [← e.sum_comp]
    simp only [Equiv.symm_apply_apply]
    exact h.2.1 t (e.symm i)
  · rw [← e.sum_comp]
    simpa using h.2.2.2




theorem bad_approx : ∀ v : ℕ,0<v→∀ k : ℤ,(1/3:ℝ)/(v:ℝ)≤|(v:ℝ)*α-(k:ℝ)| := by
  intro v hv k
  have H:=ClockworkGolden.golden_badly_approximable v hv k
  unfold α
  convert H using 1; ring

theorem exact_width_upper : ∃ C : ℝ,0<C ∧ ∀ N : ℕ,0<N→
    ∃ m : ℕ,0<m ∧ (m:ℝ)^3≤C*N ∧ ExactWidth m N := by
  obtain ⟨C,hC,hE⟩ := exact_upper_cubic_order q α (1/3) (by unfold q;norm_num) (by unfold q;norm_num) (by norm_num) bad_approx
  refine ⟨C,hC,?_⟩
  intro N hN
  obtain ⟨m,hm,hcap,K,μ,h0,h1,hμ,hmass,hE⟩:=hE N hN
  refine ⟨2*m,by omega,by exact_mod_cast hcap,extendK N K,μ,extendK_generator N K μ h0 h1 hμ hmass,?_⟩
  intro w
  unfold mixtureLaw P record
  simp_rw [extendK_law N K (List.ofFn w) 0 _ (by simp)]
  exact hE (List.ofFn w) (by simp)

theorem exact_width_lower : ∃ C : ℝ,0<C ∧ ∀ m N:ℕ,ExactWidth m N→(N:ℝ)≤C*(m:ℝ)^3 := by
  refine ⟨24*(1000000*(12+(48/(1/3:ℝ))^2))+26,by norm_num,?_⟩
  intro m N H
  obtain ⟨K,μ,h,hEq⟩ := H
  have hm:0<m := by
    by_contra hm
    have : m=0 := by omega
    subst m
    simpa using h.2.2.2
  exact ClockworkPosterior.exact_record_cubic_lower q α (1/3) (by unfold q;norm_num) (by unfold q;norm_num) (by norm_num) bad_approx m N hm μ K h.2.2.1 h.1 h.2.1 hEq

theorem approx_width_upper (ε : ℝ) (hε0:0<ε) (hε1:ε<1) :
    ∃ C : ℝ,0<C ∧ ∀ N : ℕ,0<N→∃ m : ℕ,0<m ∧ (m:ℝ)^3≤C*Real.log ((N:ℝ)+2) ∧ ApproxWidth ε m N := by
  obtain ⟨C,hC,hE⟩ := fixed_upper_log_order q α (1/3) ε (by unfold q;norm_num) (by unfold q;norm_num) (by norm_num) hε0 hε1 bad_approx
  refine ⟨C,hC,?_⟩
  intro N hN
  obtain ⟨m,hm,hcap,K,μ,h0,h1,hμ,hmass,hTV⟩:=hE N hN
  let e : (Bool × Fin (2*m)) ≃ Fin (4*m) := (Fintype.equivFin _).trans (finCongr (by simp; omega))
  refine ⟨4*m,by omega,by exact_mod_cast hcap,_,_,generator_relabel e K μ ⟨h0,h1,hμ,hmass⟩,?_⟩
  simp_rw [mixture_relabel]
  exact hTV

#print axioms exact_width_upper
#print axioms exact_width_lower
#print axioms approx_width_upper
end ClockworkHeadline
