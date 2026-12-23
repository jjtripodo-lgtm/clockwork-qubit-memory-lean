module

public import ClockworkRawLower
public import ClockworkStationary

@[expose] public section
namespace ClockworkPosterior
open ClockworkUpper
open scoped BigOperators

theorem raw_prefix_replay_of_full (q α:ℝ) (m N:ℕ)
    (μ:Fin m→ℝ) (K:ℕ→Fin m→Symbol→Fin m→ℝ)
    (hK1:∀ n s,∑ a,∑ u,K n s a u=1)
    (hFull:∀ w:Fin N→Symbol,(∑ s,μ s*ClockworkTransport.clockedLaw K (List.ofFn w) 0 s)=record q α N w) :
    ∀ w:List Symbol,w.length≤N →
       (∑ s,μ s*ClockworkTransport.clockedLaw K w 0 s)=
       ClockworkTransport.suffixFunctional (channel q α) mass w (v3 1 0 0) := by
  have hAtN : ∀ w:List Symbol,w.length=N→
      (∑ s,μ s*ClockworkTransport.clockedLaw K w 0 s)=ClockworkTransport.suffixFunctional (channel q α) mass w (v3 1 0 0) := by
    intro w hw
    let f:Fin N→Symbol:=fun i=>w.get (i.cast hw.symm)
    have hf:List.ofFn f=w := by
      apply List.ext_getElem (by simp [hw])
      intro j hj1 hj2
      rw [List.getElem_ofFn]
      rfl
    have h:=hFull f
    unfold record at h
    rwa [hf] at h
  have hSum : ∀ w i s,(∑ a:Symbol,ClockworkTransport.clockedLaw K (w++[a]) i s)=
      ClockworkTransport.clockedLaw K w i s := by
    intro w
    induction w with
    | nil=>
      intro i s
      simpa [ClockworkTransport.clockedLaw] using hK1 i s
    | cons b w ih=>
      intro i s
      simp only [List.cons_append,ClockworkTransport.clockedLaw]
      rw [Finset.sum_comm]
      simp_rw [←Finset.mul_sum,ih]
  have hAll : ∀ d (w:List Symbol),w.length+d=N→
      (∑ s,μ s*ClockworkTransport.clockedLaw K w 0 s)=ClockworkTransport.suffixFunctional (channel q α) mass w (v3 1 0 0) := by
    intro d
    induction d with
    | zero=>intro w hw;exact hAtN w (by simpa using hw)
    | succ d ih=>
      intro w hw
      have h (a:Symbol): (∑ s,μ s*ClockworkTransport.clockedLaw K (w++[a]) 0 s)=
        ClockworkTransport.suffixFunctional (channel q α) mass (w++[a]) (v3 1 0 0) := by
        apply ih
        simp only [List.length_append,List.length_cons,List.length_nil]
        omega
      have hs:=Finset.sum_congr (s₁:=Finset.univ) rfl (fun a _=>h a)
      rw [Finset.sum_comm] at hs
      simp_rw [←Finset.mul_sum,hSum,ClockworkUpper.last_symbol_consistency] at hs
      exact hs
  intro w hw
  exact hAll (N-w.length) w (by omega)

theorem exact_record_cubic_lower (q α γ:ℝ) (hq:0<q) (hq1:q<1) (hγ:0<γ)
    (hBA:∀ n:ℕ,0<n→∀ k:ℤ,γ/(n:ℝ)≤|(n:ℝ)*α-(k:ℝ)|)
    (m N:ℕ) (hm:0<m)
    (μ:Fin m→ℝ) (K:ℕ→Fin m→Symbol→Fin m→ℝ)
    (hμ:∀ s,0≤μ s) (hK:∀ n s a u,0≤K n s a u)
    (hK1:∀ n s,∑ a,∑ u,K n s a u=1)
    (hFull:∀ w:Fin N→Symbol,(∑ s,μ s*ClockworkTransport.clockedLaw K (List.ofFn w) 0 s)=record q α N w) :
    (N:ℝ)≤(24*(1000000*(12+(48/γ)^2))+26)*(m:ℝ)^3 :=
  exact_raw_cubic_lower q α γ hq hq1 hγ hBA m N hm μ K hμ hK (raw_prefix_replay_of_full q α m N μ K hK1 hFull)

#print axioms exact_record_cubic_lower

end ClockworkPosterior
