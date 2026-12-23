module

public import ClockworkActualRepeat
public import ClockworkTail

@[expose] public section
namespace ClockworkPrefix
open ClockworkUpper ClockworkTransport
open scoped BigOperators
theorem actual_full_record_tv (q α γ : ℝ) (hq : 0<q) (hq1 : q<1) (hγ : 0<γ)
    (hBA : ∀ v : ℕ,0<v → ∀ k : ℤ,γ/(v:ℝ)≤|(v:ℝ)*α-(k:ℝ)|)
    (m M N : ℕ) (hm : 0<m)
    (hLong : 1000000*(12+(48/γ)^2)*(m:ℝ)^2<(M:ℝ))
    (μ : Fin m → ℝ) (K : ℕ → Fin m → Symbol → Fin m → ℝ)
    (hμ : ∀ s,0≤μ s) (hμ1 : ∑ s,μ s=1) (hK : ∀ n s a u,0≤K n s a u)
    (hK1 : ∀ t s,∑ a,∑ u,K t s a u=1) :
    let B := 24*m
    let L := B*M+2
    let g := ((1-q)^2/12)*(((B+1:ℕ):ℝ)*(q/2)^B)^M
    1-1/(1+((N/L:ℕ):ℝ)*g*(1/800:ℝ)^2/2) ≤
      (∑ w : Fin N → Symbol, |truePrefix q α (List.ofFn w)-rivalPrefix K μ (List.ofFn w)|)/2 := by
  dsimp only
  let B := 24*m
  let L := B*M+2
  let n := N/L
  let R := N%L
  have hN : n*L+R=N := by dsimp [n,R]; rw [Nat.mul_comm,Nat.div_add_mod]
  have hb := repeat_actual_blocks q α γ hq hq1 hγ hBA m M hm hLong μ K hμ hμ1 hK hK1 n
  have ht := tail_tv_monotone q α K μ hK1 L n R
  rw [hN] at ht
  exact hb.trans ht

#print axioms actual_full_record_tv
end ClockworkPrefix
/- Strict combined stdin replay exit0, final actual full-record TV lower standard axioms only. -/

