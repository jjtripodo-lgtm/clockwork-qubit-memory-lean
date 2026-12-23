module


public import ClockworkPosterior

@[expose] public section
namespace ClockworkPosterior
open scoped BigOperators

theorem blockDrop_exists (e:ℕ→ℝ) (h K:ℕ) (hK:0<K)
    (hbd:e 0-e (K*h)≤4/25) :
    ∃ i:ℕ, i+h≤K*h ∧ e i-e (i+h)≤(4/25:ℝ)/(K:ℝ) := by
  classical
  have hTel : ∀ n:ℕ, (∑ k∈Finset.range n, (e (k*h)-e ((k+1)*h)))=e 0-e (n*h) := by
    intro n
    induction n with
    | zero=>simp
    | succ n ih => rw [Finset.sum_range_succ,ih]; ring
  by_contra he
  push Not at he
  have hgt : ∀ k∈Finset.range K, (4/25:ℝ)/(K:ℝ)< e (k*h)-e ((k+1)*h) := by
    intro k hk
    have hk' : k+1≤K := by exact Finset.mem_range.mp hk
    have hd:=he (k*h) (by rw [←Nat.succ_mul]; exact Nat.mul_le_mul_right h hk')
    simpa [Nat.succ_mul] using hd
  have hSum : (∑ k∈Finset.range K, (4/25:ℝ)/(K:ℝ)) < ∑ k∈Finset.range K, (e (k*h)-e ((k+1)*h)) :=
    Finset.sum_lt_sum (fun k hk=>(hgt k hk).le) ⟨0,Finset.mem_range.mpr hK,hgt 0 (Finset.mem_range.mpr hK)⟩
  rw [hTel] at hSum
  have hK':(K:ℝ)≠0 := by exact_mod_cast hK.ne'
  have hconst : (K:ℝ)*(4/25/(K:ℝ))=4/25 := by field_simp
  simp only [Finset.sum_const,Finset.card_range,nsmul_eq_mul,hconst] at hSum
  linarith

section ActualSmallDrop
variable {S J:Type*} [Fintype S] [Fintype J]
theorem energyAt_antitone (μ:S→ℝ) (K:ℕ→S→J→S→ℝ) (R:J→Plane→ₗ[ℝ]Plane)
    (x0:Plane) (hμ:∀ s,0≤μ s) (hK:∀ n s j t,0≤K n s j t)
    (hK1:∀ n s,∑ j,∑ t,K n s j t=1) (hR:∀ j v,sq (R j v)=sq v) :
    Antitone (energyAt μ K R x0) := by
  apply antitone_nat_of_succ_le
  intro n
  have h := pEnergy_step μ K R x0 hμ hK hK1 hR n
  have hn:0≤∑ t,∑ s,∑ j,pMass μ K n s*K n s j t*
       sq (R j (pCenter μ K R x0 n s)-pCenter μ K R x0 (n+1) t) :=
    Finset.sum_nonneg fun t _=>Finset.sum_nonneg fun s _=>Finset.sum_nonneg fun j _=>
      mul_nonneg (mul_nonneg (pMass_nonneg μ K hμ hK n s) (hK n s j t)) (sq_nonneg _)
  unfold energyAt
  linarith only [h,hn]
theorem energyAt_bounds (μ:S→ℝ) (K:ℕ→S→J→S→ℝ) (R:J→Plane→ₗ[ℝ]Plane)
    (x0:Plane) (hμ:∀ s,0≤μ s) (hμ1:∑ s,μ s=1) (hK:∀ n s j t,0≤K n s j t)
    (hK1:∀ n s,∑ j,∑ t,K n s j t=1) (hR:∀ j v,sq (R j v)=sq v) (hr:sq x0≤4/25) (n:ℕ) :
    0≤energyAt μ K R x0 n ∧ energyAt μ K R x0 n≤4/25 := by
  unfold energyAt
  constructor
  · exact Finset.sum_nonneg fun s _=>mul_nonneg (pMass_nonneg μ K hμ hK n s) (sq_nonneg _)
  · calc
      _ ≤ ∑ s,pMass μ K n s*(4/25) := Finset.sum_le_sum fun s _=>
        mul_le_mul_of_nonneg_left ((pCenter_sq_le μ K R x0 hμ hK hR n s).trans hr) (pMass_nonneg μ K hμ hK n s)
      _ = _ := by rw [←Finset.sum_mul,pMass_total μ K hμ1 hK1,one_mul]
theorem actual_small_drop (μ:S→ℝ) (K:ℕ→S→J→S→ℝ) (R:J→Plane→ₗ[ℝ]Plane)
    (x0:Plane) (h μ1:ℕ) 
    (hμ:∀ s,0≤μ s) (hμ1:∑ s,μ s=1) (hK:∀ n s j t,0≤K n s j t)
    (hK1:∀ n s,∑ j,∑ t,K n s j t=1) (hR:∀ j v,sq (R j v)=sq v) (hr:sq x0≤4/25)
    (hH:1000000*h≤μ1) 
    (hFinal:1/625≤energyAt μ K R x0 μ1) :
    ∃ i:ℕ,i+h≤μ1 ∧ 1/625≤energyAt μ K R x0 (i+h) ∧
      energyAt μ K R x0 i-energyAt μ K R x0 (i+h)≤(4/25:ℝ)/1000000 := by
  have h0:=energyAt_bounds μ K R x0 hμ hμ1 hK hK1 hR hr 0
  have h1:=energyAt_bounds μ K R x0 hμ hμ1 hK hK1 hR hr (1000000*h)
  obtain ⟨i,hi,hd⟩:=blockDrop_exists (energyAt μ K R x0) h 1000000 (by norm_num) (by linarith only [h0.2,h1.1])
  refine ⟨i,hi.trans hH,hFinal.trans (energyAt_antitone μ K R x0 hμ hK hK1 hR (hi.trans hH)),?_⟩
  exact_mod_cast hd
end ActualSmallDrop

end ClockworkPosterior
#print axioms ClockworkPosterior.actual_small_drop
