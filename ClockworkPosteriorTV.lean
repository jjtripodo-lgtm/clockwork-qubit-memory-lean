module


public import ClockworkPosteriorObservable

@[expose] public section
namespace ClockworkPosterior
open scoped BigOperators
section MarginalTV
variable {S J:Type*} [Fintype S] [Fintype J]

theorem forwardObs_cons_sum (μ:S→ℝ) (K:ℕ→S→J→S→ℝ) (i n:ℕ) (w:Fin n→J) :
    (∑ j:J,forwardObs μ K i (n+1) (Fin.cons j w))=forwardObs μ K (i+1) n w := by
  unfold forwardObs
  simp_rw [List.ofFn_succ,Fin.cons_zero,Fin.cons_succ,ClockworkTransport.clockedLaw,Finset.mul_sum]
  simp_rw [←mul_assoc]
  rw [Finset.sum_comm]
  have h (s:S) : (∑ j:J,∑ t:S,pMass μ K i s*K i s j t*ClockworkTransport.clockedLaw K (List.ofFn w) (i+1) t)=
    ∑ t:S,∑ j:J,pMass μ K i s*K i s j t*ClockworkTransport.clockedLaw K (List.ofFn w) (i+1) t := Finset.sum_comm
  simp_rw [h]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro t _
  simp_rw [←Finset.sum_mul,pMass_step]

theorem clockedLaw_append_sum (K:ℕ→S→J→S→ℝ) 
    (hK1:∀ n s,∑ j,∑ t,K n s j t=1) :
    ∀ w:List J,∀ n i s,
      (∑ v:Fin n→J,ClockworkTransport.clockedLaw K (w++List.ofFn v) i s)=ClockworkTransport.clockedLaw K w i s := by
  intro w
  induction w with
  | nil=>intro n i s; simp [ClockworkTransport.clockedLaw,clockedLaw_sum_one K hK1]
  | cons j w ih=>
    intro n i s
    simp only [List.cons_append,ClockworkTransport.clockedLaw]
    rw [Finset.sum_comm]
    simp_rw [←Finset.mul_sum,ih]
theorem forwardObs_suffix_sum (μ:S→ℝ) (K:ℕ→S→J→S→ℝ) 
    (hK1:∀ n s,∑ j,∑ t,K n s j t=1) (i n k:ℕ) (w:Fin n→J) :
    (∑ v:Fin k→J,forwardObs μ K i (n+k) (Fin.append w v))=forwardObs μ K i n w := by
  unfold forwardObs
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro s _
  simp_rw [←Finset.mul_sum,List.ofFn_fin_append,clockedLaw_append_sum K hK1]


variable [Nonempty J]
noncomputable def uniformLaw (J:Type*) [Fintype J] (n:ℕ) (_:Fin n→J) : ℝ :=
  1/(Fintype.card J:ℝ)^n

theorem uniformLaw_cons_sum (n:ℕ) (w:Fin n→J) :
    (∑ j:J,uniformLaw J (n+1) (Fin.cons j w))=uniformLaw J n w := by
  have hn:(Fintype.card J:ℝ)≠0 := by exact_mod_cast Fintype.card_pos.ne'
  simp only [uniformLaw,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,pow_succ]
  field_simp

theorem uniformLaw_suffix_sum (n k:ℕ) (w:Fin n→J) :
    (∑ v:Fin k→J,uniformLaw J (n+k) (Fin.append w v))=uniformLaw J n w := by
  have hn:(Fintype.card J:ℝ)≠0 := by exact_mod_cast Fintype.card_pos.ne'
  simp only [uniformLaw,Finset.sum_const,Finset.card_univ,Fintype.card_fun,Fintype.card_fin,
    nsmul_eq_mul,Nat.cast_pow,pow_add]
  field_simp

noncomputable def uniformTV (μ:S→ℝ) (K:ℕ→S→J→S→ℝ) (i n:ℕ) : ℝ :=
  (1/2:ℝ)*∑ w:Fin n→J,|forwardObs μ K i n w-uniformLaw J n w|

theorem uniformTV_drop_first (μ:S→ℝ) (K:ℕ→S→J→S→ℝ) (i n:ℕ) :
    uniformTV μ K (i+1) n≤uniformTV μ K i (n+1) := by
  unfold uniformTV
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  rw [←Equiv.sum_comp (Fin.consEquiv fun _ : Fin (n+1)=>J),Fintype.sum_prod_type,Finset.sum_comm]
  apply Finset.sum_le_sum
  intro w _
  rw [←forwardObs_cons_sum μ K i n w,←uniformLaw_cons_sum n w,←Finset.sum_sub_distrib]
  exact Finset.abs_sum_le_sum_abs _ _
theorem uniformTV_drop_suffix (μ:S→ℝ) (K:ℕ→S→J→S→ℝ)
    (hK1:∀ n s,∑ j,∑ t,K n s j t=1) (i n k:ℕ) :
    uniformTV μ K i n≤uniformTV μ K i (n+k) := by
  unfold uniformTV
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  rw [←Equiv.sum_comp (Fin.appendEquiv n k),Fintype.sum_prod_type]
  apply Finset.sum_le_sum
  intro w _
  rw [←forwardObs_suffix_sum μ K hK1 i n k w,←uniformLaw_suffix_sum n k w,←Finset.sum_sub_distrib]
  exact Finset.abs_sum_le_sum_abs _ _
theorem uniformTV_drop_prefix (μ:S→ℝ) (K:ℕ→S→J→S→ℝ) (i n:ℕ) :
    ∀ d,uniformTV μ K (i+d) n≤uniformTV μ K i (n+d) := by
  intro d
  induction d generalizing i with
  | zero=>simp
  | succ d ih=>
    rw [show i+(d+1)=i+1+d by omega,show n+(d+1)=n+d+1 by omega]
    exact (ih (i+1)).trans (uniformTV_drop_first μ K i (n+d))

theorem uniformTV_interval (μ:S→ℝ) (K:ℕ→S→J→S→ℝ)
    (hK1:∀ n s,∑ j,∑ t,K n s j t=1) (i h M:ℕ) (hi:i+h≤M) :
    uniformTV μ K i h≤uniformTV μ K 0 M := by
  have hp:=uniformTV_drop_prefix μ K 0 h i
  simp only [Nat.zero_add] at hp
  have hs:=uniformTV_drop_suffix μ K hK1 0 (h+i) (M-(h+i))
  rw [show h+i+(M-(h+i))=M by omega] at hs
  exact hp.trans hs

end MarginalTV
end ClockworkPosterior

#print axioms ClockworkPosterior.uniformTV_interval
