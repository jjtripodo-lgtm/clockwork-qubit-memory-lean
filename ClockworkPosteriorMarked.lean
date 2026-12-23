module


public import ClockworkPosteriorTV

@[expose] public section
namespace ClockworkPosterior
open scoped BigOperators
section MarkedWitness
variable {S J M:Type*} [Fintype S] [Fintype J] [Fintype M]

def historyPairs : (n:ℕ)→History S J n→(Fin n→S×J)
  | 0,_=>fun i=>Fin.elim0 i
  | n+1,h=>Fin.cons (h.1,h.2.1) (historyPairs n h.2.2)
def pairsHistory : (n:ℕ)→(Fin n→S×J)→History S J n
  | 0,_=>PUnit.unit
  | n+1,w=>((w 0).1,(w 0).2,pairsHistory n (Fin.tail w))

omit [Fintype S] [Fintype J] in
theorem history_left_inverse : ∀ n (h:History S J n),pairsHistory n (historyPairs n h)=h := by
  intro n
  induction n with
  | zero=>intro h;cases h;rfl
  | succ n ih=>
    intro h
    change (h.1,h.2.1,pairsHistory n (historyPairs n h.2.2))=h
    rw [ih]
    exact Prod.eta _
omit [Fintype S] [Fintype J] in
theorem history_right_inverse : ∀ n (w:Fin n→S×J),historyPairs n (pairsHistory n w)=w := by
  intro n
  induction n with
  | zero=>intro w;funext i;exact Fin.elim0 i
  | succ n ih=>
    intro w
    change Fin.cons ((w 0).1,(w 0).2) (historyPairs n (pairsHistory n (Fin.tail w)))=w
    rw [ih]
    rw [Prod.eta]
    exact Fin.cons_self_tail _
def histEquiv (n:ℕ) : History S J n ≃ (Fin n→S×J) where
  toFun:=historyPairs n
  invFun:=pairsHistory n
  left_inv:=history_left_inverse n
  right_inv:=history_right_inverse n
noncomputable def markedObs (μ:S→ℝ) (K:ℕ→S→J→S→ℝ) (T:S→M→ℝ) (n:ℕ)
    (w:Fin n→J) (m:M) : ℝ :=
  ∑ s,reversedForwardMass μ K 0 (List.ofFn w) s*T s m

def reverseWordValue (x0:Plane) (R:J→Plane→ₗ[ℝ]Plane) : List J→Plane
  | []=>x0
  | j::w=>R j (reverseWordValue x0 R w)

omit [Fintype S] [Fintype J] in
theorem historyValue_pairs (x0:Plane) (R:J→Plane→ₗ[ℝ]Plane) :
    ∀ n (w:Fin n→S×J),historyValue x0 R n (pairsHistory n w)=
      reverseWordValue x0 R (List.ofFn (fun j=>(w j).2)) := by
  intro n
  induction n with
  | zero=>intro w; simp [historyValue,reverseWordValue]
  | succ n ih=>
    intro w
    rw [historyValue,pairsHistory,List.ofFn_succ,reverseWordValue,ih]
    congr 2

theorem forwardHist_sum_states (μ:S→ℝ) (K:ℕ→S→J→S→ℝ) :
    ∀ n t (w:Fin n→J),
      (∑ p:Fin n→S,forwardJoint μ K n t (pairsHistory n (reversePairs (w,p))))=
        reversedForwardMass μ K 0 (List.ofFn w) t := by
  intro n
  induction n with
  | zero=>
    intro t w
    change (∑ p:Fin 0→S,μ t)=∑ p:PUnit,μ t
    simp
  | succ n ih=>
    intro t w
    rw [←Equiv.sum_comp (Fin.consEquiv fun _ : Fin (n+1)=>S),Fintype.sum_prod_type]
    simp only [Fin.consEquiv_apply,reversePairs,pairsHistory,forwardJoint]
    change (∑ s:S,∑ p:Fin n→S,
      forwardJoint μ K n s (pairsHistory n (reversePairs (Fin.tail w,p)))*K n s (w 0) t)=_
    simp_rw [←Finset.sum_mul,ih]
    rw [List.ofFn_succ,reversedForwardMass]
    simp only [List.length_ofFn,zero_add]
    rfl

theorem marked_witness_exact (μ:S→ℝ) (K:ℕ→S→J→S→ℝ) (R:J→Plane→ₗ[ℝ]Plane)
    (T:S→M→ℝ) (x0:Plane) (y:M→Plane) (n:ℕ) :
    (∑ s,∑ m,∑ h:History S J n,forwardJoint μ K n s h*T s m*dot (historyValue x0 R n h) (y m))=
      ∑ w:Fin n→J,∑ m,markedObs μ K T n w m*dot (reverseWordValue x0 R (List.ofFn w)) (y m) := by
  classical
  have hh (s:S) (m:M) :
      (∑ h:History S J n,forwardJoint μ K n s h*T s m*dot (historyValue x0 R n h) (y m))=
      ∑ w:Fin n→J,reversedForwardMass μ K 0 (List.ofFn w) s*T s m*dot (reverseWordValue x0 R (List.ofFn w)) (y m) := by
    rw [←Equiv.sum_comp (histEquiv (S:=S) (J:=J) n).symm,←Equiv.sum_comp (reversePairs (S:=S) (J:=J) (n:=n)),Fintype.sum_prod_type]
    apply Finset.sum_congr rfl
    intro w _
    change (∑ p,forwardJoint μ K n s (pairsHistory n (reversePairs (w,p)))*T s m*
      dot (historyValue x0 R n (pairsHistory n (reversePairs (w,p)))) (y m))=_
    simp_rw [historyValue_pairs]
    have hW (p:Fin n→S) : (fun i=>(reversePairs (w,p) i).2)=w := rfl
    simp_rw [hW,←Finset.sum_mul,forwardHist_sum_states]
  simp_rw [hh]
  have hswap(s:S): (∑ m,∑ w:Fin n→J,reversedForwardMass μ K 0 (List.ofFn w) s*T s m*
      dot (reverseWordValue x0 R (List.ofFn w)) (y m))=
     ∑ w:Fin n→J,∑ m,reversedForwardMass μ K 0 (List.ofFn w) s*T s m*
      dot (reverseWordValue x0 R (List.ofFn w)) (y m):=Finset.sum_comm
  simp_rw [hswap]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro w _
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro m _
  unfold markedObs
  rw [Finset.sum_mul]

/-- The terminal mark is observable, but never the last hidden label. -/
theorem markedObs_sum_mark (μ:S→ℝ) (K:ℕ→S→J→S→ℝ) (T:S→M→ℝ) 
    (hT1:∀ s,∑ m,T s m=1) (hμ:∀ s,0≤μ s) (hK:∀ n s j t,0≤K n s j t)
    (n:ℕ) (w:Fin n→J) :
    (∑ m,markedObs μ K T n w m)=reverseObs μ K 0 n w := by
  unfold markedObs reverseObs
  rw [Finset.sum_comm]
  simp_rw [←Finset.mul_sum,hT1,mul_one,reverse_observed_mass μ K 0 hμ hK,List.length_ofFn]
theorem dot_abs_le_of_radius (x y:Plane) (hx:sq x≤4/25) (hy:sq y=1) : |dot x y|≤2/5 := by
  have hh:=dot_sq_le x y hy
  rw [abs_le]
  constructor <;> nlinarith
omit [Fintype S] [Fintype J] in
theorem reverseWordValue_sq (x0:Plane) (R:J→Plane→ₗ[ℝ]Plane)
    (hR:∀ j v,sq (R j v)=sq v) :
    ∀ w,sq (reverseWordValue x0 R w)=sq x0 := by
  intro w
  induction w with
  | nil=>rfl
  | cons j w ih=>rw [reverseWordValue,hR,ih]
theorem marked_energy_from_TV (μ:S→ℝ) (K:ℕ→S→J→S→ℝ) (R:J→Plane→ₗ[ℝ]Plane)
    (T:S→M→ℝ) (x0:Plane) (y:M→Plane) (n:ℕ)
    (P:(Fin n→J)→M→ℝ)
    (hμ:∀ s,0≤μ s) (hμ1:∑ s,μ s=1) (hK:∀ t s j u,0≤K t s j u)
    (hK1:∀ t s,∑ j,∑ u,K t s j u=1)
    (hT:∀ s m,0≤T s m) (hT1:∀ s,∑ m,T s m=1)
    (hR:∀ j v,sq (R j v)=sq v) (hr:sq x0≤4/25) (hy:∀ m,sq (y m)=1)
    (hIdeal:(2/25:ℝ)≤∑ w:Fin n→J,∑ m,P w m*dot (reverseWordValue x0 R (List.ofFn w)) (y m))
    (hTV:(1/2:ℝ)*(∑ w:Fin n→J,∑ m,|P w m-markedObs μ K T n w m|)≤1/800) :
    1/625≤energyAt μ K R x0 n := by
  let f (w:Fin n→J) (m:M) := dot (reverseWordValue x0 R (List.ofFn w)) (y m)
  have hf (w:Fin n→J) (m:M) : |f w m|≤2/5 :=
    dot_abs_le_of_radius _ _ ((reverseWordValue_sq x0 R hR _).le.trans hr) (hy m)
  have hpoint (w:Fin n→J) (m:M): 
      P w m*f w m-markedObs μ K T n w m*f w m≤(2/5)*|P w m-markedObs μ K T n w m| := by
    rw [←sub_mul]
    calc
      _ ≤ |(P w m-markedObs μ K T n w m)*f w m| := le_abs_self _
      _ = |P w m-markedObs μ K T n w m| * |f w m| := abs_mul _ _
      _ ≤ _ := by rw [mul_comm (2/5:ℝ)]; exact mul_le_mul_of_nonneg_left (hf w m) (abs_nonneg _)
  have hsum := Finset.sum_le_sum (fun w (_:w∈Finset.univ)=>
    Finset.sum_le_sum (fun m (_:m∈Finset.univ)=>hpoint w m))
  simp_rw [Finset.sum_sub_distrib,←Finset.mul_sum] at hsum
  change (2/25:ℝ)≤∑ w,∑ m,P w m*f w m at hIdeal
  have hw : (1/25:ℝ)≤∑ w,∑ m,markedObs μ K T n w m*f w m := by linarith only [hIdeal,hTV,hsum]
  change (1/25:ℝ)≤∑ w,∑ m,markedObs μ K T n w m*dot (reverseWordValue x0 R (List.ofFn w)) (y m) at hw
  rw [←marked_witness_exact] at hw
  exact witness_implies_energy (forwardJoint μ K n) (historyValue x0 R n) y T
    (forwardJoint_nonneg μ K hμ hK n) (pMass_total μ K hμ1 hK1 n) hT hT1 hy hw

#print axioms marked_energy_from_TV


variable [Nonempty J] [Nonempty M]
noncomputable def idealMarked (x0:Plane) (R:J→Plane→ₗ[ℝ]Plane) (y:M→Plane) (n:ℕ)
    (w:Fin n→J) (m:M) : ℝ :=
  (1/(Fintype.card J:ℝ)^n)*((1+dot (reverseWordValue x0 R (List.ofFn w)) (y m))/(Fintype.card M:ℝ))

omit [Nonempty J] in
theorem idealMarked_marginal (x0:Plane) (R:J→Plane→ₗ[ℝ]Plane) (y:M→Plane) (n:ℕ)
    (hY:∀ x:Plane, ∑ m,dot x (y m)=0) (w:Fin n→J) :
    (∑ m,idealMarked x0 R y n w m)=1/(Fintype.card J:ℝ)^n := by
  have hm : (Fintype.card M:ℝ)≠0 := by exact_mod_cast Fintype.card_pos.ne'
  unfold idealMarked
  rw [←Finset.mul_sum]
  simp_rw [div_eq_mul_inv,←Finset.sum_mul,Finset.sum_add_distrib,hY]
  simp [hm]
theorem idealMarked_expectation (x0:Plane) (R:J→Plane→ₗ[ℝ]Plane) (y:M→Plane) (n:ℕ)
    (hR:∀ j v,sq (R j v)=sq v) (hY:∀ x:Plane, ∑ m,dot x (y m)=0)
    (hY2:∀ x:Plane,∑ m,(dot x (y m))^2=(Fintype.card M:ℝ)*sq x/2) :
    (∑ w:Fin n→J,∑ m,idealMarked x0 R y n w m*dot (reverseWordValue x0 R (List.ofFn w)) (y m))=sq x0/2 := by
  have hm : (Fintype.card M:ℝ)≠0 := by exact_mod_cast Fintype.card_pos.ne'
  have hj : (Fintype.card J:ℝ)≠0 := by exact_mod_cast Fintype.card_pos.ne'
  have h (w:Fin n→J) : (∑ m,idealMarked x0 R y n w m*dot (reverseWordValue x0 R (List.ofFn w)) (y m))=
      (1/(Fintype.card J:ℝ)^n)*(sq x0/2) := by
    unfold idealMarked
    let x:=reverseWordValue x0 R (List.ofFn w)
    calc
      _ = (1/(Fintype.card J:ℝ)^n)*(∑ m,(dot x (y m)+(dot x (y m))^2)/(Fintype.card M:ℝ)) := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro m _
        ring
      _ = _ := by
        simp_rw [div_eq_mul_inv,←Finset.sum_mul,Finset.sum_add_distrib,hY,hY2]
        rw [zero_add,show sq x=sq x0 from reverseWordValue_sq x0 R hR _]
        field_simp
  simp_rw [h,Finset.sum_const,Finset.card_univ,Fintype.card_fun,Fintype.card_fin,nsmul_eq_mul,Nat.cast_pow]
  field_simp


omit [Nonempty J] in
theorem marked_TV_implies_uniformTV (μ:S→ℝ) (K:ℕ→S→J→S→ℝ) (T:S→M→ℝ)
    (x0:Plane) (R:J→Plane→ₗ[ℝ]Plane) (y:M→Plane) (n:ℕ)
    (hμ:∀ s,0≤μ s) (hK:∀ t s j u,0≤K t s j u) (hT1:∀ s,∑ m,T s m=1)
    (hY:∀ x:Plane,∑ m,dot x (y m)=0)
    (hTV:(1/2:ℝ)*(∑ w:Fin n→J,∑ m,|idealMarked x0 R y n w m-markedObs μ K T n w m|)≤1/800) :
    uniformTV μ K 0 n≤1/800 := by
  have hp (w:Fin n→J) : |reverseObs μ K 0 n w - 1/(Fintype.card J:ℝ)^n|≤
      ∑ m,|idealMarked x0 R y n w m-markedObs μ K T n w m| := by
    rw [abs_sub_comm,←idealMarked_marginal x0 R y n hY w,←markedObs_sum_mark μ K T hT1 hμ hK n w,←Finset.sum_sub_distrib]
    exact Finset.abs_sum_le_sum_abs _ _
  have hs: (∑ w,|reverseObs μ K 0 n w - 1/(Fintype.card J:ℝ)^n|)≤
    ∑ w:Fin n→J,∑ m,|idealMarked x0 R y n w m-markedObs μ K T n w m| :=
    Finset.sum_le_sum fun w _=>hp w
  simp_rw [reverseObs_eq μ K 0 n hμ hK] at hs
  have he := Equiv.sum_comp (reverseWordEquiv J n) (fun w=>|forwardObs μ K 0 n w-1/(Fintype.card J:ℝ)^n|)
  rw [he] at hs
  unfold uniformTV uniformLaw
  linarith only [hs,hTV]
#print axioms marked_TV_implies_uniformTV

end MarkedWitness
end ClockworkPosterior

#print axioms ClockworkPosterior.idealMarked_expectation
