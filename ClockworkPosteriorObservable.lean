module

public import ClockworkPosterior
public import ClockworkFixedUpper

@[expose] public section

namespace ClockworkPosterior
open scoped BigOperators

section Observable
variable {S J:Type*} [Fintype S] [Fintype J]

/-- Forward marginal of a specified observed word, represented in reverse
list order so each recursion appends one chronological label. -/
noncomputable def reversedForwardMass (μ:S→ℝ) (K:ℕ→S→J→S→ℝ) (i:ℕ) :
    List J→S→ℝ
  | [],s=>pMass μ K i s
  | j::w,t=>∑ s,reversedForwardMass μ K i w s*K (i+w.length) s j t

noncomputable def backwardObservedLaw (μ:S→ℝ) (K:ℕ→S→J→S→ℝ) (i:ℕ) :
    List J→S→ℝ
  | [],_=>1
  | j::w,t=>∑ s,backwardKernel μ K (i+w.length) t s j*backwardObservedLaw μ K i w s

/-- Exact reverse observed likelihood, not merely pathwise balance. -/
theorem reverse_observed_mass (μ:S→ℝ) (K:ℕ→S→J→S→ℝ) (i:ℕ)
    (hμ:∀ s,0≤μ s) (hK:∀ n s j t,0≤K n s j t) :
    ∀ w t,reversedForwardMass μ K i w t =
      pMass μ K (i+w.length) t*backwardObservedLaw μ K i w t := by
  intro w
  induction w with
  | nil=>intro t; simp [reversedForwardMass,backwardObservedLaw]
  | cons j w ih=>
    intro t
    simp only [reversedForwardMass,backwardObservedLaw,List.length_cons,ih]
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro s _
    have hb:=backward_balance μ K hμ hK (i+w.length) t s j
    rw [show i+(w.length+1)=i+w.length+1 by omega]
    calc
      _ = (pMass μ K (i+w.length) s*K (i+w.length) s j t)*backwardObservedLaw μ K i w s := by ring
      _ = _ := by rw [hb]; ring

/-- Summing arbitrary terminal observables is exactly the original clocked
likelihood with the observed word reversed back into chronological order. -/
theorem reversed_word_clocked (μ:S→ℝ) (K:ℕ→S→J→S→ℝ) (i:ℕ) :
    ∀ w tail,(∑ s,reversedForwardMass μ K i w s*
          ClockworkTransport.clockedLaw K tail (i+w.length) s)=
      ∑ s,pMass μ K i s*ClockworkTransport.clockedLaw K (w.reverse++tail) i s := by
  intro w
  induction w with
  | nil=>intro tail; simp [reversedForwardMass]
  | cons j w ih=>
    intro tail
    simp only [reversedForwardMass,List.length_cons]
    simp_rw [Finset.sum_mul]
    rw [Finset.sum_comm]
    have hh (s:S) :
      (∑ x,reversedForwardMass μ K i w s*K (i+w.length) s j x*
          ClockworkTransport.clockedLaw K tail (i+(w.length+1)) x) =
        reversedForwardMass μ K i w s*ClockworkTransport.clockedLaw K (j::tail) (i+w.length) s := by
      simp only [ClockworkTransport.clockedLaw]
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro t _
      rw [show i+(w.length+1)=i+w.length+1 by omega]
      ring
    simp_rw [hh]
    rw [ih (j::tail)]
    simp [List.reverse_cons,List.append_assoc]

theorem reverse_observed_clocked (μ:S→ℝ) (K:ℕ→S→J→S→ℝ) (i:ℕ)
    (hμ:∀ s,0≤μ s) (hK:∀ n s j t,0≤K n s j t) (w:List J) :
    (∑ t,pMass μ K (i+w.length) t*backwardObservedLaw μ K i w t) =
      ∑ s,pMass μ K i s*ClockworkTransport.clockedLaw K w.reverse i s := by
  have h:=reversed_word_clocked μ K i w []
  simp [ClockworkTransport.clockedLaw,reverse_observed_mass μ K i hμ hK] at h
  exact h

end Observable
end ClockworkPosterior
#print axioms ClockworkPosterior.reverse_observed_clocked

namespace ClockworkPosterior
open scoped BigOperators

section ReversePath
variable {S J:Type*} [Fintype S] [Fintype J]

noncomputable def revPathWeight (μ:S→ℝ) (K:ℕ→S→J→S→ℝ) (i:ℕ) :
    (n:ℕ)→S→(Fin n→S×J)→ℝ
  | 0,_,_=>1
  | n+1,t,w=>backwardKernel μ K (i+n) t (w 0).1 (w 0).2*
    revPathWeight μ K i n (w 0).1 (Fin.tail w)

theorem revPathWeight_nonneg (μ:S→ℝ) (K:ℕ→S→J→S→ℝ) (i:ℕ)
    (hμ:∀ s,0≤μ s) (hK:∀ n s j t,0≤K n s j t) :
    ∀ n t w,0≤revPathWeight μ K i n t w := by
  intro n
  induction n with
  | zero=>intro t w; norm_num [revPathWeight]
  | succ n ih=>
    intro t w
    exact mul_nonneg (backward_nonneg μ K hμ hK _ _ _ _) (ih _ _)

def reversePairs {n:ℕ} : ((Fin n→J)×(Fin n→S)) ≃ (Fin n→S×J) where
  toFun p i:=(p.2 i,p.1 i)
  invFun w:=(fun i=>(w i).2,fun i=>(w i).1)
  left_inv p:=by cases p; rfl
  right_inv w:=by funext i; exact Prod.eta _

theorem revPath_sum_states (μ:S→ℝ) (K:ℕ→S→J→S→ℝ) (i:ℕ) :
    ∀ n t (w:Fin n→J),
      (∑ p:Fin n→S,revPathWeight μ K i n t (reversePairs (w,p))) =
        backwardObservedLaw μ K i (List.ofFn w) t := by
  intro n
  induction n with
  | zero=>intro t w; simp [revPathWeight,backwardObservedLaw]
  | succ n ih=>
    intro t w
    rw [←Equiv.sum_comp (Fin.consEquiv fun _ : Fin (n+1)=>S),Fintype.sum_prod_type]
    simp only [Fin.consEquiv_apply,revPathWeight,reversePairs]
    rw [List.ofFn_succ,backwardObservedLaw]
    apply Finset.sum_congr rfl
    intro s _
    change (∑ y:Fin n→S,backwardKernel μ K (i+n) t s (w 0)*revPathWeight μ K i n s (reversePairs (Fin.tail w,y))) = _
    rw [←Finset.mul_sum,ih,List.length_ofFn]
    rfl

/-- Good path predicate in explicit finite reverse-order state/label arrays. -/
def reversePathGood (μ:S→ℝ) (K:ℕ→S→J→S→ℝ) (R:J→Plane→ₗ[ℝ]Plane)
    (x0:Plane) (i:ℕ) (target:Plane) (a2:ℝ) :
    (n:ℕ)→S→(Plane→ₗ[ℝ]Plane)→ℝ→(Fin n→S×J)→Prop
  | 0,t,T,acc,_=>sq (T (pCenter μ K R x0 i t)-target)<a2 ∧ acc≤a2
  | n+1,t,T,acc,w=>sq (T (pCenter μ K R x0 (i+n+1) t)-target)<a2 ∧
      reversePathGood μ K R x0 i target a2 n (w 0).1 (T.comp (R (w 0).2))
        (acc+sq (R (w 0).2 (pCenter μ K R x0 (i+n) (w 0).1)-pCenter μ K R x0 (i+n+1) t))
        (Fin.tail w)

noncomputable def goodPathMass (μ:S→ℝ) (K:ℕ→S→J→S→ℝ) (R:J→Plane→ₗ[ℝ]Plane)
    (x0:Plane) (i:ℕ) (target:Plane) (a2:ℝ)
    (n:ℕ) (t:S) (T:Plane→ₗ[ℝ]Plane) (acc:ℝ) : ℝ := by
  classical
  exact ∑ w:Fin n→S×J,if reversePathGood μ K R x0 i target a2 n t T acc w then
    revPathWeight μ K i n t w else 0

/-- The earlier backward-tree good event is exactly this finite
state/label path sum for every positive-mass terminal state. The cemetery
branch is unused on any positive-weight path. -/
theorem goodTree_eq_pathMass (μ:S→ℝ) (K:ℕ→S→J→S→ℝ) (R:J→Plane→ₗ[ℝ]Plane)
    (x0:Plane) (i:ℕ) (target:Plane) (a2:ℝ)
    (hμ:∀ s,0≤μ s) (hK:∀ n s j t,0≤K n s j t) :
    ∀ n t T acc,0<pMass μ K (i+n) t →
      goodTree μ K R x0 i target a2 n (some t,T) acc =
        goodPathMass μ K R x0 i target a2 n t T acc := by
  classical
  intro n
  induction n with
  | zero=>
    intro t T acc ht
    change (if a2≤sq (T (pCenter μ K R x0 i t)-target) then (0:ℝ)
      else if acc≤a2 then 1 else 0)=_
    unfold goodPathMass
    simp only [reversePathGood,revPathWeight]
    by_cases h:a2≤sq (T (pCenter μ K R x0 i t)-target)
    · simp [h,not_lt_of_ge h]
    · have hh:=lt_of_not_ge h
      by_cases ha:acc≤a2 <;> simp [h,hh,ha]
  | succ n ih=>
    intro t T acc ht
    change (if a2≤sq (T (pCenter μ K R x0 (i+(n+1)) t)-target) then 0 else
      ∑ b,reverseProb μ K (i+n) (some t) b*
        goodTree μ K R x0 i target a2 n (reverseNext R (some t,T) b)
          (acc+localDrift μ K R x0 (i+n) (some t) b))=_
    unfold goodPathMass
    rw [←Equiv.sum_comp (Fin.consEquiv fun _ : Fin (n+1)=>S×J),Fintype.sum_prod_type]
    simp only [Fin.consEquiv_apply,reversePathGood,revPathWeight,Fin.cons_zero,Fin.tail_cons]
    rw [show i+(n+1)=i+n+1 by omega]
    by_cases h:a2≤sq (T (pCenter μ K R x0 (i+n+1) t)-target)
    · simp [h,not_lt_of_ge h]
    · have hh:=lt_of_not_ge h
      have ht' : pMass μ K (i+n+1) t≠0 := by simpa [Nat.add_assoc] using ne_of_gt ht
      simp only [h,↓reduceIte,hh,true_and]
      rw [Fintype.sum_option]
      simp only [reverseProb,ht',↓reduceIte,zero_mul,zero_add,reverseNext,localDrift]
      apply Finset.sum_congr rfl
      rintro ⟨s,j⟩ _
      let dr := sq (R j (pCenter μ K R x0 (i+n) s)-pCenter μ K R x0 (i+n+1) t)
      by_cases hs:pMass μ K (i+n) s=0
      · simp [backwardKernel,hs]
      · have hs' : 0<pMass μ K (i+n) s :=
          lt_of_le_of_ne (pMass_nonneg μ K hμ hK _ _) (Ne.symm hs)
        rw [ih s (T.comp (R j)) (acc+dr) hs']
        unfold goodPathMass
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro w _
        by_cases hg : reversePathGood μ K R x0 i target a2 n s (T.comp (R j)) (acc+dr) w <;>
          simp [hg,dr]

/-- Planar norm separation from the terminal target. -/
theorem large_of_near (x target:Plane) (a2:ℝ)
    (hT:4*a2≤sq target) (hNear:sq (x-target)<a2) : a2≤sq x := by
  have h0 : 0≤(2*x 0-target 0)^2 := by positivity
  have h1 : 0≤(2*x 1-target 1)^2 := by positivity
  unfold sq at *
  simp only [Pi.sub_apply] at hNear
  linarith [h0,h1]

def reverseLarge (μ:S→ℝ) (K:ℕ→S→J→S→ℝ) (R:J→Plane→ₗ[ℝ]Plane)
    (x0:Plane) (i:ℕ) (a2:ℝ) :
    (n:ℕ)→S→(Fin n→S×J)→Prop
  | 0,t,_=>a2≤sq (pCenter μ K R x0 i t)
  | n+1,t,w=>a2≤sq (pCenter μ K R x0 (i+n+1) t) ∧
      reverseLarge μ K R x0 i a2 n (w 0).1 (Fin.tail w)

noncomputable def reverseDriftTotal (μ:S→ℝ) (K:ℕ→S→J→S→ℝ) (R:J→Plane→ₗ[ℝ]Plane)
    (x0:Plane) (i:ℕ) :
    (n:ℕ)→S→(Fin n→S×J)→ℝ
  | 0,_,_=>0
  | n+1,t,w=>sq (R (w 0).2 (pCenter μ K R x0 (i+n) (w 0).1)-pCenter μ K R x0 (i+n+1) t)+
      reverseDriftTotal μ K R x0 i n (w 0).1 (Fin.tail w)

theorem good_path_eligible (μ:S→ℝ) (K:ℕ→S→J→S→ℝ) (R:J→Plane→ₗ[ℝ]Plane)
    (x0:Plane) (i:ℕ) (target:Plane) (a2:ℝ) (hR:∀ j v,sq (R j v)=sq v)
    (hTarget:4*a2≤sq target) :
    ∀ n t T acc w,(∀ v,sq (T v)=sq v) →
      reversePathGood μ K R x0 i target a2 n t T acc w→
      reverseLarge μ K R x0 i a2 n t w ∧ acc+reverseDriftTotal μ K R x0 i n t w≤a2 := by
  intro n
  induction n with
  | zero=>
    intro t T acc w hT hG
    refine ⟨?_,by simpa [reverseDriftTotal] using hG.2⟩
    have hh:=large_of_near (T (pCenter μ K R x0 i t)) target a2 hTarget hG.1
    simpa [reverseLarge,hT] using hh
  | succ n ih=>
    intro t T acc w hT hG
    have hNow:=large_of_near (T (pCenter μ K R x0 (i+n+1) t)) target a2 hTarget hG.1
    have hNextT (v:Plane) : sq ((T.comp (R (w 0).2)) v)=sq v := by simp [hT,hR]
    have hNext := ih _ _ _ _ hNextT hG.2
    constructor
    · exact ⟨by simpa [hT] using hNow,hNext.1⟩
    · simp only [reverseDriftTotal]
      linarith only [hNext.2]

end ReversePath
end ClockworkPosterior
#print axioms ClockworkPosterior.goodTree_eq_pathMass
#print axioms ClockworkPosterior.good_path_eligible

namespace ClockworkPosterior
open scoped BigOperators

section Successful
variable {S J:Type*} [Fintype S] [Fintype J]

def reverseSuccess (μ:S→ℝ) (K:ℕ→S→J→S→ℝ) (R:J→Plane→ₗ[ℝ]Plane)
    (x0:Plane) (i n:ℕ) (a2:ℝ) (word:Fin n→J) : Prop :=
  ∃ t:S,∃ p:Fin n→S,
    reverseLarge μ K R x0 i a2 n t (reversePairs (word,p)) ∧
    reverseDriftTotal μ K R x0 i n t (reversePairs (word,p))≤a2

/-- Push the actual reverse-tree good-path probability onto observed
rotation words, existentially quantifying the unobserved state path.
Duplicate good paths do not duplicate observable word probability. -/
theorem good_mass_le_reverse_observed (μ:S→ℝ) (K:ℕ→S→J→S→ℝ) (R:J→Plane→ₗ[ℝ]Plane)
    (x0:Plane) (i n:ℕ) (a2:ℝ) (hμ:∀ s,0≤μ s) (hK:∀ n s j t,0≤K n s j t)
    (hR:∀ j v,sq (R j v)=sq v) :
    (∑ t,if 4*a2≤sq (pCenter μ K R x0 (i+n) t) then
      pMass μ K (i+n) t*goodTree μ K R x0 i (pCenter μ K R x0 (i+n) t)
        a2 n (some t,LinearMap.id) 0 else 0)≤
      ∑ w:Fin n→J,(by classical exact if reverseSuccess μ K R x0 i n a2 w then
        (∑ t,pMass μ K (i+n) t*backwardObservedLaw μ K i (List.ofFn w) t) else 0) := by
  classical
  let p:=pMass μ K (i+n)
  let z:=pCenter μ K R x0 (i+n)
  let Good (t:S) := goodTree μ K R x0 i (z t) a2 n (some t,LinearMap.id) 0
  let success : (Fin n→J)→Prop := reverseSuccess μ K R x0 i n a2
  have hTerm (t:S) :
      (if 4*a2≤sq (z t) then p t*Good t else 0) ≤ p t*
        (∑ path:Fin n→S×J,if success (fun i=>(path i).2) then revPathWeight μ K i n t path else 0) := by
    have hp0 := pMass_nonneg μ K hμ hK (i+n) t
    have hsum0 : 0≤∑ path:Fin n→S×J,if success (fun i=>(path i).2) then revPathWeight μ K i n t path else 0 := by
      apply Finset.sum_nonneg
      intro path _
      split_ifs
      · exact revPathWeight_nonneg μ K i hμ hK _ _ _
      · norm_num
    by_cases hHigh:4*a2≤sq (z t)
    · simp only [hHigh,↓reduceIte]
      by_cases hpt:p t=0
      · simp [hpt]
      · have hpos:0<p t:=lt_of_le_of_ne hp0 (Ne.symm hpt)
        apply mul_le_mul_of_nonneg_left _ hp0
        dsimp [Good]
        rw [goodTree_eq_pathMass μ K R x0 i (z t) a2 hμ hK n t _ 0 hpos]
        unfold goodPathMass
        apply Finset.sum_le_sum
        intro path _
        by_cases hg:reversePathGood μ K R x0 i (z t) a2 n t LinearMap.id 0 path
        · have hpath:=good_path_eligible μ K R x0 i (z t) a2 hR hHigh n t LinearMap.id 0 path (by intro v;rfl) hg
          have hpairs : reversePairs ((fun j=>(path j).2),(fun j=>(path j).1))=path := by
            funext j
            exact Prod.eta _
          have hs : success (fun j=>(path j).2) := by
            refine ⟨t,(fun j=>(path j).1),?_⟩
            rw [hpairs]
            exact ⟨hpath.1,by simpa using hpath.2⟩
          simp [hg,hs]
        · simp [hg]
          split_ifs
          · exact revPathWeight_nonneg μ K i hμ hK _ _ _
          · norm_num
    · simp only [hHigh,↓reduceIte]
      exact mul_nonneg hp0 hsum0
  calc
    _ ≤ ∑ t,p t*(∑ path:Fin n→S×J,if success (fun i=>(path i).2) then revPathWeight μ K i n t path else 0) :=
      Finset.sum_le_sum fun t _=>hTerm t
    _ = ∑ t,p t*(∑ w:Fin n→J,if success w then backwardObservedLaw μ K i (List.ofFn w) t else 0) := by
      apply Finset.sum_congr rfl
      intro t _
      apply congrArg (p t * ·)
      rw [←Equiv.sum_comp (reversePairs (S:=S) (J:=J) (n:=n)),Fintype.sum_prod_type]
      apply Finset.sum_congr rfl
      intro w _
      have hh (r:Fin n→S) : (fun j=>(reversePairs (w,r) j).2)=w := rfl
      simp_rw [hh]
      by_cases hw:success w <;> simp [hw,revPath_sum_states μ K i]
    _ = _ := by
      simp_rw [Finset.mul_sum]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro w _
      change (∑ t,p t*(if success w then backwardObservedLaw μ K i (List.ofFn w) t else 0)) =
        (if success w then (∑ t,p t*backwardObservedLaw μ K i (List.ofFn w) t) else 0)
      by_cases hw:success w <;> simp [hw]

theorem observable_good_reverse_mass (μ:S→ℝ) (K:ℕ→S→J→S→ℝ) (R:J→Plane→ₗ[ℝ]Plane)
    (x0:Plane) (i n:ℕ) (hμ:∀ s,0≤μ s) (hμ1:∑ s,μ s=1)
    (hK:∀ n s j t,0≤K n s j t) (hK1:∀ n s,∑ j,∑ t,K n s j t=1)
    (hR:∀ j v,sq (R j v)=sq v) (hr:sq x0≤4/25)
    (hE:1/625≤energyAt μ K R x0 (i+n))
    (hDrop:energyAt μ K R x0 i-energyAt μ K R x0 (i+n)≤(4/25)/1000000) :
    (1/400:ℝ)≤ ∑ w:Fin n→J,(by classical exact if reverseSuccess μ K R x0 i n (1/5000) w then (∑ t,pMass μ K (i+n) t*backwardObservedLaw μ K i (List.ofFn w) t) else (0:ℝ)) := by
  have hg:=integrated_good_lower μ K R x0 i n hμ hμ1 hK hK1 hR hr hE hDrop
  have hb:=good_mass_le_reverse_observed μ K R x0 i n (1/5000) hμ hK hR
  norm_num only [show (4:ℝ)*(1/5000)=1/1250 by norm_num] at hb
  exact hg.trans hb

end Successful
end ClockworkPosterior
#print axioms ClockworkPosterior.observable_good_reverse_mass

namespace ClockworkPosterior
open scoped BigOperators

def reverseWordEquiv (J:Type*) (n:ℕ) : Equiv.Perm (Fin n→J) where
  toFun w j:=w j.rev
  invFun w j:=w j.rev
  left_inv w:=by funext j; simp
  right_inv w:=by funext j; simp

theorem ofFn_reverseWord {J:Type*} {n:ℕ} (w:Fin n→J) :
    List.ofFn (reverseWordEquiv J n w)=(List.ofFn w).reverse := by
  apply List.ext_getElem (by simp)
  intro j hj1 hj2
  rw [List.getElem_ofFn,List.getElem_reverse,List.getElem_ofFn]
  apply congrArg w
  apply Fin.ext
  simp [Fin.val_rev]
  omega

theorem tv_good_event {Ω:Type*} [Fintype Ω] (p q:Ω→ℝ) (good:Ω→Prop) [DecidablePred good]
    (hMass:∑ x,p x=∑ x,q x) :
    (∑ x,if good x then p x else 0)-(∑ x,if good x then q x else 0)≤
      (1/2:ℝ)*∑ x,|p x-q x| := by
  classical
  have hh (x:Ω) : 2*((if good x then p x else 0)-(if good x then q x else 0))≤
      |p x-q x|+(p x-q x) := by
    split_ifs
    · linarith [le_abs_self (p x-q x)]
    · linarith [neg_le_abs (p x-q x)]
  have hsum : (∑ x,2*((if good x then p x else 0)-(if good x then q x else 0)))≤
      ∑ x,(|p x-q x|+(p x-q x)) := Finset.sum_le_sum fun x _=>hh x
  rw [←Finset.mul_sum,Finset.sum_sub_distrib,Finset.sum_add_distrib,Finset.sum_sub_distrib,hMass] at hsum
  linarith

end ClockworkPosterior
#print axioms ClockworkPosterior.tv_good_event

namespace ClockworkPosterior
open scoped BigOperators

section ReverseTV
variable {S J:Type*} [Fintype S] [Fintype J]

noncomputable def forwardObs (μ:S→ℝ) (K:ℕ→S→J→S→ℝ) (i n:ℕ) (w:Fin n→J) : ℝ :=
  ∑ s,pMass μ K i s*ClockworkTransport.clockedLaw K (List.ofFn w) i s

noncomputable def reverseObs (μ:S→ℝ) (K:ℕ→S→J→S→ℝ) (i n:ℕ) (w:Fin n→J) : ℝ :=
  ∑ s,pMass μ K (i+n) s*backwardObservedLaw μ K i (List.ofFn w) s

theorem reverseObs_eq (μ:S→ℝ) (K:ℕ→S→J→S→ℝ) (i n:ℕ)
    (hμ:∀ s,0≤μ s) (hK:∀ n s j t,0≤K n s j t) (w:Fin n→J) :
    reverseObs μ K i n w=forwardObs μ K i n (reverseWordEquiv J n w) := by
  unfold reverseObs forwardObs
  rw [ofFn_reverseWord]
  simpa using reverse_observed_clocked μ K i hμ hK (List.ofFn w)

theorem clockedLaw_sum_one (K:ℕ→S→J→S→ℝ)
    (hK1:∀ n s,∑ j,∑ t,K n s j t=1) :
    ∀ n i s,∑ w:Fin n→J,ClockworkTransport.clockedLaw K (List.ofFn w) i s=1 := by
  intro n
  induction n with
  | zero=>intro i s; simp [ClockworkTransport.clockedLaw]
  | succ n ih=>
    intro i s
    rw [←Equiv.sum_comp (Fin.consEquiv fun _ : Fin (n+1)=>J),Fintype.sum_prod_type]
    simp only [Fin.consEquiv_apply,List.ofFn_succ,Fin.cons_zero,Fin.cons_succ,ClockworkTransport.clockedLaw]
    apply Eq.trans _ (hK1 i s)
    apply Finset.sum_congr rfl
    intro a _
    rw [Finset.sum_comm]
    simp_rw [←Finset.mul_sum,ih,mul_one]

theorem forwardObs_sum_one (μ:S→ℝ) (K:ℕ→S→J→S→ℝ)
    (hμ1:∑ s,μ s=1) (hK1:∀ n s,∑ j,∑ t,K n s j t=1) (i n:ℕ) :
    ∑ w:Fin n→J,forwardObs μ K i n w=1 := by
  unfold forwardObs
  rw [Finset.sum_comm]
  simp_rw [←Finset.mul_sum,clockedLaw_sum_one K hK1,mul_one,pMass_total μ K hμ1 hK1]

theorem reverseObs_sum_one (μ:S→ℝ) (K:ℕ→S→J→S→ℝ) (i n:ℕ)
    (hμ:∀ s,0≤μ s) (hμ1:∑ s,μ s=1)
    (hK:∀ n s j t,0≤K n s j t) (hK1:∀ n s,∑ j,∑ t,K n s j t=1) :
    ∑ w:Fin n→J,reverseObs μ K i n w=1 := by
  simp_rw [reverseObs_eq μ K i n hμ hK]
  rw [Equiv.sum_comp]
  exact forwardObs_sum_one μ K hμ1 hK1 i n

theorem uniform_success_lower (μ:S→ℝ) (K:ℕ→S→J→S→ℝ) (R:J→Plane→ₗ[ℝ]Plane)
    [Nonempty J]
    (x0:Plane) (i n:ℕ) (hμ:∀ s,0≤μ s) (hμ1:∑ s,μ s=1)
    (hK:∀ n s j t,0≤K n s j t) (hK1:∀ n s,∑ j,∑ t,K n s j t=1)
    (hR:∀ j v,sq (R j v)=sq v) (hr:sq x0≤4/25)
    (hE:1/625≤energyAt μ K R x0 (i+n))
    (hDrop:energyAt μ K R x0 i-energyAt μ K R x0 (i+n)≤(4/25)/1000000)
    (hTV:(1/2:ℝ)*(∑ w:Fin n→J,|forwardObs μ K i n w-1/(Fintype.card J:ℝ)^n|)≤1/800) :
    (1/800:ℝ)≤∑ w:Fin n→J,(by classical exact if reverseSuccess μ K R x0 i n (1/5000) w then (1:ℝ)/(Fintype.card J:ℝ)^n else 0) := by
  classical
  let uniform : (Fin n→J)→ℝ := fun _=>1/(Fintype.card J:ℝ)^n
  have hU1 : ∑ w,uniform w=1 := by
    have hpos:0<(Fintype.card J:ℝ):=by exact_mod_cast Fintype.card_pos
    simp [uniform,div_eq_mul_inv,ne_of_gt (pow_pos hpos n)]
  have hMass : (∑ w,reverseObs μ K i n w)=∑ w,uniform w := by
    rw [reverseObs_sum_one μ K i n hμ hμ1 hK hK1,hU1]
  have hTVrev : (1/2:ℝ)*∑ w,|reverseObs μ K i n w-uniform w|≤1/800 := by
    simp_rw [reverseObs_eq μ K i n hμ hK]
    have he : (∑ w:Fin n→J,|forwardObs μ K i n (reverseWordEquiv J n w)-uniform w|)=
        ∑ w:Fin n→J,|forwardObs μ K i n w-uniform w| :=
      Equiv.sum_comp (reverseWordEquiv J n) (fun w => |forwardObs μ K i n w-uniform w|)
    rw [he]
    exact hTV
  have hEvent:=tv_good_event (reverseObs μ K i n) uniform (reverseSuccess μ K R x0 i n (1/5000)) hMass
  have hg:=observable_good_reverse_mass μ K R x0 i n hμ hμ1 hK hK1 hR hr hE hDrop
  change (1/400:ℝ)≤∑ w,if reverseSuccess μ K R x0 i n (1/5000) w then reverseObs μ K i n w else 0 at hg
  change (1/800:ℝ)≤∑ w,if reverseSuccess μ K R x0 i n (1/5000) w then uniform w else 0
  linarith only [hEvent,hg,hTVrev]

end ReverseTV
end ClockworkPosterior
#print axioms ClockworkPosterior.uniform_success_lower

namespace ClockworkPosterior
open scoped BigOperators

theorem uniform_success_mass_eq_card {J:Type*} [Fintype J] (n:ℕ) (good:(Fin n→J)→Prop)
    [DecidablePred good] :
    (∑ w:Fin n→J,if good w then (1:ℝ)/(Fintype.card J:ℝ)^n else 0)=
      ((Finset.univ.filter good).card:ℝ)/(Fintype.card J:ℝ)^n := by
  rw [←Finset.sum_filter]
  simp [div_eq_mul_inv]

end ClockworkPosterior
