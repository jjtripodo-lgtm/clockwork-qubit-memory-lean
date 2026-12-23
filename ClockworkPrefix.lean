module

public import ClockworkLiteralRival
public import ClockworkStationary

@[expose] public section
namespace ClockworkPrefix
open ClockworkUpper ClockworkTransport
open ClockworkDoob
open scoped BigOperators

noncomputable def runState (q α : ℝ) : List Symbol → V → V
  | [],v => v
  | a::w,v => runState q α w (channel q α a v)

theorem suffix_append (q α : ℝ) : ∀ (w u : List Symbol) (v : V),
    suffixFunctional (channel q α) mass (w++u) v =
      suffixFunctional (channel q α) mass u (runState q α w v) := by
  intro w
  induction w with
  | nil => intro u v; rfl
  | cons a w ih => intro u v; exact ih u (channel q α a v)

theorem runState_mass (q α : ℝ) (w : List Symbol) (v : V) :
    mass (runState q α w v)=suffixFunctional (channel q α) mass w v := by
  simpa [suffixFunctional] using (suffix_append q α w [] v).symm

noncomputable def truePrefix (q α : ℝ) (w : List Symbol) : ℝ :=
    suffixFunctional (channel q α) mass w (v3 1 0 0)

noncomputable def truePost (q α : ℝ) (w : List Symbol) : V :=
    (truePrefix q α w)⁻¹ • runState q α w (v3 1 0 0)

theorem truePost_mass (q α : ℝ) (w : List Symbol) (hp : 0 < truePrefix q α w) :
    mass (truePost q α w)=1 := by
  rw [truePost,map_smul,smul_eq_mul,runState_mass]
  exact inv_mul_cancel₀ hp.ne'

theorem truePrefix_factor (q α : ℝ) (w u : List Symbol) (hp : 0 < truePrefix q α w) :
    truePrefix q α (w++u)=truePrefix q α w*suffixFunctional (channel q α) mass u (truePost q α w) := by
  rw [truePrefix,suffix_append,truePost,map_smul,smul_eq_mul]
  rw [← mul_assoc,mul_inv_cancel₀ hp.ne',one_mul]

variable {S : Type*} [Fintype S]
noncomputable def rivalPrefix (K : ℕ → S → Symbol → S → ℝ) (μ : S → ℝ) (w : List Symbol) : ℝ :=
  ∑ i,μ i*clockedLaw K w 0 i

noncomputable def rivalUnnorm (K : ℕ → S → Symbol → S → ℝ) (μ : S → ℝ) (w : List Symbol) (j : S) : ℝ :=
  ∑ i,μ i*block K w 0 i j

noncomputable def rivalPost (K : ℕ → S → Symbol → S → ℝ) (μ : S → ℝ) (w : List Symbol) (j : S) : ℝ :=
  rivalUnnorm K μ w j / rivalPrefix K μ w

theorem rival_append (K : ℕ → S → Symbol → S → ℝ) (μ : S → ℝ) (w u : List Symbol) :
    rivalPrefix K μ (w++u)=∑ j,rivalUnnorm K μ w j*clockedLaw K u w.length j := by
  unfold rivalPrefix rivalUnnorm
  simp_rw [ClockworkLiteralSelector.clockedLaw_eq_weight,weight_append]
  simp_rw [Finset.mul_sum,Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl; intro j _
  apply Finset.sum_congr rfl; intro i _
  ring

theorem rivalUnnorm_sum (K : ℕ → S → Symbol → S → ℝ) (μ : S → ℝ) (w : List Symbol) :
    (∑ j,rivalUnnorm K μ w j)=rivalPrefix K μ w := by
  simpa [clockedLaw] using (rival_append K μ w []).symm

theorem rivalPost_sum (K : ℕ → S → Symbol → S → ℝ) (μ : S → ℝ) (w : List Symbol)
    (hp : 0<rivalPrefix K μ w) : ∑ j,rivalPost K μ w j=1 := by
  unfold rivalPost
  simp_rw [div_eq_mul_inv]
  rw [← Finset.sum_mul,rivalUnnorm_sum,mul_inv_cancel₀ hp.ne']

theorem rivalPost_nonneg (K : ℕ → S → Symbol → S → ℝ) (μ : S → ℝ) (w : List Symbol)
    (hK : ∀ t i a j,0≤K t i a j) (hμ : ∀ i,0≤μ i) (hp : 0<rivalPrefix K μ w) :
    ∀ j,0≤rivalPost K μ w j := by
  intro j
  apply div_nonneg _ hp.le
  exact Finset.sum_nonneg (fun i _=>mul_nonneg (hμ i) (block_nonneg K hK w 0 i j))

theorem rivalPrefix_factor (K : ℕ → S → Symbol → S → ℝ) (μ : S → ℝ) (w u : List Symbol)
    (hp : 0<rivalPrefix K μ w) :
    rivalPrefix K μ (w++u)=rivalPrefix K μ w*
      (∑ j,rivalPost K μ w j*clockedLaw K u w.length j) := by
  rw [rival_append,Finset.mul_sum]
  apply Finset.sum_congr rfl; intro j _
  unfold rivalPost
  field_simp

theorem rival_word_sum (K : ℕ → S → Symbol → S → ℝ)
    (hK : ∀ t i,∑ a,∑ j,K t i a j=1) :
    ∀ n t i, (∑ w : Fin n → Symbol,clockedLaw K (List.ofFn w) t i)=1 := by
  intro n
  induction n with
  | zero => intro t i; simp [clockedLaw]
  | succ n ih =>
    intro t i
    rw [← Equiv.sum_comp (Fin.consEquiv (fun _ : Fin (n+1) => Symbol)),Fintype.sum_prod_type]
    simp only [Fin.consEquiv_apply,List.ofFn_succ,Fin.cons_zero,Fin.cons_succ,clockedLaw]
    apply Eq.trans _ (hK t i)
    apply Finset.sum_congr rfl; intro a _
    rw [Finset.sum_comm]
    simp_rw [←Finset.mul_sum,ih,mul_one]

theorem true_prefix_consistency (q α : ℝ) (w : List Symbol) (L : ℕ) :
    (∑ u : Fin L → Symbol,truePrefix q α (w++List.ofFn u))=truePrefix q α w := by
  simp_rw [truePrefix,suffix_append,record_mass_sum,runState_mass]

theorem rival_prefix_consistency (K : ℕ → S → Symbol → S → ℝ) (μ : S → ℝ)
    (hK : ∀ t i,∑ a,∑ j,K t i a j=1) (w : List Symbol) (L : ℕ) :
    (∑ u : Fin L → Symbol,rivalPrefix K μ (w++List.ofFn u))=rivalPrefix K μ w := by
  simp_rw [rival_append]
  rw [Finset.sum_comm]
  simp_rw [←Finset.mul_sum,rival_word_sum K hK,mul_one,rivalUnnorm_sum]

#print axioms truePost_mass
#print axioms truePrefix_factor
#print axioms rivalPost_nonneg
#print axioms rivalPost_sum
#print axioms rivalPrefix_factor
#print axioms true_prefix_consistency
#print axioms rival_prefix_consistency
end ClockworkPrefix
/- Isolated strict stdin replay against ClockworkLiteralRival and ClockworkStationary oleans: exit 0, seven printed declarations standard axioms only. -/

