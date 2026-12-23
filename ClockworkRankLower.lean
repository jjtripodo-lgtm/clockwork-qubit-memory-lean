module

public import ClockworkCutRank
public import ClockworkCutMinor

@[expose] public section

namespace ClockworkUpper
open scoped BigOperators
open Matrix Real

def iMark : Fin 3 → Fin 12 := ![0,3,6]

theorem mark_angles (i : Fin 3) :
    prepareAngle (iMark i) = ![0, π/2, π] i := by
  fin_cases i <;> norm_num [prepareAngle,iMark] <;> ring

theorem mark_readout (i j : Fin 3) :
    readout (iMark j) (prep (iMark i)) = ClockworkCutMinor.markMinor (2/5) i j := by
  change 1-cos (prepareAngle (iMark j))*((2/5)*cos (prepareAngle (iMark i))) -
    sin (prepareAngle (iMark j))*((2/5)*sin (prepareAngle (iMark i))) = _
  rw [mark_angles,mark_angles]
  fin_cases i <;> fin_cases j <;>
    norm_num [ClockworkCutMinor.markMinor,cos_zero,sin_zero,cos_pi_div_two,sin_pi_div_two,cos_pi,sin_pi]

def rowWord (t : ℕ) (i : Fin 3) : Fin (t+1) → Symbol :=
  Fin.snoc (fun _ => Sum.inl false) (Sum.inr (0,iMark i))
def colWord (s : ℕ) (j : Fin 3) : Fin (s+1) → Symbol :=
  Fin.cons (Sum.inr (iMark j,0)) (fun _ => Sum.inl false)

theorem rowWord_list (t : ℕ) (i : Fin 3) :
    List.ofFn (rowWord t i) = List.replicate t (Sum.inl false) ++ [Sum.inr (0,iMark i)] := by
  rw [List.ofFn_succ_last]
  simp [rowWord, List.ofFn_const]

theorem colWord_list (s : ℕ) (j : Fin 3) :
    List.ofFn (colWord s j) = Sum.inr (iMark j,0) :: List.replicate s (Sum.inl false) := by
  rw [List.ofFn_succ]
  simp [colWord,List.ofFn_const]

theorem identity_prefix (q α : ℝ) :
    ∀ (t : ℕ) (w : List Symbol) (v : V),
      ClockworkTransport.suffixFunctional (channel q α) mass (List.replicate t (Sum.inl false)++w) v =
        (q/2)^t * ClockworkTransport.suffixFunctional (channel q α) mass w v := by
  intro t
  induction t with
  | zero => intro w v; simp
  | succ t ih =>
    intro w v
    simp only [List.replicate_succ,List.cons_append,ClockworkTransport.suffixFunctional,LinearMap.comp_apply]
    rw [ih]
    change (q/2)^t * (ClockworkTransport.suffixFunctional (channel q α) mass w) ((q/2) • v) = _
    rw [map_smul,smul_eq_mul,pow_succ]
    ring

theorem two_reset_minor (q α : ℝ) (t s : ℕ) (i j : Fin 3) :
    chronologicalCut q α (t+1) (s+1) (rowWord t i) (colWord s j) =
      ((q/2)^(t+s)*((1-q)/144)^2) * ClockworkCutMinor.markMinor (2/5) i j := by
  rw [chronologicalCut,rowWord_list,colWord_list,List.append_assoc]
  rw [identity_prefix]
  simp only [List.singleton_append,ClockworkTransport.suffixFunctional,LinearMap.comp_apply]
  have hlast (v : V) :
      ClockworkTransport.suffixFunctional (channel q α) mass (List.replicate s (Sum.inl false)) v =
        (q/2)^s * mass v := by
    simpa [ClockworkTransport.suffixFunctional] using identity_prefix q α s [] v
  rw [hlast]
  simp only [channel,LinearMap.smul_apply,LinearMap.smulRight_apply,map_smul,
    smul_eq_mul,mass,LinearMap.proj_apply,prep,v3,Matrix.cons_val_zero]
  simp only [readout,LinearMap.sub_apply,LinearMap.proj_apply,LinearMap.smul_apply,smul_eq_mul]
  -- Reduce stationarity readout and reassemble literal mark.
  simp
  rw [pow_add]
  have hm := mark_readout i j
  change 1-cos (prepareAngle (iMark j))*((2/5)*cos (prepareAngle (iMark i))) -
    sin (prepareAngle (iMark j))*((2/5)*sin (prepareAngle (iMark i))) = _ at hm
  rw [← hm]
  ring

#print axioms two_reset_minor

theorem every_internal_cut_rank_three (q α : ℝ) (hq0 : 0 < q) (hq1 : q < 1)
    (t s : ℕ) : (chronologicalCut q α (t+1) (s+1)).rank = 3 := by
  let c := (q/2)^(t+s)*((1-q)/144)^2
  have hc : c ≠ 0 := by dsimp [c]; positivity
  have hM : (chronologicalCut q α (t+1) (s+1)).submatrix (rowWord t) (colWord s) =
      c • ClockworkCutMinor.markMinor (2/5) := by
    ext i j
    exact two_reset_minor q α t s i j
  have hdet : ((chronologicalCut q α (t+1) (s+1)).submatrix (rowWord t) (colWord s)).det ≠ 0 := by
    rw [hM,Matrix.det_smul]
    exact mul_ne_zero (pow_ne_zero _ hc) ClockworkCutMinor.physical_mark_minor_nonsingular
  have hminor := Matrix.rank_of_det_ne_zero hdet
  have hle := Matrix.rank_submatrix_le (chronologicalCut q α (t+1) (s+1)) (rowWord t) (colWord s)
  have h3 : 3 ≤ (chronologicalCut q α (t+1) (s+1)).rank := by simpa [hminor] using hle
  exact le_antisymm (ordinary_rank_le_three q α (t+1) (s+1)) h3

#print axioms every_internal_cut_rank_three
end ClockworkUpper
