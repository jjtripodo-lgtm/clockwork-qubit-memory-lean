module


public import ClockworkPosteriorMarked

@[expose] public section
namespace ClockworkPosterior
open scoped BigOperators
open Real ClockworkUpper
noncomputable def literalReadoutY (k:Fin 12) : Plane :=
  ![-cos (prepareAngle k),-sin (prepareAngle k)]
noncomputable def literalX0 : Plane := ![(2/5:ℝ),0]
theorem literalX0_sq : sq literalX0=4/25 := by norm_num [sq,literalX0]
theorem literalReadoutY_sq (k:Fin 12) : sq (literalReadoutY k)=1 := by
  simp [sq,literalReadoutY,cos_sq_add_sin_sq]
theorem literalReadoutY_zero (x:Plane) : ∑ k,dot x (literalReadoutY k)=0 := by
  simp only [dot,literalReadoutY,Matrix.cons_val_zero,Matrix.cons_val_one,mul_neg,
    Finset.sum_add_distrib]
  simp_rw [Finset.sum_neg_distrib,←Finset.mul_sum,prepare_cos_sum,prepare_sin_sum]
  ring
theorem readoutQuarter (i:Fin 9) :
    prepareAngle (Fin.natAdd 3 i)=prepareAngle (Fin.castAdd 3 i)+π/2 := by
  simp [prepareAngle];ring
theorem literalReadoutY_tight (x:Plane) : ∑ k,(dot x (literalReadoutY k))^2=(Fintype.card (Fin 12):ℝ)*sq x/2 := by
  have h6 (i:Fin 6):prepareAngle (Fin.natAdd 6 i)=prepareAngle (Fin.castAdd 6 i)+π := by
    simp [prepareAngle];ring
  have h3 (i:Fin 3):
      prepareAngle (Fin.castAdd 6 (Fin.natAdd 3 i))=
      prepareAngle (Fin.castAdd 6 (Fin.castAdd 3 i))+π/2 := by
    simp [prepareAngle];ring
  have hw (i:Fin 6) : (dot x (literalReadoutY (Fin.natAdd 6 i)))^2=
      (dot x (literalReadoutY (Fin.castAdd 6 i)))^2 := by
    simp only [dot,literalReadoutY,Matrix.cons_val_zero,Matrix.cons_val_one,h6,cos_add_pi,sin_add_pi]
    ring
  change (∑ k:Fin (6+6),(dot x (literalReadoutY k))^2)=_
  rw [Fin.sum_univ_add]
  simp_rw [hw]
  change (∑ k:Fin (3+3),(dot x (literalReadoutY (Fin.castAdd 6 k)))^2)+
    (∑ k:Fin (3+3),(dot x (literalReadoutY (Fin.castAdd 6 k)))^2)=_
  rw [Fin.sum_univ_add]
  have hpair (i:Fin 3) : (dot x (literalReadoutY (Fin.castAdd 6 (Fin.castAdd 3 i))))^2+
      (dot x (literalReadoutY (Fin.castAdd 6 (Fin.natAdd 3 i))))^2=sq x := by
    simp only [dot,literalReadoutY,Matrix.cons_val_zero,Matrix.cons_val_one,h3,cos_add_pi_div_two,sin_add_pi_div_two,sq]
    let θ:=prepareAngle (Fin.castAdd 6 (Fin.castAdd 3 i))
    change (x 0 * -cos θ+x 1 * -sin θ)^2+(x 0 * -(-sin θ)+x 1 * -cos θ)^2=x 0^2+x 1^2
    calc
      _ = (cos θ^2+sin θ^2)*(x 0^2+x 1^2) := by ring
      _ = _ := by rw [cos_sq_add_sin_sq,one_mul]
  rw [←Finset.sum_add_distrib]
  simp_rw [hpair,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
  ring
#print axioms literalReadoutY_tight
end ClockworkPosterior
