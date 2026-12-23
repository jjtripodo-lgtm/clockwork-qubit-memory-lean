module

public import ClockworkInstrument

@[expose] public section

namespace ClockworkPhysical
open Matrix Complex
open scoped BigOperators Matrix ComplexOrder
open ClockworkUpper

theorem trace_physical_map (q α : ℝ) (a : Symbol) (X : Q) :
    (physicalMap q α a X).trace = (effect q α a * X).trace := by
  unfold physicalMap effect
  rw [Matrix.add_mul,Matrix.trace_add,Matrix.trace_add]
  have hl (K : Q) : (K*X*Kᴴ).trace = (Kᴴ*K*X).trace := by
    rw [Matrix.trace_mul_comm (K*X) Kᴴ,← Matrix.mul_assoc]
  exact congrArg₂ (·+·) (hl _) (hl _)

theorem trace_preserving (q α : ℝ) (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (X : Q) :
    (∑ a : Symbol, (physicalMap q α a X).trace) = X.trace := by
  simp_rw [trace_physical_map]
  rw [← Matrix.trace_sum,← Matrix.sum_mul,effect_completeness q α hq0 hq1,one_mul]

theorem physicalMap_positive (q α : ℝ) (a : Symbol) (X : Q) (hX : X.PosSemidef) :
    (physicalMap q α a X).PosSemidef := by
  unfold physicalMap
  exact (hX.mul_mul_conjTranspose_same _).add (hX.mul_mul_conjTranspose_same _)

theorem bloch_zero : bloch (0:V) = 0 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [bloch]

theorem bloch_add (u v : V) : bloch (u+v) = bloch u+bloch v := by
  ext i j
  change bloch (u+v) i j = bloch u i j+bloch v i j
  fin_cases i <;> fin_cases j <;> simp [bloch] <;> ring

theorem bloch_sum {I : Type*} (s : Finset I) (v : I → V) :
    bloch (∑ i ∈ s,v i) = ∑ i ∈ s,bloch (v i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [bloch_zero]
  | insert i s hi ih => rw [Finset.sum_insert hi,Finset.sum_insert hi,bloch_add,ih]

theorem initial_density_matrix : bloch (v3 1 0 0) = (1/2:ℂ) • (1:Q) := by
  ext i j
  change bloch (v3 1 0 0) i j = (1/2:ℂ)*(1:Q) i j
  fin_cases i <;> fin_cases j <;> norm_num [bloch,v3]

theorem initial_density_pos : (bloch (v3 1 0 0)).PosSemidef := by
  rw [initial_density_matrix]
  let A : Q := (Real.sqrt (1/2):ℂ) • (1:Q)
  have H : A*Aᴴ = (1/2:ℂ) • (1:Q) := by
    have H := sqrt_scale_sandwich (1/2) (by norm_num) (1:Q) (1:Q)
    simp only [Matrix.mul_one, Matrix.conjTranspose_one] at H
    have hh : ((1/2:ℝ):ℂ) = (1/2:ℂ) := by norm_num
    rw [hh] at H
    exact H
  rw [← H]
  exact Matrix.posSemidef_self_mul_conjTranspose _

theorem physical_stationary (q α : ℝ) (hq0 : 0 ≤ q) (hq1 : q ≤ 1) :
    (∑ a : Symbol,physicalMap q α a (bloch (v3 1 0 0))) = bloch (v3 1 0 0) := by
  simp_rw [physical_planar_bridge q α hq0 hq1]
  rw [← bloch_sum Finset.univ,initial_stationary]

/-- The actual Kraus quantum instrument is CP on any finite ancillary space,
trace-preserving when outcomes are forgotten, stationary at the maximally
mixed initial density, and has exactly the literal observed-word law. -/
theorem physical_instrument_record (q α : ℝ) (hq0 : 0 ≤ q) (hq1 : q ≤ 1) :
    (∑ a : Symbol, effect q α a) = (1:Q) ∧
    (bloch (v3 1 0 0)).PosSemidef ∧ (bloch (v3 1 0 0)).trace = 1 ∧
    (∑ a : Symbol, physicalMap q α a (bloch (v3 1 0 0))) = bloch (v3 1 0 0) ∧
    (∀ X : Q, (∑ a : Symbol, (physicalMap q α a X).trace) = X.trace) ∧
    ∀ w : List Symbol, (quantumWord q α w (bloch (v3 1 0 0))).trace =
      (ClockworkTransport.suffixFunctional (channel q α) mass w (v3 1 0 0):ℂ) := by
  exact ⟨effect_completeness q α hq0 hq1,initial_density_pos,
    by rw [initial_density_matrix,Matrix.trace_smul,Matrix.trace_one]; norm_num,
    physical_stationary q α hq0 hq1,trace_preserving q α hq0 hq1,
    fun w => actual_word_trace q α hq0 hq1 w _⟩

#print axioms trace_preserving
#print axioms physical_instrument_record
end ClockworkPhysical
