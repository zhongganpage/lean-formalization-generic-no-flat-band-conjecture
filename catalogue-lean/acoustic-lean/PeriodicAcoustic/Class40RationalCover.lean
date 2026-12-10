import PeriodicAcoustic.Class39RepetitionProfile

/-! A rational closed slope is removed by a linear change of marked cell.
The inverse descends as a torus cover and preserves the axial variable up
to a transverse translation. -/

noncomputable section

open UnitAddTorus
open scoped ContDiff Matrix BigOperators

namespace PeriodicAcoustic.Class40

open Class35 Class37 Class39 Class43

attribute [local instance] circleHaarMeasureSpace

def rationalSlope (q : ℕ) (b : Fin 2 → ℤ) : TransversePhase :=
  fun j => (b j : ℝ)/(q : ℝ)

/-- From the marked coordinates with zero slope to the original marked
coordinates. The first coordinate is sheared by an integer form. -/
def rationalSlopeCoverCell (q : ℕ) (b : Fin 2 → ℤ) (x : Cell) : Cell :=
  ![x 0+b 0 • x 1+b 1 • x 2,q • x 1,q • x 2]

theorem rationalSlopeCoverCell_continuous (q : ℕ) (b : Fin 2 → ℤ) :
    Continuous (rationalSlopeCoverCell q b) := by
  apply continuous_pi
  intro i
  fin_cases i
  · exact ((continuous_apply (0 : Fin 3)).add
      ((continuous_zsmul (b 0)).comp (continuous_apply (1 : Fin 3)))).add
      ((continuous_zsmul (b 1)).comp (continuous_apply (2 : Fin 3)))
  · exact (continuous_nsmul q).comp (continuous_apply (1 : Fin 3))
  · exact (continuous_nsmul q).comp (continuous_apply (2 : Fin 3))

private def rationalSlopeCoverLinear (q : ℕ) (hq : 0 < q) (b : Fin 2 → ℤ) : Phase ≃ₗ[ℝ] Phase where
  toFun x := ![x 0-rationalSlope q b 0*x 1-rationalSlope q b 1*x 2,x 1/q,x 2/q]
  invFun y := ![y 0+(b 0 : ℝ)*y 1+(b 1 : ℝ)*y 2,(q : ℝ)*y 1,(q : ℝ)*y 2]
  map_add' x y := by
    funext i
    fin_cases i <;> simp [Pi.add_apply] <;> ring
  map_smul' r x := by
    funext i
    fin_cases i <;> simp [Pi.smul_apply,smul_eq_mul] <;> ring
  left_inv x := by
    have hn : (q : ℝ) ≠ 0 := by exact_mod_cast hq.ne'
    funext i
    fin_cases i <;> simp [rationalSlope]
    all_goals field_simp
    all_goals ring
  right_inv x := by
    have hn : (q : ℝ) ≠ 0 := by exact_mod_cast hq.ne'
    funext i
    fin_cases i <;> simp [rationalSlope]
    all_goals field_simp
    all_goals ring

def rationalSlopeCoverChart (q : ℕ) (hq : 0 < q) (b : Fin 2 → ℤ) : EuclideanLinearChart :=
  (rationalSlopeCoverLinear q hq b).toContinuousLinearEquiv

theorem rationalSlopeCoverChart_apply (q : ℕ) (hq : 0 < q) (b : Fin 2 → ℤ) (x : Phase) :
    rationalSlopeCoverChart q hq b x =
      ![x 0-rationalSlope q b 0*x 1-rationalSlope q b 1*x 2,x 1/q,x 2/q] := rfl

theorem rationalSlopeCoverChart_symm_apply (q : ℕ) (hq : 0 < q) (b : Fin 2 → ℤ) (y : Phase) :
    (rationalSlopeCoverChart q hq b).symm y =
      ![y 0+(b 0 : ℝ)*y 1+(b 1 : ℝ)*y 2,(q : ℝ)*y 1,(q : ℝ)*y 2] := rfl

theorem rationalSlopeCoverCell_torusProjection (q : ℕ) (hq : 0 < q) (b : Fin 2 → ℤ) (x : Phase) :
    rationalSlopeCoverCell q b (torusProjection x) =
      torusProjection ((rationalSlopeCoverChart q hq b).symm x) := by
  funext i
  fin_cases i
  · change (x 0 : UnitAddCircle)+b 0 • (x 1 : UnitAddCircle)+b 1 • (x 2 : UnitAddCircle) =
      (↑(x 0+(b 0 : ℝ)*x 1+(b 1 : ℝ)*x 2) : UnitAddCircle)
    rw [← zsmul_eq_mul,← zsmul_eq_mul,AddCircle.coe_add,AddCircle.coe_add,
      AddCircle.coe_zsmul,AddCircle.coe_zsmul]
  · change q • (x 1 : UnitAddCircle) = (↑((q : ℝ)*x 1) : UnitAddCircle)
    rw [← nsmul_eq_mul,AddCircle.coe_nsmul]
  · change q • (x 2 : UnitAddCircle) = (↑((q : ℝ)*x 2) : UnitAddCircle)
    rw [← nsmul_eq_mul,AddCircle.coe_nsmul]

theorem rationalSlopeCoverCell_chart (q : ℕ) (hq : 0 < q) (b : Fin 2 → ℤ) (x : Phase) :
    rationalSlopeCoverCell q b (torusProjection (rationalSlopeCoverChart q hq b x)) =
      torusProjection x := by
  rw [rationalSlopeCoverCell_torusProjection q hq b,ContinuousLinearEquiv.symm_apply_apply]

set_option maxHeartbeats 1000000 in
theorem rationalSlopeCoverChart_conductivity (q : ℕ) (hq : 0 < q) (b : Fin 2 → ℤ)
    (α : Cell → ℝ) (C : Matrix (Fin 2) (Fin 2) ℝ) :
    (rationalSlopeCoverChart q hq b).ConductivityRelation
      (stationaryField α (fun _ => C) (rationalSlope q b))
      (stationaryField (α ∘ rationalSlopeCoverCell q b)
        (scaleTransverseTensor (fun _ => C) ((q : ℝ)⁻¹^2)) 0) := by
  intro x i j
  have hα := congrArg α (rationalSlopeCoverCell_chart q hq b x)
  have h₁ (r : ℝ) (f : Fin 2 → ℝ) : Fin.cases r f 1 = f 0 := rfl
  have h₂ (r : ℝ) (f : Fin 2 → ℝ) : Fin.cases r f 2 = f 1 := rfl
  fin_cases i <;> fin_cases j <;>
    simp [Fin.sum_univ_three,Fin.sum_univ_two,coordinateUnit,stationaryField,
      horizontalLift,scaleTransverseTensor,h₁,h₂,hα] <;>
    simp [rationalSlopeCoverChart_apply,div_eq_mul_inv] <;> ring

theorem rationalSlopeCoverCell_smooth_profile (q : ℕ) (hq : 0 < q) (b : Fin 2 → ℤ)
    {α : Cell → ℝ} (hα : SmoothPeriodicScalar (fun x => (α x : ℂ))) :
    SmoothPeriodicScalar (fun x => (α (rationalSlopeCoverCell q b x) : ℂ)) := by
  change ContDiff ℝ ∞ (fun x : Phase => (α (rationalSlopeCoverCell q b (torusProjection x)) : ℂ))
  simp_rw [rationalSlopeCoverCell_torusProjection q hq b]
  exact hα.comp (rationalSlopeCoverChart q hq b).symm.toContinuousLinearMap.contDiff

private theorem rationalSlopeCoverCell_translate (q : ℕ) (b : Fin 2 → ℤ) (x : Cell) (t : ℝ) :
    rationalSlopeCoverCell q b (x + coordinateShift 0 t) =
      rationalSlopeCoverCell q b x + coordinateShift 0 t := by
  funext i
  fin_cases i <;> simp [rationalSlopeCoverCell,coordinateShift]
  all_goals abel

theorem realCoordinateDeriv_zero_rationalSlopeCoverCell (q : ℕ) (b : Fin 2 → ℤ) (α : Cell → ℝ) :
    realCoordinateDeriv 0 (α ∘ rationalSlopeCoverCell q b) =
      (realCoordinateDeriv 0 α) ∘ rationalSlopeCoverCell q b := by
  funext x
  simp only [realCoordinateDeriv,Function.comp_apply,rationalSlopeCoverCell_translate]

theorem axialDerivativesBounded_rationalSlopeCoverCell {N : ℕ} {B : ℝ} {α : Cell → ℝ}
    (hα : AxialDerivativesBounded N B α) (q : ℕ) (b : Fin 2 → ℤ) :
    AxialDerivativesBounded N B (α ∘ rationalSlopeCoverCell q b) := by
  have he (n : ℕ) : (realCoordinateDeriv 0)^[n] (α ∘ rationalSlopeCoverCell q b) =
      ((realCoordinateDeriv 0)^[n] α) ∘ rationalSlopeCoverCell q b := by
    induction n with
    | zero => rfl
    | succ n ih => rw [Function.iterate_succ_apply',Function.iterate_succ_apply',ih,
        realCoordinateDeriv_zero_rationalSlopeCoverCell]
  intro n hn x
  rw [he]
  exact hα n hn _

theorem transverseFunction_rationalSlopeCoverCell {X : Type*} {V : Cell → X}
    (hV : TransverseFunction V) (q : ℕ) (b : Fin 2 → ℤ) :
    TransverseFunction (V ∘ rationalSlopeCoverCell q b) := by
  intro x y h
  apply hV
  intro i hi
  fin_cases i
  · exact (hi rfl).elim
  · exact congrArg (q • ·) (h 1 (by decide))
  · exact congrArg (q • ·) (h 2 (by decide))

end PeriodicAcoustic.Class40
