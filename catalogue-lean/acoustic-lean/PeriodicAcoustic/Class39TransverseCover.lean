import PeriodicAcoustic.Class37SmoothNoFlat
import PeriodicAcoustic.WholeSpaceLinearCovariance

/-! Exact transverse repetition at constant transverse conductivity is a
linear cover. In the short cell the conductivity increases by the square
of the covering degree. -/

noncomputable section

open UnitAddTorus
open scoped ContDiff BigOperators

namespace PeriodicAcoustic.Class39

open Class35 Class37 Class43
attribute [local instance] circleHaarMeasureSpace

/-- Repeat both transverse coordinates with the same integer degree. -/
def transverseCoverCell (j : ℕ) (x : Cell) : Cell := ![x 0,j • x 1,j • x 2]

theorem transverseCoverCell_continuous (j : ℕ) : Continuous (transverseCoverCell j) := by
  apply continuous_pi
  intro i
  fin_cases i
  · exact continuous_apply (0 : Fin 3)
  · exact (continuous_nsmul j).comp (continuous_apply (1 : Fin 3))
  · exact (continuous_nsmul j).comp (continuous_apply (2 : Fin 3))

private def transverseCoverLinear (j : ℕ) (hj : 0 < j) : Phase ≃ₗ[ℝ] Phase where
  toFun x := ![x 0,(j : ℝ)*x 1,(j : ℝ)*x 2]
  invFun x := ![x 0,x 1/(j : ℝ),x 2/(j : ℝ)]
  map_add' x y := by
    funext i
    fin_cases i <;> simp [Pi.add_apply,mul_add]
  map_smul' r x := by
    funext i
    fin_cases i <;> simp [Pi.smul_apply,smul_eq_mul,mul_left_comm]
  left_inv x := by
    have h : (j : ℝ) ≠ 0 := ne_of_gt (by exact_mod_cast hj)
    funext i
    fin_cases i <;> simp [mul_comm (j : ℝ),h]
  right_inv x := by
    have h : (j : ℝ) ≠ 0 := ne_of_gt (by exact_mod_cast hj)
    funext i
    fin_cases i <;> simp [mul_comm (j : ℝ),h]

def transverseCoverChart (j : ℕ) (hj : 0 < j) : EuclideanLinearChart :=
  (transverseCoverLinear j hj).toContinuousLinearEquiv

theorem transverseCoverChart_apply (j : ℕ) (hj : 0 < j) (x : Phase) :
    transverseCoverChart j hj x = ![x 0,(j : ℝ)*x 1,(j : ℝ)*x 2] := rfl

theorem transverseCoverCell_torusProjection (j : ℕ) (hj : 0 < j) (x : Phase) :
    transverseCoverCell j (torusProjection x) = torusProjection (transverseCoverChart j hj x) := by
  funext i
  fin_cases i
  · rfl
  · change j • (x 1 : UnitAddCircle) = (↑((j : ℝ)*x 1) : UnitAddCircle)
    rw [← nsmul_eq_mul,AddCircle.coe_nsmul]
  · change j • (x 2 : UnitAddCircle) = (↑((j : ℝ)*x 2) : UnitAddCircle)
    rw [← nsmul_eq_mul,AddCircle.coe_nsmul]

/-- Repetition in physical coordinates agrees with transverse scaling in
short-cell coordinates and leaves the axial coefficient unchanged. -/
theorem transverseCoverChart_conductivity (j : ℕ) (hj : 0 < j) (α : Cell → ℝ)
    (C : Matrix (Fin 2) (Fin 2) ℝ) :
    (transverseCoverChart j hj).ConductivityRelation
      (stationaryField (α ∘ transverseCoverCell j) (fun _ => C) 0)
      (stationaryField α (scaleTransverseTensor (fun _ => C) ((j : ℝ)^2)) 0) := by
  intro x i k
  have hα := congrArg α (transverseCoverCell_torusProjection j hj x)
  change α (transverseCoverCell j (torusProjection x)) = _ at hα
  have hi₁ (r : ℝ) (f : Fin 2 → ℝ) : Fin.cases r f 1 = f 0 := rfl
  have hi₂ (r : ℝ) (f : Fin 2 → ℝ) : Fin.cases r f 2 = f 1 := rfl
  fin_cases i <;> fin_cases k <;>
    simp [Fin.sum_univ_two,transverseCoverChart_apply,coordinateUnit,Pi.single_apply,
      stationaryField,horizontalLift,hi₁,hi₂,scaleTransverseTensor,hα] <;> ring

theorem flat_iff_transverseCover (j : ℕ) (hj : 0 < j) (α : Cell → ℝ) (hα : Continuous α)
    (hαpos : ∀ x, 0 < α x) (C : Matrix (Fin 2) (Fin 2) ℝ)
    (hCpos : ∀ (z : TransversePhase), z ≠ 0 → 0 < transverseQuadratic C z) (E : ℝ) :
    Flat (stationaryField (α ∘ transverseCoverCell j) (fun _ => C) 0) E ↔
      Flat (stationaryField α (scaleTransverseTensor (fun _ => C) ((j : ℝ)^2)) 0) E := by
  let G := scaleTransverseTensor (fun _ => C) ((j : ℝ)^2)
  have hG (i k : Fin 2) : Continuous fun y => G y i k := continuous_const
  have hA := stationaryField_continuous (α ∘ transverseCoverCell j) (fun _ => C) 0
    (hα.comp (transverseCoverCell_continuous j)) (fun _ _ => continuous_const)
  have hB := stationaryField_continuous α G 0 hα hG
  have hj' : 0 < (j : ℝ) := by exact_mod_cast hj
  obtain ⟨a,ha,hellA⟩ := (positiveField_iff_uniform hA).mp
    (stationaryField_positive _ _ 0 (fun x => hαpos (transverseCoverCell j x)) (fun _ => hCpos))
  have hGpos (y : TransverseCell) (z : TransversePhase) (hz : z ≠ 0) :
      0 < ∑ i, ∑ k, G y i k*(z i*z k) := by
    have he : (∑ i, ∑ k, G y i k*(z i*z k)) = ((j : ℝ)^2)*transverseQuadratic C z := by
      simp only [G,scaleTransverseTensor,transverseQuadratic,Finset.mul_sum,mul_assoc]
    rw [he]
    exact mul_pos (sq_pos_of_pos hj') (hCpos z hz)
  obtain ⟨b,hb,hellB⟩ := (positiveField_iff_uniform hB).mp
    (stationaryField_positive α G 0 hαpos hGpos)
  exact EuclideanLinearChart.flat_iff_of_linear_cover (transverseCoverChart_conductivity j hj α C)
    (continuous_boundedField hA) (continuous_boundedField hB) a b ha hb hellA hellB E

/-- Exact fast transverse repetition excludes every flat energy, with no
restriction on the axial Fourier degree of the repeated profile. -/
theorem stationaryField_noFlat_of_fastTransverseCover
    (α : Cell → ℝ) (hs : SmoothPeriodicScalar (fun x => (α x : ℂ))) (hαpos : ∀ x, 0 < α x)
    (C : Matrix (Fin 2) (Fin 2) ℝ) (hCsym : ∀ i j, C i j = C j i)
    {m : ℝ} (hm : 0 < m)
    (hC : ∀ z : TransversePhase, m*(z 0^2+z 1^2) ≤ transverseQuadratic C z) :
    ∃ J : ℕ, ∀ j ≥ J, ∀ E, ¬ Flat (stationaryField (α ∘ transverseCoverCell j) (fun _ => C) 0) E := by
  obtain ⟨R₀,_,hR⟩ := closedSlopeField_allEnergy_noFlat_of_smooth_constantTransverse α hs hαpos C hCsym hm hC
  obtain ⟨J,hJ⟩ := exists_nat_gt (max 1 R₀)
  refine ⟨J,fun j hj E hf => ?_⟩
  have hj' : (J : ℝ) ≤ j := by exact_mod_cast hj
  have h₁ : (1 : ℝ) < j := (le_max_left _ _).trans_lt (hJ.trans_le hj')
  have hjpos : 0 < j := by exact_mod_cast (zero_lt_one.trans h₁)
  have hjSquared : R₀ < (j : ℝ)^2 := ((le_max_right _ _).trans_lt (hJ.trans_le hj')).trans_le (by
    simpa only [one_mul,pow_two] using mul_le_mul_of_nonneg_right h₁.le (Nat.cast_nonneg j))
  have hα : Continuous α := Complex.continuous_re.comp hs.continuous
  have hCpos := constantTransverse_pointwisePositive C hm hC (0 : TransverseCell)
  have he := (flat_iff_transverseCover j hjpos α hα hαpos C hCpos E).mp hf
  have hzero : closedSlopeField α (scaleTransverseTensor (fun _ => C) ((j : ℝ)^2)) 0 0 =
      stationaryField α (scaleTransverseTensor (fun _ => C) ((j : ℝ)^2)) 0 := by
    funext x
    simp [closedSlopeField,realCoordinateDeriv,Pi.zero_def]
  have hψ : TransverseFunction (0 : Cell → ℝ) := fun _ _ _ => rfl
  exact hR ((j : ℝ)^2) hjSquared 0 0 hψ contDiff_const E (hzero.symm ▸ he)

end PeriodicAcoustic.Class39
