import PeriodicAcoustic.Class69SeparatedWeightedData
import PeriodicAcoustic.Class69SectorGraph

/-! The weighted three-dimensional weak pencil has exact scalar
separation on its finite axial row pairings. -/

noncomputable section

open MeasureTheory Set UnitAddTorus
open scoped BigOperators InnerProductSpace ComplexConjugate

namespace PeriodicAcoustic.Class69

open Class35 Class37 Class38 Class43

attribute [local instance] circleHaarMeasureSpace

private theorem zeroFieldEntry (A : Field) (hA : BoundedField A) (i j : Fin 3)
    (h : ∀ x, A x i j = 0) (g : CellL2) : fieldEntryCLM A hA i j g = 0 := by
  apply Lp.ext
  filter_upwards [fieldEntryCLM_ae A hA i j g,Lp.coeFn_zero (μ := (volume : Measure Cell)) (E := ℂ) (p := 2)]
    with x hx hzero
  rw [hx,h,Complex.ofReal_zero,zero_mul]
  simpa only [Pi.zero_apply] using hzero.symm

private theorem sum_block_diagonal (F : Fin 3 → Fin 3 → ℂ)
    (h0 : ∀ j : Fin 2, F 0 j.succ = 0) (h1 : ∀ i : Fin 2, F i.succ 0 = 0) :
    (∑ i, ∑ j, F i j) = F 0 0+∑ i : Fin 2, ∑ j : Fin 2, F i.succ j.succ := by
  have ha : (∑ j : Fin 3, F 0 j) = F 0 0 := by
    rw [Fin.sum_univ_succ]
    simp only [h0,Finset.sum_const_zero,add_zero]
  have hb (i : Fin 2) : (∑ j : Fin 3, F i.succ j) = ∑ j : Fin 2, F i.succ j.succ := by
    rw [Fin.sum_univ_succ,h1,zero_add]
  rw [Fin.sum_univ_succ,ha]
  simp only [hb]

def shiftMomentum (z : ℂ) (r : ℤ) : ℂ := ((2*Real.pi*(r:ℝ):ℝ):ℂ)+z

private theorem shiftMomentum_conj (z : ℂ) (r : ℤ) :
    conj (shiftMomentum (conj z) r) = shiftMomentum z r := by
  simp only [shiftMomentum,map_add,Complex.conj_ofReal,Complex.conj_conj]

private theorem projected_axial_shiftedGrad (z : ℂ) (r : ℤ) (u : formGraph 0) :
    formGraphGrad 0 0 (axialProjection r u)+z • formGraphValue 0 (axialProjection r u) =
      shiftMomentum z r • formGraphValue 0 (axialProjection r u) := by
  rw [axialProjection_first_grad,← add_smul]
  simp only [shiftMomentum,Pi.zero_apply,add_zero]

private theorem transverseGraphSector_val_on_project (β : TransversePhase) (r : ℤ) (u : formGraph 0) :
    transverseSectorForcing r (formGraphValue 0 (axialProjection r u)) =
      (transverseGraphSector β r u).val :=
  congrArg TransverseFormVector.val (transverseGraphSector_projection β r u)

/-- The fixed-energy transverse forms appear in the exact weak axial
row formula. No angular approximation is made. -/
theorem SeparatedFieldData.projected_row_pair {ι : Type*} [Fintype ι] (d : SeparatedFieldData ι)
    (β : TransversePhase) (z : ℂ) (E : ℝ) (r m : ℤ)
    (v u : formGraph 0) :
    let vR := transverseGraphSector β r v
    let uM := transverseGraphSector β m u
    let M := transverseWeightedPair d.transverseMass vR.val uM.val
    inner ℂ (axialProjection r v) (d.pencil β z E (axialProjection m u)) =
      shiftMomentum z r*shiftMomentum z m*
        fourierCoeff (fun t => (d.axialConductivity t:ℂ)) (r-m)*M+
        (∑ q, fourierCoeff (fun t => (d.transverseTime q t:ℂ)) (r-m)*
          (transverseWeakForm (fun y i j => d.transverseTensor q i j y) vR uM-
            (E:ℂ)*transverseWeightedPair (d.transverseDensity q) vR.val uM.val))-
        (E:ℂ)*fourierCoeff (fun t => (d.axialDensity t:ℂ)) (r-m)*M := by
  let Z := SeparatedFieldData.phase β z
  let V := formGraphValue 0 (axialProjection r v)
  let U := formGraphValue 0 (axialProjection m u)
  let vR := transverseGraphSector β r v
  let uM := transverseGraphSector β m u
  let M := transverseWeightedPair d.transverseMass vR.val uM.val
  let Vg (i : Fin 3) := formGraphGrad 0 i (axialProjection r v)+conj (Z i) • V
  let Ug (j : Fin 3) := formGraphGrad 0 j (axialProjection m u)+Z j • U
  let F (i j : Fin 3) := inner ℂ (Vg i) (fieldEntryCLM d.field
    (continuous_boundedField d.field_continuous) i j (Ug j))
  have hv : AxialL2SupportedOn ({r}:Set ℤ) V := by
    change AxialL2SupportedOn ({r}:Set ℤ) (formGraphValue 0 (axialProjection r v))
    rw [axialProjection_value]
    exact axialL2Projection_supported r _
  have hu : AxialL2SupportedOn ({m}:Set ℤ) U := by
    change AxialL2SupportedOn ({m}:Set ℤ) (formGraphValue 0 (axialProjection m u))
    rw [axialProjection_value]
    exact axialL2Projection_supported m _
  have hF0 (j : Fin 2) : F 0 j.succ = 0 := by
    unfold F
    rw [zeroFieldEntry _ _ _ _ (fun _ => rfl),inner_zero_right]
  have hF1 (i : Fin 2) : F i.succ 0 = 0 := by
    unfold F
    rw [zeroFieldEntry _ _ _ _ (fun _ => rfl),inner_zero_right]
  have hV0 : Vg 0 = shiftMomentum (conj z) r • V :=
    projected_axial_shiftedGrad _ _ _
  have hU0 : Ug 0 = shiftMomentum z m • U :=
    projected_axial_shiftedGrad _ _ _
  have hF00 : F 0 0 = shiftMomentum z r*shiftMomentum z m*
      fourierCoeff (fun t => (d.axialConductivity t:ℂ)) (r-m)*M := by
    unfold F
    rw [hV0,hU0,map_smul,inner_smul_left,inner_smul_right,shiftMomentum_conj,
      separatedFieldEntry_pair_eq_rows _ _ _ _ d.axialConductivity d.transverseMass
        d.axialConductivity.continuous d.transverseMass.continuous (fun _ => rfl) hv hu]
    rw [show transverseSectorForcing r V = vR.val from transverseGraphSector_val_on_project β r v,
      show transverseSectorForcing m U = uM.val from transverseGraphSector_val_on_project β m u]
    rw [← mul_assoc,← mul_assoc]
  have hFij (i j : Fin 2) :
      F i.succ j.succ = ∑ q, fourierCoeff (fun t => (d.transverseTime q t:ℂ)) (r-m)*
        transverseWeightedPair (d.transverseTensor q i j) (vR.grad i) (uM.grad j) := by
    have hI := d.horizontal_entry_pair i j
      (shiftedGraphGrad_of_projected_supported r (conj (Z i.succ)) v i.succ)
      (shiftedGraphGrad_of_projected_supported m (Z j.succ) u j.succ)
    change F i.succ j.succ = _ at hI
    have hvI : transverseSectorForcing r (Vg i.succ) = vR.grad i := by
      simp only [Vg,Z,SeparatedFieldData.phase,Fin.cases_succ,Complex.conj_ofReal]
      exact transverseGraphSector_grad_on_project β r v i
    have huJ : transverseSectorForcing m (Ug j.succ) = uM.grad j := transverseGraphSector_grad_on_project β m u j
    rw [hvI,huJ] at hI
    exact hI
  have hHorizontal : (∑ i : Fin 2, ∑ j : Fin 2, F i.succ j.succ) =
      ∑ q, fourierCoeff (fun t => (d.transverseTime q t:ℂ)) (r-m)*
        transverseWeakForm (fun y i j => d.transverseTensor q i j y) vR uM := by
    simp_rw [hFij,transverseWeakForm_eq_sum_weightedPair,Finset.mul_sum]
    trans (∑ i : Fin 2, ∑ q : ι, ∑ j : Fin 2,
      fourierCoeff (fun t => (d.transverseTime q t:ℂ)) (r-m)*
        transverseWeightedPair (d.transverseTensor q i j) (vR.grad i) (uM.grad j))
    · exact Finset.sum_congr rfl (fun i _ => Finset.sum_comm)
    · exact Finset.sum_comm
  have hRho := d.density_pair hv hu
  rw [show transverseSectorForcing r V = vR.val from transverseGraphSector_val_on_project β r v,
    show transverseSectorForcing m U = uM.val from transverseGraphSector_val_on_project β m u] at hRho
  change inner ℂ (axialProjection r v) (d.pencil β z E (axialProjection m u)) = _
  rw [SeparatedFieldData.pencil,inner_complexPencilWithPotential,inner_complexFormPencil]
  simp only [Complex.ofReal_zero,zero_mul,sub_zero,smul_apply,inner_smul_right]
  change (∑ i, ∑ j, F i j) + -(E:ℂ)*
    inner ℂ V (potentialOperator d.density (continuous_boundedPotential d.density_continuous) U) = _
  rw [sum_block_diagonal _ hF0 hF1,hF00,hHorizontal,hRho]
  let c (q : ι) := fourierCoeff (fun t => (d.transverseTime q t:ℂ)) (r-m)
  let T (q : ι) := transverseWeakForm (fun y i j => d.transverseTensor q i j y) vR uM
  let P (q : ι) := transverseWeightedPair (d.transverseDensity q) vR.val uM.val
  let A := shiftMomentum z r*shiftMomentum z m*
    fourierCoeff (fun t => (d.axialConductivity t:ℂ)) (r-m)*M
  let D := fourierCoeff (fun t => (d.axialDensity t:ℂ)) (r-m)*M
  change A+(∑ q, c q*T q)+-(E:ℂ)*(D+∑ q, c q*P q) =
    A+(∑ q, c q*(T q-(E:ℂ)*P q))-(E:ℂ)*fourierCoeff (fun t => (d.axialDensity t:ℂ)) (r-m)*M
  have hS : (∑ q, c q*(T q-(E:ℂ)*P q)) = (∑ q, c q*T q)-(E:ℂ)*(∑ q, c q*P q) := by
    rw [Finset.mul_sum,← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl (fun q _ => by ring)
  rw [hS]
  unfold D
  ring

end PeriodicAcoustic.Class69
