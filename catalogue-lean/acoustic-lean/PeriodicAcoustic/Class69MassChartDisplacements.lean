import PeriodicAcoustic.Class69MassChartSmooth
import PeriodicAcoustic.MarkedCoordinates
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff

/-! Smooth inverse displacements representing the triangular mass transport
in the exact lattice marking of the physical weak-fibre graph. -/

noncomputable section

open Filter MeasureTheory Set
open scoped ContDiff Topology

namespace PeriodicAcoustic.Class69

private def phaseTriple : Phase ≃ (ℝ × ℝ × ℝ) where
  toFun x := (x 0,x 1,x 2)
  invFun p := ![p.1,p.2.1,p.2.2]
  left_inv x := by
    funext i
    fin_cases i <;> rfl
  right_inv p := by rfl

def TriangularMassChart.coordinateEquiv {ρ : ℝ → ℝ → ℝ → ℝ}
    (C : TriangularMassChart ρ) : Phase ≃ Phase :=
  phaseTriple.trans (C.equiv.trans phaseTriple.symm)

theorem TriangularMassChart.coordinateEquiv_eq_coordinateMap {ρ : ℝ → ℝ → ℝ → ℝ}
    (C : TriangularMassChart ρ) : (C.coordinateEquiv : Phase → Phase) = C.coordinateMap :=
  rfl

theorem TriangularMassChart.coordinateMap_latticeEquivariant {ρ : ℝ → ℝ → ℝ → ℝ}
    (C : TriangularMassChart ρ)
    (ht : ∀ t x y (n : ℤ), ρ (t+n) x y = ρ t x y)
    (hx : ∀ t x y (n : ℤ), ρ t (x+n) y = ρ t x y) :
    LatticeEquivariant C.coordinateMap := by
  intro n x
  have h := C.equiv_add_int ht hx (x 0) (x 1) (x 2) (n 0) (n 1) (n 2)
  funext i
  fin_cases i
  · change (C.equiv ((n 0:ℝ)+x 0,(n 1:ℝ)+x 1,(n 2:ℝ)+x 2)).1 =
      (n 0:ℝ)+(C.equiv (x 0,x 1,x 2)).1
    simpa only [add_comm] using congrArg Prod.fst h
  · change (C.equiv ((n 0:ℝ)+x 0,(n 1:ℝ)+x 1,(n 2:ℝ)+x 2)).2.1 =
      (n 1:ℝ)+(C.equiv (x 0,x 1,x 2)).2.1
    simpa only [add_comm] using congrArg (fun q : ℝ × ℝ × ℝ => q.2.1) h
  · change (C.equiv ((n 0:ℝ)+x 0,(n 1:ℝ)+x 1,(n 2:ℝ)+x 2)).2.2 =
      (n 2:ℝ)+(C.equiv (x 0,x 1,x 2)).2.2
    simpa only [add_comm] using congrArg (fun q : ℝ × ℝ × ℝ => q.2.2) h

private theorem massChartDerivativeMatrix_eq_toMatrix (L : Phase →L[ℝ] Phase) :
    massChartDerivativeMatrix L = L.toLinearMap.toMatrix' := by
  ext i j
  rw [LinearMap.toMatrix'_apply]
  rfl

private theorem contDiff_phaseEquiv_inverse (F : Phase ≃ Phase)
    (hF : ContDiff ℝ ∞ (F : Phase → Phase))
    (hdet : ∀ x, (fderiv ℝ (F : Phase → Phase) x).det ≠ 0) :
    ContDiff ℝ ∞ (F.symm : Phase → Phase) := by
  apply contDiff_iff_contDiffAt.mpr
  intro y
  obtain ⟨x,rfl⟩ := F.surjective y
  let L := fderiv ℝ (F : Phase → Phase) x
  have huL : IsUnit L := ContinuousLinearMap.isUnit_iff_isUnit_toLinearMap.mpr
    ((LinearMap.isUnit_iff_isUnit_det L.toLinearMap).mpr (isUnit_iff_ne_zero.mpr (hdet x)))
  have hBij := ContinuousLinearMap.isUnit_iff_bijective.mp huL
  let e := ContinuousLinearEquiv.ofBijective L
    (LinearMap.ker_eq_bot.mpr hBij.1) (LinearMap.range_eq_top.mpr hBij.2)
  have hL : HasFDerivAt (F : Phase → Phase) (e : Phase →L[ℝ] Phase) x := by
    rw [ContinuousLinearEquiv.coe_ofBijective]
    exact (hF.differentiable (by simp) x).hasFDerivAt
  have hfx : ContDiffAt ℝ ∞ (F : Phase → Phase) x := hF.contDiffAt
  have hs := hfx.hasStrictFDerivAt' hL (by simp)
  exact (hfx.to_localInverse hL (by simp)).congr_of_eventuallyEq
    (hs.localInverse_unique (Eventually.of_forall F.symm_apply_apply))

/-- The chart data used by the weak-fibre change of variables. The forward
lift is retained literally and the determinant is the desired density. -/
structure MassChartDisplacements (ρ : Cell → ℝ) (F : Phase → Phase) where
  forward : Fin 3 → Cell → ℝ
  inverse : Fin 3 → Cell → ℝ
  smooth_forward : SmoothDisplacement forward
  smooth_inverse : SmoothDisplacement inverse
  left : Function.LeftInverse (displacementLift inverse) (displacementLift forward)
  right : Function.RightInverse (displacementLift inverse) (displacementLift forward)
  forward_eq : displacementLift forward = F
  jacobian_eq : displacementJacobian forward = ρ

theorem TriangularMassChart.exists_massChartDisplacements {ρ : ℝ → ℝ → ℝ → ℝ}
    (C : TriangularMassChart ρ) (ρcell : Cell → ℝ)
    (hDesc : ∀ x : Phase, ρcell (torusProjection x) = ρ (x 0) (x 1) (x 2))
    (hρ : ContDiff ℝ ∞ (fun p : (ℝ × ℝ) × ℝ => ρ p.1.1 p.1.2 p.2))
    (hpos : ∀ t x y, 0 < ρ t x y)
    (ht : ∀ t x y (n : ℤ), ρ (t+n) x y = ρ t x y)
    (hx : ∀ t x y (n : ℤ), ρ t (x+n) y = ρ t x y) :
    Nonempty (MassChartDisplacements ρcell C.coordinateMap) := by
  let F := C.coordinateEquiv
  have hF : ContDiff ℝ ∞ (F : Phase → Phase) := triangularMassChart_coordinateMap_contDiff C hρ hpos
  have hEq : LatticeEquivariant (F : Phase → Phase) := C.coordinateMap_latticeEquivariant ht hx
  have hm := verticalMass_contDiff hρ
  have hSlice (t x : ℝ) : Continuous (ρ t x) :=
    hρ.continuous.comp ((continuous_const : Continuous (fun _ : ℝ => (t,x))).prodMk continuous_id)
  have hDet (x : Phase) : (fderiv ℝ (F : Phase → Phase) x).det = ρ (x 0) (x 1) (x 2) := by
    let L := fderiv ℝ (F : Phase → Phase) x
    have hd : HasFDerivAt C.coordinateMap L x :=
      (hF.differentiable (by simp) x).hasFDerivAt
    have ha := axialMass_pos ρ hSlice
      (fun t => hm.continuous.comp (continuous_const.prodMk continuous_id)) hpos (x 0)
    have hh := verticalMass_pos ρ hSlice hpos (x 0) (x 1)
    change L.det = _
    rw [ContinuousLinearMap.det,← LinearMap.det_toMatrix',← massChartDerivativeMatrix_eq_toMatrix]
    exact C.jacobian_det hd ha.ne' hh.ne'
  have hInv := contDiff_phaseEquiv_inverse F hF (fun x => by
    rw [hDet]
    exact (hpos _ _ _).ne')
  have hEqInv : LatticeEquivariant (F.symm : Phase → Phase) := by
    intro n x
    apply F.injective
    rw [F.apply_symm_apply]
    calc
      _ = latticeEmbedding n + F (F.symm x) := by rw [F.apply_symm_apply]
      _ = F (latticeEmbedding n + F.symm x) := (hEq n (F.symm x)).symm
  obtain ⟨δ,hδ,hδF⟩ := exists_displacement_of_equivariant F hF hEq
  obtain ⟨ε,hε,hεF⟩ := exists_displacement_of_equivariant F.symm hInv hEqInv
  refine ⟨⟨δ,ε,hδ,hε,?_,?_,hδF,?_⟩⟩
  · rw [hδF,hεF]
    exact F.symm_apply_apply
  · rw [hδF,hεF]
    exact F.apply_symm_apply
  · funext z
    obtain ⟨x,rfl⟩ := torusProjection_quotient.surjective z
    rw [← hδ.abs_det,hδF,hDet,hDesc,abs_of_pos (hpos _ _ _)]

end PeriodicAcoustic.Class69

