import PeriodicAcoustic.Class44OpticalTransport
import PeriodicAcoustic.Class44DirectionalDensity
import PeriodicAcoustic.Class37LayeredNoFlat
import PeriodicAcoustic.Class39TransverseCoordinatePotential

/-! Removing the first-coordinate optical density produces the
stationary potential given by the last-coordinate conductivity
times the first-coordinate density correction. -/

noncomputable section

open MeasureTheory Topology UnitAddTorus
open scoped ContDiff

namespace PeriodicAcoustic.Class44

open Class35 Class37 Class39 Class43

attribute [local instance] circleHaarMeasureSpace

theorem firstOpticalInverseDensity_eq
    {J : ℝ → ℝ} (C : AxialOpticalChart J) (hJ : Function.Periodic J 1)
    (hpos : ∀ t, 0 < J t) (x : Cell) :
    displacementJacobian (transverseProductDisplacement (firstOpticalInverseDisplacement C)) x =
      (hJ.lift (firstOpticalInversePoint C (x 1)))⁻¹ := by
  let η := firstOpticalForwardDisplacement C
  let ζ := firstOpticalInverseDisplacement C
  let χ := transverseProductDisplacement η
  let ψ := transverseProductDisplacement ζ
  have hχ := transverseProductDisplacement_smooth η (firstOpticalForwardDisplacement_smooth C)
  have hψ := transverseProductDisplacement_smooth ζ (firstOpticalInverseDisplacement_smooth C)
  have hr := transverseProductDisplacement_leftInverse ζ η (firstOpticalDisplacement_rightInverse C)
  have h := inverse_displacement_jacobian hψ hχ hr x
  have hfirst : displacementMap ψ x 1 = firstOpticalInversePoint C (x 1) := rfl
  have hJac : displacementJacobian χ (displacementMap ψ x) =
      hJ.lift (firstOpticalInversePoint C (x 1)) := by
    rw [transverseProductDisplacement_jacobian, firstOpticalDet_eq C hJ hpos]
    exact congrArg hJ.lift hfirst
  rw [hJac] at h
  exact eq_inv_of_mul_eq_one_left h

/-- The half-density is a function of the first transverse coordinate alone. -/
theorem firstOpticalDensityFactor_depends_first
    {J : ℝ → ℝ} (C : AxialOpticalChart J) (hJ : Function.Periodic J 1)
    (hpos : ∀ t, 0 < J t) (x y : Cell) (h : x 1 = y 1) :
    transverseDensityFactor (firstOpticalInverseDisplacement C) x =
      transverseDensityFactor (firstOpticalInverseDisplacement C) y := by
  simp only [transverseDensityFactor, firstOpticalInverseDensity_eq C hJ hpos, h]

private theorem firstDirectionalCorrection_depends_first (c : ℝ) (f : Cell → ℝ)
    (hf : ∀ x y : Cell, x 1 = y 1 → f x = f y) {x y : Cell} (hxy : x 1 = y 1) :
    directionalDensityCorrection 1 (fun _ => c) f x =
      directionalDensityCorrection 1 (fun _ => c) f y := by
  have shifts (u v : Cell) (h : u 1 = v 1) (t : ℝ) :
      (u+coordinateShift 1 t) 1 = (v+coordinateShift 1 t) 1 := by simp only [Pi.add_apply, h]
  have hd (u v : Cell) (h : u 1 = v 1) :
      realCoordinateDeriv 1 f u = realCoordinateDeriv 1 f v := by
    unfold realCoordinateDeriv
    congr 1
    funext t
    exact hf _ _ (shifts u v h t)
  have he (t : ℝ) : c*realCoordinateDeriv 1 f (x+coordinateShift 1 t) =
      c*realCoordinateDeriv 1 f (y+coordinateShift 1 t) :=
    congrArg (c*·) (hd _ _ (shifts x y hxy t))
  unfold directionalDensityCorrection realCoordinateDeriv
  rw [show f x = f y from hf _ _ hxy]
  congr 1
  exact congrArg (fun g : ℝ → ℝ => deriv g 0) (funext he)

set_option maxHeartbeats 1000000 in
/-- Exact original-to-layered fibre equivalence with the fixed potential
(B(z)V_x(X)), valid at every real phase and energy and for every
continuous axial coefficient. -/
theorem exists_firstOptical_present_iff_layeredPotential
    (d B F : UnitAddCircle → ℝ)
    (hd : ContDiff ℝ ∞ (fun x : ℝ => d (x : UnitAddCircle))) (hdpos : ∀ x, 0 < d x)
    (hB : ContDiff ℝ ∞ (fun x : ℝ => B (x : UnitAddCircle))) (hF : Continuous F) :
    let C := firstTransverseOpticalChart d hd hdpos
    ∃ (Vx : UnitAddCircle → ℝ), Continuous Vx ∧
      ∃ hV : BoundedPotential (fun x : Cell => B (x 2)*Vx (x 1)),
        (∀ r u, axialL2Projection r (potentialOperator (fun x : Cell => B (x 2)*Vx (x 1)) hV u) =
          potentialOperator (fun x : Cell => B (x 2)*Vx (x 1)) hV (axialL2Projection r u)) ∧
        ∀ (α : Cell → ℝ), Continuous α → ∀ (k : Phase) (E : ℝ),
          Present (stationaryField α (productTransverseMatrix d B F) 0) k E ↔
            PresentWithPotential (stationaryField (firstOpticalTransport C α)
              (firstOpticalLayeredMatrix d B F) 0)
              (potentialOperator (fun x : Cell => B (x 2)*Vx (x 1)) hV) k E := by
  dsimp only
  let C := firstTransverseOpticalChart d hd hdpos
  let η := firstOpticalForwardDisplacement C
  let ζ := firstOpticalInverseDisplacement C
  let ρ := displacementJacobian (transverseProductDisplacement ζ)
  let f := transverseDensityFactor ζ
  have hJper := opticalJacobian_periodic (fun x : ℝ => d (x : UnitAddCircle)) (fun _ => 1)
    (fun x => by
      change d ((x+1 : ℝ) : UnitAddCircle) = d (x : UnitAddCircle)
      rw [AddCircle.coe_add, AddCircle.coe_period, add_zero])
    (fun _ => rfl)
  have hJpos := opticalJacobian_pos (fun x : ℝ => d (x : UnitAddCircle)) (fun _ => 1)
    hd.continuous continuous_const (fun x => hdpos x) (fun _ => zero_lt_one)
  have hfDir : ∀ x y : Cell, x 1 = y 1 → f x = f y :=
    firstOpticalDensityFactor_depends_first C hJper hJpos
  obtain ⟨hfpos,hf⟩ := transverseDensityFactor_positive_smooth η ζ
    (firstOpticalForwardDisplacement_smooth C) (firstOpticalInverseDisplacement_smooth C)
    (firstOpticalDisplacement_rightInverse C)
  have hfρ (x : Cell) : ρ x = f x^2 := (transverseDensityFactor_sq ζ x).symm
  let c := layeredOpticalStrength d
  let V (x : Cell) := directionalDensityCorrection 1 (fun _ => c) f x
  let Vx (u : UnitAddCircle) := V ![0,u,0]
  have hc : SmoothPeriodicScalar (fun _ => (c : ℂ)) := by
    unfold SmoothPeriodicScalar
    exact contDiff_const
  have hV : Continuous V :=
    Complex.continuous_re.comp (directionalDensityCorrection_smooth 1 (fun _ => c) f hc hf hfpos).continuous
  have hsection : Continuous (fun u : UnitAddCircle => (![0,u,0] : Cell)) := by
    apply continuous_pi
    intro i
    fin_cases i
    · exact continuous_const
    · exact continuous_id
    · exact continuous_const
  have hVx : Continuous Vx := hV.comp hsection
  have hBc : Continuous B := by
    have hq : IsQuotientMap (fun x : ℝ => (x : UnitAddCircle)) :=
      QuotientAddGroup.isOpenQuotientMap_mk.isQuotientMap
    exact hq.continuous_iff.mpr hB.continuous
  let W (x : Cell) := B (x 2)*Vx (x 1)
  let hW : BoundedPotential W := continuous_boundedPotential ((hBc.comp (continuous_apply 2)).mul
    (hVx.comp (continuous_apply 1)))
  refine ⟨Vx, hVx, hW, ?_, ?_⟩
  · have hInv : AxiallyInvariant (fun x _ _ => W x) :=
      axiallyInvariant_of_independent _ (fun x y h => congrArg (fun u => fun _ _ : Fin 3 => u) (by
        simp only [W, h 1 (by decide), h 2 (by decide)]))
    unfold potentialOperator
    intro r u
    exact (fieldEntryCLM_commutes_axial _ _ hInv 0 0 r u).symm
  · intro α hα k E
    let A := stationaryField (firstOpticalTransport C α) (firstOpticalLayeredMatrix d B F) 0
    have hαc : Continuous (firstOpticalTransport C α) := by
      rw [firstOpticalTransport_eq_productPullback]
      exact transverseTransportedAxialProfile_continuous ζ (firstOpticalInverseDisplacement_smooth C) hα
    have hG (i j : Fin 2) : Continuous (fun y => firstOpticalLayeredMatrix d B F y i j) :=
      layeredTransverseMatrix_continuous _ _ _ (hBc.const_mul c) continuous_const hF i j
    have hSym := stationaryField_symmetric (firstOpticalTransport C α) (firstOpticalLayeredMatrix d B F)
      0 (layeredTransverseMatrix_symmetric _ _ _)
    let a (x : Cell) := c*B (x 2)
    have ha : SmoothPeriodicScalar (fun x => (a x : ℂ)) := by
      change ContDiff ℝ ∞ (fun y : Phase => (a (torusProjection y) : ℂ))
      simpa only [Function.comp_apply, a, Complex.ofReal_mul] using
        (hc.mul (layeredOpticalLastScalar_smooth B hB))
    have hcol (x : Cell) (i : Fin 3) : A x i 1 = if i = 1 then a x else 0 := by
      let a₀ := firstOpticalTransport C α x
      let M := firstOpticalLayeredMatrix d B F (transversePoint x)
      change paddedTransverseMatrix a₀ M i 1 = _
      fin_cases i
      · change paddedTransverseMatrix a₀ M 0 (0 : Fin 2).succ = 0
        exact paddedTransverseMatrix_zero_succ _ _ _
      · change paddedTransverseMatrix a₀ M (0 : Fin 2).succ (0 : Fin 2).succ = a x
        rw [paddedTransverseMatrix_succ_succ]
        rfl
      · change paddedTransverseMatrix a₀ M (1 : Fin 2).succ (0 : Fin 2).succ = 0
        rw [paddedTransverseMatrix_succ_succ]
        rfl
    obtain ⟨hρ, hTransport⟩ := firstOptical_present_iff_weighted d B F hd hdpos α
    have hDensity := directionalDensity_present_iff_fixedPotential 1 A
      (stationaryField_continuous _ _ 0 hαc hG) hSym a f ha hf hfDir hfpos hcol ρ hρ hfρ k E
    have hEq (x : Cell) : directionalDensityCorrection 1 a f x = W x := by
      let b (y : Cell) := B (y 2)
      have hmul : a = b*(fun _ => c) := by funext y; exact mul_comm _ _
      rw [hmul, directionalDensityCorrection_mul 1 _ _ _ (fun y t => by simp [b, coordinateShift])]
      change b x*directionalDensityCorrection 1 (fun _ => c) f x = W x
      rw [firstDirectionalCorrection_depends_first c f hfDir (x := x) (y := ![0,x 1,0]) rfl]
    let hPot : BoundedPotential (directionalDensityCorrection 1 a f) := continuous_boundedPotential
      (Complex.continuous_re.comp (directionalDensityCorrection_smooth 1 a f ha hf hfpos).continuous)
    have hOp : potentialOperator (directionalDensityCorrection 1 a f) hPot = potentialOperator W hW := by
      ext1 u
      apply Lp.ext
      filter_upwards [potentialOperator_ae _ hPot u,potentialOperator_ae W hW u]
        with x hx hy
      rw [hx,hy,hEq]
    change PresentWithPotential (fun x i l => ρ x*A x i l) (-(E : ℂ) • potentialOperator ρ hρ) k 0 ↔
      PresentWithPotential A (potentialOperator (directionalDensityCorrection 1 a f) hPot) k E at hDensity
    rw [hOp] at hDensity
    exact (hTransport k E).trans hDensity

end PeriodicAcoustic.Class44

