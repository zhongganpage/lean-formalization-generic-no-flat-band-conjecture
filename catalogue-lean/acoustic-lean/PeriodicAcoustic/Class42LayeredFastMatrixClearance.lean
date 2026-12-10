import PeriodicAcoustic.Class42LayeredRowOutsidePhase
import PeriodicAcoustic.Class44AverageMatrixPhase
import PeriodicAcoustic.Class44LiteralWindingBudget
import PeriodicAcoustic.Class44OmittedRowLevels

/-! The actual fast part of the coupled layered omitted matrix is small
at a phase outside the measurable slow exceptional set. -/

noncomputable section

open Filter MeasureTheory Set UnitAddTorus
open scoped ContDiff Topology

namespace PeriodicAcoustic.Class42

open Class35 Class37 Class38 Class39 Class41 Class43 Class44

attribute [local instance] circleHaarMeasureSpace

private def identityOpticalChart : AxialOpticalChart (fun _ => 1) where
  map := Homeomorph.refl ℝ
  integral_eq t := by simp
  deriv t := hasDerivAt_id t
  forward_smooth := contDiff_id
  inverse_smooth := contDiff_id
  forward_add_int _ _ := rfl
  inverse_add_int _ _ := rfl

private theorem firstOpticalTransport_identityOpticalChart (u : Cell → ℝ) :
    firstOpticalTransport identityOpticalChart u = u := by
  funext x
  obtain ⟨t,ht⟩ := QuotientAddGroup.mk_surjective (x 1)
  have hp : firstOpticalInversePoint identityOpticalChart (x 1) = x 1 := by
    rw [← ht,firstOpticalInversePoint_coe]
    rfl
  unfold firstOpticalTransport
  rw [hp]
  congr 1
  funext i
  fin_cases i <;> rfl

set_option maxHeartbeats 3500000 in
/-- Uniform fast matrix clearance with the same physical projection on
which the slow exceptional phase estimates are imposed. -/
theorem eventually_exists_layeredFastOmittedMatrix_clearance_outside
    (F B : UnitAddCircle → ℝ) (hF : Continuous F) (hB : Continuous B)
    (hFs : ContDiff ℝ ∞ (fun z : ℝ => F (z : UnitAddCircle)))
    (hBs : ContDiff ℝ ∞ (fun z : ℝ => B (z : UnitAddCircle)))
    {Bmin Bmax Flo Fhi a : ℝ} (hFlo : 0 < Flo) (hFbounds : ∀ z, Flo ≤ F z ∧ F z ≤ Fhi)
    (hBmin : 0 < Bmin) (hBbounds : ∀ z, Bmin ≤ B z ∧ B z ≤ Bmax)
    (ha : 0 < a)
    (hG : ∀ i j, Continuous (fun y => layeredTransverseMatrix B 0 F y i j))
    (hGsym : ∀ y i j, layeredTransverseMatrix B 0 F y i j = layeredTransverseMatrix B 0 F y j i)
    (hG₀ : ∀ y (z : TransversePhase), 0 ≤ ∑ i, ∑ j, layeredTransverseMatrix B 0 F y i j*(z i*z j))
    (a₀ : ℝ → ℝ) (ha₀ : ContDiff ℝ ∞ a₀) (hper : Function.Periodic a₀ 1)
    (hpos : ∀ t, 0 < a₀ t)
    (β : UnitAddTorus (Fin 4) → ℝ) (hβ : ContDiff ℝ ∞ (β ∘ fastTorusProjection))
    (hMean : ∀ x : Cell, (∫ u : UnitAddCircle, β (fastCirclePoint x u)) = 0)
    (d U : ℕ → Cell → ℝ) (hd : ∀ i, Continuous (d i)) (hU : ∀ i, Continuous (U i))
    (hds : ∀ i, SmoothPeriodicScalar (fun x => (d i x : ℂ)))
    (hUs : ∀ i, SmoothPeriodicScalar (fun x => (U i x : ℂ)))
    (hEq :
      let D := fixedAxialOpticalDisplacement a₀ ha₀ hper hpos
      let J := axialProfile (opticalJacobian a₀ (fun _ => 1))
      let f := axialOpticalHalfDensity D.ψ J
      ∀ i, d i = axialOpticalTransportedProfile D.ψ J
          (fun x : Cell => β (fastCirclePoint x (i • x 1))) ∧ U i = axialDensityCorrection (d i) f)
    (N : ℕ) (s : ℂ) (rows : Finset ℤ) {L δ : ℝ} (hL : 0 ≤ L) (hδ : 0 < δ) :
    ∀ᶠ i : ℕ in atTop, ∀ E ≥ 0, ∀ p ≥ 0,
      ∀ (hell : RealElliptic (stationaryField (fun _ => p) (layeredTransverseMatrix B 0 F) 0) a),
      E+L < p*(2*Real.pi)^2 →
      ∀ bad : Set (ℝ × ℝ), MeasurableSet bad →
        volume bad ≤ ENNReal.ofReal ((2*Real.pi)^2/2) →
      ∃ b : ℝ × ℝ, b ∈ Ioc 0 (2*Real.pi) ×ˢ Ioc 0 (2*Real.pi) ∧ b ∉ bad ∧
        let χ := finitePaddedShellProjection rows
          (fun r => (paddedTransverseRowShell (layeredTransverseMatrix B 0 F)
            hG hGsym p ha hell ![b.1,b.2] 0 E L r).starProjection)
        let K := finiteOmittedAxialMatrix N rows
          (class39OmittedBlocks s (axialProfileMultiplier (d i) (hd i)) (axialProfileMultiplier (U i) (hU i)))
        ‖χ.comp (K.comp χ)‖ ≤ δ := by
  classical
  let R := ↥rows × ↥rows
  let e (i : ℕ) (r : R) := layeredOmittedPairRow N s (d i) (U i) (hd i) (hU i) r.1.val r.2.val
  let M := (rows.card : ℝ)^2
  let ε := δ/(M+1)
  have hDen : 0 < M+1 := by dsimp only [M]; positivity
  have hε : 0 < ε := div_pos hδ hDen
  have hFactor : M*ε ≤ δ := by
    dsimp only [ε]
    rw [← mul_div_assoc]
    apply (div_le_iff₀ hDen).mpr
    linarith only [hδ]
  obtain ⟨cap,mass,C,hC,hc,h₀,h₁,hm₀,hcap,hSum,hMass,hvan⟩ :=
    exists_doubleOpticalWinding_omittedRowPhaseBudget identityOpticalChart (fun _ => rfl)
      continuous_const (fun _ => zero_lt_one) a₀ ha₀ hper hpos β hβ hMean (R := R) N s
      (fun r => r.1.val) (fun r => r.2.val) d U hd hU (by
        simpa only [firstOpticalTransport_identityOpticalChart] using hEq)
  have hPhase := eventually_exists_layeredPhysicalRowPhase_outside F B hF hB hFs hBs hFlo hFbounds
    hBmin hBbounds hL ha hG hGsym hG₀ atTop e
    (fun i r => layeredOmittedPairRow_smooth N s (d i) (U i) (hd i) (hU i) r.1.val r.2.val (hds i) (hUs i))
    cap hc h₀ h₁ mass hC hm₀ hcap hSum hMass hvan hε
  filter_upwards [hPhase] with i hi
  intro E hE p hp hell hPad bad hBad hmBad
  obtain ⟨b,hb,hOutside,hRow⟩ := hi E hE p hp hell hPad bad hBad hmBad
  let G := layeredTransverseMatrix B 0 F
  let b₀ : TransversePhase := ![b.1,b.2]
  let Q (r : ℤ) := (paddedTransverseRowShell G hG hGsym p ha hell b₀ 0 E L r).starProjection
  have hQ (r : ℤ) (_ : r ∈ rows) : (Q r).adjoint = Q r :=
    ((ContinuousLinearMap.eq_adjoint_iff _ _).mpr
      (fun u v => (paddedTransverseRowShell G hG hGsym p ha hell b₀ 0 E L r).starProjection_isSymmetric u v)).symm
  have hZero (r : ℤ) (_ : r ∈ rows) (x : CellL2) : axialL2Projection 0 (Q r x) = Q r x :=
    paddedTransverseRowShell_axialZero_fixed G hG hGsym hG₀ hp ha hell b₀ 0 hPad r
      (Submodule.starProjection_apply_mem _ x)
  have hRows (r : ℤ) (hr : r ∈ rows) (m : ℤ) (hm : m ∈ rows) :
      ‖(Q r).comp ((continuousScalarL2Mul (rowTransverseSymbol (e i (⟨r,hr⟩,⟨m,hm⟩)))).comp (Q m))‖ ≤ ε := by
    change ‖(paddedTransverseRowShell G hG hGsym p ha hell b₀ 0 E L r).starProjection.comp
      ((continuousScalarL2Mul (rowTransverseSymbol (e i (⟨r,hr⟩,⟨m,hm⟩)))).comp
        (paddedTransverseRowShell G hG hGsym p ha hell b₀ 0 E L m).starProjection)‖ ≤ ε
    rw [paddedTransverseRowShellProjection_unlinked_eq_zero_row G hG hGsym p ha hell b₀ E L r,
      paddedTransverseRowShellProjection_unlinked_eq_zero_row G hG hGsym p ha hell b₀ E L m]
    exact (hRow (⟨r,hr⟩,⟨m,hm⟩)).le
  refine ⟨b,hb,hOutside,?_⟩
  exact (finiteOmittedAxialMatrix_layeredShell_norm_le_of_rowBounds N rows s (d i) (U i)
    (hd i) (hU i) Q hQ hZero ε hRows).trans hFactor

end PeriodicAcoustic.Class42
