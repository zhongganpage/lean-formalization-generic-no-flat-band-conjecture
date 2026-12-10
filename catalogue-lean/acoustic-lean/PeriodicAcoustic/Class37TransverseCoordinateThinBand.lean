import PeriodicAcoustic.Class37TransverseDensity
import PeriodicAcoustic.Class37FixedDensityPotential
import PeriodicAcoustic.Class37SchrodingerThinBandTransfer

/-! A smooth product chart with identity lattice marking transfers the
actual transverse fibre to a constant-principal Schrödinger fibre with
one fixed potential, and hence gives the Class 37 thin-band premise. -/

noncomputable section

open MeasureTheory UnitAddTorus
open scoped BigOperators ContDiff

namespace PeriodicAcoustic.Class37

open Class35 Class43

attribute [local instance] circleHaarMeasureSpace

private theorem scalarMomentum_transverse {f : Cell → ℂ} (hf : TransverseFunction f) (i : Fin 3) :
    TransverseFunction (scalarMomentum i f) := by
  intro x y h
  have he : (fun t : ℝ => f (x+coordinateShift i t)) = fun t => f (y+coordinateShift i t) := by
    funext t
    apply hf
    intro j hj
    simp only [Pi.add_apply,h j hj]
  simp only [scalarMomentum,coordinateDeriv,he]

private theorem scalarMomentum_axial_eq_zero_of_transverse {f : Cell → ℂ} (hf : TransverseFunction f) :
    scalarMomentum 0 f = 0 := by
  funext x
  have he : (fun t : ℝ => f (x+coordinateShift 0 t)) = fun _ => f x := by
    funext t
    apply hf
    intro j hj
    simp [coordinateShift,Pi.single_eq_of_ne hj]
  simp [scalarMomentum,coordinateDeriv,he]

private theorem scalarPhysicalFlux_constant_transverse (B : Fin 3 → Fin 3 → ℝ) {f : Cell → ℝ}
    (hf : TransverseFunction f) (i : Fin 3) : TransverseFunction (scalarPhysicalFlux (fun _ => B) f i) := by
  intro x y h
  unfold scalarPhysicalFlux
  apply Finset.sum_congr rfl
  intro j _
  rw [scalarMomentum_transverse (fun u v huv => congrArg Complex.ofReal (hf u v huv)) j x y h]

theorem constantDensityPotential_transverse (B : Fin 3 → Fin 3 → ℝ) {f : Cell → ℝ}
    (hf : TransverseFunction f) : TransverseFunction (constantDensityPotential B f) := by
  intro x y h
  have he : (∑ i, scalarMomentum i (scalarPhysicalFlux (fun _ => B) f i) x) =
      ∑ i, scalarMomentum i (scalarPhysicalFlux (fun _ => B) f i) y := by
    apply Finset.sum_congr rfl
    intro i _
    exact scalarMomentum_transverse (scalarPhysicalFlux_constant_transverse B hf i) i x y h
  simp only [constantDensityPotential,he,hf x y h]

/-- The density potential does not use the axial stiffness if the density
is independent of that coordinate. -/
theorem constantDensityPotential_padded_eq (a : ℝ) (M : Matrix (Fin 2) (Fin 2) ℝ) {f : Cell → ℝ}
    (hf : TransverseFunction f) :
    constantDensityPotential (paddedTransverseMatrix a M) f = constantDensityPotential (paddedTransverseMatrix 0 M) f := by
  have h₀ := scalarMomentum_axial_eq_zero_of_transverse (fun u v h => congrArg Complex.ofReal (hf u v h))
  have hflux (i : Fin 3) : scalarPhysicalFlux (fun _ => paddedTransverseMatrix a M) f i =
      scalarPhysicalFlux (fun _ => paddedTransverseMatrix 0 M) f i := by
    funext x
    refine Fin.cases ?_ (fun j => ?_) i
    · simp [scalarPhysicalFlux,Fin.sum_univ_succ,h₀]
    · simp [scalarPhysicalFlux,Fin.sum_univ_succ]
  funext x
  simp only [constantDensityPotential,hflux]

private def transverseZeroSection (y : TransverseCell) : Cell := Fin.cases 0 y

private theorem continuous_transverseZeroSection : Continuous transverseZeroSection := by
  apply continuous_pi
  intro i
  exact Fin.cases continuous_const (fun j => continuous_apply j) i

/-- The actual transverse weak fibre of the coordinate metric is
equivalent at every phase and energy to a constant-principal fibre with
one continuous real potential. -/
theorem transverseWeakPresent_iff_schrodinger_of_product_chart
    (η ζ : Fin 2 → TransverseCell → ℝ)
    (hη : ∀ j, ContDiff ℝ ∞ (η j ∘ transverseTorusProjection))
    (hζ : ∀ j, ContDiff ℝ ∞ (ζ j ∘ transverseTorusProjection))
    (hl : Function.LeftInverse (transverseDisplacementLift ζ) (transverseDisplacementLift η))
    (hr : Function.RightInverse (transverseDisplacementLift ζ) (transverseDisplacementLift η))
    (G : TransverseCell → Fin 2 → Fin 2 → ℝ) (hGc : ∀ i j, Continuous fun y => G y i j)
    (hGsym : ∀ y i j, G y i j = G y j i)
    (hG₀ : ∀ y (z : TransversePhase), 0 ≤ ∑ i, ∑ j, G y i j*(z i*z j))
    (M : Matrix (Fin 2) (Fin 2) ℝ) (hMsym : ∀ i j, M i j = M j i)
    (hM₀ : ∀ z : TransversePhase, 0 ≤ transverseQuadratic M z)
    (hG : ∀ y i j, (∑ p, ∑ r, transverseDisplacementMatrix η y i p * G y p r *
      transverseDisplacementMatrix η y j r) = M i j) :
    ∃ (V : TransverseCell → ℝ) (hV : Continuous V),
      ∀ b E, TransverseWeakPresent G b E ↔ TransverseSchrodingerPresent M V hV b E := by
  let f := transverseDensityFactor ζ
  obtain ⟨hpos,hf⟩ := transverseDensityFactor_positive_smooth η ζ hη hζ hr
  have hft := transverseDensityFactor_transverse ζ
  let V := constantDensityPotential (paddedTransverseMatrix 0 M) f ∘ transverseZeroSection
  have hV : Continuous V := (constantDensityPotential_continuous _ f hf hpos).comp continuous_transverseZeroSection
  let W := fullTransversePotential V hV
  have hVeq (a : ℝ) (x : Cell) : constantDensityPotential (paddedTransverseMatrix a M) f x = V (transversePoint x) := by
    rw [constantDensityPotential_padded_eq a M hft]
    apply constantDensityPotential_transverse _ hft
    intro j hj
    refine Fin.cases (fun h => False.elim (h rfl)) (fun i _ => rfl) j hj
  refine ⟨V,hV,fun b E => ?_⟩
  let d := (2*Real.pi)^2
  have hd : 0 < d := by dsimp only [d]; positivity
  let a := (|E|+‖W‖+1)/d
  have ha : 0 < a := div_pos (by positivity) hd
  have hE : E < a*(2*Real.pi)^2-‖W‖ := by
    change E < (|E|+‖W‖+1)/d*d-‖W‖
    rw [div_mul_cancel₀ _ hd.ne']
    linarith only [le_abs_self E]
  have hEa : E < a*(2*Real.pi)^2 := hE.trans_le (sub_le_self _ (norm_nonneg _))
  have hpad := (stationaryField_present_iff_transverse_below (fun _ => a) G b 0 continuous_const (fun _ => ha.le)
    hGc hGsym hG₀ (axialSliceThreshold_ge continuous_const ha.le (fun _ => le_rfl)) hEa).trans
      (transversePresent_iff_transverseWeakPresent G hGc b E)
  obtain ⟨hρ,htransport⟩ := transverseProductDisplacement_present_iff_weighted η ζ hη hζ hl hr a G M hG
  let B := paddedTransverseMatrix a M
  let hB := paddedTransverseMatrix_symm a M hMsym
  let ρ := displacementJacobian (transverseProductDisplacement ζ)
  have hDensity := constantDensity_present_iff_fixedPotential B hB f hf hpos ρ hρ
    (fun x => (transverseDensityFactor_sq ζ x).symm) (linkedPhase b 0 0) E
  have hW : potentialOperator (constantDensityPotential B f)
      (continuous_boundedPotential (constantDensityPotential_continuous B f hf hpos)) = W := by
    apply ContinuousLinearMap.ext
    intro u
    apply Lp.ext
    filter_upwards [potentialOperator_ae (constantDensityPotential B f) _ u,fullTransversePotential_ae V hV u] with x hx hx'
    rw [hx,hx',hVeq a x]
  rw [hW] at hDensity
  exact hpad.symm.trans ((htransport E (linkedPhase b 0 0)).trans
    (hDensity.trans (fullTransversePotential_present_iff_below a M ha hMsym hM₀ V hV b hE)))

/-- Class 37's uniform thin-band property holds for every transverse
metric taken to a constant positive metric by a smooth product chart. -/
theorem uniformTransverseThinBand_of_product_chart
    (η ζ : Fin 2 → TransverseCell → ℝ)
    (hη : ∀ j, ContDiff ℝ ∞ (η j ∘ transverseTorusProjection))
    (hζ : ∀ j, ContDiff ℝ ∞ (ζ j ∘ transverseTorusProjection))
    (hl : Function.LeftInverse (transverseDisplacementLift ζ) (transverseDisplacementLift η))
    (hr : Function.RightInverse (transverseDisplacementLift ζ) (transverseDisplacementLift η))
    (G : TransverseCell → Fin 2 → Fin 2 → ℝ) (hGc : ∀ i j, Continuous fun y => G y i j)
    (hGsym : ∀ y i j, G y i j = G y j i)
    (hG₀ : ∀ y (z : TransversePhase), 0 ≤ ∑ i, ∑ j, G y i j*(z i*z j))
    (M : Matrix (Fin 2) (Fin 2) ℝ) (hMsym : ∀ i j, M i j = M j i)
    {a : ℝ} (ha : 0 < a) (hell : ∀ z : TransversePhase, a*(z 0^2+z 1^2) ≤ transverseQuadratic M z)
    (hG : ∀ y i j, (∑ p, ∑ r, transverseDisplacementMatrix η y i p * G y p r *
      transverseDisplacementMatrix η y j r) = M i j) : UniformTransverseThinBand G := by
  obtain ⟨V,hV,h⟩ := transverseWeakPresent_iff_schrodinger_of_product_chart η ζ hη hζ hl hr G hGc hGsym hG₀ M hMsym
    (fun z => (mul_nonneg ha.le (by positivity)).trans (hell z)) hG
  exact uniformTransverseThinBand_of_schrodinger_equivalence G M hMsym ha hell V hV h

end PeriodicAcoustic.Class37
