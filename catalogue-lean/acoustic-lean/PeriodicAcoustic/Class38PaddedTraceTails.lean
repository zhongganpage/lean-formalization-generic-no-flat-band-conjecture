import PeriodicAcoustic.Class38PaddedAxialZeroShell
import PeriodicAcoustic.Class38PaddedShellProjection
import PeriodicAcoustic.Class38ConstantTraceTails
import PeriodicAcoustic.Class38DegreeTwoOuterReference

/-! Actual complementary spectral estimates for the two physical bridge rows,
at arbitrary continuous positive transverse conductivity. -/

noncomputable section

open UnitAddTorus
open scoped InnerProductSpace

namespace PeriodicAcoustic.Class38

open Class31 Class35 Class37 Class43
attribute [local instance] circleHaarMeasureSpace

/-- The physical transverse shell in the padded representation of one axial
row, with its own shifted transverse phase. -/
abbrev paddedTransverseRowShell (G : TransverseCell → Fin 2 → Fin 2 → ℝ)
    (hG : ∀ i j, Continuous fun y => G y i j) (hGsym : ∀ y i j, G y i j = G y j i)
    (a : ℝ) {a₀ : ℝ} (ha₀ : 0 < a₀) (hell : RealElliptic (stationaryField (fun _ => a) G 0) a₀)
    (b c : TransversePhase) (E L : ℝ) (r : ℤ) : Submodule ℂ CellL2 :=
  realFibreSpectralShell (stationaryField (fun _ => a) G 0)
    (continuous_boundedField (stationaryField_continuous (fun _ => a) G 0 continuous_const hG))
    a₀ ha₀ hell (stationaryField_symmetric (fun _ => a) G 0 hGsym)
    (linkedPhase (shiftedTransversePhase b c r) 0 0) (E-L) (E+L)

theorem paddedTransverseRowShell_axialZero_fixed
    (G : TransverseCell → Fin 2 → Fin 2 → ℝ)
    (hG : ∀ i j, Continuous fun y => G y i j) (hGsym : ∀ y i j, G y i j = G y j i)
    (hG₀ : ∀ y (z : TransversePhase), 0 ≤ ∑ i, ∑ j, G y i j*(z i*z j))
    {a a₀ : ℝ} (ha : 0 ≤ a) (ha₀ : 0 < a₀) (hell : RealElliptic (stationaryField (fun _ => a) G 0) a₀)
    (b c : TransversePhase) {E L : ℝ} (hhi : E+L < a*(2*Real.pi)^2) (r : ℤ)
    {x : CellL2} (hx : x ∈ paddedTransverseRowShell G hG hGsym a ha₀ hell b c E L r) :
    axialL2Projection 0 x = x := by
  rw [axialL2Projection_zero_eq_passiveMean]
  exact paddedSpectralShell_axialMean_fixed G (shiftedTransversePhase b c r) hG hGsym hG₀
    ha ha₀ hell (E-L) (E+L) hhi x hx

/-- Uniform right tail of the diagonal exterior reference. The padding and
the choice of energy do not enter the coefficient multiplying `1/L`. -/
theorem degreeTwoPaddedShell_rightTail_opNorm_le
    (α : Cell → ℝ) (hα : Continuous α) (hdeg : AxialProfileDegree 2 α)
    (G : TransverseCell → Fin 2 → Fin 2 → ℝ)
    (hG : ∀ i j, Continuous fun y => G y i j) (hGsym : ∀ y i j, G y i j = G y j i)
    (b c : TransversePhase) (hA : BoundedField (stationaryField α G c))
    (hB : BoundedField (stationaryField 0 G c)) (E : ℝ) (s : ℂ) (hs : ‖s‖ ≤ 1)
    (a : ℝ) {a₀ : ℝ} (ha₀ : 0 < a₀) (hell : RealElliptic (stationaryField (fun _ => a) G 0) a₀)
    {A ρ L : ℝ} (hA₀ : 0 ≤ A) (hαcap : ‖axialProfileMultiplier α hα‖ ≤ A)
    (hρ : 0 ≤ ρ) (hL : 0 < L) (R : CellL2 →L[ℂ] CellL2)
    (hrows : HasOuterReferenceRows (complexFormPencil (stationaryField α G c) hA E
      (alignedShift (linkedPhase b c 0) (linkedDirection c) s)) R ρ) :
    let Q (r : ℤ) := (paddedTransverseRowShell G hG hGsym a ha₀ hell b c E L r).starProjection
    ‖(1-degreeTwoPaddedShellProjection (Q 1) (Q (-1))).comp (degreeTwoAxialBridgeTrace.comp R)‖ ≤
      2*(1+degreeTwoAxialRowCap A*ρ)/L := by
  dsimp only
  let Q (r : ℤ) := (paddedTransverseRowShell G hG hGsym a ha₀ hell b c E L r).starProjection
  let χ := degreeTwoPaddedShellProjection (Q 1) (Q (-1))
  let J := degreeTwoAxialRowCap A
  have hJ : 0 ≤ J := by dsimp only [J,degreeTwoAxialRowCap]; positivity
  have hcap : ‖axialProfileMultiplier α hα‖*(2*Real.pi*(1 : ℕ)+‖s‖)*
      (2*Real.pi*((1 : ℕ)+2)+‖s‖) ≤ J := by
    dsimp only [J,degreeTwoAxialRowCap]
    norm_num
    gcongr
  have hrow (f : CellL2) (r : ℤ) (hr : r = -1 ∨ r = 1) :
      L*‖(1-χ) (axialL2Projection r (R f))‖ ≤ (1+J*ρ)*‖f‖ := by
    obtain ⟨u,hu,hRu,hweak⟩ := hrows f r hr
    have ht : axialTraceToZero r (formGraphValue 0 u) = axialTraceToZero r (R f) := by
      have hh := congrArg (axialTraceToZero r) hRu
      simpa only [axialTraceToZero_of_same_row] using hh
    have hr₁ : |r| ≤ (1 : ℤ) := by rcases hr with rfl | rfl <;> norm_num
    have hv := finiteDegree_axialRow_lifted_spectralTail_le α hα G hG hGsym b c hA hB E s
      (N := 1) hdeg r hr₁ u f hweak a ha₀ hL hell
    dsimp only at hv
    have hnorm : ‖(1-χ) (axialL2Projection r (R f))‖ ≤
        ‖(1-Q r) (axialTraceToZero r (formGraphValue 0 u))‖ := by
      rw [show χ = degreeTwoPaddedShellProjection (Q 1) (Q (-1)) from rfl,
        degreeTwoPaddedShellProjection_complement_row Q hr,← ht]
      exact axialTraceToZero_adjoint_norm_le _ _
    have hQ : (paddedTransverseRowShell G hG hGsym a ha₀ hell b c E L r)ᗮ.starProjection =
        1-Q r := Submodule.starProjection_orthogonal _
    rw [hQ,← axialTraceToZero_eq_transverseSectorRestriction,chart_value] at hv
    calc
      _ ≤ _ := mul_le_mul_of_nonneg_left hnorm hL.le
      _ ≤ _ := hv
      _ ≤ ‖f‖+J*(ρ*‖f‖) := add_le_add le_rfl (mul_le_mul hcap hu (norm_nonneg _) hJ)
      _ = _ := by ring
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro f
  rw [ContinuousLinearMap.comp_apply,ContinuousLinearMap.comp_apply,degreeTwoAxialBridgeTrace_eq_sum,
    add_apply,map_add]
  change ‖(1-χ) (axialL2Projection 1 (R f))+(1-χ) (axialL2Projection (-1) (R f))‖ ≤ _
  apply le_of_mul_le_mul_left _ hL
  calc
    _ ≤ L*(‖(1-χ) (axialL2Projection 1 (R f))‖+‖(1-χ) (axialL2Projection (-1) (R f))‖) :=
      mul_le_mul_of_nonneg_left (norm_add_le _ _) hL.le
    _ ≤ (1+J*ρ)*‖f‖+(1+J*ρ)*‖f‖ := by
      rw [mul_add]
      exact add_le_add (hrow f 1 (Or.inr rfl)) (hrow f (-1) (Or.inl rfl))
    _ = _ := by
      change _ = L*(2*(1+J*ρ)/L*‖f‖)
      field_simp [hL.ne']
      ring

end PeriodicAcoustic.Class38
