import PeriodicAcoustic.Class36ZeroAxialBudget
import PeriodicAcoustic.Class37AxialDegreeShear
import PeriodicAcoustic.Class37PhysicalOuterSign

/-! Zero axial Schur closure for Class 36 at the physical transverse
strength. The central axial term is quadratic in the height, even
though its two off-block couplings are only linear. -/

noncomputable section

open UnitAddTorus
open scoped ComplexConjugate ContDiff InnerProductSpace

namespace PeriodicAcoustic.Class36

open Class31 Class35 Class43 Class37

/-- The signed outer estimate needed at one height for an unscaled
stationary transverse tensor. -/
def ZeroAxialSignedGap (α : Cell → ℝ) (hα : Continuous α)
    (G : TransverseCell → Fin 2 → Fin 2 → ℝ)
    (hG : ∀ i j, Continuous (fun y => G y i j))
    (c : Fin 2 → ℝ) (τ κ : ℝ) : Prop :=
  ∀ (b : Fin 2 → ℝ) (E : ℝ) (y : formGraph 0), axialBandGraphProjection 0 y = 0 →
    κ*‖formGraphValue 0 y‖^2 ≤
      (inner ℂ (outerAxialSign y)
        (complexFormPencil (stationaryField α G c)
          (continuous_boundedField (stationaryField_continuous α G c hα hG)) E
          (alignedShift (linkedPhase b c 0) (linkedDirection c) ((τ : ℂ)*Complex.I)) y)).im

/-- A forced estimate on the full nonzero-axial block is sufficient for
the zero-mode Schur step, including when the two halves interact. -/
theorem stationaryField_not_flat_of_zeroAxialSchur_residual
    (α : Cell → ℝ) (hα : Continuous α) (hs : SmoothPeriodicScalar (fun x => (α x : ℂ)))
    (G : TransverseCell → Fin 2 → Fin 2 → ℝ) (hGsym : ∀ y i j, G y i j = G y j i)
    (b c : Fin 2 → ℝ) (hA : BoundedField (stationaryField α G c))
    (hB : BoundedField (stationaryField 0 G c)) (a : ℝ) (ha : 0 < a)
    (hell : RealElliptic (stationaryField α G c) a) (E : ℝ) (s : ℂ)
    {g κ : ℝ} (hκ : 0 < κ)
    (hsize : ‖s^2 • axialProfileMultiplier α hα‖ +
      ‖(smoothAxialCoupling 0 (conj s) α hα hs).adjoint‖*‖smoothAxialCoupling 0 s α hα hs‖/κ < g)
    (hgap : ∀ x, axialBandGraphProjection 0 x = x → ∀ f : CellL2,
      (∀ p, axialBandGraphProjection 0 p = p →
        inner ℂ p (formPencil (stationaryField 0 G c) hB E (linkedPhase b c 0) x) =
          inner ℂ (formGraphValue 0 p) f) →
      g*‖formGraphValue 0 x‖ ≤ ‖f‖)
    (hgapOuter : ∀ y, axialBandGraphProjection 0 y = 0 → ∀ f : CellL2,
      (∀ p, axialBandGraphProjection 0 p = 0 →
        inner ℂ p (complexFormPencil (stationaryField α G c) hA E
          (alignedShift (linkedPhase b c 0) (linkedDirection c) s) y) =
            inner ℂ (formGraphValue 0 p) f) → κ*‖formGraphValue 0 y‖ ≤ ‖f‖) :
    ¬ Flat (stationaryField α G c) E := by
  let z := alignedShift (linkedPhase b c 0) (linkedDirection c) s
  let T := complexFormPencil (stationaryField α G c) hA E z
  let T₀ := formPencil (stationaryField 0 G c) hB E (linkedPhase b c 0)
  let V := formGraphValue 0
  let P := axialBandGraphProjection 0
  let K := s^2 • axialProfileMultiplier α hα
  let L := smoothAxialCoupling 0 s α hα hs
  let L' := (smoothAxialCoupling 0 (conj s) α hα hs).adjoint
  have hP (u : formGraph 0) (hu : P u = u) : AxialBandSupported 0 u :=
    (axialBandGraphProjection_fixed_iff 0 u).mp hu
  have hsplit (v u : formGraph 0) :
      inner ℂ v (T u) = inner ℂ v (T₀ u) +
        inner ℂ (axialShiftedMomentum (conj s) v) (axialProfileMultiplier α hα (axialShiftedMomentum s u)) :=
    stationaryField_linkedPencil_axial_split α hα G hGsym b c hA hB E s v u
  have hreduce (v u : formGraph 0) :
      inner ℂ (P v) (T₀ u) = inner ℂ v (T₀ (P u)) :=
    transverseReference_axialBandProjection_pairing G c (linkedPhase b c 0) hB E 0 v u
  have hcenter (p x y : formGraph 0) (hp : P p = p) (hx : P x = x) (hy : P y = 0) :
      inner ℂ p (T (x+y)) = inner ℂ p (T₀ x) + inner ℂ (V p) (K (V x)+L' (V y)) := by
    have hz := hreduce p y
    rw [hp,hy,map_zero,inner_zero_right] at hz
    rw [map_add,inner_add_right,hsplit p x,hsplit p y,
      zeroAxialBand_central_pairing α hα s (hP p hp) (hP x hx),
      ← smoothAxialCoupling_to_center_pairing s hα hs (hP p hp) y,
      hz,zero_add,inner_add_right]
    abel
  have houter (p x y : formGraph 0) (hp : P p = 0) (hx : P x = x) :
      inner ℂ p (T (x+y)) = inner ℂ p (T y) + inner ℂ (V p) (L (V x)) := by
    have hz := hreduce p x
    rw [hp,hx,inner_zero_left] at hz
    rw [map_add,inner_add_right,hsplit p x,
      ← smoothAxialCoupling_from_center_pairing s hα hs (hP x hx) p,← hz,zero_add,add_comm]
  apply not_flat_of_complex_injective _ hA a ha hell E z
  have hV : Function.Injective V := by
    intro u v huv
    apply sub_eq_zero.mp
    apply formGraph_zero_of_value_zero 0
    rw [map_sub,huv,sub_self]
  exact weakPencil_injective_of_residualSchur T V hV P (axialBandGraphProjection_idempotent 0)
    (fun p x => inner ℂ p (T₀ x)) (fun p y => inner ℂ p (T y))
    K L' L hκ hsize hgap hgapOuter hcenter (fun p x y hp hx _ => houter p x y hp hx)

/-- The exact zero-cutoff Schur budget gives all-energy exclusion in the
original closed-slope field, using only one height and the unscaled
transverse central and signed outer gaps. -/
theorem closedSlopeField_allEnergy_of_zeroAxialSchur
    (α : Cell → ℝ) (hs : SmoothPeriodicScalar (fun x => (α x : ℂ)))
    (hαpos : ∀ x, 0 < α x) {A₀ A₁ : ℝ} (h₀ : 0 ≤ A₀) (h₁ : 0 ≤ A₁)
    (hα : ∀ x : Cell, |α x| ≤ A₀)
    (hD : ∀ x : Cell, ‖scalarMomentum 0 (fun x => (α x : ℂ)) x‖ ≤ A₁)
    (G : TransverseCell → Fin 2 → Fin 2 → ℝ)
    (hG : ∀ i j, Continuous (fun y => G y i j))
    (hGsym : ∀ y i j, G y i j = G y j i)
    (hGpos : ∀ y (v : Fin 2 → ℝ), v ≠ 0 → 0 < ∑ i, ∑ j, G y i j * (v i*v j))
    (c : Fin 2 → ℝ) {ψ : Cell → ℝ} (hp : TransverseFunction ψ)
    (hψ : ContDiff ℝ ∞ (ψ ∘ torusProjection))
    {τ g κ : ℝ} (hτ : 0 ≤ τ) (hκ : 0 < κ)
    (hsize : A₀*τ^2+(zeroAxialSchurBudget A₀ A₁ τ)^2/κ < g)
    (hcenter : ∀ E, ∃ b, CentralReferenceWeakGap G hG 0 b c E g)
    (houter : ZeroAxialSignedGap (transportedAxialProfile α ψ)
      (transportedAxialProfile_continuous α ψ hs hψ) G hG c τ κ) :
    ∀ E, ¬ Flat (closedSlopeField α G c ψ) E := by
  let β := transportedAxialProfile α ψ
  let hβ := transportedAxialProfile_continuous α ψ hs hψ
  let hsβ := transportedAxialProfile_periodicSmooth α ψ hs hψ
  let s : ℂ := (τ : ℂ)*Complex.I
  let A := stationaryField β G c
  let hA := continuous_boundedField (stationaryField_continuous β G c hβ hG)
  let hB := transverseReferenceBounded G hG c
  have hM : ‖axialProfileMultiplier β hβ‖ ≤ A₀ := by
    refine (transportedAxialProfile_multiplier_opNorm_le_sup α ψ hs hψ).trans ?_
    exact (ContinuousMap.norm_le _ h₀).mpr (fun x => by
      simpa only [ContinuousMap.coe_mk,Complex.norm_real,Real.norm_eq_abs] using hα x)
  have hK : ‖s^2 • axialProfileMultiplier β hβ‖ ≤ A₀*τ^2 := by
    have hsn : ‖s‖ = τ := by
      simp only [s,norm_mul,Complex.norm_real,Real.norm_eq_abs,Complex.norm_I,mul_one,abs_of_nonneg hτ]
    rw [norm_smul,norm_pow,hsn,mul_comm]
    exact mul_le_mul_of_nonneg_right hM (sq_nonneg τ)
  have ⟨hL,hR⟩ := transported_zeroAxialCoupling_opNorm_le α hs h₀ h₁ hτ hα hD hp hψ
  have hLR : ‖(smoothAxialCoupling 0 (conj s) β hβ hsβ).adjoint‖ *
      ‖smoothAxialCoupling 0 s β hβ hsβ‖ ≤ (zeroAxialSchurBudget A₀ A₁ τ)^2 := by
    rw [pow_two]
    exact mul_le_mul hR hL (norm_nonneg _) (zeroAxialSchurBudget_nonneg h₀ h₁ hτ)
  have hsmall :=
    (add_le_add hK (div_le_div_of_nonneg_right hLR hκ.le)).trans_lt hsize
  have hcont := stationaryField_continuous β G c hβ hG
  have hpos : positiveField A := stationaryField_positive β G c (fun x => hαpos _) hGpos
  obtain ⟨a,ha,hell⟩ := (positiveField_iff_uniform hcont).mp hpos
  intro E hflat
  obtain ⟨b,hb⟩ := hcenter E
  apply stationaryField_not_flat_of_zeroAxialSchur_residual β hβ hsβ G hGsym b c hA hB
    a ha hell E s hκ hsmall hb
  · intro y hy f hf
    exact weakResidualLower_of_signed_test (formGraphValue 0) y (outerAxialSign y)
      (fun p u => inner ℂ p (complexFormPencil A hA E
        (alignedShift (linkedPhase b c 0) (linkedDirection c) s) u))
      f κ (outerAxialSign_value_norm hy).le (houter b E y hy)
      (hf _ (outerAxialSign_preserves_outer hy))
  · intro k
    exact (closedSlopeField_present_iff α G c hp hψ k E).mp (hflat k)

end PeriodicAcoustic.Class36
