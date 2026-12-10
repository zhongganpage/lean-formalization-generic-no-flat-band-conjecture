import PeriodicAcoustic.Class37LinkedSchur
import PeriodicAcoustic.Class35Crossing
import PeriodicAcoustic.Class43PeriodicShear

/-! Uniform all-energy assembly for strong transverse stiffness in
Class 37. The central phase is selected at the unscaled energy E/R. -/

noncomputable section

open Filter MeasureTheory Set UnitAddTorus
open scoped BigOperators ComplexConjugate ContDiff InnerProductSpace

namespace PeriodicAcoustic.Class37

open Class31 Class35 Class43

attribute [local instance] circleHaarMeasureSpace

def scaleTransverseTensor (G : TransverseCell → Fin 2 → Fin 2 → ℝ) (R : ℝ) :
    TransverseCell → Fin 2 → Fin 2 → ℝ := fun y i j => R*G y i j

theorem scaleTransverseTensor_continuous (G : TransverseCell → Fin 2 → Fin 2 → ℝ)
    (hG : ∀ i j, Continuous (fun y => G y i j)) (R : ℝ) (i j : Fin 2) :
    Continuous (fun y => scaleTransverseTensor G R y i j) := continuous_const.mul (hG i j)

theorem transverseReferenceBounded (G : TransverseCell → Fin 2 → Fin 2 → ℝ)
    (hG : ∀ i j, Continuous (fun y => G y i j)) (c : Fin 2 → ℝ) :
    BoundedField (stationaryField 0 G c) :=
  continuous_boundedField (stationaryField_continuous 0 G c continuous_const hG)

private theorem scaled_transverseReference_entry (G : TransverseCell → Fin 2 → Fin 2 → ℝ)
    (R : ℝ) (c : Fin 2 → ℝ) (x : Cell) (i j : Fin 3) :
    stationaryField 0 (scaleTransverseTensor G R) c x i j = R*stationaryField 0 G c x i j := by
  simp only [stationaryField,Pi.zero_apply,ite_self,zero_add,scaleTransverseTensor,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro l _
  apply Finset.sum_congr rfl
  intro m _
  ring

private theorem scaled_transverseReference_multiplier (G : TransverseCell → Fin 2 → Fin 2 → ℝ)
    (hG : ∀ i j, Continuous (fun y => G y i j)) (R : ℝ) (c : Fin 2 → ℝ)
    (i j : Fin 3) (f : CellL2) :
    fieldEntryCLM (stationaryField 0 (scaleTransverseTensor G R) c)
      (transverseReferenceBounded _ (scaleTransverseTensor_continuous G hG R) c) i j f =
      (R : ℂ) • fieldEntryCLM (stationaryField 0 G c) (transverseReferenceBounded G hG c) i j f := by
  let B := stationaryField 0 G c
  let C := stationaryField 0 (scaleTransverseTensor G R) c
  let hB := transverseReferenceBounded G hG c
  let hC := transverseReferenceBounded _ (scaleTransverseTensor_continuous G hG R) c
  let L := fieldEntryCLM B hB i j f
  apply Lp.ext
  filter_upwards [fieldEntryCLM_ae C hC i j f,fieldEntryCLM_ae B hB i j f,Lp.coeFn_smul (R : ℂ) L]
    with x hC' hB' hR
  change fieldEntryCLM C hC i j f x = ((R : ℂ) • L : CellL2) x
  rw [hC',hR]
  change (C x i j : ℂ)*f x = (R : ℂ)*fieldEntryCLM B hB i j f x
  rw [hB']
  change (stationaryField 0 (scaleTransverseTensor G R) c x i j : ℂ)*f x = _
  rw [scaled_transverseReference_entry,Complex.ofReal_mul,mul_assoc]

/-- Both the transverse stiffness and the reference spectral parameter
scale by the same real factor in the actual weak pairing. -/
theorem stationaryReference_scaled_formPairing (G : TransverseCell → Fin 2 → Fin 2 → ℝ)
    (hG : ∀ i j, Continuous (fun y => G y i j)) (R e : ℝ) (b c : Fin 2 → ℝ)
    (v u : formGraph 0) :
    inner ℂ v (formPencil (stationaryField 0 (scaleTransverseTensor G R) c)
      (transverseReferenceBounded _ (scaleTransverseTensor_continuous G hG R) c)
      (R*e) (linkedPhase b c 0) u) =
      (R : ℂ)*inner ℂ v
        (formPencil (stationaryField 0 G c) (transverseReferenceBounded G hG c) e (linkedPhase b c 0) u) := by
  rw [inner_formPencil,inner_formPencil]
  simp only [scaled_transverseReference_multiplier G hG R c,inner_smul_right,
    ← Finset.mul_sum,Complex.ofReal_mul,mul_sub,mul_assoc]

/-- A lower bound for the inverse of the retained transverse reference
on physical forcing, stated entirely in terms of weak tests. -/
def CentralReferenceWeakGap (G : TransverseCell → Fin 2 → Fin 2 → ℝ)
    (hG : ∀ i j, Continuous (fun y => G y i j))
    (N : ℕ) (b c : Fin 2 → ℝ) (e g : ℝ) : Prop :=
  ∀ x, axialBandGraphProjection N x = x → ∀ f : CellL2,
    (∀ p, axialBandGraphProjection N p = p →
      inner ℂ p (formPencil (stationaryField 0 G c) (transverseReferenceBounded G hG c)
        e (linkedPhase b c 0) x) = inner ℂ (formGraphValue 0 p) f) →
    g*‖formGraphValue 0 x‖ ≤ ‖f‖

theorem centralReferenceWeakGap_scale (G : TransverseCell → Fin 2 → Fin 2 → ℝ)
    (hG : ∀ i j, Continuous (fun y => G y i j))
    (N : ℕ) (b c : Fin 2 → ℝ) (e g : ℝ) {R : ℝ} (hR : 0 < R)
    (hgap : CentralReferenceWeakGap G hG N b c e g) :
    CentralReferenceWeakGap (scaleTransverseTensor G R) (scaleTransverseTensor_continuous G hG R)
      N b c (R*e) (R*g) := by
  intro x hx f htests
  have hn : (R : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hR.ne'
  have htest (p : formGraph 0) (hp : axialBandGraphProjection N p = p) :
      inner ℂ p (formPencil (stationaryField 0 G c) (transverseReferenceBounded G hG c)
        e (linkedPhase b c 0) x) = inner ℂ (formGraphValue 0 p) ((R : ℂ)⁻¹ • f) := by
    have h := htests p hp
    rw [stationaryReference_scaled_formPairing G hG R e b c p x] at h
    have hh := congrArg (fun z : ℂ => (R : ℂ)⁻¹*z) h
    simpa only [← mul_assoc,inv_mul_cancel₀ hn,one_mul,inner_smul_right] using hh
  have hp := hgap x hx ((R : ℂ)⁻¹ • f) htest
  rw [norm_smul,norm_inv,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hR,inv_mul_eq_div] at hp
  calc
    _ = (g*‖formGraphValue 0 x‖)*R := by ring
    _ ≤ ‖f‖ := (le_div_iff₀ hR).mp hp

theorem scaledStationaryFieldBounded (α : Cell → ℝ) (hα : Continuous α)
    (G : TransverseCell → Fin 2 → Fin 2 → ℝ) (hG : ∀ i j, Continuous (fun y => G y i j))
    (R : ℝ) (c : Fin 2 → ℝ) :
    BoundedField (stationaryField α (scaleTransverseTensor G R) c) :=
  continuous_boundedField (stationaryField_continuous α _ c hα (scaleTransverseTensor_continuous G hG R))

/-- This is the outer physical input to the strong-transverse argument.
Its constants and the sign test are common to all phases, slopes, real
energies and positive transverse scalings. -/
def UniformLinkedOuterGap (α : Cell → ℝ) (hα : Continuous α)
    (G : TransverseCell → Fin 2 → Fin 2 → ℝ) (hG : ∀ i j, Continuous (fun y => G y i j))
    (N : ℕ) (s : ℂ) (κ : ℝ) (S : formGraph 0 → formGraph 0) : Prop :=
  ∀ R > 0, ∀ (b c : Fin 2 → ℝ) (E : ℝ) (y : formGraph 0),
    axialBandGraphProjection N y = 0 →
    κ*‖formGraphValue 0 y‖^2 ≤ (inner ℂ (S y)
      (complexFormPencil (stationaryField α (scaleTransverseTensor G R) c)
        (scaledStationaryFieldBounded α hα G hG R c) E
        (alignedShift (linkedPhase b c 0) (linkedDirection c) s) y)).im

private theorem scaledStationaryField_positive (α : Cell → ℝ) (hα : ∀ x, 0 < α x)
    (G : TransverseCell → Fin 2 → Fin 2 → ℝ)
    (hG : ∀ y (v : Fin 2 → ℝ), v ≠ 0 → 0 < ∑ i, ∑ j, G y i j * (v i*v j))
    (c : Fin 2 → ℝ) {R : ℝ} (hR : 0 < R) :
    positiveField (stationaryField α (scaleTransverseTensor G R) c) := by
  apply stationaryField_positive α _ c hα
  intro y v hv
  have he : (∑ i, ∑ j, scaleTransverseTensor G R y i j * (v i*v j)) =
      R*(∑ i, ∑ j, G y i j * (v i*v j)) := by
    simp only [scaleTransverseTensor,Finset.mul_sum,mul_assoc]
  rw [he]
  exact mul_pos hR (hG y v hv)

theorem stationaryField_not_flat_of_uniformPhaseGap
    (α : Cell → ℝ) (hα : Continuous α) (hs : SmoothPeriodicScalar (fun x => (α x : ℂ)))
    (hαpos : ∀ x, 0 < α x)
    (G : TransverseCell → Fin 2 → Fin 2 → ℝ) (hGcont : ∀ i j, Continuous (fun y => G y i j))
    (hGsym : ∀ y i j, G y i j = G y j i)
    (hGpos : ∀ y (v : Fin 2 → ℝ), v ≠ 0 → 0 < ∑ i, ∑ j, G y i j * (v i*v j))
    (N : ℕ) (s : ℂ) (S : formGraph 0 → formGraph 0) {R g κ : ℝ} (hR : 0 < R)
    (hκ : 0 < κ)
    (hsize : let M := smoothAxialCouplingBudget N s α hα hs; M+M^2/κ < R*g)
    (hcenter : ∀ (c : Fin 2 → ℝ) (e : ℝ), ∃ b, CentralReferenceWeakGap G hGcont N b c e g)
    (hS : ∀ y, axialBandGraphProjection N y = 0 →
      axialBandGraphProjection N (S y) = 0 ∧ ‖formGraphValue 0 (S y)‖ ≤ ‖formGraphValue 0 y‖)
    (houter : UniformLinkedOuterGap α hα G hGcont N s κ S) :
    ∀ (c : Fin 2 → ℝ) (E : ℝ), ¬ Flat (stationaryField α (scaleTransverseTensor G R) c) E := by
  intro c E
  let G' := scaleTransverseTensor G R
  let hG' := scaleTransverseTensor_continuous G hGcont R
  obtain ⟨b,hb⟩ := hcenter c (E/R)
  have hgap : CentralReferenceWeakGap G' hG' N b c E (R*g) := by
    have he : R*(E/R) = E := mul_div_cancel₀ _ hR.ne'
    simpa only [he] using centralReferenceWeakGap_scale G hGcont N b c (E/R) g hR hb
  have hs' (y : TransverseCell) (i j : Fin 2) : G' y i j = G' y j i := by
    change R*G y i j = R*G y j i
    rw [hGsym]
  have hcont := stationaryField_continuous α G' c hα hG'
  obtain ⟨a,ha,hell⟩ := (positiveField_iff_uniform hcont).mp
    (scaledStationaryField_positive α hαpos G hGpos c hR)
  exact stationaryField_not_flat_of_smoothAxialSchur α hα hs G' hs' b c
    (scaledStationaryFieldBounded α hα G hGcont R c) (transverseReferenceBounded G' hG' c)
    a ha hell E s N S hκ hsize hgap hS (houter R hR b c E)

/-- A single explicit lower bound for transverse stiffness gives absence
of flat bands at every real energy and every constant mixed slope. -/
theorem stationaryField_allEnergy_of_strongTransverse
    (α : Cell → ℝ) (hα : Continuous α) (hs : SmoothPeriodicScalar (fun x => (α x : ℂ)))
    (hαpos : ∀ x, 0 < α x)
    (G : TransverseCell → Fin 2 → Fin 2 → ℝ) (hGcont : ∀ i j, Continuous (fun y => G y i j))
    (hGsym : ∀ y i j, G y i j = G y j i)
    (hGpos : ∀ y (v : Fin 2 → ℝ), v ≠ 0 → 0 < ∑ i, ∑ j, G y i j * (v i*v j))
    (N : ℕ) (s : ℂ) (S : formGraph 0 → formGraph 0) {g κ : ℝ} (hg : 0 < g) (hκ : 0 < κ)
    (hcenter : ∀ (c : Fin 2 → ℝ) (e : ℝ), ∃ b, CentralReferenceWeakGap G hGcont N b c e g)
    (hS : ∀ y, axialBandGraphProjection N y = 0 →
      axialBandGraphProjection N (S y) = 0 ∧ ‖formGraphValue 0 (S y)‖ ≤ ‖formGraphValue 0 y‖)
    (houter : UniformLinkedOuterGap α hα G hGcont N s κ S) :
    let M := smoothAxialCouplingBudget N s α hα hs
    ∀ R > (M+M^2/κ)/g, ∀ (c : Fin 2 → ℝ) (E : ℝ),
      ¬ Flat (stationaryField α (scaleTransverseTensor G R) c) E := by
  intro M R hR
  have hM : 0 ≤ M := by dsimp [M,smoothAxialCouplingBudget]; positivity
  have hRpos : 0 < R := (div_nonneg (by positivity) hg.le).trans_lt hR
  exact stationaryField_not_flat_of_uniformPhaseGap α hα hs hαpos G hGcont hGsym hGpos
    N s S hRpos hκ ((div_lt_iff₀ hg).mp hR) hcenter hS houter

theorem transportedAxialProfile_periodicSmooth (α ψ : Cell → ℝ)
    (hs : SmoothPeriodicScalar (fun x => (α x : ℂ)))
    (hψ : ContDiff ℝ ∞ (ψ ∘ torusProjection)) :
    SmoothPeriodicScalar (fun x => (transportedAxialProfile α ψ x : ℂ)) := by
  change ContDiff ℝ ∞ (fun y => (transportedAxialProfile α ψ (torusProjection y) : ℂ))
  simpa only [Function.comp_def,displacementLift_descends,transportedAxialProfile] using
    hs.comp (smooth_shearDisplacement hψ).lift

theorem transportedAxialProfile_continuous (α ψ : Cell → ℝ)
    (hs : SmoothPeriodicScalar (fun x => (α x : ℂ)))
    (hψ : ContDiff ℝ ∞ (ψ ∘ torusProjection)) :
    Continuous (transportedAxialProfile α ψ) :=
  Complex.continuous_re.comp (transportedAxialProfile_periodicSmooth α ψ hs hψ).continuous

private theorem shearMap_axialTranslate {ψ : Cell → ℝ} (hp : TransverseFunction ψ)
    (x : Cell) (t : ℝ) :
    displacementMap (shearDisplacement ψ) (x + coordinateShift 0 t) =
      displacementMap (shearDisplacement ψ) x + coordinateShift 0 t := by
  have hψ : ψ (x+coordinateShift 0 t) = ψ x := by
    apply hp
    intro j hj
    simp [coordinateShift,Pi.single_eq_of_ne hj]
  have he : (fun i => shearDisplacement ψ i (x+coordinateShift 0 t)) =
      fun i => shearDisplacement ψ i x := by
    funext i
    by_cases hi : i = 0 <;> simp [shearDisplacement,hi,hψ]
  simp only [displacementMap,he]
  abel

/-- The axial momentum of the transported profile is the transport of
the original axial momentum. No transverse derivative of the shear
appears in this identity. -/
theorem transportedAxialProfile_momentum_zero (α : Cell → ℝ)
    {ψ : Cell → ℝ} (hp : TransverseFunction ψ) (x : Cell) :
    scalarMomentum 0 (fun y => (transportedAxialProfile α ψ y : ℂ)) x =
      scalarMomentum 0 (fun y => (α y : ℂ)) (displacementMap (shearDisplacement ψ) x) := by
  have he : (fun t : ℝ => (transportedAxialProfile α ψ (x+coordinateShift 0 t) : ℂ)) =
      fun t => (α (displacementMap (shearDisplacement ψ) x+coordinateShift 0 t) : ℂ) := by
    funext t
    simp only [transportedAxialProfile,Function.comp_apply,shearMap_axialTranslate hp x t]
  simp only [scalarMomentum,coordinateDeriv,he]

theorem smoothL2Mul_opNorm_le_of_pointwise (f : Cell → ℂ) (hs : SmoothPeriodicScalar f)
    {M : ℝ} (hM : 0 ≤ M) (hf : ∀ x, ‖f x‖ ≤ M) :
    ‖smoothL2Mul f hs‖ ≤ M := by
  apply ContinuousLinearMap.opNorm_le_bound _ hM
  intro u
  apply Lp.norm_le_mul_norm_of_ae_le_mul
  filter_upwards [continuousScalarL2Mul_ae ⟨f,hs.continuous⟩ u] with x hx
  change ‖continuousScalarL2Mul ⟨f,hs.continuous⟩ u x‖ ≤ M*‖u x‖
  rw [hx,norm_mul]
  exact mul_le_mul_of_nonneg_right (hf x) (norm_nonneg _)

/-- A shear-independent physical axial budget, using the original
supremum norms of the coefficient and its axial momentum. -/
def smoothAxialSupBudget (N : ℕ) (s : ℂ) (α : Cell → ℝ)
    (hs : SmoothPeriodicScalar (fun x => (α x : ℂ))) : ℝ :=
  let d := 2*Real.pi*N+‖s‖
  ‖(⟨fun x => (α x : ℂ),hs.continuous⟩ : C(Cell, ℂ))‖*d^2 +
    ‖(⟨scalarMomentum 0 (fun x => (α x : ℂ)),(smooth_scalarMomentum hs 0).continuous⟩ :
      C(Cell, ℂ))‖*d

theorem transportedAxialProfile_budget_le (N : ℕ) (s : ℂ) (α : Cell → ℝ)
    (hs : SmoothPeriodicScalar (fun x => (α x : ℂ)))
    {ψ : Cell → ℝ} (hp : TransverseFunction ψ) (hψ : ContDiff ℝ ∞ (ψ ∘ torusProjection)) :
    smoothAxialCouplingBudget N s (transportedAxialProfile α ψ)
      (transportedAxialProfile_continuous α ψ hs hψ) (transportedAxialProfile_periodicSmooth α ψ hs hψ) ≤
      smoothAxialSupBudget N s α hs := by
  let β := transportedAxialProfile α ψ
  let hβ := transportedAxialProfile_continuous α ψ hs hψ
  let hsβ := transportedAxialProfile_periodicSmooth α ψ hs hψ
  let M₀ : C(Cell, ℂ) := ⟨fun x => (α x : ℂ),hs.continuous⟩
  let M₁ : C(Cell, ℂ) := ⟨scalarMomentum 0 (fun x => (α x : ℂ)),(smooth_scalarMomentum hs 0).continuous⟩
  have h₀ : ‖axialProfileMultiplier β hβ‖ ≤ ‖M₀‖ := by
    rw [axialProfileMultiplier_eq_smooth β hβ hsβ]
    exact smoothL2Mul_opNorm_le_of_pointwise _ hsβ (norm_nonneg M₀)
      (fun x => M₀.norm_coe_le_norm (displacementMap (shearDisplacement ψ) x))
  have h₁ :
      ‖smoothL2Mul (scalarMomentum 0 (fun x => (β x : ℂ))) (smooth_scalarMomentum hsβ 0)‖ ≤ ‖M₁‖ := by
    apply smoothL2Mul_opNorm_le_of_pointwise _ _ (norm_nonneg M₁)
    intro x
    rw [show scalarMomentum 0 (fun y => (β y : ℂ)) x = _ from transportedAxialProfile_momentum_zero α hp x]
    exact M₁.norm_coe_le_norm (displacementMap (shearDisplacement ψ) x)
  exact add_le_add (mul_le_mul_of_nonneg_right h₀ (sq_nonneg _))
    (mul_le_mul_of_nonneg_right h₁ (by positivity))

/-- A common signed-gap bound for the transported profiles gives an
all-energy threshold in the laboratory closed-slope geometry. Neither
the constant slope nor the periodic shear enters the stated threshold. -/
theorem closedSlopeField_allEnergy_of_strongTransverse
    (α : Cell → ℝ) (hs : SmoothPeriodicScalar (fun x => (α x : ℂ))) (hαpos : ∀ x, 0 < α x)
    (G : TransverseCell → Fin 2 → Fin 2 → ℝ) (hGcont : ∀ i j, Continuous (fun y => G y i j))
    (hGsym : ∀ y i j, G y i j = G y j i)
    (hGpos : ∀ y (v : Fin 2 → ℝ), v ≠ 0 → 0 < ∑ i, ∑ j, G y i j * (v i*v j))
    (N : ℕ) (s : ℂ) (S : formGraph 0 → formGraph 0) {g κ : ℝ} (hg : 0 < g) (hκ : 0 < κ)
    (hcenter : ∀ (c : Fin 2 → ℝ) (e : ℝ), ∃ b, CentralReferenceWeakGap G hGcont N b c e g)
    (hS : ∀ y, axialBandGraphProjection N y = 0 →
      axialBandGraphProjection N (S y) = 0 ∧ ‖formGraphValue 0 (S y)‖ ≤ ‖formGraphValue 0 y‖)
    (houter : ∀ (ψ : Cell → ℝ), TransverseFunction ψ →
      ∀ hψ : ContDiff ℝ ∞ (ψ ∘ torusProjection),
      UniformLinkedOuterGap (transportedAxialProfile α ψ)
        (transportedAxialProfile_continuous α ψ hs hψ) G hGcont N s κ S) :
    let M := smoothAxialSupBudget N s α hs
    ∀ R > (M+M^2/κ)/g, ∀ (c : Fin 2 → ℝ) (ψ : Cell → ℝ),
      TransverseFunction ψ → ContDiff ℝ ∞ (ψ ∘ torusProjection) →
      ∀ E : ℝ, ¬ Flat (closedSlopeField α (scaleTransverseTensor G R) c ψ) E := by
  intro M R hR c ψ hp hψ E
  let β := transportedAxialProfile α ψ
  let hβ := transportedAxialProfile_continuous α ψ hs hψ
  let hsβ := transportedAxialProfile_periodicSmooth α ψ hs hψ
  let Mβ := smoothAxialCouplingBudget N s β hβ hsβ
  have hMβ : 0 ≤ Mβ := by dsimp [Mβ,smoothAxialCouplingBudget]; positivity
  have hM : Mβ ≤ M := transportedAxialProfile_budget_le N s α hs hp hψ
  have hM₀ : 0 ≤ M := hMβ.trans hM
  have hRpos : 0 < R := (div_nonneg (by positivity) hg.le).trans_lt hR
  have hsize : Mβ+Mβ^2/κ < R*g :=
    (add_le_add hM (div_le_div_of_nonneg_right ((sq_le_sq₀ hMβ hM₀).mpr hM) hκ.le)).trans_lt
      ((div_lt_iff₀ hg).mp hR)
  have hno := stationaryField_not_flat_of_uniformPhaseGap β hβ hsβ
    (fun x => hαpos (displacementMap (shearDisplacement ψ) x)) G hGcont hGsym hGpos
    N s S hRpos hκ hsize hcenter hS (houter ψ hp hψ) c E
  intro hflat
  exact hno (fun k => (closedSlopeField_present_iff α (scaleTransverseTensor G R) c hp hψ k E).mp (hflat k))

end PeriodicAcoustic.Class37
