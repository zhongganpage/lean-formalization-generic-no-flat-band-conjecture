import PeriodicAcoustic.MassWeightedPassingTrials
import PeriodicAcoustic.MassWeightedRawAffine
import PeriodicAcoustic.SharpComplexFourierWeight

/-! An omitting complex phase admits a finite physical mass-weighted Schur
certificate on a closed energy interval of positive width. -/

noncomputable section

open Set UnitAddTorus ContinuousLinearMap
open scoped Topology

namespace PeriodicAcoustic.ComplexResidual

attribute [local instance] circleHaarMeasureSpace

private abbrev exteriorNormedSpace (S : Finset Index) : NormedSpace ℂ (exteriorGraph 0 S) :=
  (Submodule.innerProductSpace (exteriorGraph 0 S)).toNormedSpace

private theorem continuous_affine_opNorm {X Y : Type*}
    [NormedAddCommGroup X] [NormedSpace ℂ X] [NormedAddCommGroup Y] [NormedSpace ℂ Y]
    (f : ℝ → X →L[ℂ] Y) (hf : ∀ e, f e = f 0 + (e : ℂ) • (f 1 - f 0)) :
    Continuous (fun e => ‖f e‖) := by
  have he : (fun e => ‖f e‖) = fun e : ℝ => ‖f 0 + (e : ℂ) • (f 1 - f 0)‖ :=
    funext (fun e => congrArg norm (hf e))
  rw [he]
  exact (continuous_const.add (Complex.continuous_ofReal.smul continuous_const)).norm

private theorem affine_opNorm_at_endpoints {X Y : Type*}
    [NormedAddCommGroup X] [NormedSpace ℂ X] [NormedAddCommGroup Y] [NormedSpace ℂ Y]
    (f : ℝ → X →L[ℂ] Y) (hf : ∀ e, f e = f 0 + (e : ℂ) • (f 1 - f 0)) {l h e : ℝ}
    (he : e ∈ Icc l h) : ‖f e‖ ≤ max ‖f l‖ ‖f h‖ :=
  norm_at_energy_le_endpoints f (f 1 - f 0) hf he

private theorem opNorm_nonnegative {X Y : Type*}
    [NormedAddCommGroup X] [NormedSpace ℂ X] [NormedAddCommGroup Y] [NormedSpace ℂ Y]
    (f : X →L[ℂ] Y) : 0 ≤ ‖f‖ := f.opNorm_nonneg

variable (A : Field) (hA : BoundedField A) (z : Fin 3 → ℂ) (S : Finset Index)
  (W : ComparableFourierWeight) (R L : EuclideanSpace ℂ S →L[ℂ] exteriorGraph 0 S)

/-- Endpoint residual norms, a midpoint lower bound and the exact
energy slope of the trial effective operator certify the entire interval. -/
def MassWeightedRawIntervalPasses (E δ m : ℝ) : Prop :=
  let pL e := massWeightedLeftResidualOfRaw A hA e z S W L
  let pR e := massWeightedRightResidualOfRaw A hA e z S W R
  let Γ e := massWeightedTrialEffectiveOfRaw A hA e z S W R L
  (∀ v, m * ‖v‖ ≤ ‖Γ E v‖) ∧
    max ‖pL (E - δ)‖ ‖pL (E + δ)‖ * max ‖pR (E - δ)‖ ‖pR (E + δ)‖ <
      m - δ * ‖Γ 1 - Γ 0‖

set_option maxHeartbeats 2400000 in
set_option maxRecDepth 3500 in
/-- A passing fixed-energy test gives the exact endpoint and slope margin on
a positive-width symmetric interval strictly below any prescribed larger cap. -/
theorem exists_rawIntervalPasses_of_massWeightedPasses {E H m : ℝ} (hEH : E < H)
    (hpass : MassWeightedPasses A hA E z S W (weightedRightTrialOfRaw W S R)
      (weightedLeftTrialOfRaw W S L) m) :
    ∃ δ : ℝ, 0 < δ ∧ E + δ < H ∧ MassWeightedRawIntervalPasses A hA z S W R L E δ m := by
  let pL e := massWeightedLeftResidualOfRaw A hA e z S W L
  let pR e := massWeightedRightResidualOfRaw A hA e z S W R
  let pLa e := adjoint (𝕜 := ℂ) (E := exteriorGraph 0 S) (F := EuclideanSpace ℂ S) (pL e)
  let Γ e := massWeightedTrialEffectiveOfRaw A hA e z S W R L
  let g δ := max ‖pL (E - δ)‖ ‖pL (E + δ)‖ * max ‖pR (E - δ)‖ ‖pR (E + δ)‖ +
    δ * ‖Γ 1 - Γ 0‖
  have hRc : Continuous (fun e => ‖pR e‖) :=
    @continuous_affine_opNorm (EuclideanSpace ℂ S) (exteriorGraph 0 S) _ _ _ (exteriorNormedSpace S) pR
      (massWeightedRightResidualOfRaw_affine A hA z S W R)
  have hLac : Continuous (fun e => ‖pLa e‖) :=
    @continuous_affine_opNorm (EuclideanSpace ℂ S) (exteriorGraph 0 S) _ _ _ (exteriorNormedSpace S) pLa
      (massWeightedLeftResidualOfRaw_adjoint_affine A hA z S W L)
  have hLa e : ‖pLa e‖ = ‖pL e‖ := LinearIsometryEquiv.norm_map _ _
  have hLc : Continuous (fun e => ‖pL e‖) := by
    rw [show (fun e => ‖pL e‖) = (fun e => ‖pLa e‖) from funext fun e => (hLa e).symm]
    exact hLac
  have hgc : Continuous g :=
    (((hLc.comp (continuous_const.sub continuous_id)).max
      (hLc.comp (continuous_const.add continuous_id))).mul
      ((hRc.comp (continuous_const.sub continuous_id)).max
        (hRc.comp (continuous_const.add continuous_id)))).add (continuous_id.mul continuous_const)
  change (∀ v, m * ‖v‖ ≤ ‖Γ E v‖) ∧ ‖pL E‖ * ‖pR E‖ < m at hpass
  have hg : g 0 < m := by
    simpa only [g, sub_zero, add_zero, max_self, zero_mul] using hpass.2
  have hgNear : {d : ℝ | g d < m} ∈ 𝓝 0 := (isOpen_lt hgc continuous_const).mem_nhds hg
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp hgNear
  let δ := min (r / 2) ((H - E) / 2)
  have hδ : 0 < δ := lt_min (half_pos hr) (half_pos (sub_pos.mpr hEH))
  have hd₁ : δ ≤ r / 2 := min_le_left _ _
  have hd₂ : δ ≤ (H - E) / 2 := min_le_right _ _
  have hδball : δ ∈ Metric.ball (0 : ℝ) r := by
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos hδ]
    linarith only [hd₁, hr]
  have hδg := hball hδball
  change g δ < m at hδg
  refine ⟨δ, hδ, by linarith only [hd₂, hEH], hpass.1, ?_⟩
  change _ < m - δ * ‖Γ 1 - Γ 0‖
  exact lt_sub_iff_add_lt.mpr hδg

set_option maxHeartbeats 2500000 in
set_option maxRecDepth 3500 in
/-- From the endpoint criterion, every energy in the closed interval
passes with the midpoint bound reduced by the worst-case slope error. -/
theorem massWeightedPasses_of_rawIntervalPasses {E δ m e : ℝ}
    (h : MassWeightedRawIntervalPasses A hA z S W R L E δ m) (he : e ∈ Icc (E - δ) (E + δ)) :
    MassWeightedPasses A hA e z S W (weightedRightTrialOfRaw W S R) (weightedLeftTrialOfRaw W S L)
      (m - δ * ‖massWeightedTrialEffectiveOfRaw A hA 1 z S W R L -
        massWeightedTrialEffectiveOfRaw A hA 0 z S W R L‖) := by
  let pL e := massWeightedLeftResidualOfRaw A hA e z S W L
  let pR e := massWeightedRightResidualOfRaw A hA e z S W R
  let pLa e := adjoint (𝕜 := ℂ) (E := exteriorGraph 0 S) (F := EuclideanSpace ℂ S) (pL e)
  let Γ e := massWeightedTrialEffectiveOfRaw A hA e z S W R L
  let c := δ * ‖Γ 1 - Γ 0‖
  change (∀ v, m * ‖v‖ ≤ ‖Γ E v‖) ∧
    max ‖pL (E - δ)‖ ‖pL (E + δ)‖ * max ‖pR (E - δ)‖ ‖pR (E + δ)‖ < m - c at h
  change (∀ v, (m - c) * ‖v‖ ≤ ‖Γ e v‖) ∧ ‖pL e‖ * ‖pR e‖ < m - c
  have hΓ := norm_at_energy_sub_midpoint Γ (Γ 1 - Γ 0)
    (massWeightedTrialEffectiveOfRaw_affine A hA z S W R L) he
  rw [show (E - δ + (E + δ)) / 2 = E by ring, show (E + δ - (E - δ)) / 2 = δ by ring] at hΓ
  refine ⟨lower_bound_of_operator_error (Γ E) (Γ e) h.1 hΓ, ?_⟩
  have hLa t : ‖pLa t‖ = ‖pL t‖ := LinearIsometryEquiv.norm_map _ _
  have hL : ‖pL e‖ ≤ max ‖pL (E - δ)‖ ‖pL (E + δ)‖ := calc
    _ = ‖pLa e‖ := (hLa e).symm
    _ ≤ max ‖pLa (E - δ)‖ ‖pLa (E + δ)‖ :=
      @affine_opNorm_at_endpoints (EuclideanSpace ℂ S) (exteriorGraph 0 S) _ _ _
        (exteriorNormedSpace S) pLa (massWeightedLeftResidualOfRaw_adjoint_affine A hA z S W L) _ _ _ he
    _ ≤ _ := max_le_max (hLa _).le (hLa _).le
  have hR := @affine_opNorm_at_endpoints (EuclideanSpace ℂ S) (exteriorGraph 0 S) _ _ _
    (exteriorNormedSpace S) pR (massWeightedRightResidualOfRaw_affine A hA z S W R) _ _ _ he
  have hL₀ : 0 ≤ ‖pL e‖ :=
    @opNorm_nonnegative (exteriorGraph 0 S) (EuclideanSpace ℂ S) _ (exteriorNormedSpace S) _ _ (pL e)
  have hR₀ : 0 ≤ ‖pR e‖ :=
    @opNorm_nonnegative (EuclideanSpace ℂ S) (exteriorGraph 0 S) _ _ _ (exteriorNormedSpace S) (pR e)
  exact (mul_le_mul hL hR hR₀ (hL₀.trans hL)).trans_lt h.2

set_option maxHeartbeats 3600000 in
set_option maxRecDepth 3500 in
/-- An arbitrarily chosen cap strictly above an omitting energy gives one sharp
exterior chart, two finite physical trial families and an exact endpoint
certificate. Every energy in the certified closed interval omits the fiber. -/
theorem exists_sharp_rawInterval_of_not_complexPresent
    (hs : ∀ x i j, A x i j = A x j i) {a B E H : ℝ} (ha : 0 < a) (hell : RealElliptic A a)
    (k b : Phase) (hB : ∀ x, imaginaryPhaseQuadratic A b x ≤ B) (hEH : E < H)
    (hO : ¬ ComplexPresent A hA E (phaseWithImaginaryPart k b)) :
    ∃ (K : ℕ) (W : ComparableFourierWeight) (F : Finset Index)
      (R L : EuclideanSpace ℂ (modeCube K) →L[ℂ] exteriorGraph 0 (modeCube K)) (δ m : ℝ),
      Disjoint F (modeCube K) ∧ (∀ v, ExteriorFourierSupported F (R v)) ∧
      (∀ v, ExteriorFourierSupported F (L v)) ∧
      (∀ n ∉ modeCube K, W.weight n = sharpExteriorFourierWeight a k B H n) ∧
      0 < δ ∧ E + δ < H ∧ 0 < m ∧
      MassWeightedRawIntervalPasses A hA (phaseWithImaginaryPart k b) (modeCube K) W R L E δ m ∧
      ∀ e ∈ Icc (E - δ) (E + δ), ¬ ComplexPresent A hA e (phaseWithImaginaryPart k b) := by
  obtain ⟨K, hK⟩ := exists_cube_reference_le_sharpWeight ha k B H
  let z := phaseWithImaginaryPart k b
  let S := modeCube K
  have hS (n : Index) (hn : n ∉ S) : 0 < sharpExteriorFourierWeight a k B H n :=
    (mul_pos (by positivity : 0 < a / 4) (referenceFourierWeight_pos n)).trans_le (hK n hn)
  obtain ⟨W, hW, D, hD, _⟩ := exists_sharpWeightedExterior_inverse A hA hs ha hell k b hB hEH.le S hS
  obtain ⟨F, R, L, m, hFS, hR, hL, hm, hpass⟩ :=
    exists_finite_raw_massWeighted_passingTrial_of_not_complexPresent A hA E z S W D hD hO
  obtain ⟨δ, hδ, hδH, hδpass⟩ := exists_rawIntervalPasses_of_massWeightedPasses A hA z S W R L hEH hpass
  refine ⟨K, W, F, R, L, δ, m, hFS, hR, hL, hW, hδ, hδH, hm, hδpass, fun e he => ?_⟩
  obtain ⟨De, hDe, hInv⟩ := weightedExteriorCompression_inverse_bound W A hA hs hell k b hB
    (he.2.trans hδH.le) S hW
  exact not_complexPresent_of_massWeightedResidual A hA e z S W De hDe hInv
    (weightedRightTrialOfRaw W S R) (weightedLeftTrialOfRaw W S L)
    (massWeightedPasses_of_rawIntervalPasses A hA z S W R L hδpass he)

set_option maxHeartbeats 1800000 in
/-- The exact energy slope is the negative physical mass pairing between
the corrected left and right trial families. -/
theorem massWeightedTrialEffectiveOfRaw_energySlope :
    massWeightedTrialEffectiveOfRaw A hA 1 z S W R L -
      massWeightedTrialEffectiveOfRaw A hA 0 z S W R L =
      -(((formGraphValue 0).comp (rawTrialDifference S L)).adjoint.comp
        ((formGraphValue 0).comp (rawTrialDifference S R))) := by
  have hM : complexFormPencil A hA 1 z - complexFormPencil A hA 0 z =
      -((formGraphValue 0).adjoint.comp (formGraphValue 0)) := by
    simp only [complexFormPencil, Complex.ofReal_one, one_smul, Complex.ofReal_zero, zero_smul, sub_zero]
    abel
  simp only [massWeightedTrialEffectiveOfRaw_eq, ← comp_sub, ← sub_comp, hM,
    neg_comp, comp_neg, adjoint_comp, comp_assoc]

end PeriodicAcoustic.ComplexResidual
