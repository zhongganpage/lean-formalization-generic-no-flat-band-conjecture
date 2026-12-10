import PeriodicAcoustic.Class53RealFibreCertificate
import PeriodicAcoustic.Class53WindowExclusion

/-! At a prescribed omitted interval, the left upper trial and the right
lower comparison eventually give one exact nonsingular cross-endpoint
certificate. -/

noncomputable section

open Set Filter UnitAddTorus Matrix
open scoped BigOperators ComplexOrder

namespace PeriodicAcoustic.Class53

attribute [local instance] circleHaarMeasureSpace

/-- Threshold ranks are equal when no spectral value lies between the
two thresholds. In fact their spectral projections are equal. -/
theorem resolventThresholdCount_eq_of_spectrum_avoids_Icc
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (T : H →L[ℂ] H) {a b : ℝ} (hab : a ≤ b)
    (hGap : ∀ t ∈ Icc a b, t ∉ spectrum ℝ T) :
    resolventThresholdCount a T = resolventThresholdCount b T := by
  have hProjection : resolventThresholdProjection a T = resolventThresholdProjection b T := by
    unfold resolventThresholdProjection
    apply cfc_congr
    intro t ht
    by_cases ha : a < t
    · have hb : b < t := lt_of_not_ge fun h => hGap t ⟨ha.le, h⟩ ht
      simp [thresholdStep, ha, hb]
    · have hb : ¬ b < t := fun h => ha (hab.trans_lt h)
      simp [thresholdStep, ha, hb]
  unfold resolventThresholdCount
  rw [hProjection]

/-- A closed omitted energy interval yields a constant resolvent
threshold count when the shifted energies are positive. -/
theorem resolventThresholdCount_inv_add_eq_of_omitted_window
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (T : H →L[ℂ] H) (shift : ℝ) {l u : ℝ} (hlu : l ≤ u) (hPos : 0 < l+shift)
    (hGap : ∀ E ∈ Icc l u, (E+shift)⁻¹ ∉ spectrum ℝ T) :
    resolventThresholdCount (l+shift)⁻¹ T = resolventThresholdCount (u+shift)⁻¹ T := by
  have hShiftOrder : l+shift ≤ u+shift := by linarith only [hlu]
  have huPos : 0 < u+shift := hPos.trans_le hShiftOrder
  have hRev : (u+shift)⁻¹ ≤ (l+shift)⁻¹ :=
    (inv_le_inv₀ huPos hPos).mpr hShiftOrder
  symm
  apply resolventThresholdCount_eq_of_spectrum_avoids_Icc T hRev
  intro t ht
  have htPos : 0 < t := (inv_pos.mpr huPos).trans_le ht.1
  have hl : l+shift ≤ t⁻¹ := by
    simpa only [inv_inv] using (inv_le_inv₀ (inv_pos.mpr hPos) htPos).mpr ht.2
  have hu : t⁻¹ ≤ u+shift := by
    simpa only [inv_inv] using (inv_le_inv₀ htPos (inv_pos.mpr huPos)).mpr ht.1
  have htE : t⁻¹-shift ∈ Icc l u := ⟨le_sub_iff_add_le.mpr hl, sub_le_iff_le_add.mpr hu⟩
  simpa only [sub_add_cancel, inv_inv] using hGap (t⁻¹-shift) htE

/-- Along an exhaustion, a closed interval of omitted resolvent
thresholds eventually yields matching left-upper and right-lower
inertias, with the exterior diagonal above the right endpoint. -/
theorem eventually_matchingEndpointInertia_at_resolvent_window
    {ι σ : Type*} [Fintype ι] (D : WeightedMatrixSquares ι) (hHerm : D.constant.IsHermitian)
    (s : Filter σ) (F : σ → Finset Index) (hExhaust : ∀ r, ∀ᶠ n in s, r ∈ F n)
    (k : Phase) {a : ℝ} (ha : 0 < a) (hC : ConstantMatrixLower D.constant a)
    (shift : ℝ) (hShift : a ≤ shift) (l u : ℝ) (hl : 0 ≤ l) (hlu : l ≤ u)
    (hGap : ∀ E ∈ Icc l u,
      (E+shift)⁻¹ ∉ spectrum ℝ (matrixResolvent D k ha hC shift hShift)) :
    ∀ᶠ n in s, (∀ r ∉ F n, u < constantMatrixDiagonal D.constant k r) ∧
      MatchingEndpointInertia D k l u (F n) (F n) := by
  have hlPos : 0 < l+shift := add_pos_of_nonneg_of_pos hl (ha.trans_le hShift)
  have hCount := resolventThresholdCount_inv_add_eq_of_omitted_window
    (matrixResolvent D k ha hC shift hShift) shift hlu hlPos hGap
  have hExterior := eventually_strict_constantMatrix_exterior s F hExhaust D.constant ha hC k u
  have hExteriorL : ∀ᶠ n in s, ∀ r ∉ F n, l < constantMatrixDiagonal D.constant k r :=
    hExterior.mono fun n hn r hr => hlu.trans_lt (hn r hr)
  have hAtL := eventually_equal_finite_inertias_at_resolvent_gap D hHerm s F hExhaust
    k ha hC shift hShift l hl hExteriorL (hGap l ⟨le_rfl, hlu⟩)
  have hAtU := eventually_equal_finite_inertias_at_resolvent_gap D hHerm s F hExhaust
    k ha hC shift hShift u (hl.trans hlu) hExterior (hGap u ⟨hlu, le_rfl⟩)
  filter_upwards [hAtL, hAtU, hExterior] with n hnL hnU hnExt
  exact ⟨hnExt, hnL.2.1.trans (hCount.trans hnU.1.symm), hnL.2.2.2, hnU.2.2.1⟩

/-- The count of the original real physical resolvent is constant across
a closed omitted energy interval. -/
theorem fibreResolventThresholdCount_eq_of_omitted_window
    (A : Field) (hA : BoundedField A) {b : ℝ} (hb : 0 < b) (hell : RealElliptic A b)
    (k : Phase) {l u : ℝ} (hl : 0 ≤ l) (hlu : l ≤ u)
    (hGap : ∀ E ∈ Icc l u, ¬ Present A k E) :
    resolventThresholdCount (l+1)⁻¹ (fibreResolvent A hA b hb hell k) =
      resolventThresholdCount (u+1)⁻¹ (fibreResolvent A hA b hb hell k) := by
  apply resolventThresholdCount_inv_add_eq_of_omitted_window _ 1 hlu (by positivity)
  intro E hE hSpec
  have hNonzero : (E+1)⁻¹ ≠ 0 := inv_ne_zero (by linarith only [hl, hE.1])
  have h := (mem_fibreResolvent_spectrum_iff_present A hA b hb hell k hNonzero).mp hSpec
  rw [inv_inv, add_sub_cancel_right] at h
  exact hGap E hE h

/-- Every real fibre interval known to be omitted eventually has certified
left-upper and right-lower inertia under an exact square representation. -/
theorem eventually_matchingEndpointInertia_at_real_fibre_window
    {ι σ : Type*} [Fintype ι] (D : WeightedMatrixSquares ι) (hHerm : D.constant.IsHermitian)
    (A : TrigTensor) {b : ℝ} (hb : 0 < b) (hell : RealElliptic A.field b)
    (hField : ∀ x, D.field x = Matrix.of (fun i j => (A.field x i j : ℂ)))
    {a : ℝ} (ha : 0 < a) (ha1 : a ≤ 1) (hC : ConstantMatrixLower D.constant a)
    (s : Filter σ) (F : σ → Finset Index) (hExhaust : ∀ r, ∀ᶠ n in s, r ∈ F n)
    (k : Phase) (l u : ℝ) (hl : 0 ≤ l) (hlu : l ≤ u)
    (hGap : ∀ E ∈ Icc l u, ¬ Present A.field k E) :
    ∀ᶠ n in s, (∀ r ∉ F n, u < constantMatrixDiagonal D.constant k r) ∧
      MatchingEndpointInertia D k l u (F n) (F n) := by
  apply eventually_matchingEndpointInertia_at_resolvent_window
    D hHerm s F hExhaust k ha hC 1 ha1 l u hl hlu
  intro E hE
  exact matrixResolvent_inv_add_one_not_mem_spectrum_of_omitted
    D hHerm A.field A.boundedField A.field_symmetric hField k ha hC ha1 hb hell E
    (hl.trans hE.1) (hGap E hE)

/-- One exact Fourier-square representation of the original real tensor
gives cross-endpoint certificates for every omitted closed nonnegative
energy interval and every real phase. -/
theorem exists_exact_crossEndpoint_certificates_for_realTensor
    {σ : Type*} (A : TrigTensor) {b : ℝ} (hb : 0 < b) (hell : RealElliptic A.field b)
    (s : Filter σ) (F : σ → Finset Index) (hExhaust : ∀ r, ∀ᶠ n in s, r ∈ F n) :
    ∃ (a : ℝ) (S : Finset Index) (D : WeightedMatrixSquares (Option S)),
      0 < a ∧ a ≤ 1 ∧ (D.constant-a • (1 : MaterialMatrix)).PosDef ∧
      (∀ x, D.field x = Matrix.of (fun i j => (A.field x i j : ℂ))) ∧
      ∀ (k : Phase) (l u : ℝ), 0 ≤ l → l ≤ u →
        (∀ E ∈ Icc l u, ¬ Present A.field k E) →
        ∀ᶠ n in s, (∀ r ∉ F n, u < constantMatrixDiagonal D.constant k r) ∧
          MatchingEndpointInertia D k l u (F n) (F n) := by
  obtain ⟨a,S,D,ha,ha1,hReserve,hField,_⟩ :=
    exists_exact_inertia_certificates_for_realTensor A hb hell s F hExhaust
  have hC := constantMatrixLower_of_posDef_sub D.constant a hReserve
  have hHerm : D.constant.IsHermitian := by
    have hIdentity : (a • (1 : MaterialMatrix)).IsHermitian :=
      Matrix.isHermitian_one.smul (IsSelfAdjoint.all a)
    simpa only [sub_add_cancel] using hReserve.isHermitian.add hIdentity
  exact ⟨a,S,D,ha,ha1,hReserve,hField,
    fun k l u hl hlu hGap => eventually_matchingEndpointInertia_at_real_fibre_window
      D hHerm A hb hell hField ha ha1 hC s F hExhaust k l u hl hlu hGap⟩

end PeriodicAcoustic.Class53

