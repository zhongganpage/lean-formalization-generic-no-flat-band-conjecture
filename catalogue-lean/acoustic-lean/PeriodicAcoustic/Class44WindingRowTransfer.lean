import PeriodicAcoustic.Class44DoubleOptical
import PeriodicAcoustic.Class44OpticalWindingMoment
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.MeasureTheory.Integral.Prod

/-! Axial averaging preserves fixed first-transverse winding-mode
decay and the uniform bounds of the slow vertical derivatives. -/

noncomputable section

open Filter MeasureTheory Set UnitAddTorus
open scoped ContDiff Topology

namespace PeriodicAcoustic.Class44

open Class41

attribute [local instance] circleHaarMeasureSpace

private abbrev WindingProfile := UnitAddTorus (Fin 4) → ℝ
local notation "μc" => (AddCircle.haarAddCircle : Measure UnitAddCircle)

private def woundProfile (f : WindingProfile) (N : ℕ) (x : Cell) : ℝ :=
  f (fastCirclePoint x (N • x 1))

private theorem woundProfile_realDeriv (f : WindingProfile) (N : ℕ) (j : Fin 3) (hj : j ≠ 1) :
    realCoordinateDeriv j (woundProfile f N) = woundProfile (slowFastDerivative j f) N := by
  funext x
  have h1 (s : ℝ) : (x + coordinateShift j s) 1 = x 1 := by
    simp [coordinateShift, Pi.single_eq_of_ne (Ne.symm hj)]
  have hshift (u : UnitAddCircle) (s : ℝ) :
      fastCirclePoint (x + coordinateShift j s) u =
        fastCirclePoint x u + Pi.single j.succ (s : UnitAddCircle) := by
    funext i
    refine Fin.cases ?_ (fun k => ?_) i
    · simp [fastCirclePoint]
    · change (x + coordinateShift j s) k =
        x k + (Pi.single j.succ (s : UnitAddCircle) : UnitAddTorus (Fin 4)) k.succ
      by_cases hk : k = j
      · subst k
        simp [coordinateShift]
      · have hks : k.succ ≠ j.succ := fun hh => hk (Fin.succ_inj.mp hh)
        simp [coordinateShift, Pi.single_eq_of_ne hk, Pi.single_eq_of_ne hks]
  simp only [realCoordinateDeriv, woundProfile, slowFastDerivative, h1, hshift]

private def opticalWoundValue {J : ℝ → ℝ} (C : AxialOpticalChart J)
    (f : WindingProfile) (N : ℕ) (x : Cell) : ℂ :=
  firstOpticalTransport C (woundProfile f N) x

private theorem opticalWoundValue_smooth {J : ℝ → ℝ} (C : AxialOpticalChart J)
    {f : WindingProfile} (hf : ContDiff ℝ ∞ (f ∘ fastTorusProjection)) (N : ℕ) :
    SmoothPeriodicScalar (opticalWoundValue C f N) :=
  firstOpticalTransport_smooth C (fastWinding_smooth hf N)

private theorem opticalWoundValue_coordDeriv {J : ℝ → ℝ} (C : AxialOpticalChart J)
    {f : WindingProfile} (hf : ContDiff ℝ ∞ (f ∘ fastTorusProjection))
    (N : ℕ) (j : Fin 3) (hj : j ≠ 1) :
    coordinateDeriv j (opticalWoundValue C f N) =
      opticalWoundValue C (slowFastDerivative j f) N := by
  have hT := realCoordinateDeriv_iterate_firstOpticalTransport C (woundProfile f N) j hj 1
  rw [Function.iterate_one] at hT
  change coordinateDeriv j (fun x => (firstOpticalTransport C (woundProfile f N) x : ℂ)) = _
  rw [coordinateDeriv_ofReal _ (opticalWoundValue_smooth C hf N), hT,
    woundProfile_realDeriv f N j hj]
  rfl

private theorem exists_opticalWoundValue_bound {J : ℝ → ℝ} (C : AxialOpticalChart J)
    {f : WindingProfile} (hf : ContDiff ℝ ∞ (f ∘ fastTorusProjection)) :
    ∃ B > 0, ∀ N x, ‖opticalWoundValue C f N x‖ ≤ B := by
  have hfc := fastTorusProjection_quotient.continuous_iff.mpr hf.continuous
  obtain ⟨B,hB,hbound⟩ := (isCompact_univ.image hfc).isBounded.exists_pos_norm_le
  refine ⟨B,hB,fun N x => ?_⟩
  let X := firstOpticalInversePoint C (x 1)
  change ‖(f (fastCirclePoint ![x 0,X,x 2] (N • X)) : ℂ)‖ ≤ B
  rw [Complex.norm_real]
  exact hbound _ (mem_image_of_mem _ (mem_univ _))

/-- The axial trace of a wound profile after the fixed first-transverse
optical change. The input coordinates are the first and last
transverse circles in physical order. -/
def axialWeightedOpticalWindingRow {J : ℝ → ℝ} (C : AxialOpticalChart J)
    (w : C(UnitAddCircle, ℂ)) (f : WindingProfile) (N : ℕ)
    (y : UnitAddCircle × UnitAddCircle) : ℂ :=
  ∫ s : UnitAddCircle, w s * opticalWoundValue C f N ![s,y.1,y.2] ∂μc

private theorem continuous_windingRowSection :
    Continuous (fun q : (UnitAddCircle × UnitAddCircle) × UnitAddCircle =>
      (![q.2,q.1.1,q.1.2] : Cell)) := by
  apply continuous_pi
  intro i
  fin_cases i
  · exact continuous_snd
  · exact continuous_fst.comp continuous_fst
  · exact continuous_snd.comp continuous_fst

theorem axialWeightedOpticalWindingRow_continuous {J : ℝ → ℝ} (C : AxialOpticalChart J)
    (w : C(UnitAddCircle, ℂ)) {f : WindingProfile}
    (hf : ContDiff ℝ ∞ (f ∘ fastTorusProjection)) (N : ℕ) :
    Continuous (axialWeightedOpticalWindingRow C w f N) := by
  let F (y : UnitAddCircle × UnitAddCircle) (s : UnitAddCircle) :=
    w s * opticalWoundValue C f N ![s,y.1,y.2]
  have hF : Continuous F.uncurry := (w.continuous.comp continuous_snd).mul
    ((opticalWoundValue_smooth C hf N).continuous.comp continuous_windingRowSection)
  change Continuous (fun y => ∫ s, F y s ∂μc)
  simpa only [Measure.restrict_univ] using
    continuous_parametric_integral_of_continuous hF isCompact_univ

/-- A real vertical derivative of the axial trace is the trace of the
corresponding slow fast-torus derivative. -/
theorem axialWeightedOpticalWindingRow_hasDerivAt {J : ℝ → ℝ} (C : AxialOpticalChart J)
    (w : C(UnitAddCircle, ℂ)) {f : WindingProfile}
    (hf : ContDiff ℝ ∞ (f ∘ fastTorusProjection)) (N : ℕ) (X : UnitAddCircle) (t : ℝ) :
    HasDerivAt (fun s : ℝ => axialWeightedOpticalWindingRow C w f N (X,(s : UnitAddCircle)))
      (axialWeightedOpticalWindingRow C w (slowFastDerivative 2 f) N (X,(t : UnitAddCircle))) t := by
  let g := opticalWoundValue C f N
  let d := opticalWoundValue C (slowFastDerivative 2 f) N
  let F (s : ℝ) (u : UnitAddCircle) := w u * g ![u,X,(s : UnitAddCircle)]
  let D (s : ℝ) (u : UnitAddCircle) := w u * d ![u,X,(s : UnitAddCircle)]
  have hg : SmoothPeriodicScalar g := opticalWoundValue_smooth C hf N
  have hd : SmoothPeriodicScalar d := opticalWoundValue_smooth C (slowFastDerivative_smooth 2 hf) N
  have hc (s : ℝ) : Continuous (fun u : UnitAddCircle => (![u,X,(s : UnitAddCircle)] : Cell)) := by
    apply continuous_pi
    intro i
    fin_cases i
    · exact continuous_id
    · exact continuous_const
    · exact continuous_const
  have hF (s : ℝ) : Continuous (F s) := w.continuous.mul (hg.continuous.comp (hc s))
  have hD (s : ℝ) : Continuous (D s) := w.continuous.mul (hd.continuous.comp (hc s))
  have hder (u : UnitAddCircle) (s : ℝ) : HasDerivAt (fun t => F t u) (D s u) s := by
    let x : Cell := ![u,X,0]
    have hshift (r : ℝ) : x + coordinateShift 2 r = ![u,X,(r : UnitAddCircle)] := by
      funext i
      fin_cases i <;> simp [x, coordinateShift]
    have hg' := hg.hasDerivAt_translate x 2 s
    change HasDerivAt (fun t => g (x + coordinateShift 2 t))
      (coordinateDeriv 2 (opticalWoundValue C f N) (x + coordinateShift 2 s)) s at hg'
    rw [opticalWoundValue_coordDeriv C hf N 2 (by decide)] at hg'
    simpa only [F,D,d,hshift] using hg'.const_mul (w u)
  obtain ⟨B,hB,hBound⟩ := exists_opticalWoundValue_bound C (slowFastDerivative_smooth 2 hf)
  have hDom (u : UnitAddCircle) (s : ℝ) : ‖D s u‖ ≤ ‖w‖*B := by
    simp only [D,norm_mul]
    exact mul_le_mul (w.norm_coe_le_norm u) (hBound N _) (norm_nonneg _) (norm_nonneg _)
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ := μc) (F := F) (F' := D) (x₀ := t) (s := univ) univ_mem
    (Eventually.of_forall fun s => (hF s).aestronglyMeasurable)
    ((hF t).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
    (hD t).aestronglyMeasurable (Eventually.of_forall fun u s _ => hDom u s)
    (integrable_const _) (Eventually.of_forall fun u s _ => hder u s)).2

theorem exists_axialWeightedOpticalWindingRow_bound {J : ℝ → ℝ} (C : AxialOpticalChart J)
    (w : C(UnitAddCircle, ℂ)) {f : WindingProfile}
    (hf : ContDiff ℝ ∞ (f ∘ fastTorusProjection)) :
    ∃ B ≥ 0, ∀ N y, ‖axialWeightedOpticalWindingRow C w f N y‖ ≤ B := by
  obtain ⟨B,hB,hbound⟩ := exists_opticalWoundValue_bound C hf
  refine ⟨‖w‖*B, mul_nonneg (norm_nonneg _) hB.le, fun N y => ?_⟩
  unfold axialWeightedOpticalWindingRow
  have hb (s : UnitAddCircle) : ‖w s * opticalWoundValue C f N ![s,y.1,y.2]‖ ≤ ‖w‖*B := by
    rw [norm_mul]
    exact mul_le_mul (w.norm_coe_le_norm _) (hbound _ _) (norm_nonneg _) (norm_nonneg _)
  simpa only [probReal_univ, mul_one] using norm_integral_le_of_norm_le_const (μ := μc)
    (Eventually.of_forall hb)

/-- Fubini expresses a fixed transverse mode of the axial trace as a
fixed weighted average of the original transverse optical moments. -/
theorem fourierCoeff_axialWeightedOpticalWindingRow {J : ℝ → ℝ} (C : AxialOpticalChart J)
    (w : C(UnitAddCircle, ℂ)) {f : WindingProfile}
    (hf : ContDiff ℝ ∞ (f ∘ fastTorusProjection)) (N : ℕ) (z : UnitAddCircle) (h : ℤ) :
    fourierCoeff (fun X => axialWeightedOpticalWindingRow C w f N (X,z)) h =
      ∫ s : UnitAddCircle, w s * firstOpticalWindingMoment C f h N ![s,0,z] ∂μc := by
  let G (X s : UnitAddCircle) := fourier (-h) X * (w s * opticalWoundValue C f N ![s,X,z])
  have hchart : Continuous (fun p : UnitAddCircle × UnitAddCircle => (![p.2,p.1,z] : Cell)) := by
    apply continuous_pi
    intro i
    fin_cases i
    · exact continuous_snd
    · exact continuous_fst
    · exact continuous_const
  have hG : Continuous G.uncurry := ((fourier (-h)).continuous.comp continuous_fst).mul
    ((w.continuous.comp continuous_snd).mul ((opticalWoundValue_smooth C hf N).continuous.comp hchart))
  have hGi : Integrable G.uncurry ((μc).prod μc) :=
    hG.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  unfold fourierCoeff axialWeightedOpticalWindingRow
  simp only [smul_eq_mul, ← integral_const_mul]
  change (∫ X : UnitAddCircle, ∫ s : UnitAddCircle, G X s ∂μc ∂μc) = _
  rw [integral_integral_swap hGi]
  apply integral_congr_ae
  apply Eventually.of_forall
  intro s
  have he (X : UnitAddCircle) :
      G X s = w s * (fourier (-h) X * opticalWoundValue C f N ![s,X,z]) := by
    simp only [G]
    ring
  simp_rw [he, integral_const_mul]
  rfl

theorem tendstoUniformly_fourierCoeff_axialWeightedOpticalWindingRow
    {J : ℝ → ℝ} (C : AxialOpticalChart J) (hJ : Function.Periodic J 1) (hJc : Continuous J)
    (hpos : ∀ t, 0 < J t) (w : C(UnitAddCircle, ℂ)) {f : WindingProfile}
    (hf : ContDiff ℝ ∞ (f ∘ fastTorusProjection))
    (hMean : ∀ x : Cell, (∫ u : UnitAddCircle, f (fastCirclePoint x u)) = 0) (h : ℤ) :
    TendstoUniformly (fun N z => fourierCoeff (fun X =>
      axialWeightedOpticalWindingRow C w f N (X,z)) h) 0 atTop := by
  have ht := tendstoUniformly_firstOpticalWindingMoment_derivatives C hJ hJc hpos hf hMean h 0 0
  simp only [Function.iterate_zero, id_eq] at ht
  rw [Metric.tendstoUniformly_iff] at ht ⊢
  intro ε hε
  let A := 1+‖w‖
  have hA : 0 < A := by dsimp only [A]; positivity
  let δ := ε/(2*A)
  have hδ : 0 < δ := div_pos hε (by positivity)
  filter_upwards [ht δ hδ] with N hN
  intro z
  rw [Pi.zero_apply, dist_zero_left, fourierCoeff_axialWeightedOpticalWindingRow C w hf]
  have hb (s : UnitAddCircle) :
      ‖w s*firstOpticalWindingMoment C f h N ![s,0,z]‖ ≤ A*δ := by
    rw [norm_mul]
    have ha : ‖w s‖ ≤ A := (w.norm_coe_le_norm _).trans (by dsimp only [A]; linarith)
    have hm : ‖firstOpticalWindingMoment C f h N ![s,0,z]‖ ≤ δ := by
      simpa only [Pi.zero_apply, dist_zero_left] using (hN ![s,0,z]).le
    exact mul_le_mul ha hm (norm_nonneg _) hA.le
  have hI : ‖∫ s : UnitAddCircle, w s*firstOpticalWindingMoment C f h N ![s,0,z] ∂μc‖ ≤ A*δ := by
    simpa only [probReal_univ, mul_one] using norm_integral_le_of_norm_le_const (μ := μc)
      (Eventually.of_forall hb)
  have he : A*δ = ε/2 := by dsimp only [δ]; field_simp
  exact hI.trans_lt (he.trans_lt (half_lt_self hε))

end PeriodicAcoustic.Class44

