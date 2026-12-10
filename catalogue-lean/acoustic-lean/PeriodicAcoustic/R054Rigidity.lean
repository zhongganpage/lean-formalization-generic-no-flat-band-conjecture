import PeriodicAcoustic.Class71WeightedGraphIBP
import PeriodicAcoustic.Class42WoundRateIntegral

/-! Rigidity of the stationary product-rule correction from Class 170. -/

noncomputable section

open Filter MeasureTheory Set UnitAddTorus
open scoped ContDiff Topology Interval

namespace PeriodicAcoustic.R054

attribute [local instance] circleHaarMeasureSpace
local instance : IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (IsProbabilityMeasure AddCircle.haarAddCircle)
local instance : (volume : Measure UnitAddCircle).IsAddHaarMeasure :=
  inferInstanceAs AddCircle.haarAddCircle.IsAddHaarMeasure

abbrev Smooth (f : Cell → ℝ) := ContDiff ℝ ∞ (f ∘ torusProjection)
abbrev Profile := Cell → ℝ

private theorem Smooth.continuous {f : Profile} (h : Smooth f) : Continuous f :=
  torusProjection_quotient.continuous_iff.mpr (ContDiff.continuous h)

private theorem Smooth.product {f g : Profile} (hf : Smooth f) (hg : Smooth g) : Smooth (f * g) :=
  hf.mul hg

private theorem Continuous.cellIntegrable {f : Profile} (hf : Continuous f) : Integrable f :=
  hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

private theorem Smooth.deriv {f : Profile} (h : Smooth f) (i : Fin 3) :
    Smooth (realCoordinateDeriv i f) :=
  Class71.realProfileDerivative_smooth ⟨f, h.continuous⟩ h i

private theorem Smooth.path {f : Profile} (hf : Smooth f) (x : Cell) (i : Fin 3) (s : ℝ) :
    HasDerivAt (fun t => f (x + coordinateShift i t))
      (realCoordinateDeriv i f (x + coordinateShift i s)) s := by
  have hc : SmoothPeriodicScalar (fun x => (f x : ℂ)) := Complex.ofRealCLM.contDiff.comp hf
  have hh := hc.hasDerivAt_translate x i s
  rw [coordinateDeriv_ofReal _ hc] at hh
  simpa only [Function.comp_def, Complex.reCLM_apply, Complex.ofReal_re] using
    Complex.reCLM.hasFDerivAt.comp_hasDerivAt s hh

private theorem partial_add (i : Fin 3) {f g : Profile} (hf : Smooth f) (hg : Smooth g) :
    realCoordinateDeriv i (f + g) = realCoordinateDeriv i f + realCoordinateDeriv i g := by
  funext x
  change deriv ((fun t => f (x + coordinateShift i t)) + fun t => g (x + coordinateShift i t)) 0 =
    realCoordinateDeriv i f x + realCoordinateDeriv i g x
  simpa only [coordinateShift_zero, add_zero] using ((hf.path x i 0).add (hg.path x i 0)).deriv

private theorem partial_mul (i : Fin 3) {f g : Profile} (hf : Smooth f) (hg : Smooth g) :
    realCoordinateDeriv i (f * g) = realCoordinateDeriv i f * g + f * realCoordinateDeriv i g := by
  funext x
  change deriv ((fun t => f (x + coordinateShift i t)) * fun t => g (x + coordinateShift i t)) 0 =
    realCoordinateDeriv i f x * g x + f x * realCoordinateDeriv i g x
  simpa only [coordinateShift_zero, add_zero] using ((hf.path x i 0).mul (hg.path x i 0)).deriv

/-- `∂_{y_i} + c_i ∂_t` in the rectified, marked physical coordinates. -/
def linkedDeriv (c : Fin 2 → ℝ) (i : Fin 2) (f : Profile) : Profile :=
  realCoordinateDeriv i.succ f + c i • realCoordinateDeriv 0 f

private theorem Smooth.linked {f : Profile} (hf : Smooth f) (c : Fin 2 → ℝ) (i : Fin 2) :
    Smooth (linkedDeriv c i f) :=
  (hf.deriv i.succ).add (contDiff_const.mul (hf.deriv 0))

private theorem linked_add (c : Fin 2 → ℝ) (i : Fin 2) {f g : Profile}
    (hf : Smooth f) (hg : Smooth g) :
    linkedDeriv c i (f + g) = linkedDeriv c i f + linkedDeriv c i g := by
  simp only [linkedDeriv, partial_add _ hf hg, smul_add]
  abel

private theorem linked_mul (c : Fin 2 → ℝ) (i : Fin 2) {f g : Profile}
    (hf : Smooth f) (hg : Smooth g) :
    linkedDeriv c i (f * g) = linkedDeriv c i f * g + f * linkedDeriv c i g := by
  funext x
  simp only [linkedDeriv, partial_mul _ hf hg, Pi.add_apply, Pi.mul_apply, Pi.smul_apply, smul_eq_mul]
  ring

/-- Stationary axial mean, with the actual probability Haar measure. -/
def axialMean (f : Profile) (x : Cell) : ℝ :=
  ∫ t : UnitAddCircle, f (x + Pi.single (0 : Fin 3) t)

private theorem continuous_axialInclusion :
    Continuous (fun u : UnitAddCircle => (Pi.single (0 : Fin 3) u : Cell)) := by
  apply continuous_pi
  intro j
  by_cases hj : j = 0
  · subst j
    have hc : Continuous (fun u : UnitAddCircle => u) := continuous_id
    simpa only [Pi.single_eq_same] using hc
  · simpa [Pi.single_eq_of_ne hj] using
      (continuous_const : Continuous (fun _ : UnitAddCircle => (0 : UnitAddCircle)))

theorem axialMean_stationary (f : Profile) (x : Cell) (s : ℝ) :
    axialMean f (x + coordinateShift 0 s) = axialMean f x := by
  unfold axialMean
  have he (t : UnitAddCircle) : (x + coordinateShift 0 s) + Pi.single (0 : Fin 3) t =
      x + Pi.single (0 : Fin 3) (t + (s : UnitAddCircle)) := by
    ext i
    by_cases hi : i = 0
    · subst i
      simp [coordinateShift, add_comm, add_left_comm]
    · simp [coordinateShift, Pi.single_eq_of_ne hi]
  simp_rw [he]
  exact integral_add_right_eq_self (μ := (volume : Measure UnitAddCircle))
    (fun t : UnitAddCircle => f (x + Pi.single (0 : Fin 3) t)) (s : UnitAddCircle)

private theorem axialMean_interval (f : Profile) (x : Cell) :
    axialMean f x = ∫ t in (0 : ℝ)..1, f (x + coordinateShift 0 t) := by
  unfold axialMean
  change (∫ u, f (x + Pi.single (0 : Fin 3) u) ∂AddCircle.haarAddCircle) = _
  have h := AddCircle.intervalIntegral_preimage (1 : ℝ) 0 (fun u => f (x + Pi.single (0 : Fin 3) u))
  simpa only [zero_add, AddCircle.volume_eq_smul_haarAddCircle, ENNReal.ofReal_one, one_smul,
    coordinateShift] using h.symm

private theorem Smooth.mean {f : Profile} (hf : Smooth f) : Smooth (axialMean f) := by
  let g (p : Phase × ℝ) := f (torusProjection (p.1 + p.2 • coordinateUnit 0))
  have hg : ContDiff ℝ ∞ g := hf.comp (contDiff_fst.add (contDiff_snd.smul contDiff_const))
  have he : axialMean f ∘ torusProjection = fun y => ∫ t in (0 : ℝ)..1, g (y,t) := by
    funext y
    rw [Function.comp_apply, axialMean_interval]
    simp only [g, torusProjection_translate]
  unfold Smooth
  rw [he]
  exact contDiff_infty.mpr fun n =>
    Class42.contDiff_parameterIntervalIntegral n g (contDiff_infty.mp hg n) 0 1

private theorem axialMean_coordinateDeriv {f : Profile} (hf : Smooth f) (i : Fin 3) :
    realCoordinateDeriv i (axialMean f) = axialMean (realCoordinateDeriv i f) := by
  funext x
  let v (u : UnitAddCircle) : Cell := Pi.single (0 : Fin 3) u
  let F (s : ℝ) (u : UnitAddCircle) := f (x + v u + coordinateShift i s)
  let D (s : ℝ) (u : UnitAddCircle) := realCoordinateDeriv i f (x + v u + coordinateShift i s)
  have hV (s : ℝ) : Continuous (fun u => x + v u + coordinateShift i s) :=
    (continuous_const.add continuous_axialInclusion).add continuous_const
  have hF (s : ℝ) : Continuous (F s) := hf.continuous.comp (hV s)
  have hD (s : ℝ) : Continuous (D s) := (hf.deriv i).continuous.comp (hV s)
  obtain ⟨B, _, hB⟩ := (isCompact_univ.image (hf.deriv i).continuous).isBounded.exists_pos_norm_le
  have hd := (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ := (volume : Measure UnitAddCircle)) (F := F) (F' := D)
    (x₀ := (0 : ℝ)) (s := univ) univ_mem (Eventually.of_forall fun s => (hF s).aestronglyMeasurable)
    ((hF 0).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
    ((hD 0).aestronglyMeasurable)
    (Eventually.of_forall fun u s _ => hB _ (mem_image_of_mem _ (mem_univ _)))
    (integrable_const B) (Eventually.of_forall fun u s _ => hf.path (x + v u) i s)).2
  have he : (fun s => ∫ u : UnitAddCircle, F s u) =
      fun s => axialMean f (x + coordinateShift i s) := by
    funext s
    simp only [axialMean, F, v, add_right_comm]
  rw [he] at hd
  simpa only [realCoordinateDeriv, D, coordinateShift_zero, add_zero, axialMean, v] using hd.deriv

private theorem integral_partial_zero {f : Profile} (hf : Smooth f) (i : Fin 3) :
    (∫ x, realCoordinateDeriv i f x) = 0 := by
  have hc : SmoothPeriodicScalar (fun x => (f x : ℂ)) := Complex.ofRealCLM.contDiff.comp hf
  have h := hc.fourier_coordinateDeriv i 0
  rw [coordinateDeriv_ofReal _ hc] at h
  simp only [Pi.zero_apply, Int.cast_zero, mul_zero, Complex.ofReal_zero, zero_mul] at h
  have he : mFourierCoeff (fun x => (realCoordinateDeriv i f x : ℂ)) 0 =
      ((∫ x, realCoordinateDeriv i f x) : ℂ) := by
    simp [mFourierCoeff, mFourier_zero]
  rw [he] at h
  exact_mod_cast h

abbrev Tensor := Fin 2 → Fin 2 → Profile

def linkedFlux (c : Fin 2 → ℝ) (G : Tensor) (f : Profile) (i : Fin 2) : Profile :=
  ∑ j, G i j * linkedDeriv c j f

def linkedDivergence (c : Fin 2 → ℝ) (F : Fin 2 → Profile) : Profile :=
  ∑ i, linkedDeriv c i (F i)

def linkedSecond (c : Fin 2 → ℝ) (G : Tensor) (f : Profile) : Profile :=
  linkedDivergence c (linkedFlux c G f)

private theorem flux_smooth (c : Fin 2 → ℝ) {G : Tensor} (hG : ∀ i j, Smooth (G i j))
    {f : Profile} (hf : Smooth f) (i : Fin 2) : Smooth (linkedFlux c G f i) := by
  change ContDiff ℝ ∞ (fun y : Phase => (∑ j, G i j * linkedDeriv c j f) (torusProjection y))
  simp only [Finset.sum_apply, Pi.mul_apply]
  exact ContDiff.sum (fun j _ => (hG i j).mul (hf.linked c j))

private theorem axialMean_add {f g : Profile} (hf : Continuous f) (hg : Continuous g) :
    axialMean (f + g) = axialMean f + axialMean g := by
  funext x
  have hv : Continuous (fun u : UnitAddCircle => x + Pi.single (0 : Fin 3) u) :=
    continuous_const.add continuous_axialInclusion
  simp only [axialMean, Pi.add_apply]
  exact integral_add ((hf.comp hv).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
    ((hg.comp hv).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))

private theorem axialMean_scale (a : ℝ) (f : Profile) : axialMean (a • f) = a • axialMean f := by
  funext x
  simp only [axialMean, Pi.smul_apply, smul_eq_mul, integral_const_mul]

private theorem axialMean_stationary_mul (g f : Profile)
    (hg : ∀ x s, g (x + coordinateShift 0 s) = g x) :
    axialMean (g * f) = g * axialMean f := by
  funext x
  have he (u : UnitAddCircle) : g (x + Pi.single (0 : Fin 3) u) = g x := by
    obtain ⟨s, rfl⟩ := QuotientAddGroup.mk_surjective u
    exact hg x s
  simp only [axialMean, Pi.mul_apply, he, integral_const_mul]

private theorem axialMean_linked {f : Profile} (hf : Smooth f) (c : Fin 2 → ℝ) (i : Fin 2) :
    axialMean (linkedDeriv c i f) = linkedDeriv c i (axialMean f) := by
  have hx : Continuous (c i • realCoordinateDeriv 0 f) :=
    continuous_const.smul (hf.deriv 0).continuous
  unfold linkedDeriv
  rw [axialMean_add (hf.deriv i.succ).continuous hx, axialMean_scale,
    axialMean_coordinateDeriv hf, axialMean_coordinateDeriv hf]

private theorem axialMean_second (c : Fin 2 → ℝ) {G : Tensor} (hG : ∀ i j, Smooth (G i j))
    (hGs : ∀ i j x s, G i j (x + coordinateShift 0 s) = G i j x)
    {f : Profile} (hf : Smooth f) :
    axialMean (linkedSecond c G f) = linkedSecond c G (axialMean f) := by
  have hm (i : Fin 2) : axialMean (linkedFlux c G f i) = linkedFlux c G (axialMean f) i := by
    rw [linkedFlux, linkedFlux, Fin.sum_univ_two, Fin.sum_univ_two]
    rw [axialMean_add ((hG i 0).continuous.mul (hf.linked c 0).continuous)
      ((hG i 1).continuous.mul (hf.linked c 1).continuous)]
    rw [axialMean_stationary_mul _ _ (hGs i 0), axialMean_stationary_mul _ _ (hGs i 1),
      axialMean_linked hf, axialMean_linked hf]
  unfold linkedSecond linkedDivergence
  simp only [Fin.sum_univ_two]
  rw [axialMean_add ((flux_smooth c hG hf 0).linked c 0).continuous
    ((flux_smooth c hG hf 1).linked c 1).continuous,
    axialMean_linked (flux_smooth c hG hf 0), axialMean_linked (flux_smooth c hG hf 1), hm, hm]

private theorem linked_flux_mul (c : Fin 2 → ℝ) (G : Tensor) {g v : Profile}
    (hg : Smooth g) (hv : Smooth v) (i : Fin 2) :
    linkedFlux c G (g * v) i = g * linkedFlux c G v i + v * linkedFlux c G g i := by
  funext x
  simp only [linkedFlux, Fin.sum_univ_two, linked_mul _ _ hg hv, Pi.mul_apply, Pi.add_apply]
  ring

private theorem ground_transform (c : Fin 2 → ℝ) {G : Tensor}
    (hG : ∀ i j, Smooth (G i j)) (hSym : ∀ i j, G i j = G j i)
    {g v : Profile} (hg : Smooth g) (hv : Smooth v) :
    linkedDivergence c (fun i => (g * g) * linkedFlux c G v i) =
      g * (linkedSecond c G (g * v) - v * linkedSecond c G g) := by
  have hTerm (i : Fin 2) : linkedDeriv c i (linkedFlux c G (g * v) i) =
      (linkedDeriv c i g * linkedFlux c G v i + g * linkedDeriv c i (linkedFlux c G v i)) +
      (linkedDeriv c i v * linkedFlux c G g i + v * linkedDeriv c i (linkedFlux c G g i)) := by
    rw [linked_flux_mul c G hg hv, linked_add c i (hg.product (flux_smooth c hG hv i))
      (hv.product (flux_smooth c hG hg i)), linked_mul c i hg (flux_smooth c hG hv i),
      linked_mul c i hv (flux_smooth c hG hg i)]
  have hScale (i : Fin 2) := linked_mul c i (hg.product hg) (flux_smooth c hG hv i)
  have hScale' (i : Fin 2) := linked_mul c i hg hg
  funext x
  simp only [linkedSecond, linkedDivergence, Fin.sum_univ_two, Pi.mul_apply, Pi.add_apply, Pi.sub_apply]
  rw [congrFun (hScale 0) x, congrFun (hScale 1) x, congrFun (hTerm 0) x, congrFun (hTerm 1) x,
    hScale', hScale']
  simp only [linkedFlux, Fin.sum_univ_two, Pi.mul_apply, Pi.add_apply, hSym (0 : Fin 2) 1]
  ring

private theorem integral_linked_zero (c : Fin 2 → ℝ) (i : Fin 2) {f : Profile} (hf : Smooth f) :
    (∫ x, linkedDeriv c i f x) = 0 := by
  simp only [linkedDeriv, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  rw [integral_add (Continuous.cellIntegrable (hf.deriv i.succ).continuous)
    ((Continuous.cellIntegrable (hf.deriv 0).continuous).const_mul _),
    integral_const_mul, integral_partial_zero hf, integral_partial_zero hf, mul_zero, add_zero]

private theorem linked_deriv_eq_zero_of_divergence_zero (c : Fin 2 → ℝ) {G : Tensor}
    (hG : ∀ i j, Smooth (G i j))
    (hPos : ∀ x (z : Fin 2 → ℝ), z ≠ 0 → 0 < ∑ i, ∑ j, G i j x * (z i * z j))
    {g v : Profile} (hg : Smooth g) (hv : Smooth v) (hgpos : ∀ x, 0 < g x)
    (hDiv : linkedDivergence c (fun i => (g * g) * linkedFlux c G v i) = 0) :
    ∀ i, linkedDeriv c i v = 0 := by
  let F (i : Fin 2) : Profile := (g * g) * linkedFlux c G v i
  have hF (i : Fin 2) : Smooth (F i) := (hg.product hg).product (flux_smooth c hG hv i)
  have hvF (i : Fin 2) := integral_linked_zero c i (hv.product (hF i))
  let energy (x : Cell) := ∑ i, linkedDeriv c i v x * F i x
  have hEnergyC : Continuous energy :=
    continuous_finsetSum _ (fun i _ => (hv.linked c i).continuous.mul (hF i).continuous)
  have hEnergy (x : Cell) : energy x =
      (g x)^2 * ∑ i, ∑ j, G i j x * (linkedDeriv c i v x * linkedDeriv c j v x) := by
    simp only [energy, F, linkedFlux, Fin.sum_univ_two, Pi.mul_apply, Pi.add_apply]
    ring
  have hEnergyNonneg (x : Cell) : 0 ≤ energy x := by
    rw [hEnergy]
    apply mul_nonneg (sq_nonneg _)
    by_cases hz : (fun i => linkedDeriv c i v x) = 0
    · have hz' (i : Fin 2) : linkedDeriv c i v x = 0 := congrFun hz i
      simp [hz']
    · exact (hPos x _ hz).le
  have hEnergyInt : (∫ x, energy x) = 0 := by
    have he (x : Cell) : energy x = ∑ i, linkedDeriv c i (v * F i) x := by
      have hz : ∑ i, linkedDeriv c i (F i) x = 0 := by
        simpa only [linkedDivergence, Finset.sum_apply, Pi.zero_apply] using congrFun hDiv x
      simp only [linked_mul _ _ hv (hF _), Pi.add_apply, Pi.mul_apply, Finset.sum_add_distrib,
        ← Finset.mul_sum, hz, mul_zero, add_zero, energy]
    simp_rw [he]
    rw [integral_finsetSum _ (fun i _ => Continuous.cellIntegrable ((hv.product (hF i)).linked c i).continuous)]
    simp [hvF]
  have hZero := (integral_eq_zero_iff_of_nonneg_ae (Eventually.of_forall hEnergyNonneg)
    (Continuous.cellIntegrable hEnergyC)).mp hEnergyInt
  have hEz : ∀ x, energy x = 0 := by
    have hEq := MeasureTheory.Measure.eq_of_ae_eq hZero hEnergyC continuous_const
    exact fun x => congrFun hEq x
  intro i
  funext x
  by_contra hi
  have hvx : (fun j => linkedDeriv c j v x) ≠ 0 := fun hn => hi (congrFun hn i)
  have hp := mul_pos (sq_pos_of_pos (hgpos x)) (hPos x _ hvx)
  rw [← hEnergy, hEz] at hp
  exact (lt_irrefl 0) hp

theorem axialMean_positive {f : Profile} (hf : Smooth f) (hp : ∀ x, 0 < f x) (x : Cell) :
    0 < axialMean f x := by
  obtain ⟨x0, _, hmin⟩ := isCompact_univ.exists_isMinOn
    (univ_nonempty : (univ : Set Cell).Nonempty) hf.continuous.continuousOn
  have hcont : Continuous (fun u : UnitAddCircle => f (x + Pi.single (0 : Fin 3) u)) :=
    hf.continuous.comp (continuous_const.add continuous_axialInclusion)
  refine (hp x0).trans_le ?_
  unfold axialMean
  simpa only [integral_const, probReal_univ, one_smul] using
    integral_mono (integrable_const (μ := (volume : Measure UnitAddCircle)) (f x0))
      (hcont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
      (fun u => hmin (mem_univ (x + Pi.single (0 : Fin 3) u)))

/-- A stationary product-rule correction forces the positive normalized
profile to have zero linked horizontal gradient. The normalizing factor
is the actual axial mean, and it solves the same equation. -/
theorem stationaryCorrection_normalized_linkedDeriv_eq_zero (c : Fin 2 → ℝ) {G : Tensor}
    (hG : ∀ i j, Smooth (G i j)) (hSym : ∀ i j, G i j = G j i)
    (hGs : ∀ i j x s, G i j (x + coordinateShift 0 s) = G i j x)
    (hPos : ∀ x (z : Fin 2 → ℝ), z ≠ 0 → 0 < ∑ i, ∑ j, G i j x * (z i * z j))
    {q U : Profile} (hq : Smooth q) (hqpos : ∀ x, 0 < q x)
    (hUs : ∀ x s, U (x + coordinateShift 0 s) = U x)
    (hPDE : linkedSecond c G q = U * q) :
    linkedSecond c G (axialMean q) = U * axialMean q ∧
      (∀ i, linkedDeriv c i (q / axialMean q) = 0) := by
  have hq0 : linkedSecond c G (axialMean q) = U * axialMean q := by
    rw [← axialMean_second c hG hGs hq, hPDE, axialMean_stationary_mul _ _ hUs]
  refine ⟨hq0, ?_⟩
  let g := axialMean q
  let v := q / g
  have hg := hq.mean
  have hgp := axialMean_positive hq hqpos
  have hv : Smooth v := ContDiff.div hq hg (fun x => (hgp (torusProjection x)).ne')
  have hq' : g * v = q := by
    funext x
    change g x * (q x / g x) = q x
    rw [← mul_div_assoc, mul_comm, mul_div_cancel_right₀ _ (hgp x).ne']
  have hDiv := ground_transform c hG hSym hg hv
  rw [hq', hPDE, hq0] at hDiv
  have he : g * (U * q - v * (U * g)) = 0 := by
    funext x
    have hqx : g x * v x = q x := congrFun hq' x
    simp only [Pi.mul_apply, Pi.sub_apply, Pi.zero_apply]
    rw [← hqx]
    ring
  exact linked_deriv_eq_zero_of_divergence_zero c hG hPos hg hv hgp (hDiv.trans he)

private def linkedDirection (c : Fin 2 → ℝ) (i : Fin 2) : Phase :=
  coordinateUnit i.succ + c i • coordinateUnit 0

private theorem linked_lift_eq_fderiv {v : Profile} (hv : Smooth v) (c : Fin 2 → ℝ)
    (i : Fin 2) (y : Phase) :
    linkedDeriv c i v (torusProjection y) =
      fderiv ℝ (v ∘ torusProjection) y (linkedDirection c i) := by
  have hp (j : Fin 3) : realCoordinateDeriv j v (torusProjection y) =
      fderiv ℝ (v ∘ torusProjection) y (coordinateUnit j) := by
    have hy := hv.differentiable (by simp) y
    have hline : HasDerivAt (fun t : ℝ => y + t • coordinateUnit j) (coordinateUnit j) 0 := by
      simpa only [id_eq, one_smul] using ((hasDerivAt_id (0 : ℝ)).smul_const (coordinateUnit j)).const_add y
    have hy' : HasFDerivAt (v ∘ torusProjection) (fderiv ℝ (v ∘ torusProjection) y)
        (y + (0 : ℝ) • coordinateUnit j) := by
      simpa only [zero_smul, add_zero] using hy.hasFDerivAt
    have h := hy'.comp_hasDerivAt (0 : ℝ) hline
    change HasDerivAt (fun t => v (torusProjection (y + t • coordinateUnit j))) _ 0 at h
    simp only [torusProjection_translate] at h
    exact h.deriv
  simp only [linkedDeriv, linkedDirection, Pi.add_apply, Pi.smul_apply, smul_eq_mul, hp,
    map_add, map_smul, smul_eq_mul]

private theorem linked_lift_constant {v : Profile} (hv : Smooth v) (c : Fin 2 → ℝ)
    (h : ∀ i, linkedDeriv c i v = 0) (i : Fin 2) (y : Phase) (a : ℝ) :
    v (torusProjection (y + a • linkedDirection c i)) = v (torusProjection y) := by
  let f (t : ℝ) := v (torusProjection (y + t • linkedDirection c i))
  have hd (s : ℝ) : HasDerivAt f 0 s := by
    have hline : HasDerivAt (fun t : ℝ => y + t • linkedDirection c i) (linkedDirection c i) s := by
      simpa only [id_eq, one_smul] using ((hasDerivAt_id s).smul_const (linkedDirection c i)).const_add y
    have hf := (hv.differentiable (by simp) (y + s • linkedDirection c i)).hasFDerivAt.comp_hasDerivAt s hline
    rw [← linked_lift_eq_fderiv hv c i, h i, Pi.zero_apply] at hf
    exact hf
  simpa only [f, zero_smul, add_zero] using
    is_const_of_deriv_eq_zero (fun s => (hd s).differentiableAt) (fun s => (hd s).deriv) a 0

/-- The scalar factor in the stationary correction is the restriction of
the normalized profile to the original axial circle. -/
def axialFactor (v : Profile) (t : UnitAddCircle) : ℝ := v (Pi.single (0 : Fin 3) t)

def rectifiedAxialArgument (c : Fin 2 → ℝ) (y : Phase) : ℝ :=
  y 0 - ∑ i : Fin 2, c i * y i.succ

private theorem linked_factorizes {v : Profile} (hv : Smooth v) (c : Fin 2 → ℝ)
    (h : ∀ i, linkedDeriv c i v = 0) (y : Phase) :
    v (torusProjection y) = axialFactor v (rectifiedAxialArgument c y : UnitAddCircle) := by
  have hcoord : y + (-y 1) • linkedDirection c 0 + (-y 2) • linkedDirection c 1 =
      rectifiedAxialArgument c y • coordinateUnit 0 := by
    ext j
    fin_cases j
    · simp [linkedDirection, rectifiedAxialArgument, coordinateUnit, Fin.sum_univ_two]
      ring
    · simp [linkedDirection, rectifiedAxialArgument, coordinateUnit, Fin.sum_univ_two]
    · simp [linkedDirection, rectifiedAxialArgument, coordinateUnit, Fin.sum_univ_two]
  have ha : torusProjection (rectifiedAxialArgument c y • coordinateUnit 0) =
      Pi.single (0 : Fin 3) (rectifiedAxialArgument c y : UnitAddCircle) := by
    ext j
    fin_cases j <;> simp [torusProjection, coordinateUnit]
  unfold axialFactor
  rw [← ha, ← hcoord, linked_lift_constant hv c h 1, linked_lift_constant hv c h 0]

private theorem axialFactor_continuous {v : Profile} (hv : Smooth v) : Continuous (axialFactor v) :=
  hv.continuous.comp continuous_axialInclusion

private theorem axialFactor_shift {v : Profile} (hv : Smooth v) (c : Fin 2 → ℝ)
    (h : ∀ i, linkedDeriv c i v = 0) (i : Fin 2) (u : UnitAddCircle) :
    axialFactor v (u + ((-c i : ℝ) : UnitAddCircle)) = axialFactor v u := by
  obtain ⟨t, rfl⟩ := QuotientAddGroup.mk_surjective u
  let y := t • coordinateUnit 0 + coordinateUnit i.succ
  have hy : torusProjection y = Pi.single (0 : Fin 3) (t : UnitAddCircle) := by
    ext j
    fin_cases i <;> fin_cases j <;> simp [y, torusProjection, coordinateUnit, AddCircle.coe_period]
  have ha : rectifiedAxialArgument c y = t - c i := by
    fin_cases i <;> simp [rectifiedAxialArgument, y, coordinateUnit, Fin.sum_univ_two]
  rw [← AddCircle.coe_add, ← sub_eq_add_neg, ← ha, ← linked_factorizes hv c h y, hy]
  rfl

private theorem axialFactor_support {v : Profile} (hv : Smooth v) (c : Fin 2 → ℝ)
    (h : ∀ i, linkedDeriv c i v = 0) (n : ℤ)
    (hn : fourierCoeff (fun t => (axialFactor v t : ℂ)) n ≠ 0) :
    ∀ i, ∃ m : ℤ, (n : ℝ) * c i = m := by
  intro i
  let a : UnitAddCircle := ((-c i : ℝ) : UnitAddCircle)
  let F (t : UnitAddCircle) : ℂ := fourier (-n) t * (axialFactor v t : ℂ)
  have hF (t : UnitAddCircle) : F (t + a) = fourier (-n) a * F t := by
    unfold F
    rw [axialFactor_shift hv c h i t]
    have hAdd : fourier (-n) (t + a) = fourier (-n) a * fourier (-n) t := by
      simp only [fourier_apply, add_comm t a, zsmul_add, AddCircle.toCircle_add, Circle.coe_mul]
    rw [hAdd, mul_assoc]
  have he := integral_add_right_eq_self (μ := AddCircle.haarAddCircle) F a
  simp_rw [hF, integral_const_mul] at he
  have hIf : (∫ t : UnitAddCircle, F t ∂AddCircle.haarAddCircle) ≠ 0 := hn
  have hOne : fourier (-n) a = 1 := by
    apply mul_right_cancel₀ hIf
    simpa only [one_mul] using he
  have hExp : Complex.exp (((2 * Real.pi * (n : ℝ) * c i : ℝ) : ℂ) * Complex.I) = 1 := by
    rw [show a = ((-c i : ℝ) : UnitAddCircle) by rfl, fourier_coe_apply] at hOne
    convert hOne using 2
    push_cast
    ring
  obtain ⟨m, hm⟩ := Complex.exp_eq_one_iff.mp hExp
  refine ⟨m, ?_⟩
  have hIm := congrArg Complex.im hm
  simp [Complex.mul_im] at hIm
  nlinarith only [hIm, Real.pi_pos]

/-- Exact factorization of the positive profile `q` (the square root of
the physical coefficient in R054), with its actual axial mean and the
arithmetic support constraint on the scalar factor. -/
theorem stationaryCorrection_factorizes (c : Fin 2 → ℝ) {G : Tensor}
    (hG : ∀ i j, Smooth (G i j)) (hSym : ∀ i j, G i j = G j i)
    (hGs : ∀ i j x s, G i j (x + coordinateShift 0 s) = G i j x)
    (hPos : ∀ x (z : Fin 2 → ℝ), z ≠ 0 → 0 < ∑ i, ∑ j, G i j x * (z i * z j))
    {q U : Profile} (hq : Smooth q) (hqpos : ∀ x, 0 < q x)
    (hUs : ∀ x s, U (x + coordinateShift 0 s) = U x)
    (hPDE : linkedSecond c G q = U * q) :
    linkedSecond c G (axialMean q) = U * axialMean q ∧
      ∃ f : C(UnitAddCircle, ℝ), (∀ t, 0 < f t) ∧
        (∀ y : Phase, q (torusProjection y) = axialMean q (torusProjection y) *
          f (rectifiedAxialArgument c y : UnitAddCircle)) ∧
        (∀ n : ℤ, fourierCoeff (fun t => (f t : ℂ)) n ≠ 0 →
          ∀ i, ∃ m : ℤ, (n : ℝ) * c i = m) := by
  obtain ⟨hMean, hZero⟩ := stationaryCorrection_normalized_linkedDeriv_eq_zero
    c hG hSym hGs hPos hq hqpos hUs hPDE
  let v := q / axialMean q
  have hv : Smooth v := ContDiff.div hq hq.mean (fun x => (axialMean_positive hq hqpos _).ne')
  refine ⟨hMean, ⟨axialFactor v, axialFactor_continuous hv⟩, ?_, ?_, ?_⟩
  · intro t
    apply div_pos (hqpos _)
    exact axialMean_positive hq hqpos _
  · intro y
    change q (torusProjection y) = axialMean q (torusProjection y) *
      axialFactor v (rectifiedAxialArgument c y : UnitAddCircle)
    rw [← linked_factorizes hv c hZero y]
    change q (torusProjection y) = axialMean q (torusProjection y) *
      (q (torusProjection y) / axialMean q (torusProjection y))
    rw [← mul_div_assoc, mul_comm, mul_div_cancel_right₀ _ (axialMean_positive hq hqpos _).ne']
  · exact axialFactor_support hv c hZero

private theorem only_zero_fourier_constant (f : C(UnitAddCircle, ℝ))
    (h : ∀ n : ℤ, n ≠ 0 → fourierCoeff (fun t => (f t : ℂ)) n = 0) :
    ∀ x y, f x = f y := by
  let F : C(UnitAddCircle, ℂ) := ⟨fun t => (f t : ℂ), Complex.continuous_ofReal.comp f.continuous⟩
  have hs : Summable (fourierCoeff F) := by
    apply summable_of_ne_finset_zero (s := {(0 : ℤ)})
    intro n hn
    exact h n (by simpa using hn)
  have he (x : UnitAddCircle) : F x = fourierCoeff F 0 := by
    rw [← (has_pointwise_sum_fourier_series_of_summable hs x).tsum_eq,
      tsum_eq_single 0 (fun n hn => by
        change fourierCoeff (fun t => (f t : ℂ)) n • (fourier n) x = 0
        rw [h n hn]; simp)]
    simp
  intro x y
  exact Complex.ofReal_injective ((he x).trans (he y).symm)

theorem stationaryCorrection_axiallyStationary_of_noResonance (c : Fin 2 → ℝ) {G : Tensor}
    (hG : ∀ i j, Smooth (G i j)) (hSym : ∀ i j, G i j = G j i)
    (hGs : ∀ i j x s, G i j (x + coordinateShift 0 s) = G i j x)
    (hPos : ∀ x (z : Fin 2 → ℝ), z ≠ 0 → 0 < ∑ i, ∑ j, G i j x * (z i * z j))
    {q U : Profile} (hq : Smooth q) (hqpos : ∀ x, 0 < q x)
    (hUs : ∀ x s, U (x + coordinateShift 0 s) = U x)
    (hPDE : linkedSecond c G q = U * q)
    (hNo : ∀ n : ℤ, n ≠ 0 → ¬ (∀ i, ∃ m : ℤ, (n : ℝ) * c i = m)) :
    ∀ x s, q (x + coordinateShift 0 s) = q x := by
  obtain ⟨_, f, _, hFactor, hSupport⟩ := stationaryCorrection_factorizes c hG hSym hGs hPos hq hqpos hUs hPDE
  have hConst := only_zero_fourier_constant f (fun n hn => not_ne_iff.mp (hNo n hn ∘ hSupport n))
  intro x s
  obtain ⟨y, rfl⟩ := torusProjection_quotient.surjective x
  rw [← torusProjection_translate, hFactor, hFactor, torusProjection_translate, axialMean_stationary,
    hConst _ (rectifiedAxialArgument c y : UnitAddCircle)]

#print axioms stationaryCorrection_factorizes
#print axioms stationaryCorrection_axiallyStationary_of_noResonance

end PeriodicAcoustic.R054
