import PeriodicAcoustic.SmoothFourierDecay
import PeriodicAcoustic.ScalarConductivity
import PeriodicAcoustic.ScalarConductivityLimit
import PeriodicAcoustic.ScalarLiouvillePotential

/-! The all-energy scalar-conductivity theorem with a smooth positive factor. -/

noncomputable section

open Filter MeasureTheory Set UnitAddTorus
open scoped ComplexConjugate ContDiff Topology

namespace PeriodicAcoustic

attribute [local instance] circleHaarMeasureSpace

private def symmetricSupport (S : Finset Index) : Finset Index := S ∪ S.image Neg.neg

private theorem symmetricSupport_symmetric (S : Finset Index) (r : Index) :
    -r ∈ symmetricSupport S ↔ r ∈ symmetricSupport S := by
  have h (r : Index) : r ∈ S.image Neg.neg ↔ -r ∈ S := by
    rw [Finset.mem_image]
    constructor
    · rintro ⟨z, hz, hzr⟩
      simpa only [← hzr, neg_neg] using hz
    · intro hr
      exact ⟨-r, hr, neg_neg r⟩
  simp only [symmetricSupport, Finset.mem_union, h, neg_neg, or_comm]

private theorem symmetricSupport_tendsto : Tendsto symmetricSupport atTop atTop := by
  refine tendsto_atTop.mpr fun S => eventually_atTop.mpr ⟨S, fun T hST => ?_⟩
  exact hST.trans (Finset.subset_union_left)

def scalarMomentum (j : Fin 3) (f : Cell → ℂ) : Cell → ℂ :=
  fun x => -Complex.I * coordinateDeriv j f x

/-- The ordinary real derivative in a torus coordinate. -/
def realCoordinateDeriv (j : Fin 3) (f : Cell → ℝ) (x : Cell) : ℝ :=
  deriv (fun t : ℝ => f (x + coordinateShift j t)) 0

/-- The ordinary divergence of the constant-matrix flux B ∇f. -/
def scalarFluxDivergence (B : Fin 3 → Fin 3 → ℝ) (f : Cell → ℝ) (x : Cell) : ℝ :=
  ∑ i, ∑ j, B i j * realCoordinateDeriv i (realCoordinateDeriv j f) x

theorem smooth_scalarMomentum {f : Cell → ℂ} (hf : SmoothPeriodicScalar f) (j : Fin 3) :
    SmoothPeriodicScalar (scalarMomentum j f) :=
  contDiff_const.mul (hf.coordinateDerivative j)

theorem coordinateDeriv_ofReal (f : Cell → ℝ)
    (hf : SmoothPeriodicScalar (fun x => (f x : ℂ))) (j : Fin 3) :
    coordinateDeriv j (fun x => (f x : ℂ)) = fun x => (realCoordinateDeriv j f x : ℂ) := by
  funext x
  have h := hf.hasDerivAt_translate x j 0
  rw [coordinateShift_zero, add_zero] at h
  have hr := Complex.reCLM.hasFDerivAt.comp_hasDerivAt 0 h
  have hr' : HasDerivAt (fun t => f (x + coordinateShift j t))
      (coordinateDeriv j (fun x => (f x : ℂ)) x).re 0 := by
    simpa only [Function.comp_def, Complex.reCLM_apply, Complex.ofReal_re] using hr
  unfold realCoordinateDeriv
  rw [hr'.deriv]
  exact h.unique hr'.ofReal_comp

private theorem scalarMomentum_hessian_ofReal (f : Cell → ℝ)
    (hf : SmoothPeriodicScalar (fun x => (f x : ℂ))) (i j : Fin 3) (x : Cell) :
    scalarMomentum i (scalarMomentum j (fun y => (f y : ℂ))) x =
      -(realCoordinateDeriv i (realCoordinateDeriv j f) x : ℂ) := by
  have hj := hf.coordinateDerivative j
  have hpath := hj.hasDerivAt_translate x i 0
  rw [coordinateShift_zero, add_zero] at hpath
  have h := (hpath.const_mul (-Complex.I)).deriv
  change coordinateDeriv i (scalarMomentum j (fun y => (f y : ℂ))) x =
    -Complex.I * coordinateDeriv i (coordinateDeriv j (fun y => (f y : ℂ))) x at h
  have hj' : SmoothPeriodicScalar (fun y => (realCoordinateDeriv j f y : ℂ)) :=
    coordinateDeriv_ofReal f hf j ▸ hj
  rw [coordinateDeriv_ofReal f hf j, coordinateDeriv_ofReal _ hj' i] at h
  change -Complex.I * coordinateDeriv i (scalarMomentum j (fun y => (f y : ℂ))) x = _
  rw [h, ← mul_assoc, neg_mul_neg, ← pow_two, Complex.I_sq, neg_one_mul]

theorem fourier_scalarMomentum {f : Cell → ℂ} (hf : SmoothPeriodicScalar f) (j : Fin 3) :
    mFourierCoeff (scalarMomentum j f) = scalarDCoeff (mFourierCoeff f) j := by
  funext n
  have h : mFourierCoeff (scalarMomentum j f) n =
      -Complex.I * mFourierCoeff (coordinateDeriv j f) n := by
    simp only [mFourierCoeff, smul_eq_mul, scalarMomentum,
      mul_left_comm (mFourier (-n) _) (-Complex.I), integral_const_mul]
  rw [h, hf.fourier_coordinateDeriv, scalarDCoeff]
  conv_lhs => rw [show -Complex.I * ((((2 * Real.pi * n j : ℝ) : ℂ) * Complex.I) *
      mFourierCoeff f n) = -(Complex.I ^ 2) * (((2 * Real.pi * n j : ℝ) : ℂ) *
      mFourierCoeff f n) by ring, Complex.I_sq]
  ring

def smoothScalarApproximation (B : Fin 3 → Fin 3 → ℝ) (f : Cell → ℝ)
    (hf : SmoothPeriodicScalar (fun x => (f x : ℂ)))
    (hL : Summable (fun n : Index => ‖fun i => (n i : ℝ)‖⁻¹ ^ 4)) :
    ScalarMultiplierApproximation (atTop : Filter (Finset Index)) B f := by
  let F : C(Cell, ℂ) := ⟨_, hf.continuous⟩
  let G (j : Fin 3) : C(Cell, ℂ) := ⟨scalarMomentum j F, (smooth_scalarMomentum hf j).continuous⟩
  let H (i j : Fin 3) : C(Cell, ℂ) := ⟨scalarMomentum i (G j),
    (smooth_scalarMomentum (smooth_scalarMomentum hf j) i).continuous⟩
  let b := mFourierCoeff F
  have hcoeff (r : Index) : conj (b r) = b (-r) := mFourierCoeff_conj_of_real f r
  have hG (j : Fin 3) : mFourierCoeff (G j) = scalarDCoeff b j := fourier_scalarMomentum hf j
  have hH (i j : Fin 3) : mFourierCoeff (H i j) = scalarDCoeff (scalarDCoeff b j) i := by
    have h := fourier_scalarMomentum (smooth_scalarMomentum hf j) i
    change mFourierCoeff (H i j) = scalarDCoeff (mFourierCoeff (G j)) i at h
    rwa [hG] at h
  have hsum (g : C(Cell, ℂ)) (hg : SmoothPeriodicScalar g) : Summable (mFourierCoeff g) :=
    (hg.summable_fourierCoeff_of_lattice 4 hL).of_norm
  have ht (g : C(Cell, ℂ)) (hg : SmoothPeriodicScalar g) (u : CellL2) :
      Tendsto (fun S => fourierScalarL2Mul (symmetricSupport S) (mFourierCoeff g) u) atTop
        (𝓝 (continuousScalarL2Mul g u)) :=
    (tendsto_fourierScalarL2Mul_apply g (hsum g hg) u).comp symmetricSupport_tendsto
  refine {
    supports := symmetricSupport
    coeff := fun _ => b
    value := continuousScalarL2Mul F
    derivative := fun j => continuousScalarL2Mul (G j)
    hessian := ∑ i, ∑ j, (B i j : ℂ) • continuousScalarL2Mul (H i j)
    realValue := fun S => scalarFourierValue_real _ _ (symmetricSupport_symmetric S) (fun r _ => hcoeff r)
    imaginaryDerivative := fun S => scalarFourierValue_derivative_antiReal _ _
      (symmetricSupport_symmetric S) (fun r _ => hcoeff r)
    value_ae := continuousScalarL2Mul_ae F
    value_limit := ht F hf
    derivative_limit := ?_
    hessian_limit := ?_ }
  · intro j u
    simpa only [hG] using ht (G j) (smooth_scalarMomentum hf j) u
  · intro u
    simp only [scalarHessianCorrection, sum_apply, smul_apply]
    refine tendsto_finsetSum _ fun i _ => tendsto_finsetSum _ fun j _ => ?_
    have hh := ht (H i j) (smooth_scalarMomentum (smooth_scalarMomentum hf j) i) u
    rw [hH] at hh
    exact tendsto_const_nhds.smul hh

private def bundledScalarMomentumHessian (f : Cell → ℝ)
    (hf : SmoothPeriodicScalar (fun x => (f x : ℂ))) (i j : Fin 3) : C(Cell, ℂ) :=
  ⟨scalarMomentum i (scalarMomentum j (fun x => (f x : ℂ))),
    (smooth_scalarMomentum (smooth_scalarMomentum hf j) i).continuous⟩

private def bundledFluxCorrection (B : Fin 3 → Fin 3 → ℝ) (f : Cell → ℝ)
    (hf : SmoothPeriodicScalar (fun x => (f x : ℂ))) : C(Cell, ℂ) :=
  ∑ i, ∑ j, (B i j : ℂ) • bundledScalarMomentumHessian f hf i j

private theorem bundledFluxCorrection_eq (B : Fin 3 → Fin 3 → ℝ) (f : Cell → ℝ)
    (hf : SmoothPeriodicScalar (fun x => (f x : ℂ))) (x : Cell) :
    bundledFluxCorrection B f hf x = (-(scalarFluxDivergence B f x) : ℝ) := by
  simp only [bundledFluxCorrection, ContinuousMap.sum_apply, ContinuousMap.smul_apply, smul_eq_mul,
    bundledScalarMomentumHessian, ContinuousMap.coe_mk, scalarMomentum_hessian_ofReal f hf,
    scalarFluxDivergence, Complex.ofReal_neg, Complex.ofReal_sum, Complex.ofReal_mul,
    mul_neg, Finset.sum_neg_distrib]

private theorem smoothScalarApproximation_hessian_ae (B : Fin 3 → Fin 3 → ℝ) (f : Cell → ℝ)
    (hf : SmoothPeriodicScalar (fun x => (f x : ℂ)))
    (hL : Summable (fun n : Index => ‖fun i => (n i : ℝ)‖⁻¹ ^ 4)) (u : CellL2) :
    ∀ᵐ x ∂(volume : Measure Cell), (smoothScalarApproximation B f hf hL).hessian u x =
      (-(scalarFluxDivergence B f x) : ℝ) * u x := by
  have he : (smoothScalarApproximation B f hf hL).hessian =
      continuousScalarL2Mul (bundledFluxCorrection B f hf) := by
    simp only [bundledFluxCorrection, map_sum, map_smul]
    rfl
  rw [he]
  filter_upwards [continuousScalarL2Mul_ae (bundledFluxCorrection B f hf) u] with x hx
  rw [hx, bundledFluxCorrection_eq]

theorem continuous_boundedField {A : Field} (h : ∀ i j, Continuous (fun x => A x i j)) :
    BoundedField A := by
  have hb (i j : Fin 3) := (continuous_boundedPotential (h i j)).bound
  choose C hC using hb
  let c (i j : Fin 3) := max (C i j) 0
  have hc (i j : Fin 3) : 0 ≤ c i j := le_max_right _ _
  refine ⟨fun i j => (h i j).aestronglyMeasurable, ⟨∑ i, ∑ j, c i j, fun i j => ?_⟩⟩
  filter_upwards [hC i j] with x hx
  exact hx.trans ((le_max_left _ _).trans
    ((Finset.single_le_sum (fun j _ => hc i j) (Finset.mem_univ j)).trans
      (Finset.single_le_sum (fun i _ => Finset.sum_nonneg fun j _ => hc i j) (Finset.mem_univ i))))

theorem scalarSmooth_omitted_in_open_of_lattice (B : Fin 3 → Fin 3 → ℝ)
    (hB : ∀ i j, B i j = B j i) (a : ℝ) (ha : 0 < a)
    (hell : RealElliptic (constantTensor B hB).field a) (f : Cell → ℝ)
    (hf : ContDiff ℝ ∞ (f ∘ torusProjection)) (hpos : ∀ x, 0 < f x)
    (hL : Summable (fun n : Index => ‖fun i => (n i : ℝ)‖⁻¹ ^ 4)) (A : Field)
    (hA : ∀ x i j, A x i j = B i j * f x ^ 2) (E : ℝ) (U : Set Phase)
    (ho : IsOpen U) (hne : U.Nonempty) : ∃ k ∈ U, ¬ Present A k E := by
  have hF : SmoothPeriodicScalar (fun x => (f x : ℂ)) := Complex.ofRealCLM.contDiff.comp hf
  have hfc : Continuous f := torusProjection_quotient.continuous_iff.mpr hf.continuous
  obtain ⟨x₀, _, hmin⟩ := isCompact_univ.exists_isMinOn (univ_nonempty : (univ : Set Cell).Nonempty)
    hfc.continuousOn
  have hbA : BoundedField A := continuous_boundedField fun i j => by
    simp_rw [hA]
    exact continuous_const.mul (hfc.pow 2)
  have hfloor : ∀ᵐ x ∂(volume : Measure Cell), f x₀ ≤ f x :=
    Eventually.of_forall fun x => hmin (mem_univ x)
  exact (smoothScalarApproximation B f hF hL).omitted_in_open hB (f x₀) (hpos x₀) hfloor A hbA hA
    a ha hell E U ho hne

/-- Smooth positive periodic scalar modulation of a positive definite
constant matrix has an omitting phase in each nonempty open phase region,
at every energy. No Fourier-support hypothesis is needed. -/
theorem scalarSmooth_omitted_in_open (B : Fin 3 → Fin 3 → ℝ)
    (hB : ∀ i j, B i j = B j i) (a : ℝ) (ha : 0 < a)
    (hell : RealElliptic (constantTensor B hB).field a) (f : Cell → ℝ)
    (hf : ContDiff ℝ ∞ (f ∘ torusProjection)) (hpos : ∀ x, 0 < f x) (A : Field)
    (hA : ∀ x i j, A x i j = B i j * f x ^ 2) (E : ℝ) (U : Set Phase)
    (ho : IsOpen U) (hne : U.Nonempty) : ∃ k ∈ U, ¬ Present A k E :=
  scalarSmooth_omitted_in_open_of_lattice B hB a ha hell f hf hpos
    (fourierIndex_summable_real_norm_inv_pow 4 (by decide)) A hA E U ho hne

theorem scalarSmooth_noFlatOn_univ (B : Fin 3 → Fin 3 → ℝ)
    (hB : ∀ i j, B i j = B j i) (a : ℝ) (ha : 0 < a)
    (hell : RealElliptic (constantTensor B hB).field a) (f : Cell → ℝ)
    (hf : ContDiff ℝ ∞ (f ∘ torusProjection)) (hpos : ∀ x, 0 < f x) (A : Field)
    (hA : ∀ x i j, A x i j = B i j * f x ^ 2) : NoFlatOn A univ := by
  intro E _
  obtain ⟨k, _, hk⟩ := scalarSmooth_omitted_in_open B hB a ha hell f hf hpos A hA E
    univ isOpen_univ univ_nonempty
  exact ⟨k, hk⟩

/-- The bounded correction for smooth positive periodic modulation is the
ordinary multiplication potential div(B ∇f)/f − E/f², and a single such
potential works for all real phases. -/
theorem present_scalarSmooth_iff_explicitPotential (B : Fin 3 → Fin 3 → ℝ)
    (hB : ∀ i j, B i j = B j i) (f : Cell → ℝ)
    (hf : ContDiff ℝ ∞ (f ∘ torusProjection)) (hpos : ∀ x, 0 < f x) (A : Field)
    (hA : ∀ x i j, A x i j = B i j * f x ^ 2) (E : ℝ) :
    ∃ hV : BoundedPotential (fun x => scalarFluxDivergence B f x / f x - E / f x ^ 2), ∀ k,
      Present A k E ↔ PresentWithPotential (constantTensor B hB).field
        (potentialOperator (fun x => scalarFluxDivergence B f x / f x - E / f x ^ 2) hV) k 0 := by
  have hF : SmoothPeriodicScalar (fun x => (f x : ℂ)) := Complex.ofRealCLM.contDiff.comp hf
  have hfc : Continuous f := torusProjection_quotient.continuous_iff.mpr hf.continuous
  obtain ⟨x₀, _, hmin⟩ := isCompact_univ.exists_isMinOn (univ_nonempty : (univ : Set Cell).Nonempty)
    hfc.continuousOn
  have hbA : BoundedField A := continuous_boundedField fun i j => by
    simp_rw [hA]
    exact continuous_const.mul (hfc.pow 2)
  have hfloor : ∀ x, f x₀ ≤ f x := fun x => hmin (mem_univ x)
  let h (x : Cell) : ℝ := -scalarFluxDivergence B f x
  have hhc : Continuous h := by
    have he : h = fun x => (bundledFluxCorrection B f hF x).re := by
      funext x
      rw [bundledFluxCorrection_eq, Complex.ofReal_re]
    rw [he]
    exact Complex.continuous_re.comp (bundledFluxCorrection B f hF).continuous
  have hL := fourierIndex_summable_real_norm_inv_pow 4 (by decide)
  let p := smoothScalarApproximation B f hF hL
  have hc := p.present_iff_hessianPotential hB hfc h hhc
    (smoothScalarApproximation_hessian_ae B f hF hL) (f x₀) (hpos x₀) hfloor A hbA hA E
  have heq : scalarLiouvillePotential f h E =
      (fun x => scalarFluxDivergence B f x / f x - E / f x ^ 2) := by
    funext x
    simp only [scalarLiouvillePotential, h, neg_neg]
  rw [← heq]
  exact ⟨scalarLiouvillePotential_bounded f h E hfc hhc (fun x => (hpos x).ne'), hc⟩

end PeriodicAcoustic
