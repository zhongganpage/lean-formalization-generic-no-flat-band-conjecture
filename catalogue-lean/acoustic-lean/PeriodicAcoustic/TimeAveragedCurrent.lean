import PeriodicAcoustic.Class43CrossingRank
import PeriodicAcoustic.Class69CompactEigenBlocks
import PeriodicAcoustic.SelfAdjointFibre
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Support
import Mathlib.Analysis.InnerProductSpace.l2Space
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-! Vanishing compressed currents and the spectral-gap bound for time averages. -/

noncomputable section

open Filter MeasureTheory
open scoped Topology InnerProductSpace ENNReal

namespace PeriodicAcoustic

open Class43

section Compression

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- Differentiate a constant eigenvalue equation represented on a common form space,
then pair with another vector in the eigenspace. The derivative of the
kernel section disappears by symmetry. -/
theorem compressed_form_derivative_eq_zero
    {T : ℝ → H →L[ℝ] H} {T' : H →L[ℝ] H} {t : ℝ}
    (hT : HasDerivAt T T' t)
    (hSymm : ∀ x y, inner ℂ (T t x) y = inner ℂ x (T t y))
    {u : ℝ → H} {u' v : H} (hu : HasDerivAt u u' t)
    (hEquation : (fun s => T s (u s)) =ᶠ[𝓝 t] (fun _ => 0))
    (hv : T t v = 0) : inner ℂ v (T' (u t)) = 0 := by
  have hprod := hT.clm_apply hu
  have h := hprod.unique (hEquation.hasDerivAt_iff.mpr (hasDerivAt_const t (0 : H)))
  have hi := congrArg (inner ℂ v) h
  rw [inner_add_right, ← hSymm v, hv, inner_zero_left, inner_zero_right] at hi
  simpa using hi

end Compression

/-- At a locally constant nullity the compressed derivative is zero for the
actual weak fibre. A local bound from below suffices. -/
theorem formPencilCrossingDerivative_eq_zero_of_locally_minimal_nullity
    (A : Field) (hA : BoundedField A) (hsym : ∀ x i j, A x i j = A x j i)
    (a : ℝ) (ha : 0 < a) (hell : RealElliptic A a) (E : ℝ) (k d : Phase)
    (hr : ∀ᶠ s : ℝ in 𝓝[≠] 0, Module.finrank ℂ (formPencil A hA E k).ker ≤
      Module.finrank ℂ (formPencil A hA E (k + s • d)).ker) :
    formPencilCrossingDerivative A hA E k d = 0 := by
  let K := (formPencil A hA E k).ker
  let : FiniteDimensional ℂ K :=
    (formPencil_finite_ker_closed_range A hA a ha hell E k).1
  let T := formPencilCrossingDerivative A hA E k d
  have hrank : ∀ᶠ s : ℝ in 𝓝[≠] 0, Module.finrank ℂ T.range = 0 := by
    filter_upwards [eventually_finrank_crossing_add_kernel_le A hA hsym a ha hell E k d, hr]
      with s hs hsr
    change Module.finrank ℂ T.range + _ ≤ _ at hs
    omega
  have hzero : T.range = ⊥ := Submodule.finrank_eq_zero.mp (eventually_const.mp hrank)
  apply ContinuousLinearMap.ext
  intro u
  have hmem : T u ∈ T.range := ⟨u, rfl⟩
  rw [hzero] at hmem
  exact (Submodule.mem_bot ℂ).mp hmem

/-- The physical weak-form directional current vanishes on every pair of vectors
in the fixed-energy eigenspace when its dimension is locally constant. -/
theorem hasDerivAt_weakForm_zero_of_locally_minimal_nullity
    (A : Field) (hA : BoundedField A) (hsym : ∀ x i j, A x i j = A x j i)
    (a : ℝ) (ha : 0 < a) (hell : RealElliptic A a) (E : ℝ) (k d : Phase)
    (hr : ∀ᶠ s : ℝ in 𝓝[≠] 0, Module.finrank ℂ (formPencil A hA E k).ker ≤
      Module.finrank ℂ (formPencil A hA E (k + s • d)).ker)
    (v u : (formPencil A hA E k).ker) :
    HasDerivAt (fun s : ℝ => weakForm A (fibreChart (k + s • d) v)
      (fibreChart (k + s • d) u)) 0 0 := by
  simpa [formPencilCrossingDerivative_eq_zero_of_locally_minimal_nullity
    A hA hsym a ha hell E k d hr] using
      hasDerivAt_weakForm_crossing_pairing A hA E k d v u

/-- A physical fibre has a complete orthonormal basis of weak eigenvectors.
Its labels are obtained from the nonzero eigenvalues of the actual resolvent. -/
theorem exists_realFibre_weakEigenbasis
    (A : Field) (hA : BoundedField A) (hsym : ∀ x i j, A x i j = A x j i)
    (a : ℝ) (ha : 0 < a) (hell : RealElliptic A a) (k : Phase) :
    ∃ (ι : Type) (b : HilbertBasis ι ℂ CellL2) (e : ι → ℝ) (u : ι → formGraph 0),
      ∀ i, formGraphValue 0 (u i) = b i ∧ formPencil A hA (e i) k (u i) = 0 := by
  let R := fibreResolvent A hA a ha hell k
  let X (z : Class69.CompactEigenvalue) := Class69.CompactEigenBlock R z
  have hR := ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp
    (fibreResolvent_isSelfAdjoint A hA hsym a ha hell k)
  obtain ⟨b, _, _, hComplete⟩ := Class69.exists_complete_compactEigenBlock_basis R
    (isCompactOperator_fibreResolvent A hA a ha hell k) hR
    (fibreResolvent_injective A hA a ha hell k) (fun _ => 0) (by intro z x y; simp)
  let I := Σ z : Class69.CompactEigenvalue, Fin (Module.finrank ℂ (X z))
  let f (i : I) : CellL2 := b i.1 i.2
  have hO : Orthonormal ℂ f := by
    constructor
    · rintro ⟨z, j⟩
      exact (b z).orthonormal.norm_eq_one j
    · rintro ⟨z, i⟩ ⟨w, j⟩ hij
      by_cases hz : z = w
      · subst w
        exact (b z).orthonormal.2 (fun h => hij (by cases h; rfl))
      · exact hR.orthogonalFamily_eigenspaces
          (fun h => hz (Subtype.ext h)) (b z i) (b w j)
  have hspan : (Submodule.span ℂ (Set.range f))ᗮ = ⊥ := by
    apply (Submodule.eq_bot_iff _).mpr
    intro v hv
    apply hComplete v
    intro z j
    exact (Submodule.mem_orthogonal _ _).mp hv _
      (Submodule.subset_span ⟨⟨z, j⟩, rfl⟩)
  let B := HilbertBasis.mkOfOrthogonalEqBot hO hspan
  have hB : ⇑B = f := HilbertBasis.coe_mkOfOrthogonalEqBot hO hspan
  let e (i : I) : ℝ := i.1.val.re⁻¹ - 1
  have hf (i : I) : R (f i) = i.1.val • f i := Module.End.mem_eigenspace_iff.mp (b i.1 i.2).property
  have hEnergy (i : I) : (e i : ℂ) = i.1.val⁻¹ - 1 := by
    have hne : f i ≠ 0 := by
      intro hz
      exact (zero_ne_one : (0 : ℝ) ≠ 1) (by simpa [hz] using hO.norm_eq_one i)
    have he : Module.End.HasEigenvalue R.toLinearMap i.1.val :=
      Module.End.hasEigenvalue_of_hasEigenvector ⟨(b i.1 i.2).property, hne⟩
    have hreal := Complex.conj_eq_iff_re.mp (hR.conj_eigenvalue_eq_self he)
    simp [e, hreal]
  have hMode (i : I) : ∃ u : formGraph 0,
      formGraphValue 0 u = B i ∧ formPencil A hA (e i) k u = 0 := by
    have hg : (f i, (e i : ℂ) • f i) ∈ (realFibreOperator A hA a ha hell k).graph := by
      apply (mem_shiftedInversePMap_graph R (fibreResolvent_injective A hA a ha hell k) _ _).mpr
      refine ⟨i.1.val⁻¹ • f i, ?_, ?_⟩
      · rw [map_smul, hf, smul_smul, inv_mul_cancel₀ i.1.property, one_smul]
      · rw [hEnergy, sub_smul, one_smul]
    obtain ⟨u, hu, hw⟩ := (realFibreOperator_mem_graph_iff_weak A hA a ha hell k _ _).mp hg
    obtain ⟨w, rfl⟩ := (fibreChart k).surjective u
    refine ⟨w, ?_, ?_⟩
    · rw [← chart_value k w, hu, hB]
    · apply ext_inner_left ℂ
      intro v
      rw [inner_formPencil_physical, ← chart_apply, ← chart_apply, hw, inner_smul_right,
        chart_value, ← hu, chart_value, sub_self, inner_zero_right]
  choose u hu using hMode
  exact ⟨I, B, e, u, hu⟩

/-- The exact multiplier of the averaged unitary evolution at frequency `ω`. -/
def oscillationAverage (ω T : ℝ) : ℂ :=
  (T : ℂ)⁻¹ * ∫ t in (0 : ℝ)..T, Complex.exp ((t : ℂ) * (ω : ℂ) * Complex.I)

theorem oscillationAverage_eq (ω T : ℝ) (hω : ω ≠ 0) :
    oscillationAverage ω T =
      (T : ℂ)⁻¹ * ((Complex.exp ((T : ℂ) * (ω : ℂ) * Complex.I) - 1) /
        ((ω : ℂ) * Complex.I)) := by
  let z : ℂ := (ω : ℂ) * Complex.I
  have hz : z ≠ 0 := mul_ne_zero (Complex.ofReal_ne_zero.mpr hω) Complex.I_ne_zero
  have hd (s : ℝ) : HasDerivAt (fun t : ℝ => Complex.exp ((t : ℂ) * z) / z)
      (Complex.exp ((s : ℂ) * z)) s := by
    have hreal : HasDerivAt (fun t : ℝ => (t : ℂ)) 1 s := by
      simpa using (hasDerivAt_id s).ofReal_comp
    have hlin : HasDerivAt (fun t : ℝ => (t : ℂ) * z) z s := by
      simpa using hreal.mul_const z
    simpa only [mul_div_cancel_right₀ _ hz] using hlin.cexp.div_const z
  have hint : IntervalIntegrable (fun t : ℝ => Complex.exp ((t : ℂ) * z)) volume 0 T :=
    (Complex.continuous_exp.comp (Complex.continuous_ofReal.mul continuous_const)).intervalIntegrable ..
  have hf := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ => hd s) hint
  unfold oscillationAverage
  congr 1
  simpa only [z, mul_assoc, Complex.ofReal_zero, zero_mul, Complex.exp_zero, ← sub_div] using hf

theorem oscillationAverage_norm_le_one (ω T : ℝ) (hT : 0 < T) :
    ‖oscillationAverage ω T‖ ≤ 1 := by
  unfold oscillationAverage
  rw [norm_mul, norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hT,
    ← div_eq_inv_mul, div_le_iff₀ hT, one_mul]
  simpa [abs_of_pos hT] using intervalIntegral.norm_integral_le_of_norm_le_const
    (f := fun t : ℝ => Complex.exp ((t : ℂ) * (ω : ℂ) * Complex.I)) (C := 1)
    (a := 0) (b := T) (fun t _ => by rw [← Complex.ofReal_mul, Complex.norm_exp_ofReal_mul_I])

theorem oscillationAverage_norm_le (ω T : ℝ) (hω : ω ≠ 0) (hT : 0 < T) :
    ‖oscillationAverage ω T‖ ≤ 2 / (T * |ω|) := by
  rw [oscillationAverage_eq ω T hω, norm_mul, norm_inv, Complex.norm_real,
    Real.norm_eq_abs, abs_of_pos hT, norm_div, norm_mul, Complex.norm_real, Real.norm_eq_abs,
    Complex.norm_I, mul_one, ← div_eq_inv_mul, div_div, mul_comm |ω| T]
  apply div_le_div_of_nonneg_right _ (mul_nonneg hT.le (abs_nonneg ω))
  exact (norm_sub_le _ _).trans_eq (by rw [← Complex.ofReal_mul,
    Complex.norm_exp_ofReal_mul_I, norm_one, one_add_one_eq_two])

section SpectralAverage

variable {ι H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

private theorem square_coefficients_summable (f : lp (fun _ : ι => ℂ) 2) :
    Summable (fun i => ‖f i‖ ^ 2) := by
  simpa only [ENNReal.toReal_ofNat, Real.rpow_two] using
    (memℓp_gen_iff (by norm_num : 0 < (2 : ℝ≥0∞).toReal)).mp f.property

private theorem lp_norm_sq_eq_tsum (f : lp (fun _ : ι => ℂ) 2) :
    ‖f‖ ^ 2 = ∑' i, ‖f i‖ ^ 2 := by
  simpa only [ENNReal.toReal_ofNat, Real.rpow_two] using
    lp.norm_rpow_eq_tsum (by norm_num : 0 < (2 : ℝ≥0∞).toReal) f

/-- Averaging the conjugated current on a state of scaled energy `1`
averages its coefficients at the shifted frequencies `(λᵢ-1)/h`. -/
def timeAveragedCurrent (b : HilbertBasis ι ℂ H) (e : ι → ℝ) (h T : ℝ) (hT : 0 < T)
    (v : H) : H :=
  b.repr.symm ⟨fun i => oscillationAverage ((e i - 1) / h) T * b.repr v i,
    memℓp_gen (by
      have hh := (square_coefficients_summable (b.repr v)).of_nonneg_of_le
        (g := fun i => ‖oscillationAverage ((e i - 1) / h) T * b.repr v i‖ ^ 2)
        (fun _ => sq_nonneg _) (fun i => by
          rw [norm_mul, mul_pow]
          have hsq : ‖oscillationAverage ((e i - 1) / h) T‖ ^ 2 ≤ (1 : ℝ) ^ 2 :=
            pow_le_pow_left₀ (norm_nonneg _) (oscillationAverage_norm_le_one _ T hT) 2
          exact mul_le_of_le_one_left (sq_nonneg _) (by simpa only [one_pow] using hsq))
      simpa only [ENNReal.toReal_ofNat, Real.rpow_two] using hh)⟩

theorem timeAveragedCurrent_coeff (b : HilbertBasis ι ℂ H) (e : ι → ℝ) (h T : ℝ)
    (hT : 0 < T) (v : H) (i : ι) :
    b.repr (timeAveragedCurrent b e h T hT v) i =
      oscillationAverage ((e i - 1) / h) T * b.repr v i := by
  unfold timeAveragedCurrent
  rw [LinearIsometryEquiv.apply_symm_apply]

private theorem finiteModeSum_coeff [DecidableEq ι] (b : HilbertBasis ι ℂ H)
    (S : Finset ι) (c : ι → ℂ) (i : ι) :
    b.repr (∑ j ∈ S, c j • b j) i = if i ∈ S then c i else 0 := by
  simp only [map_sum, map_smul, lp.coeFn_sum, lp.coeFn_smul,
    Finset.sum_apply, Pi.smul_apply, HilbertBasis.repr_self, lp.single_apply,
    Pi.single_apply, smul_eq_mul, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq]

/-- On a finitely localized current, the spectral formula is the actual
Bochner time average under the shifted unitary evolution. -/
theorem timeAveragedCurrent_eq_intervalIntegral [CompleteSpace H]
    (b : HilbertBasis ι ℂ H) (e : ι → ℝ) (h T : ℝ) (hT : 0 < T)
    (S : Finset ι) (c : ι → ℂ) :
    timeAveragedCurrent b e h T hT (∑ j ∈ S, c j • b j) =
      (T : ℂ)⁻¹ • ∫ t in (0 : ℝ)..T,
        ∑ j ∈ S, (Complex.exp ((t : ℂ) * (((e j - 1) / h : ℝ) : ℂ) * Complex.I) * c j) • b j := by
  classical
  let F (t : ℝ) : H := ∑ j ∈ S,
    (Complex.exp ((t : ℂ) * (((e j - 1) / h : ℝ) : ℂ) * Complex.I) * c j) • b j
  have hcont : Continuous F := by
    dsimp [F]
    fun_prop
  apply b.repr.injective
  apply lp.ext
  funext i
  let f (t : ℝ) := Complex.exp ((t : ℂ) * (((e i - 1) / h : ℝ) : ℂ) * Complex.I)
  let L : H →L[ℂ] ℂ := innerSL ℂ (b i)
  have hEval : ∀ x, L x = b.repr x i := fun x => (b.repr_apply_apply x i).symm
  have hInt : IntervalIntegrable F volume 0 T := hcont.intervalIntegrable 0 T
  have hIntegral := L.intervalIntegral_comp_comm hInt
  change _ = b.repr ((T : ℂ)⁻¹ • ∫ t in (0 : ℝ)..T, F t) i
  rw [timeAveragedCurrent_coeff, finiteModeSum_coeff, ← hEval, map_smul, smul_eq_mul, ← hIntegral]
  have hCoeff (t : ℝ) : L (F t) = f t * (if i ∈ S then c i else 0) := by
    rw [hEval, show F t = _ from rfl, finiteModeSum_coeff]
    by_cases hi : i ∈ S <;> simp [hi, f]
  simp only [hCoeff, oscillationAverage, intervalIntegral.integral_mul_const, mul_assoc, f]

/-- The zero-frequency component vanishes by the compressed current identity.
The remaining spectral components are bounded using the actual fibre gap. -/
theorem norm_timeAveragedCurrent_le (b : HilbertBasis ι ℂ H) (e : ι → ℝ)
    {h T δ : ℝ} (hh : 0 < h) (hT : 0 < T) (hδ : 0 < δ)
    (hgap : ∀ i, e i ≠ 1 → δ ≤ |e i - 1|) (v : H)
    (hv : ∀ i, e i = 1 → b.repr v i = 0) :
    ‖timeAveragedCurrent b e h T hT v‖ ≤ (2 * h / (T * δ)) * ‖v‖ := by
  have hC : 0 ≤ 2 * h / (T * δ) := by positivity
  apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hC (norm_nonneg _))).mp
  rw [← b.repr.norm_map (timeAveragedCurrent b e h T hT v), ← b.repr.norm_map v,
    mul_pow, lp_norm_sq_eq_tsum, lp_norm_sq_eq_tsum, ← tsum_mul_left]
  apply (square_coefficients_summable _).tsum_le_tsum _ ((square_coefficients_summable _).mul_left _)
  intro i
  rw [timeAveragedCurrent_coeff, norm_mul, mul_pow]
  by_cases hi : e i = 1
  · rw [hv i hi, norm_zero, zero_pow (by decide : (2 : ℕ) ≠ 0), mul_zero, mul_zero]
  · apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
    apply pow_le_pow_left₀ (norm_nonneg _) _ 2
    have hnz : (e i - 1) / h ≠ 0 := div_ne_zero (sub_ne_zero.mpr hi) hh.ne'
    apply (oscillationAverage_norm_le _ _ hnz hT).trans
    rw [abs_div, abs_of_pos hh, ← mul_div_assoc, div_div_eq_mul_div]
    exact div_le_div_of_nonneg_left (by positivity) (mul_pos hT hδ)
      (mul_le_mul_of_nonneg_left (hgap i hi) hT.le)

theorem sum_norm_sq_timeAveragedCurrent_le {κ : Type*} (b : HilbertBasis ι ℂ H)
    (e : ι → ℝ) {h T δ : ℝ} (hh : 0 < h) (hT : 0 < T) (hδ : 0 < δ)
    (hgap : ∀ i, e i ≠ 1 → δ ≤ |e i - 1|) (J : κ → H) (S : Finset κ)
    (hJ : ∀ j ∈ S, ∀ i, e i = 1 → b.repr (J j) i = 0) :
    ∑ j ∈ S, ‖timeAveragedCurrent b e h T hT (J j)‖ ^ 2 ≤
      4 * (h / (T * δ)) ^ 2 * ∑ j ∈ S, ‖J j‖ ^ 2 := by
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro j hj
  calc
    _ ≤ ((2 * h / (T * δ)) * ‖J j‖) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) (norm_timeAveragedCurrent_le b e hh hT hδ hgap
        (J j) (hJ j hj)) 2
    _ = _ := by ring

end SpectralAverage

section PhysicalAverage

variable {ι : Type*}

/-- A finite spectral localization of the normalized weak directional current
`h⁻¹ ∂ₖ(h² H(k))` in a physical orthonormal eigenbasis. -/
def localizedWeakCurrent (A : Field) (b : HilbertBasis ι ℂ CellL2)
    (u : ι → formGraph 0) (S : Finset ι) (k d : Phase) (h : ℝ) (v : formGraph 0) :
    CellL2 :=
  ∑ i ∈ S, ((h : ℂ) * deriv (fun s : ℝ => weakForm A
    (fibreChart (k + s • d) (u i)) (fibreChart (k + s • d) v)) 0) • b i

theorem localizedWeakCurrent_coeff [DecidableEq ι] (A : Field) (b : HilbertBasis ι ℂ CellL2)
    (u : ι → formGraph 0) (S : Finset ι) (k d : Phase) (h : ℝ) (v : formGraph 0)
    (i : ι) :
    b.repr (localizedWeakCurrent A b u S k d h v) i =
      if i ∈ S then (h : ℂ) * deriv (fun s : ℝ => weakForm A
        (fibreChart (k + s • d) (u i)) (fibreChart (k + s • d) v)) 0 else 0 := by
  exact finiteModeSum_coeff b S _ i

/-- Time averaging the actual physical weak current admits the lower bound
on the true scaled fibre gap. The finite window may include the eigenspace at `E`. -/
theorem physical_localizedWeakCurrent_average_bound
    (A : Field) (hA : BoundedField A) (hsym : ∀ x i j, A x i j = A x j i)
    (a : ℝ) (ha : 0 < a) (hell : RealElliptic A a) (E : ℝ) (k : Phase)
    {h T δ : ℝ} (hh : 0 < h) (hT : 0 < T) (hδ : 0 < δ) (hE : h ^ 2 * E = 1)
    (hgap : ∀ e, Present A k e → h ^ 2 * e ≠ 1 → δ ≤ |h ^ 2 * e - 1|)
    (D : Fin 3 → Phase)
    (hr : ∀ j : Fin 3, ∀ᶠ s : ℝ in 𝓝[≠] 0,
      Module.finrank ℂ (formPencil A hA E k).ker ≤
        Module.finrank ℂ (formPencil A hA E (k + s • D j)).ker)
    (b : HilbertBasis ι ℂ CellL2) (e : ι → ℝ) (u : ι → formGraph 0)
    (hu : ∀ i, formGraphValue 0 (u i) = b i ∧ formPencil A hA (e i) k (u i) = 0)
    (S : Finset ι) (v : (formPencil A hA E k).ker) :
    ∑ j : Fin 3, ‖timeAveragedCurrent b (fun i => h ^ 2 * e i) h T hT
      (localizedWeakCurrent A b u S k (D j) h v)‖ ^ 2 ≤
    4 * (h / (T * δ)) ^ 2 * ∑ j : Fin 3, ‖localizedWeakCurrent A b u S k (D j) h v‖ ^ 2 := by
  refine sum_norm_sq_timeAveragedCurrent_le b _ hh hT hδ ?_
    (fun j => localizedWeakCurrent A b u S k (D j) h v) Finset.univ ?_
  · intro i hi
    apply hgap (e i) _ hi
    apply (present_iff_formPencil_kernel A hA (e i) k).mpr
    refine ⟨u i, ?_, (hu i).2⟩
    intro hz
    have hb : b i = 0 := by rw [← (hu i).1, hz, map_zero]
    exact (zero_ne_one : (0 : ℝ) ≠ 1) (by simpa [hb] using b.orthonormal.norm_eq_one i)
  · intro j _ i hi
    classical
    have he : e i = E := mul_left_cancel₀ (pow_ne_zero 2 hh.ne') (hi.trans hE.symm)
    have hker : u i ∈ (formPencil A hA E k).ker := he ▸ (hu i).2
    have hz := (hasDerivAt_weakForm_zero_of_locally_minimal_nullity A hA hsym a ha hell
      E k (D j) (hr j) ⟨u i, hker⟩ v).deriv
    rw [localizedWeakCurrent_coeff]
    by_cases hiS : i ∈ S
    · simp [hiS, hz]
    · simp [hiS]

end PhysicalAverage

/-- The time average of the velocity of a lifted path is its mean displacement. -/
theorem intervalIntegral_velocity_eq_displacement {V : Type*} [NormedAddCommGroup V]
    [NormedSpace ℝ V] [CompleteSpace V] (γ v : ℝ → V) (T : ℝ)
    (hv : ∀ t ∈ Set.uIcc 0 T, HasDerivAt γ (v t) t)
    (hi : IntervalIntegrable v volume 0 T) :
    T⁻¹ • (∫ t in (0 : ℝ)..T, v t) = T⁻¹ • (γ T - γ 0) := by
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hv hi]

/-- The independent lower expectation and comparison error would contradict
the quantum gap estimate once their sum is below the lower bound. -/
theorem timeAveragedCurrent_comparison_impossible
    {quantum classical m error bound : ℝ}
    (hQuantum : quantum ≤ bound) (hClassical : m ≤ classical)
    (hComparison : |quantum - classical| ≤ error) (hSmall : bound + error < m) : False := by
  have hlower := (abs_le.mp hComparison).1
  linarith

/-- A gap of order `h³` yields the reciprocal time scale `1/(T h²)`. -/
theorem timeAverage_weak_gap_scale {h T : ℝ} (hh : h ≠ 0) (hT : T ≠ 0) :
    h / (T * h ^ 3) = 1 / (T * h ^ 2) := by
  field_simp

end PeriodicAcoustic
