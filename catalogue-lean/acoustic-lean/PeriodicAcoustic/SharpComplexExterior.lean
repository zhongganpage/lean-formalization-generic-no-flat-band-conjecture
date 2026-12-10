import Mathlib.Tactic.Module
import PeriodicAcoustic.ComplexExteriorBounds
import PeriodicAcoustic.PhysicalAnalyticPersistence

/-! The real part of the complex phase form has no crossed terms for a
real symmetric tensor. Its imaginary phase contributes a scalar mass term. -/

noncomputable section

open MeasureTheory UnitAddTorus
open scoped BigOperators InnerProductSpace ComplexConjugate

namespace PeriodicAcoustic

attribute [local instance] circleHaarMeasureSpace

/-- The phase whose real and imaginary parts are `k` and `b`. -/
def phaseWithImaginaryPart (k b : Phase) : Fin 3 → ℂ :=
  fun j => (k j : ℂ) + Complex.I * (b j : ℂ)

/-- The scalar coefficient of the mass term contributed by the imaginary phase. -/
def imaginaryPhaseQuadratic (A : Field) (b : Phase) (x : Cell) : ℝ :=
  ∑ i, ∑ j, (b i * b j) * A x i j

private theorem conjugate_inner_fieldEntry (A : Field) (hA : BoundedField A)
    (hs : ∀ x i j, A x i j = A x j i) (i j : Fin 3) (f g : CellL2) :
    conj (inner ℂ f (fieldEntryCLM A hA i j g)) = inner ℂ g (fieldEntryCLM A hA j i f) := by
  rw [L2.inner_def, L2.inner_def, ← integral_conj]
  apply integral_congr_ae
  filter_upwards [fieldEntryCLM_ae A hA i j g, fieldEntryCLM_ae A hA j i f] with x hfg hgf
  simp only [hfg, hgf, RCLike.inner_apply, map_mul, Complex.conj_conj, Complex.conj_ofReal, hs x i j]
  ring

private theorem realPart_of_hermitian_gradient_pairing {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (M : Fin 3 → Fin 3 → H →L[ℂ] H)
    (hs : ∀ i j x y, conj (inner ℂ x (M i j y)) = inner ℂ y (M j i x))
    (p q : Fin 3 → H) :
    (∑ i, ∑ j, inner ℂ (p i - Complex.I • q i) (M i j (p j + Complex.I • q j))).re =
      (∑ i, ∑ j, inner ℂ (p i) (M i j (p j))).re -
        (∑ i, ∑ j, inner ℂ (q i) (M i j (q j))).re := by
  have hentry (i j : Fin 3) :
      (inner ℂ (p i - Complex.I • q i) (M i j (p j + Complex.I • q j))).re =
        (inner ℂ (p i) (M i j (p j))).re - (inner ℂ (q i) (M i j (q j))).re -
          (inner ℂ (p i) (M i j (q j))).im - (inner ℂ (q i) (M i j (p j))).im := by
    simp only [map_add, map_smul, inner_sub_left, inner_add_right, inner_smul_left, inner_smul_right,
      Complex.conj_I, mul_add, mul_sub, Complex.add_re, Complex.sub_re, Complex.mul_re, Complex.mul_im,
      Complex.neg_re, Complex.neg_im, Complex.I_re, Complex.I_im]
    ring
  have hcross : ∑ i, ∑ j, (inner ℂ (q i) (M i j (p j))).im =
      -(∑ i, ∑ j, (inner ℂ (p i) (M i j (q j))).im) := by
    calc
      _ = ∑ i, ∑ j, -(inner ℂ (p j) (M j i (q i))).im := by
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
        rw [← hs j i (p j) (q i), Complex.conj_im]
      _ = _ := by rw [Finset.sum_comm]; simp only [Finset.sum_neg_distrib]
  simp only [Complex.re_sum, hentry, Finset.sum_sub_distrib, hcross]
  ring

private theorem fieldEntry_mass (A : Field) (hA : BoundedField A)
    (i j : Fin 3) (f : CellL2) :
    Integrable (fun x => A x i j * ‖f x‖ ^ 2) ∧
      (inner ℂ f (fieldEntryCLM A hA i j f)).re = ∫ x, A x i j * ‖f x‖ ^ 2 := by
  have hI := L2.integrable_inner (𝕜 := ℂ) f (fieldEntryCLM A hA i j f)
  have hm : (fun x => (inner ℂ (f x) ((fieldEntryCLM A hA i j f) x)).re) =ᵐ[volume]
      (fun x => A x i j * ‖f x‖ ^ 2) := by
    filter_upwards [fieldEntryCLM_ae A hA i j f] with x hx
    rw [hx, ← smul_eq_mul, inner_smul_right]
    simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
    exact congrArg (fun r : ℝ => A x i j * r) (norm_sq_eq_re_inner (𝕜 := ℂ) (f x)).symm
  refine ⟨hI.re.congr hm, ?_⟩
  rw [L2.inner_def]
  change RCLike.re (∫ x, inner ℂ (f x) ((fieldEntryCLM A hA i j f) x)) = _
  rw [← integral_re hI]
  exact integral_congr_ae hm

private theorem imaginaryPhase_mass_integrable (A : Field) (hA : BoundedField A)
    (b : Phase) (f : CellL2) : Integrable (fun x => imaginaryPhaseQuadratic A b x * ‖f x‖ ^ 2) := by
  simpa only [imaginaryPhaseQuadratic, Finset.sum_mul, mul_assoc] using
    (integrable_finsetSum Finset.univ fun i _ => integrable_finsetSum Finset.univ fun j _ =>
      (fieldEntry_mass A hA i j f).1.const_mul (b i * b j))

private theorem imaginaryPhase_mass_term (A : Field) (hA : BoundedField A)
    (b : Phase) (f : CellL2) :
    (∑ i, ∑ j, inner ℂ ((b i : ℂ) • f) (fieldEntryCLM A hA i j ((b j : ℂ) • f))).re =
      ∫ x, imaginaryPhaseQuadratic A b x * ‖f x‖ ^ 2 := by
  have hI (i j : Fin 3) : Integrable (fun x => (b i * b j) * (A x i j * ‖f x‖ ^ 2)) :=
    (fieldEntry_mass A hA i j f).1.const_mul _
  change _ = ∫ x, (∑ i, ∑ j, (b i * b j) * A x i j) * ‖f x‖ ^ 2
  simp only [Complex.re_sum, Finset.sum_mul, mul_assoc]
  rw [integral_finsetSum _ (fun i _ => integrable_finsetSum _ (fun j _ => by
    simpa only [mul_assoc] using hI i j))]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [integral_finsetSum _ (fun j _ => by simpa only [mul_assoc] using hI i j)]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [map_smul, inner_smul_left, inner_smul_right, Complex.conj_ofReal]
  simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
  rw [(fieldEntry_mass A hA i j f).2, ← mul_assoc, ← integral_const_mul]
  simp only [mul_assoc]

set_option maxHeartbeats 800000 in
/-- Exact real part at `k + i b`. The first term is the real-phase kinetic
form, followed by the imaginary-phase mass and the physical energy term. -/
theorem complexFormPencil_realPart_eq (A : Field) (hA : BoundedField A)
    (hs : ∀ x i j, A x i j = A x j i) (E : ℝ) (k b : Phase) (u : formGraph 0) :
    let v := formGraphEquiv k (formGraphShift 0 k u)
    (inner ℂ u (complexFormPencil A hA E (phaseWithImaginaryPart k b) u)).re =
      (weakForm A v v).re - (∫ x, imaginaryPhaseQuadratic A b x * ‖formGraphValue 0 u x‖ ^ 2) -
        E * ‖formGraphValue 0 u‖ ^ 2 := by
  let f := formGraphValue 0 u
  let p (i : Fin 3) := shiftedFormGrad k i u
  let q (i : Fin 3) := (b i : ℂ) • f
  have hleft (i : Fin 3) :
      formGraphGrad 0 i u + conj (phaseWithImaginaryPart k b i) • f = p i - Complex.I • q i := by
    simp only [phaseWithImaginaryPart, p, q, f, shiftedFormGrad, map_add, map_mul, Complex.conj_ofReal,
      Complex.conj_I, add_apply, smul_apply]
    module
  have hright (i : Fin 3) :
      formGraphGrad 0 i u + phaseWithImaginaryPart k b i • f = p i + Complex.I • q i := by
    simp only [phaseWithImaginaryPart, p, q, f, shiftedFormGrad, add_apply, smul_apply]
    module
  have hkin := inner_formPencil_physical A hA 0 k u u
  rw [inner_formPencil] at hkin
  simp only [Complex.ofReal_zero, zero_mul, sub_zero] at hkin
  rw [inner_complexFormPencil]
  change ((∑ i, ∑ j, inner ℂ (formGraphGrad 0 i u + conj (phaseWithImaginaryPart k b i) • f)
    (fieldEntryCLM A hA i j (formGraphGrad 0 j u + phaseWithImaginaryPart k b j • f))) -
      (E : ℂ) * inner ℂ f f).re = _
  simp only [hleft, hright, Complex.sub_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    zero_mul, sub_zero]
  rw [realPart_of_hermitian_gradient_pairing _ (conjugate_inner_fieldEntry A hA hs)]
  rw [show (∑ i, ∑ j, inner ℂ (p i) (fieldEntryCLM A hA i j (p j))).re = _ from
    congrArg Complex.re hkin]
  have hnorm : (inner ℂ f f).re = ‖f‖ ^ 2 := (norm_sq_eq_re_inner (𝕜 := ℂ) f).symm
  rw [show (∑ i, ∑ j, inner ℂ (q i) (fieldEntryCLM A hA i j (q j))).re = _ from
    imaginaryPhase_mass_term A hA b f, hnorm]

/-- A pointwise upper bound on `bᵀ A b` gives the sharp Fourier quadratic
lower bound for every energy below the stated ceiling. -/
theorem complexFormPencil_realPart_ge_fourierWeight (A : Field) (hA : BoundedField A)
    (hs : ∀ x i j, A x i j = A x j i) {a B E h : ℝ} (hell : RealElliptic A a)
    (k b : Phase) (hB : ∀ x, imaginaryPhaseQuadratic A b x ≤ B) (hE : E ≤ h) (u : formGraph 0) :
    (∑' n, (a * modeWeight k n - B - h) * ‖mFourierCoeff (formGraphValue 0 u) n‖ ^ 2) ≤
      (inner ℂ u (complexFormPencil A hA E (phaseWithImaginaryPart k b) u)).re := by
  let v := formGraphEquiv k (formGraphShift 0 k u)
  let f := formGraphValue 0 u
  have hval : v.val = f := formGraphValue_shift 0 k u
  have hquad := weakForm_floor hA hell v
  rw [hval] at hquad
  have hder := (gradient_parseval k v.val v.grad v.grad_coeff).summable
  rw [hval] at hder
  have hmass := hasSum_sq_mFourierCoeff f
  have hsplit : (∑' n, (a * modeWeight k n - B - h) * ‖mFourierCoeff f n‖ ^ 2) =
      a * kinetic k (mFourierCoeff f) - (B + h) * ‖f‖ ^ 2 := by
    rw [← mass_eq_norm, mass, kinetic]
    simp_rw [sub_sub, sub_mul, mul_assoc]
    rw [Summable.tsum_sub (hder.mul_left a) (hmass.summable.mul_left (B + h)), tsum_mul_left, tsum_mul_left]
  have hfI : Integrable (fun x => ‖f x‖ ^ 2) :=
    (Lp.memLp f).integrable_norm_pow (by decide : 2 ≠ 0)
  have hM := integral_mono (imaginaryPhase_mass_integrable A hA b f) (hfI.const_mul B) fun x =>
    mul_le_mul_of_nonneg_right (hB x) (sq_nonneg ‖f x‖)
  have hf : (∫ x, ‖f x‖ ^ 2) = ‖f‖ ^ 2 := hmass.tsum_eq.symm.trans (mass_eq_norm f)
  rw [integral_const_mul, hf] at hM
  change (∑' n, (a * modeWeight k n - B - h) * ‖mFourierCoeff f n‖ ^ 2) ≤ _
  rw [hsplit, complexFormPencil_realPart_eq A hA hs]
  change a * kinetic k (mFourierCoeff f) - (B + h) * ‖f‖ ^ 2 ≤
    (weakForm A v v).re - (∫ x, imaginaryPhaseQuadratic A b x * ‖f x‖ ^ 2) - E * ‖f‖ ^ 2
  linarith [mul_le_mul_of_nonneg_right hE (sq_nonneg ‖f‖)]

/-- An upper ellipticity bound supplies the catalogue's choice of the scalar
imaginary-phase loss. -/
theorem imaginaryPhaseQuadratic_le_of_upper (A : Field) (b : Phase) {upper : ℝ}
    (hupper : ∀ x (v : Phase), ∑ i, ∑ j, A x i j * (v i * v j) ≤ upper * (∑ i, v i ^ 2))
    (x : Cell) : imaginaryPhaseQuadratic A b x ≤ upper * (∑ i, b i ^ 2) := by
  simpa only [imaginaryPhaseQuadratic, mul_comm ((b _) * (b _))] using hupper x b

/-- On the exterior graph the exact lower bound uses only the unobserved
Fourier labels. A positive diagonal weight therefore bounds the exterior form. -/
theorem complexExteriorCompression_weighted_floor (A : Field) (hA : BoundedField A)
    (hs : ∀ x i j, A x i j = A x j i) {a B E h : ℝ} (hell : RealElliptic A a)
    (k b : Phase) (hB : ∀ x, imaginaryPhaseQuadratic A b x ≤ B) (hE : E ≤ h)
    (S : Finset Index) (u : exteriorGraph 0 S) :
    (∑' n : {n : Index // n ∉ S},
      (a * modeWeight k n.1 - B - h) * ‖mFourierCoeff (formGraphValue 0 u.1) n.1‖ ^ 2) ≤
      (inner ℂ u (complexExteriorCompression A hA E (phaseWithImaginaryPart k b) S u)).re := by
  change _ ≤ (inner ℂ u ((exteriorGraph 0 S).orthogonalProjectionOnto
    (complexFormPencil A hA E (phaseWithImaginaryPart k b) u.1))).re
  rw [(exteriorGraph 0 S).inner_orthogonalProjectionOnto_eq_of_mem_left]
  have hf (n : Index) (hn : n ∈ S) : mFourierCoeff (formGraphValue 0 u.1) n = 0 :=
    (mem_exteriorGraph 0 S u.1).mp u.property n hn
  let f (n : Index) := (a * modeWeight k n - B - h) * ‖mFourierCoeff (formGraphValue 0 u.1) n‖ ^ 2
  change (∑' n : {n : Index // n ∉ S}, f n.1) ≤ _
  calc
    _ = ∑' n, Set.indicator {n : Index | n ∉ S} f n := tsum_subtype {n : Index | n ∉ S} f
    _ = ∑' n, f n := tsum_congr fun n => by
      by_cases hn : n ∈ S
      · simp [f, hn, hf n hn]
      · simp [hn]
    _ ≤ _ := complexFormPencil_realPart_ge_fourierWeight A hA hs hell k b hB hE u.1

end PeriodicAcoustic
