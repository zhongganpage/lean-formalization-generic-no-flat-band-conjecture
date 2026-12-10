import PeriodicAcoustic.Class97ReflectionDenominators
import PeriodicAcoustic.Class97FriedlanderGraph

/-! The physical graph pushforward and its finite Fourier certificate. -/

noncomputable section

open UnitAddTorus Set
open scoped Matrix BigOperators ContDiff ComplexConjugate

namespace PeriodicAcoustic.Class97

open Class31

private theorem finiteRealFourier_finset_sum {ι : Type*} (S : Finset ι) (f : ι → Cell → ℝ)
    (hf : ∀ i ∈ S, FiniteRealFourier (f i)) :
    FiniteRealFourier (fun x => ∑ i ∈ S, f i x) := by
  change FiniteComplexFourier (fun x => ((∑ i ∈ S, f i x : ℝ) : ℂ))
  simpa only [Complex.ofReal_sum] using
    FiniteComplexFourier.finset_sum S (fun i x => (f i x : ℂ))
      (fun i hi => FiniteComplexFourier.ofReal (hf i hi))

private theorem transverse_realCoordinateDeriv {ψ : Cell → ℝ} (hψ : TransverseFunction ψ)
    (i : Fin 3) : TransverseFunction (realCoordinateDeriv i ψ) := by
  intro x y h
  unfold realCoordinateDeriv
  congr 1
  funext t
  apply hψ
  intro j hj
  simp only [Pi.add_apply, h j hj]

private def axialReflectionMatrix : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.diagonal (reflectionSign 0)

private theorem reflect_shearFrame (a b : ℝ) :
    axialReflectionMatrix * shearFrame (-a) (-b) = shearFrame a b * axialReflectionMatrix := by
  unfold axialReflectionMatrix
  ext i j
  rw [Matrix.diagonal_mul, Matrix.mul_diagonal]
  fin_cases i <;> fin_cases j <;> simp [shearFrame, reflectionSign]

/-- Derivative of the graph map in its original coordinates. -/
def graphJacobian (ψ : Cell → ℝ) (x : Cell) : Matrix (Fin 3) (Fin 3) ℝ :=
  !![-1, realCoordinateDeriv 1 (fun y => 2 * ψ y) x, realCoordinateDeriv 2 (fun y => 2 * ψ y) x;
     0, 1, 0;
     0, 0, 1]

private theorem shearFrame_reflection_graphJacobian (ψ : Cell → ℝ) (x : Cell) :
    shearFrame (realCoordinateDeriv 1 ψ x + realCoordinateDeriv 1 ψ x)
      (realCoordinateDeriv 2 ψ x + realCoordinateDeriv 2 ψ x) * axialReflectionMatrix =
      graphJacobian ψ x := by
  have hdouble (i : Fin 3) : realCoordinateDeriv i (fun y => 2 * ψ y) x =
      realCoordinateDeriv i ψ x + realCoordinateDeriv i ψ x := by
    unfold realCoordinateDeriv
    rw [deriv_const_mul_field, two_mul]
  unfold axialReflectionMatrix
  ext i j
  rw [Matrix.mul_diagonal]
  fin_cases i <;> fin_cases j <;> simp [shearFrame, reflectionSign, graphJacobian, hdouble]

/-- The spectral conjugation uses the same pointwise tensor as the graph
pushforward in the source. -/
theorem graphReflectTensor_jacobian {ψ : Cell → ℝ} (hψ : TransverseFunction ψ)
    (A : Field) (x : Cell) :
    fieldMatrix (graphReflectTensor ψ A) x =
      graphJacobian ψ x * fieldMatrix A (graphMirror ψ x) * (graphJacobian ψ x)ᵀ := by
  let y := displacementMap (shearDisplacement (-ψ)) x
  let z := coordinateReflection 0 y
  let U := fieldMatrix (displacementMatrix (shearDisplacement ψ)) x
  let V := fieldMatrix (displacementMatrix (shearDisplacement (-ψ))) z
  let F := fieldMatrix A (graphMirror ψ x)
  let R := axialReflectionMatrix
  have hRef (B : Field) : fieldMatrix (axialReflectTensor B) y = R * fieldMatrix B z * Rᵀ := by
    unfold R axialReflectionMatrix
    rw [Matrix.diagonal_transpose]
    ext i j
    rw [Matrix.mul_diagonal, Matrix.diagonal_mul]
    rfl
  have hz (l : Fin 3) (hl : l ≠ 0) : z l = x l := by
    simp [z, y, coordinateReflection, displacementMap, shearDisplacement, torusProjection, hl]
  have hneg : TransverseFunction (-ψ) := fun a b h => congrArg Neg.neg (hψ a b h)
  have hD (l : Fin 3) : realCoordinateDeriv l (-ψ) z = -realCoordinateDeriv l ψ x := by
    rw [show realCoordinateDeriv l (-ψ) z = -realCoordinateDeriv l ψ z from deriv.neg,
      transverse_realCoordinateDeriv hψ l z x hz]
  have hJ : U * R * V = graphJacobian ψ x := by
    have hU : U = shearFrame (realCoordinateDeriv 1 ψ x) (realCoordinateDeriv 2 ψ x) :=
      shearMatrix hψ x
    have hV : V = shearFrame (realCoordinateDeriv 1 (-ψ) z) (realCoordinateDeriv 2 (-ψ) z) :=
      shearMatrix hneg z
    rw [hU, hV, hD 1, hD 2, Matrix.mul_assoc, reflect_shearFrame,
      ← Matrix.mul_assoc, shearFrame_mul, shearFrame_reflection_graphJacobian]
  change U * fieldMatrix (axialReflectTensor (shearPullbackField (-ψ) A)) y * Uᵀ =
    graphJacobian ψ x * F * (graphJacobian ψ x)ᵀ
  calc
    _ = U * (R * (V * F * Vᵀ) * Rᵀ) * Uᵀ := by
      have hShear : fieldMatrix (shearPullbackField (-ψ) A) z = V * F * Vᵀ := by
        change V * fieldMatrix A (displacementMap (shearDisplacement (-(-ψ))) z) * Vᵀ = _
        rw [neg_neg]
        rfl
      have hh := hRef (shearPullbackField (-ψ) A)
      rw [hShear] at hh
      exact congrArg (fun C : Matrix (Fin 3) (Fin 3) ℝ => U * C * Uᵀ) hh
    _ = (U * R * V) * F * (U * R * V)ᵀ := by
      simp only [Matrix.transpose_mul, Matrix.mul_assoc]
    _ = _ := congrArg (fun J : Matrix (Fin 3) (Fin 3) ℝ => J * F * Jᵀ) hJ

private theorem finiteRealFourier_pow {f : Cell → ℝ} (hf : FiniteRealFourier f) (n : ℕ) :
    FiniteRealFourier (fun x => (f x)^n) := by
  induction n with
  | zero => simpa only [pow_zero] using FiniteRealFourier.const 1
  | succ n ih => simpa only [pow_succ] using ih.mul hf

theorem trigTensor_field_finiteRealFourier (A : TrigTensor) (i j : Fin 3) :
    FiniteRealFourier (fun x => A.field x i j) := by
  change FiniteComplexFourier (fun x => (A.field x i j : ℂ))
  have hTerm (n : Index) (c : ℂ) := (FiniteComplexFourier.constant c).mul
    (FiniteComplexFourier.character n)
  have hSum := FiniteComplexFourier.finset_sum A.frequencies
    (fun n x => A.amplitude n i j * mFourier n x + conj (A.amplitude n i j) * mFourier (-n) x)
    (fun n _ => (hTerm n (A.amplitude n i j)).add (hTerm (-n) (conj (A.amplitude n i j))))
  have he (x : Cell) : (A.field x i j : ℂ) =
      (A.background i j : ℂ) +
        ∑ n ∈ A.frequencies, (A.amplitude n i j * mFourier n x +
          conj (A.amplitude n i j) * mFourier (-n) x) := by
    simpa only [mFourier_zero, ContinuousMap.one_apply, mul_one, add_zero] using A.field_mul_mode i j 0 x
  simpa only [he] using (FiniteComplexFourier.constant _).add hSum

theorem finite_cleared_graphMirror_seed_entry {ψ : Cell → ℝ} (hψ : TransverseFunction ψ)
    {P : Cell → ℂ} (hP : FiniteComplexFourier P) (hNZ : ∀ x, P x ≠ 0)
    (hPhase : ∀ x, fourier 1 ((2 * ψ x : ℝ) : UnitAddCircle) = conj (P x) / P x)
    (A : TrigTensor) (i j : Fin 3) {U V : Cell → ℝ}
    (hU : FiniteRealFourier (fun x => ‖P x‖^2 * U x))
    (hV : FiniteRealFourier (fun x => ‖P x‖^2 * V x))
    {M : ℕ} (hM : 2 ≤ M)
    (hfreq : ∀ n ∈ A.frequencies, (n 0).natAbs + 2 ≤ M) :
    FiniteRealFourier (fun x => (‖P x‖^2)^M * A.field (graphMirror ψ x) i j * U x * V x) := by
  have h := finite_cleared_graphMirror_seed hψ hP hNZ hPhase A (M := M - 2)
    (fun n hn => by have h := hfreq n hn; omega) i j
  have he (x : Cell) : (‖P x‖^2)^M * A.field (graphMirror ψ x) i j * U x * V x =
      ((‖P x‖^2)^(M-2) * A.field (graphMirror ψ x) i j) * (‖P x‖^2 * U x) * (‖P x‖^2 * V x) := by
    nth_rw 1 [← Nat.sub_add_cancel hM]
    rw [pow_add]
    ring
  simpa only [he] using (h.mul hU).mul hV

/-- The actual graph symmetrization has finite Fourier support at the source
exponent, including both Jacobian factors. -/
theorem graphSymmetrize_finiteFourier_of_denominator
    (ψ : Cell → ℝ) (hψ : TransverseFunction ψ)
    (hg : SmoothPeriodicScalar (fun x => ((2 * ψ x : ℝ) : ℂ)))
    (P : Cell → ℂ) (hTrans : TransverseFunction P) (hP : FiniteComplexFourier P)
    (hNZ : ∀ x, P x ≠ 0)
    (hPhase : ∀ x, fourier 1 ((2 * ψ x : ℝ) : UnitAddCircle) = conj (P x) / P x)
    (A : TrigTensor) {M : ℕ} (hM : 2 ≤ M)
    (hfreq : ∀ n ∈ A.frequencies, (n 0).natAbs + 2 ≤ M) (i j : Fin 3) :
    FiniteRealFourier (fun x => graphSymmetrize ψ (fun x => (‖P x‖ ^ 2)^M) A.field x i j) := by
  let Q (x : Cell) := ‖P x‖^2
  have hQ : FiniteRealFourier Q := normSquared_finiteRealFourier hP
  have hQTrans : TransverseFunction (fun x => Q x^M) :=
    fun x y h => congrArg (fun p : ℂ => (‖p‖^2)^M) (hTrans x y h)
  have hQJ (i j : Fin 3) : FiniteRealFourier (fun x => Q x * graphJacobian ψ x i j) := by
    have h1 := cleared_graph_coordinate_derivative_finiteRealFourier P (fun x => 2*ψ x)
      hP hP.smooth hg hNZ hPhase 1
    have h2 := cleared_graph_coordinate_derivative_finiteRealFourier P (fun x => 2*ψ x)
      hP hP.smooth hg hNZ hPhase 2
    fin_cases i <;> fin_cases j <;> simp [graphJacobian] <;>
      first | exact hQ.neg | exact h1 | exact h2 | exact hQ | exact FiniteRealFourier.const 0
  have hDirect := (finiteRealFourier_pow hQ M).mul (trigTensor_field_finiteRealFourier A i j)
  have hMirror : FiniteRealFourier (fun x => Q x^M * graphReflectTensor ψ A.field x i j) := by
    have he (x : Cell) : Q x^M * graphReflectTensor ψ A.field x i j =
        ∑ l, ∑ m, Q x^M * A.field (graphMirror ψ x) l m *
          graphJacobian ψ x i l * graphJacobian ψ x j m := by
      have h := congrFun (congrFun (graphReflectTensor_jacobian hψ A.field x) i) j
      rw [shear_sum_congruence] at h
      change graphReflectTensor ψ A.field x i j = _ at h
      rw [h, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro l _
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro m _
      ring
    simp_rw [he]
    apply finiteRealFourier_finset_sum
    intro l _
    apply finiteRealFourier_finset_sum
    intro m _
    exact finite_cleared_graphMirror_seed_entry hψ hP hNZ hPhase A l m
      (hQJ i l) (hQJ j m) hM hfreq
  change FiniteRealFourier (fun x => graphSymmetrize ψ (fun y => Q y ^ M) A.field x i j)
  simp_rw [graphSymmetrize_eq_seed_plus_reflected hψ hQTrans A.field, mul_add]
  exact hDirect.add hMirror

theorem graphFourier_elliptic_noFlat_from_reflection
    (friedlander : Class03.FriedlanderReflectionTheorem)
    (ψ : Cell → ℝ) (hψ : TransverseFunction ψ)
    (hg : SmoothPeriodicScalar (fun x => ((2 * ψ x : ℝ) : ℂ)))
    (P : Cell → ℂ) (hTrans : TransverseFunction P) (hP : FiniteComplexFourier P)
    (hNZ : ∀ x, P x ≠ 0)
    (hPhase : ∀ x, fourier 1 ((2 * ψ x : ℝ) : UnitAddCircle) = conj (P x) / P x)
    (A : TrigTensor) {M : ℕ} (hM : 2 ≤ M)
    (hfreq : ∀ n ∈ A.frequencies, (n 0).natAbs + 2 ≤ M)
    {a : ℝ} (ha : 0 < a) (hell : RealElliptic A.field a) :
    let B := graphSymmetrize ψ (fun x => (‖P x‖^2)^M) A.field
    (∀ i j, FiniteRealFourier (fun x => B x i j)) ∧
    (∃ b > 0, RealElliptic B b) ∧ NoFlatOn B univ := by
  let Q (x : Cell) := (‖P x‖^2)^M
  have hQt : TransverseFunction Q :=
    fun x y h => congrArg (fun p : ℂ => (‖p‖^2)^M) (hTrans x y h)
  have hQf : FiniteRealFourier Q := finiteRealFourier_pow (normSquared_finiteRealFourier hP) M
  have hQs := (FiniteComplexFourier.ofReal hQf).smooth
  have hQ : ContDiff ℝ ∞ (Q ∘ torusProjection) :=
    Complex.reCLM.contDiff.comp hQs
  have hψs : ContDiff ℝ ∞ (ψ ∘ torusProjection) := by
    have h := Complex.reCLM.contDiff.comp hg
    have h' := (contDiff_const (c := (1/2 : ℝ))).mul h
    have he : (fun x : Phase =>
        (1/2) * Complex.reCLM (((2 * ψ (torusProjection x) : ℝ) : ℂ))) =
        ψ ∘ torusProjection := by
      funext x
      simp only [Complex.reCLM_apply, Complex.ofReal_re, Function.comp_apply]
      ring
    rw [← he]
    exact h'
  obtain ⟨x₀, _, hx₀⟩ := isCompact_univ.exists_isMinOn
    (univ_nonempty : (univ : Set Cell).Nonempty) ((hP.smooth.continuous.norm.pow 2).pow M).continuousOn
  have hpos (x : Cell) : Q x₀ ≤ Q x := hx₀ (mem_univ x)
  have hq : 0 < Q x₀ := pow_pos (pow_pos (norm_pos_iff.mpr (hNZ x₀)) _) _
  have hAs (i j : Fin 3) : ContDiff ℝ ∞ (fun x => A.field (torusProjection x) i j) :=
    Complex.reCLM.contDiff.comp (FiniteComplexFourier.ofReal (trigTensor_field_finiteRealFourier A i j)).smooth
  refine ⟨fun i j => graphSymmetrize_finiteFourier_of_denominator ψ hψ hg P hTrans hP
    hNZ hPhase A hM hfreq i j, graphSymmetrize_elliptic hψ hψs ha hq hpos hell, ?_⟩
  exact graphSymmetrize_noFlat_from_reflection friedlander ψ Q A.field hψ hQt hψs hQ hAs
    A.field_symmetric ha hq hpos hell

end PeriodicAcoustic.Class97
