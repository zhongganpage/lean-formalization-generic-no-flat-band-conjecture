import PeriodicAcoustic.FormPencil
import PeriodicAcoustic.ExteriorInverse

/-! Uniform high-mode coercivity estimates for the complex phase pencil. -/

noncomputable section

open UnitAddTorus
open scoped InnerProductSpace BigOperators ComplexConjugate

namespace PeriodicAcoustic

attribute [local instance] circleHaarMeasureSpace

/-- The three lower-order terms in one complex phase matrix entry. -/
def complexPhaseMixedEntry {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (M : H →L[ℂ] H) (x y v : H) (zi zj : ℂ) : ℂ :=
  zj * inner ℂ x (M v) + zi * inner ℂ v (M y) + (zi*zj) * inner ℂ v (M v)

private theorem mixedEntry_bound {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (M : H →L[ℂ] H) (x y v : H) (zi zj : ℂ) {R d N : ℝ}
    (hi : ‖zi‖ ≤ R) (hj : ‖zj‖ ≤ R) (hx : ‖x‖ ≤ N) (hy : ‖y‖ ≤ N)
    (hv : ‖v‖ ≤ d*N) :
    ‖complexPhaseMixedEntry M x y v zi zj‖ ≤ ‖M‖ * ((2*R*d + R^2*d^2)*N^2) := by
  have h (c : ℂ) (f g : H) (C F G : ℝ) (hc : ‖c‖ ≤ C) (hf : ‖f‖ ≤ F) (hg : ‖g‖ ≤ G) :
      ‖c * inner ℂ f (M g)‖ ≤ C * (F * (‖M‖ * G)) := by
    rw [norm_mul]
    apply mul_le_mul hc _ (norm_nonneg _) ((norm_nonneg _).trans hc)
    apply (norm_inner_le_norm _ _).trans
    exact mul_le_mul hf ((M.le_opNorm _).trans (mul_le_mul_of_nonneg_left hg (norm_nonneg _)))
      (norm_nonneg _) ((norm_nonneg _).trans hf)
  have hij : ‖zi*zj‖ ≤ R*R := by
    rw [norm_mul]
    exact mul_le_mul hi hj (norm_nonneg _) ((norm_nonneg _).trans hi)
  unfold complexPhaseMixedEntry
  apply (norm_add_le _ _).trans
  apply (add_le_add (norm_add_le _ _) le_rfl).trans
  apply (add_le_add (add_le_add (h _ _ _ _ _ _ hj hx hv) (h _ _ _ _ _ _ hi hv hy))
    (h _ _ _ _ _ _ hij hv hv)).trans_eq
  ring

private abbrev MEntry (A : Field) (hA : BoundedField A) := fieldEntryCLM A hA

/-- The coefficient norm used in the uniform correction estimate. -/
def tensorNormSum (A : Field) (hA : BoundedField A) : ℝ :=
  ∑ i, ∑ j, ‖fieldEntryCLM A hA i j‖

/-- In the weak complex-phase form the test gradient uses the conjugate
phase. Antilinearity of the first inner-product argument then produces a
polynomial in z in both gradient factors. -/
theorem inner_complexFormPencil (A : Field) (hA : BoundedField A) (E : ℝ)
    (z : Fin 3 → ℂ) (v u : formGraph 0) :
    inner ℂ v (complexFormPencil A hA E z u) =
      (∑ i, ∑ j, inner ℂ
        (formGraphGrad 0 i v + conj (z i) • formGraphValue 0 v)
        (fieldEntryCLM A hA i j (formGraphGrad 0 j u + z j • formGraphValue 0 u))) -
        (E : ℂ) * inner ℂ (formGraphValue 0 v) (formGraphValue 0 u) := by
  let G := formGraphGrad (0 : Phase)
  let V := formGraphValue (0 : Phase)
  let M := MEntry A hA
  let atom (P Q : formGraph 0 →L[ℂ] CellL2) (m : CellL2 →L[ℂ] CellL2) :=
    P.adjoint.comp (m.comp Q)
  change inner ℂ v (((∑ i, ∑ j, (atom (G i) (G j) (M i j) +
    z j • atom (G i) V (M i j) + z i • atom V (G j) (M i j) +
    (z i*z j) • atom V V (M i j))) - (E : ℂ) • V.adjoint.comp V) u) = _
  have h₁ (c : ℂ) (w : formGraph 0) : inner ℂ v (c • w) = c * inner ℂ v w :=
    inner_smul_right v w c
  have h₂ (x y : CellL2) (c : ℂ) : inner ℂ x (c • y) = c * inner ℂ x y := inner_smul_right x y c
  have h₃ (x y : CellL2) (c : ℂ) : inner ℂ (c • x) y = conj c * inner ℂ x y := inner_smul_left x y c
  simp only [sum_apply, sub_apply, add_apply, smul_apply, inner_sub_right, inner_sum, inner_add_right,
    h₁, atom, ContinuousLinearMap.comp_apply, ContinuousLinearMap.adjoint_inner_right, G,V,M,MEntry,
    map_add, map_smul, inner_add_left, h₂, h₃, Complex.conj_conj, mul_add, mul_assoc]
  congr 1
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

theorem complexFormPencil_diagonal_difference (A : Field) (hA : BoundedField A) (E : ℝ)
    (z : Fin 3 → ℂ) (u : formGraph 0) :
    inner ℂ u (complexFormPencil A hA E z u) - inner ℂ u (formPencil A hA E 0 u) =
      ∑ i, ∑ j, complexPhaseMixedEntry (fieldEntryCLM A hA i j) (formGraphGrad 0 i u)
        (formGraphGrad 0 j u) (formGraphValue 0 u) (z i) (z j) := by
  let G := formGraphGrad (0 : Phase)
  let V := formGraphValue (0 : Phase)
  let M := MEntry A hA
  let atom (P Q : formGraph 0 →L[ℂ] CellL2) (m : CellL2 →L[ℂ] CellL2) :=
    P.adjoint.comp (m.comp Q)
  change inner ℂ u (((∑ i, ∑ j, (atom (G i) (G j) (M i j) +
    z j • atom (G i) V (M i j) + z i • atom V (G j) (M i j) +
    (z i*z j) • atom V V (M i j))) - (E : ℂ) • V.adjoint.comp V) u) - _ = _
  rw [inner_formPencil]
  have hsmul (c : ℂ) (v : formGraph 0) : inner ℂ u (c • v) = c * inner ℂ u v :=
    inner_smul_right u v c
  simp only [shiftedFormGrad, Pi.zero_apply, Complex.ofReal_zero, zero_smul, add_zero,
    sum_apply, sub_apply, add_apply, smul_apply, inner_sub_right, inner_sum, inner_add_right,
    hsmul, atom, ContinuousLinearMap.comp_apply, ContinuousLinearMap.adjoint_inner_right,
    G, V, M, MEntry, complexPhaseMixedEntry, Finset.sum_add_distrib]
  abel

/-- If the value is small compared with the graph norm, the entire complex
phase correction has a uniform relative bound on the coordinate polydisc. -/
theorem complexFormPencil_error_le (A : Field) (hA : BoundedField A) (E : ℝ)
    (z : Fin 3 → ℂ) {R d : ℝ} (hz : ∀ i, ‖z i‖ ≤ R) (u : formGraph 0)
    (hv : ‖formGraphValue 0 u‖ ≤ d*‖u‖) :
    ‖inner ℂ u (complexFormPencil A hA E z u) - inner ℂ u (formPencil A hA E 0 u)‖ ≤
      tensorNormSum A hA * ((2*R*d + R^2*d^2)*‖u‖^2) := by
  have hgrad (i : Fin 3) : ‖formGraphGrad 0 i u‖ ≤ ‖u‖ := by
    apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    rw [formGraph_norm_sq]
    exact (Finset.single_le_sum (fun j _ => sq_nonneg ‖(formGraphEquiv 0 u).grad j‖)
      (Finset.mem_univ i)).trans (le_add_of_nonneg_left (sq_nonneg _))
  rw [complexFormPencil_diagonal_difference, tensorNormSum, Finset.sum_mul]
  apply (norm_sum_le ..).trans
  apply Finset.sum_le_sum
  intro i _
  rw [Finset.sum_mul]
  apply (norm_sum_le ..).trans
  apply Finset.sum_le_sum
  intro j _
  exact mixedEntry_bound _ _ _ _ _ _ (hz i) (hz j) (hgrad i) (hgrad j) hv

private theorem exists_zero_exterior_floor (w : ℝ) (hw : 0 ≤ w) :
    ∃ K : ℕ, ∀ n ∉ modeCube K, w ≤ modeWeight 0 n := by
  obtain ⟨K, hK⟩ := exists_nat_gt (Real.sqrt w)
  have h₁ : 1 ≤ 2 * Real.pi := by linarith [Real.two_le_pi]
  have h₂ := mul_le_mul_of_nonneg_right h₁ (show 0 ≤ (K : ℝ)+1/2 by positivity)
  have h₃ : Real.sqrt w ≤ 2 * Real.pi * ((K : ℝ)+1/2) := by linarith
  refine ⟨K, fun n hn => ?_⟩
  apply le_trans _ (outside_modeCube_floor K 0 (by simp [Real.pi_nonneg]) n hn)
  simpa only [Real.sq_sqrt hw] using
    (sq_le_sq₀ (Real.sqrt_nonneg w) (show 0 ≤ 2*Real.pi*((K : ℝ)+1/2) by positivity)).mpr h₃

private theorem graph_energy (u : formGraph 0) :
    ‖u‖^2 = ‖(formGraphEquiv 0 u).val‖^2 + kinetic 0 (mFourierCoeff (formGraphEquiv 0 u).val) := by
  let f := formGraphEquiv 0 u
  rw [formGraph_norm_sq]
  congr 1
  change (∑ i, ‖f.grad i‖^2) = kinetic 0 (mFourierCoeff f.val)
  rw [kinetic, (gradient_parseval 0 f.val f.grad f.grad_coeff).tsum_eq]
  exact Finset.sum_congr rfl fun i _ => (mass_eq_norm (f.grad i)).symm.trans (mass_fourierCoeff _)

private theorem at_zero_form (A : Field) (hA : BoundedField A) (E : ℝ) (u : formGraph 0) :
    (inner ℂ u (formPencil A hA E 0 u)).re =
      (weakForm A (formGraphEquiv 0 u) (formGraphEquiv 0 u)).re -
        E*‖(formGraphEquiv 0 u).val‖^2 := by
  rw [inner_formPencil, weakForm_eq_fieldEntryCLM A hA]
  simp only [shiftedFormGrad, Pi.zero_apply, Complex.ofReal_zero, zero_smul, add_zero,
    Complex.sub_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
  have hh : (inner ℂ (formGraphValue 0 u) (formGraphValue 0 u)).re = ‖formGraphValue 0 u‖^2 :=
    (norm_sq_eq_re_inner (𝕜 := ℂ) _).symm
  rw [hh]
  rfl

/-- A single cube gives coercivity at every complex phase in a prescribed
coordinate polydisc and every energy below a prescribed ceiling. -/
theorem exists_uniform_complex_exterior_cube (A : Field) (hA : BoundedField A) (a : ℝ)
    (ha : 0 < a) (hell : RealElliptic A a) (B R : ℝ) :
    ∃ K : ℕ, ∀ z : Fin 3 → ℂ, (∀ i, ‖z i‖ ≤ R) → ∀ E ≤ B,
      ∀ u : exteriorGraph 0 (modeCube K), a/4 * ‖u‖^2 ≤
        (inner ℂ u.1 (complexFormPencil A hA E z u.1)).re := by
  let C := tensorNormSum A hA
  let err (t : ℝ) := C * (2*R*t + R^2*t^2)
  have hcont : ContinuousAt err 0 := by dsimp [err]; fun_prop
  obtain ⟨d₀, hd₀, hball⟩ := Metric.continuousAt_iff.mp hcont (a/4) (by positivity)
  let d := d₀/2
  have hd : 0 < d := half_pos hd₀
  have hsmall : err d ≤ a/4 := by
    have hdist : dist d 0 < d₀ := by rw [Real.dist_eq, sub_zero, abs_of_pos hd]; dsimp [d]; linarith
    have h := hball hdist
    have he0 : err 0 = 0 := by simp [err]
    rw [Real.dist_eq, he0, sub_zero] at h
    exact (le_abs_self _).trans h.le
  let w := max (d⁻¹^2) ((B + a/2)/(a/2))
  have hw : 0 ≤ w := (sq_nonneg _).trans (le_max_left _ _)
  obtain ⟨K, hK⟩ := exists_zero_exterior_floor w hw
  refine ⟨K, fun z hz E hE u => ?_⟩
  let f := formGraphEquiv 0 u.1
  have hSupp : ExteriorModes (modeCube K) f := (mem_exteriorGraph 0 _ _).mp u.property
  have hnorm := graph_energy u.1
  change ‖u.1‖^2 = ‖f.val‖^2 + kinetic 0 (mFourierCoeff f.val) at hnorm
  have hweight := kinetic_floor_on_exterior _ hK f hSupp
  have hV : ‖f.val‖ ≤ d*‖u.1‖ := by
    have hV' : d⁻¹^2 * ‖f.val‖^2 ≤ ‖u.1‖^2 :=
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (sq_nonneg _)).trans
        (hweight.trans (by linarith [sq_nonneg ‖f.val‖]))
    rw [← mul_pow] at hV'
    have hl := (sq_le_sq₀ (mul_nonneg (inv_pos.mpr hd).le (norm_nonneg _)) (norm_nonneg _)).mp hV'
    rwa [inv_mul_le_iff₀ hd] at hl
  have hReal := exterior_graph_coercivity (E := E) (c := a/2) hA hell _ hK
    (by linarith) (by
      have h := (div_le_iff₀ (half_pos ha)).mp (le_max_right (d⁻¹^2) ((B+a/2)/(a/2)))
      dsimp [w]
      nlinarith only [h, hE]) f hSupp
  have hBase : a/2 * ‖u.1‖^2 ≤ (inner ℂ u.1 (formPencil A hA E 0 u.1)).re := by
    rw [hnorm, at_zero_form]
    exact hReal
  have hCorr := complexFormPencil_error_le A hA E z hz u.1 (d := d) hV
  rw [← mul_assoc] at hCorr
  have hlower := (Complex.abs_re_le_norm _).trans hCorr
  rw [Complex.sub_re, abs_le] at hlower
  have her := mul_le_mul_of_nonneg_right hsmall (sq_nonneg ‖u.1‖)
  dsimp only [err, C] at her
  change a/4 * ‖u.1‖^2 ≤ _
  linarith [hlower.1]

/-- The high Fourier block of the complex phase pencil on the fixed graph. -/
def complexExteriorCompression (A : Field) (hA : BoundedField A) (E : ℝ)
    (z : Fin 3 → ℂ) (S : Finset Index) : exteriorGraph 0 S →L[ℂ] exteriorGraph 0 S :=
  (exteriorGraph 0 S).orthogonalProjectionOnto.comp
    ((complexFormPencil A hA E z).comp (exteriorGraph 0 S).subtypeL)

theorem exists_uniform_isUnit_complexExteriorCompression (A : Field) (hA : BoundedField A)
    (a : ℝ) (ha : 0 < a) (hell : RealElliptic A a) (B R : ℝ) :
    ∃ K : ℕ, ∀ z : Fin 3 → ℂ, (∀ i, ‖z i‖ ≤ R) → ∀ E ≤ B,
      IsUnit (complexExteriorCompression A hA E z (modeCube K)) := by
  obtain ⟨K, hK⟩ := exists_uniform_complex_exterior_cube A hA a ha hell B R
  refine ⟨K, fun z hz E hE => ?_⟩
  have h : ComplexCoercive (H := exteriorGraph 0 (modeCube K))
      (complexExteriorCompression A hA E z (modeCube K)) (a/4) := by
    intro u
    change _ ≤ (inner ℂ u ((exteriorGraph 0 (modeCube K)).orthogonalProjectionOnto _)).re
    rw [(exteriorGraph 0 (modeCube K)).inner_orthogonalProjectionOnto_eq_of_mem_left]
    exact hK z hz E hE u
  exact ⟨(h.equiv (by positivity)).toUnit, rfl⟩

end PeriodicAcoustic
