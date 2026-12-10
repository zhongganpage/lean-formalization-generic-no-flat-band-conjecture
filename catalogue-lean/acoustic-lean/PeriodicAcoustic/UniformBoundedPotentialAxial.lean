import PeriodicAcoustic.UniformMeasurableAxialPotentialCounting

/-! Uniform collision counts and clearance in the original energy for
a bounded real potential in ordinary mass. -/

noncomputable section

open Set Filter Module MeasureTheory UnitAddTorus
open scoped Topology InnerProductSpace ComplexConjugate ENat

namespace PeriodicAcoustic

attribute [local instance] circleHaarMeasureSpace

/-- Adding a scalar to the zero-order term shifts every weak physical
eigenvalue by the same scalar. -/
theorem presentWithPotential_shift_iff (A : Field) (W : CellL2 →L[ℂ] CellL2)
    (k : Phase) (E c : ℝ) :
    PresentWithPotential A (W + (c : ℂ) • (1 : CellL2 →L[ℂ] CellL2)) k (E+c) ↔
      PresentWithPotential A W k E := by
  constructor <;> rintro ⟨u,hu,h⟩ <;> refine ⟨u,hu,fun v => ?_⟩
  · have hv := h v
    simp only [add_apply,smul_apply,one_apply_eq_self,inner_add_right,inner_smul_right,Complex.ofReal_add] at hv
    linear_combination hv
  · have hv := h v
    simp only [add_apply,smul_apply,one_apply_eq_self,inner_add_right,inner_smul_right,Complex.ofReal_add]
    linear_combination hv

private theorem potential_inner_lower_bound (W : CellL2 →L[ℂ] CellL2) {V₀ : ℝ}
    (hV₀ : ‖W‖ ≤ V₀) (f : CellL2) : -(V₀*‖f‖^2) ≤ (inner ℂ f (W f)).re := by
  have hnorm := (norm_inner_le_norm (𝕜 := ℂ) f (W f)).trans
    (mul_le_mul_of_nonneg_left (W.le_opNorm f) (norm_nonneg _))
  have habs := (Complex.abs_re_le_norm (inner ℂ f (W f))).trans hnorm
  calc
    _ ≤ -(‖f‖ * (‖W‖*‖f‖)) := by
      apply neg_le_neg
      calc
        _ = ‖W‖*‖f‖^2 := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right hV₀ (sq_nonneg _)
    _ ≤ _ := (abs_le.mp habs).1

/-- One shift depending only on the common potential norm bound gives
floor one and a common norm bound on the shifted self-adjoint terms. -/
theorem common_shift_of_bounded_selfAdjoint_potential
    (W : CellL2 →L[ℂ] CellL2) (hWs : IsSelfAdjoint W) {V₀ : ℝ} (hV₀ : ‖W‖ ≤ V₀) :
    let W' := W + ((V₀+1 : ℝ) : ℂ) • (1 : CellL2 →L[ℂ] CellL2)
    IsSelfAdjoint W' ∧ ComplexCoercive W' 1 ∧ ‖W'‖ ≤ 2*V₀+1 := by
  let W' := W + ((V₀+1 : ℝ) : ℂ) • (1 : CellL2 →L[ℂ] CellL2)
  change IsSelfAdjoint W' ∧ ComplexCoercive W' 1 ∧ ‖W'‖ ≤ 2*V₀+1
  have hV : 0 ≤ V₀ := (norm_nonneg W).trans hV₀
  have hpos : 0 ≤ V₀+1 := by positivity
  refine ⟨ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mpr ?_,?_,?_⟩
  · intro u v
    have h : inner ℂ (W u) v = inner ℂ u (W v) := hWs.isSymmetric u v
    change inner ℂ (W' u) v = inner ℂ u (W' v)
    simp only [W',add_apply,smul_apply,one_apply_eq_self,inner_add_left,inner_add_right,
      inner_smul_left,inner_smul_right,Complex.conj_ofReal,h]
  · intro u
    have huNorm : (inner ℂ u u).re = ‖u‖^2 := (norm_sq_eq_re_inner (𝕜 := ℂ) u).symm
    simp only [W',add_apply,smul_apply,one_apply_eq_self,inner_add_right,inner_smul_right,
      Complex.add_re,Complex.re_ofReal_mul,one_mul,huNorm]
    linarith only [potential_inner_lower_bound W hV₀ u]
  · calc
      ‖W'‖ ≤ ‖W‖ + ‖((V₀+1 : ℝ) : ℂ) • (1 : CellL2 →L[ℂ] CellL2)‖ := norm_add_le _ _
      _ ≤ V₀ + (V₀+1) := by
        apply add_le_add hV₀
        rw [norm_smul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hpos]
        have hnorm : ‖(1 : CellL2 →L[ℂ] CellL2)‖ ≤ 1 := ContinuousLinearMap.norm_id_le
        simpa only [mul_one] using mul_le_mul_of_nonneg_left hnorm hpos
      _ = _ := by ring

/-- No real fibre has a weak eigenvalue below the negative of the common
potential norm bound when the principal part is nonnegative. -/
theorem presentWithPotential_lower_bound (A : Field) (hA : BoundedField A)
    (hell : RealElliptic A 0) (W : CellL2 →L[ℂ] CellL2) {V₀ : ℝ} (hV₀ : ‖W‖ ≤ V₀)
    (k : Phase) (E : ℝ) (hp : PresentWithPotential A W k E) : -V₀ ≤ E := by
  obtain ⟨u,hu,he⟩ := hp
  have h := congrArg Complex.re (he u)
  have huNorm : (inner ℂ u.val u.val).re = ‖u.val‖^2 := (norm_sq_eq_re_inner (𝕜 := ℂ) u.val).symm
  simp only [Complex.add_re,Complex.re_ofReal_mul,huNorm] at h
  have hWeak : 0 ≤ (weakForm A u u).re := by simpa only [zero_mul] using weakForm_floor hA hell u
  apply (mul_le_mul_iff_left₀ (sq_pos_of_pos (norm_pos_iff.mpr hu))).mp
  rw [neg_mul,← h]
  exact (potential_inner_lower_bound W hV₀ u.val).trans (le_add_of_nonneg_left hWeak)

/-- Weak spectral clearance for the original, unshifted potential. -/
def TwoPhasePotentialWindowClearance
    (A : Field) (W : CellL2 →L[ℂ] CellL2) (k l : Phase) (I : Set ℝ) (r : ℝ) : Prop :=
  ∀ E ∈ I, (∀ e, |e-E| < r → ¬ PresentWithPotential A W k e) ∨
    (∀ e, |e-E| < r → ¬ PresentWithPotential A W l e)

/-- The count and finite-list clearance for measurable axial bases with
an arbitrary bounded self-adjoint zero-order term in ordinary mass.
The energy window is measured before any reference shift. -/
theorem uniform_measurable_axial_count_and_clearance_with_bounded_potential
    (j : Fin 3) {a M V₀ s₀ s₁ H : ℝ}
    (ha : 0 < a) (hM : 0 ≤ M) (hV : 0 ≤ V₀) (hs₀ : 0 < s₀) (hH : 0 ≤ H) :
    ∃ N : ℕ, (∀ (A : Field) (_hA : BoundedField A) (W : CellL2 →L[ℂ] CellL2),
      (∀ x i l, A x i l = A x l i) → RealElliptic A a →
      (∀ i l, ∀ᵐ x : Cell ∂volume, |A x i l| ≤ M) →
      IsSelfAdjoint W → ‖W‖ ≤ V₀ →
      {s ∈ Icc s₀ s₁ | ∃ E ∈ Icc (-V₀) H, PresentWithPotential (affineField A (axialStiffnessField j) s) W 0 E ∧
        PresentWithPotential (affineField A (axialStiffnessField j) s) W (axialComparisonPhase j) E}.encard ≤ N) ∧
      ∀ F : Finset ℝ, (↑F : Set ℝ) ⊆ Icc s₀ s₁ → N < F.card →
        ∃ r > 0, ∀ (A : Field) (_hA : BoundedField A) (W : CellL2 →L[ℂ] CellL2),
          (∀ x i l, A x i l = A x l i) → RealElliptic A a →
          (∀ i l, ∀ᵐ x : Cell ∂volume, |A x i l| ≤ M) →
          IsSelfAdjoint W → ‖W‖ ≤ V₀ →
          ∃ s ∈ F, TwoPhasePotentialWindowClearance (affineField A (axialStiffnessField j) s) W
            0 (axialComparisonPhase j) (Icc (-V₀) H) r := by
  obtain ⟨N,hN,hclear⟩ := uniform_measurable_axial_potential_count_and_clearance_below j
    (W₀ := 2*V₀+1) (s₁ := s₁) ha hM hs₀ (add_nonneg hH hV)
  let Wshift (W : CellL2 →L[ℂ] CellL2) := W + ((V₀+1 : ℝ) : ℂ) • (1 : CellL2 →L[ℂ] CellL2)
  have hpShift (A : Field) (W : CellL2 →L[ℂ] CellL2) (k : Phase) (E : ℝ) :
      PresentWithPotential A (Wshift W) k ((E+V₀)+1) ↔ PresentWithPotential A W k E := by
    simpa only [add_assoc] using presentWithPotential_shift_iff A W k E (V₀+1)
  have heShift (E : ℝ) (hE : E ∈ Icc (-V₀) H) : E+V₀ ∈ Icc 0 (H+V₀) :=
    ⟨by linarith only [hE.1],add_le_add hE.2 (le_refl _)⟩
  refine ⟨N,?_,?_⟩
  · intro A hA W hAs hell hBound hWs hW
    obtain ⟨hsa,hco,hnorm⟩ := common_shift_of_bounded_selfAdjoint_potential W hWs hW
    refine (encard_le_encard ?_).trans (hN A hA (Wshift W) hAs hell hBound hsa hco hnorm)
    rintro s ⟨hs,E,hE,h₀,h₁⟩
    exact ⟨hs,E+V₀,heShift E hE,(hpShift _ _ 0 E).mpr h₀,(hpShift _ _ (axialComparisonPhase j) E).mpr h₁⟩
  · intro F hF hcard
    obtain ⟨r,hr,hradius⟩ := hclear F hF hcard
    refine ⟨r,hr,fun A hA W hAs hell hBound hWs hW => ?_⟩
    obtain ⟨hsa,hco,hnorm⟩ := common_shift_of_bounded_selfAdjoint_potential W hWs hW
    obtain ⟨s,hs,hsep⟩ := hradius A hA (Wshift W) hAs hell hBound hsa hco hnorm
    refine ⟨s,hs,fun E hE => ?_⟩
    have hdist (e : ℝ) (he : |e-E| < r) : |(e+V₀)-(E+V₀)| < r := by
      rwa [show (e+V₀)-(E+V₀)=e-E by ring]
    exact (hsep (E+V₀) (heShift E hE)).imp
      (fun hk e he hp => hk (e+V₀) (hdist e he) ((hpShift _ _ 0 e).mpr hp))
      (fun hl e he hp => hl (e+V₀) (hdist e he) ((hpShift _ _ (axialComparisonPhase j) e).mpr hp))

/-- Multiplication by an essentially bounded real periodic potential
is self-adjoint on the ordinary mass space. -/
theorem potentialOperator_isSelfAdjoint (V : Cell → ℝ) (hV : BoundedPotential V) :
    IsSelfAdjoint (potentialOperator V hV) := by
  apply ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mpr
  intro u v
  change inner ℂ (potentialOperator V hV u) v = inner ℂ u (potentialOperator V hV v)
  rw [← inner_conj_symm (potentialOperator V hV u) v,inner_potentialOperator,inner_potentialOperator,
    ← integral_conj]
  apply integral_congr_ae
  exact Eventually.of_forall fun x => by
    simp only [RCLike.inner_apply',map_mul,Complex.conj_ofReal,Complex.conj_conj]
    ring

/-- The essential bound of the real potential bounds its multiplication
operator in the ordinary mass space. -/
theorem potentialOperator_norm_le_of_ae_bound (V : Cell → ℝ) (hV : BoundedPotential V)
    {V₀ : ℝ} (h₀ : 0 ≤ V₀) (h : ∀ᵐ x : Cell ∂volume, |V x| ≤ V₀) :
    ‖potentialOperator V hV‖ ≤ V₀ := by
  apply ContinuousLinearMap.opNorm_le_bound _ h₀
  intro u
  apply Lp.norm_le_mul_norm_of_ae_le_mul
  filter_upwards [potentialOperator_ae V hV u,h] with x hx hv
  rw [hx,norm_mul,Complex.norm_real,Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_right hv (norm_nonneg _)

/-- The uniform collision count and finite-list clearance for the
physical multiplication operator of a real periodic potential. -/
theorem uniform_measurable_axial_count_and_clearance_with_real_potential
    (j : Fin 3) {a M V₀ s₀ s₁ H : ℝ}
    (ha : 0 < a) (hM : 0 ≤ M) (hV₀ : 0 ≤ V₀) (hs₀ : 0 < s₀) (hH : 0 ≤ H) :
    ∃ N : ℕ, (∀ (A : Field) (_hA : BoundedField A) (V : Cell → ℝ) (hV : BoundedPotential V),
      (∀ x i l, A x i l = A x l i) → RealElliptic A a →
      (∀ i l, ∀ᵐ x : Cell ∂volume, |A x i l| ≤ M) →
      (∀ᵐ x : Cell ∂volume, |V x| ≤ V₀) →
      {s ∈ Icc s₀ s₁ | ∃ E ∈ Icc (-V₀) H,
        PresentWithPotential (affineField A (axialStiffnessField j) s) (potentialOperator V hV) 0 E ∧
        PresentWithPotential (affineField A (axialStiffnessField j) s) (potentialOperator V hV)
          (axialComparisonPhase j) E}.encard ≤ N) ∧
      ∀ F : Finset ℝ, (↑F : Set ℝ) ⊆ Icc s₀ s₁ → N < F.card →
        ∃ r > 0, ∀ (A : Field) (_hA : BoundedField A) (V : Cell → ℝ) (hV : BoundedPotential V),
          (∀ x i l, A x i l = A x l i) → RealElliptic A a →
          (∀ i l, ∀ᵐ x : Cell ∂volume, |A x i l| ≤ M) →
          (∀ᵐ x : Cell ∂volume, |V x| ≤ V₀) →
          ∃ s ∈ F, TwoPhasePotentialWindowClearance (affineField A (axialStiffnessField j) s)
            (potentialOperator V hV) 0 (axialComparisonPhase j) (Icc (-V₀) H) r := by
  obtain ⟨N,hcount,hclear⟩ := uniform_measurable_axial_count_and_clearance_with_bounded_potential
    j (s₁ := s₁) ha hM hV₀ hs₀ hH
  refine ⟨N,?_,?_⟩
  · intro A hA V hV hAs hEll hBound hNorm
    exact hcount A hA (potentialOperator V hV) hAs hEll hBound
      (potentialOperator_isSelfAdjoint V hV) (potentialOperator_norm_le_of_ae_bound V hV hV₀ hNorm)
  · intro F hF hcard
    obtain ⟨r,hr,hsep⟩ := hclear F hF hcard
    refine ⟨r,hr,fun A hA V hV hAs hEll hBound hNorm => ?_⟩
    exact hsep A hA (potentialOperator V hV) hAs hEll hBound
      (potentialOperator_isSelfAdjoint V hV) (potentialOperator_norm_le_of_ae_bound V hV hV₀ hNorm)

end PeriodicAcoustic
