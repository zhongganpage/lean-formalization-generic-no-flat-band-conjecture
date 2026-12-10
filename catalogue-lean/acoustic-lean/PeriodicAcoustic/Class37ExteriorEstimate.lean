import PeriodicAcoustic.Class37FiniteOuterEstimate
import PeriodicAcoustic.Class37AxialBandDensity

/-! The finite-degree signed exterior estimate on the full physical weak
graph, obtained by axial cutoff density. -/

noncomputable section

open Filter Set UnitAddTorus
open scoped ComplexConjugate InnerProductSpace

namespace PeriodicAcoustic.Class37

open Class31 Class43

attribute [local instance] circleHaarMeasureSpace

/-- A same-sign lower bound on every finite axial cutoff gives the
one-sign estimate on the entire weak graph. -/
theorem axial_anticommutator_lower_of_support {α : Cell → ℝ} (hα : Continuous α)
    {a : ℝ} (ha : ∀ x, a ≤ α x) {M N : ℕ} (hdegree : AxialProfileDegree M α)
    (σ : ℝ) {S : Set ℤ} (houter : ∀ r ∈ S, N+1 ≤ r.natAbs)
    (hsign : ∀ r ∈ S, σ*axialLabelMomentum r = |axialLabelMomentum r|)
    (hbudget : 0 ≤ 2*a - ‖axialProfileMultiplier α hα‖*finiteAxialWeightError M N)
    {u : formGraph 0} (hu : AxialL2SupportedOn S (formGraphValue 0 u)) :
    (2*a-‖axialProfileMultiplier α hα‖*finiteAxialWeightError M N)*(2*Real.pi*((N : ℝ)+1))*
      ‖formGraphValue 0 u‖^2 ≤
      σ*((inner ℂ (formGraphGrad 0 0 u) (axialProfileMultiplier α hα (formGraphValue 0 u))).re +
        (inner ℂ (formGraphValue 0 u) (axialProfileMultiplier α hα (formGraphGrad 0 0 u))).re) := by
  classical
  let T := axialProfileMultiplier α hα
  let cst := (2*a-‖T‖*finiteAxialWeightError M N)*(2*Real.pi*((N : ℝ)+1))
  let f (v : formGraph 0) := cst*‖formGraphValue 0 v‖^2
  let g (v : formGraph 0) := σ*((inner ℂ (formGraphGrad 0 0 v) (T (formGraphValue 0 v))).re +
      (inner ℂ (formGraphValue 0 v) (T (formGraphGrad 0 0 v))).re)
  have hf : Continuous f := continuous_const.mul ((formGraphValue 0).continuous.norm.pow 2)
  have hg : Continuous g := by
    unfold g
    exact continuous_const.mul ((Complex.continuous_re.comp ((formGraphGrad 0 0).continuous.inner
      (T.continuous.comp (formGraphValue 0).continuous))).add
      (Complex.continuous_re.comp ((formGraphValue 0).continuous.inner (T.continuous.comp (formGraphGrad 0 0).continuous))))
  apply le_of_axialBandGraphProjection_le u hf.continuousAt hg.continuousAt
  intro K
  let J := (Finset.Icc (-(K : ℤ)) (K : ℤ)).filter (· ∈ S)
  have hJ (r : ℤ) : r ∈ J ↔ r ∈ Set.Icc (-(K : ℤ)) (K : ℤ) ∩ S := by
    simp [J]
  have hSupp : AxialL2SupportedOn (J : Set ℤ) (formGraphValue 0 (axialBandGraphProjection K u)) := by
    intro n hn
    exact axialBandGraphProjection_axialSupport_inter K hu n (fun h => hn ((hJ _).mpr h))
  exact finite_axial_anticommutator_lower hα ha hdegree σ J
    (fun r hr => houter r ((hJ r).mp hr).2) (fun r hr => hsign r ((hJ r).mp hr).2) hbudget hSupp

theorem natAbs_ge_of_positive_outer {N : ℕ} {r : ℤ} (hr : r ∈ Ioi (N : ℤ)) :
    N+1 ≤ r.natAbs := by
  change (N : ℤ) < r at hr
  have h : (N : ℤ)+1 ≤ |r| := by rw [abs_of_pos (by omega)]; omega
  rw [← Int.natCast_natAbs] at h
  exact_mod_cast h

theorem natAbs_ge_of_negative_outer {N : ℕ} {r : ℤ} (hr : r ∈ Iio (-(N : ℤ))) :
    N+1 ≤ r.natAbs := by
  change r < -(N : ℤ) at hr
  have h : (N : ℤ)+1 ≤ |r| := by rw [abs_of_neg (by omega)]; omega
  rw [← Int.natCast_natAbs] at h
  exact_mod_cast h

theorem positive_outer_momentum {N : ℕ} {r : ℤ} (hr : r ∈ Ioi (N : ℤ)) :
    0 < axialLabelMomentum r := by
  change (N : ℤ) < r at hr
  have hr' : (0 : ℝ) < (r : ℝ) := by exact_mod_cast (show (0 : ℤ) < r by omega)
  unfold axialLabelMomentum
  positivity

theorem negative_outer_momentum {N : ℕ} {r : ℤ} (hr : r ∈ Iio (-(N : ℤ))) :
    axialLabelMomentum r < 0 := by
  change r < -(N : ℤ) at hr
  have hr' : (r : ℝ) < 0 := by exact_mod_cast (show r < (0 : ℤ) by omega)
  unfold axialLabelMomentum
  exact mul_neg_of_pos_of_neg (by positivity) hr'

private theorem outer_parts_mass_add {N : ℕ} {u : formGraph 0}
    (hu : axialBandGraphProjection N u = 0) :
    ‖formGraphValue 0 u‖^2 = ‖formGraphValue 0 (positiveAxialPart u)‖^2 +
      ‖formGraphValue 0 (negativeAxialPart u)‖^2 := by
  let f := formGraphValue 0 (positiveAxialPart u)
  let g := formGraphValue 0 (negativeAxialPart u)
  have hsep : Disjoint (Ioi (N : ℤ)) (Iio (-(N : ℤ))) := by
    apply Set.disjoint_left.mpr
    intro r h₁ h₂
    change (N : ℤ) < r at h₁
    change r < -(N : ℤ) at h₂
    omega
  have hfg : inner ℂ f g = 0 := inner_eq_zero_of_disjoint_axialSupport hsep
    (positiveAxialPart_outerSupport hu) (negativeAxialPart_outerSupport hu)
  have hgf : inner ℂ g f = 0 := by rw [← inner_conj_symm,hfg,map_zero]
  have he : f+g = formGraphValue 0 u := by
    simpa only [f,g,map_add] using congrArg (formGraphValue 0) (positive_negative_axialParts_sum hu)
  conv_lhs => rw [← he]
  change ‖f+g‖^2 = ‖f‖^2+‖g‖^2
  simp only [norm_sq_eq_re_inner (𝕜 := ℂ),RCLike.re_eq_complex_re,inner_add_left,inner_add_right,
    hfg,hgf,zero_add,add_zero,Complex.add_re]

/-- Once the opposite-sign interaction vanishes, a common lower bound for
the two signed diagonal forms gives the full physical outer gap. -/
theorem stationaryField_outerSign_im_lower_of_halves
    (α : Cell → ℝ) (hα : Continuous α)
    (G : TransverseCell → Fin 2 → Fin 2 → ℝ) (hG : ∀ y i j, G y i j = G y j i) (b c : Fin 2 → ℝ)
    (hA : BoundedField (stationaryField α G c)) (hB : BoundedField (stationaryField 0 G c))
    (E : ℝ) {τ : ℝ} (hτ : 0 ≤ τ) {M N : ℕ} (hdegree : AxialProfileDegree M α) (hMN : M < 2*(N+1))
    (D : ℝ) {u : formGraph 0} (hu : axialBandGraphProjection N u = 0)
    (hp : let v := positiveAxialPart u
      D*‖formGraphValue 0 v‖^2 ≤
        (inner ℂ (formGraphGrad 0 0 v) (axialProfileMultiplier α hα (formGraphValue 0 v))).re +
        (inner ℂ (formGraphValue 0 v) (axialProfileMultiplier α hα (formGraphGrad 0 0 v))).re)
    (hn : let w := negativeAxialPart u
      D*‖formGraphValue 0 w‖^2 ≤
        -((inner ℂ (formGraphGrad 0 0 w) (axialProfileMultiplier α hα (formGraphValue 0 w))).re +
        (inner ℂ (formGraphValue 0 w) (axialProfileMultiplier α hα (formGraphGrad 0 0 w))).re)) :
    let P := complexFormPencil (stationaryField α G c) hA E
      (alignedShift (linkedPhase b c 0) (linkedDirection c) ((τ : ℂ)*Complex.I))
    τ*D*‖formGraphValue 0 u‖^2 ≤ (inner ℂ (outerAxialSign u) (P u)).im := by
  dsimp only
  rw [stationaryField_outerSign_pairing α hα G hG b c hA hB E _ hdegree hMN hu,Complex.sub_im,
    stationaryField_linkedPencil_im_diagonal α hα G hG b c hA hB E τ,
    stationaryField_linkedPencil_im_diagonal α hα G hG b c hA hB E τ,outer_parts_mass_add hu]
  calc
    _ = τ*(D*‖formGraphValue 0 (positiveAxialPart u)‖^2+D*‖formGraphValue 0 (negativeAxialPart u)‖^2) := by
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (add_le_add hp hn) hτ
    _ = _ := by ring

/-- The exact signed physical lower bound after summing all block errors.
The constants are independent of energy, transverse stiffness, and the
chosen linked real transverse phase. -/
theorem stationaryField_outerSign_im_lower
    (α : Cell → ℝ) (hα : Continuous α) {a : ℝ} (ha : ∀ x, a ≤ α x)
    (G : TransverseCell → Fin 2 → Fin 2 → ℝ) (hG : ∀ y i j, G y i j = G y j i) (b c : Fin 2 → ℝ)
    (hA : BoundedField (stationaryField α G c)) (hB : BoundedField (stationaryField 0 G c))
    (E : ℝ) {τ : ℝ} (hτ : 0 ≤ τ) {M N : ℕ} (hdegree : AxialProfileDegree M α) (hMN : M < 2*(N+1))
    (hbudget : 0 ≤ 2*a-‖axialProfileMultiplier α hα‖*finiteAxialWeightError M N)
    {u : formGraph 0} (hu : axialBandGraphProjection N u = 0) :
    let P := complexFormPencil (stationaryField α G c) hA E
      (alignedShift (linkedPhase b c 0) (linkedDirection c) ((τ : ℂ)*Complex.I))
    τ*((2*a-‖axialProfileMultiplier α hα‖*finiteAxialWeightError M N)*(2*Real.pi*((N : ℝ)+1)))*
      ‖formGraphValue 0 u‖^2 ≤ (inner ℂ (outerAxialSign u) (P u)).im := by
  have hp := axial_anticommutator_lower_of_support hα ha hdegree 1
    (fun _ => natAbs_ge_of_positive_outer) (fun r hr => by rw [one_mul,abs_of_pos (positive_outer_momentum hr)])
    hbudget (positiveAxialPart_outerSupport hu)
  have hn := axial_anticommutator_lower_of_support hα ha hdegree (-1)
    (fun _ => natAbs_ge_of_negative_outer) (fun r hr => by rw [neg_one_mul,abs_of_neg (negative_outer_momentum hr)])
    hbudget (negativeAxialPart_outerSupport hu)
  simp only [one_mul] at hp
  simp only [neg_one_mul] at hn
  exact stationaryField_outerSign_im_lower_of_halves α hα G hG b c hA hB E hτ hdegree hMN _ hu hp hn

/-- A common multiplier bound and positive floor give one cutoff that
absorbs the normalization error and removes opposite-sign coupling. -/
theorem exists_outer_weight_error_le (A a : ℝ) (hA : 0 ≤ A) (ha : 0 < a) (M : ℕ) :
    ∃ N : ℕ, M < 2*(N+1) ∧ A*finiteAxialWeightError M N ≤ a := by
  let C := A*((2*(M : ℝ)+1)*(M : ℝ)^2)
  have hC : 0 ≤ C := by dsimp [C]; positivity
  obtain ⟨N,hN⟩ := exists_nat_gt ((M : ℝ)+C/a)
  have hN' : (M : ℝ) < (N : ℝ) := lt_of_le_of_lt (le_add_of_nonneg_right (div_nonneg hC ha.le)) hN
  have hnat : M < N := by exact_mod_cast hN'
  refine ⟨N,by omega,?_⟩
  have hsize : C/a ≤ 4*((N : ℝ)+1)^2 := by
    have hle : C/a ≤ (N : ℝ)+1 := by linarith [Nat.cast_nonneg (α := ℝ) M]
    have hsq : (N : ℝ)+1 ≤ 4*((N : ℝ)+1)^2 := by nlinarith [sq_nonneg (N : ℝ),Nat.cast_nonneg (α := ℝ) N]
    exact hle.trans hsq
  unfold finiteAxialWeightError
  rw [← mul_div_assoc]
  change C/(4*((N : ℝ)+1)^2) ≤ a
  apply (div_le_iff₀ (by positivity)).mpr
  rw [mul_comm]
  exact (div_le_iff₀ ha).mp hsize

/-- A fixed cutoff depending only on the axial profile and its positive
floor gives a strict signed exterior bound at every energy and every
positive linked imaginary height. -/
theorem exists_uniform_outerSign_lower
    (α : Cell → ℝ) (hα : Continuous α) {a : ℝ} (ha : 0 < a) (hα₀ : ∀ x, a ≤ α x)
    {M : ℕ} (hdegree : AxialProfileDegree M α) :
    ∃ N : ℕ, M < 2*(N+1) ∧
      ∀ τ : ℝ, 0 < τ → ∃ κ > 0,
      ∀ (G : TransverseCell → Fin 2 → Fin 2 → ℝ) (_hG : ∀ y i j, G y i j = G y j i) (b c : Fin 2 → ℝ)
        (hA : BoundedField (stationaryField α G c)) (_hB : BoundedField (stationaryField 0 G c))
        (E : ℝ) (u : formGraph 0), axialBandGraphProjection N u = 0 →
        let P := complexFormPencil (stationaryField α G c) hA E
          (alignedShift (linkedPhase b c 0) (linkedDirection c) ((τ : ℂ)*Complex.I))
        κ*‖formGraphValue 0 u‖^2 ≤ (inner ℂ (outerAxialSign u) (P u)).im := by
  obtain ⟨N,hMN,hErr⟩ := exists_outer_weight_error_le ‖axialProfileMultiplier α hα‖ a (norm_nonneg _) ha M
  have hbudget : 0 < 2*a-‖axialProfileMultiplier α hα‖*finiteAxialWeightError M N := by linarith
  refine ⟨N,hMN,fun τ hτ => ?_⟩
  let κ := τ*((2*a-‖axialProfileMultiplier α hα‖*finiteAxialWeightError M N)*(2*Real.pi*((N : ℝ)+1)))
  refine ⟨κ,by dsimp [κ]; positivity,?_⟩
  exact fun G hG b c hA hB E u hu =>
    stationaryField_outerSign_im_lower α hα hα₀ G hG b c hA hB E hτ.le hdegree hMN hbudget.le hu

end PeriodicAcoustic.Class37
