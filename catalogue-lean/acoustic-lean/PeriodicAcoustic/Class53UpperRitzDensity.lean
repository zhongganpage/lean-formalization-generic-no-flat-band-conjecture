import PeriodicAcoustic.Class53FiniteMatrices
import PeriodicAcoustic.Class53FiniteGraphCore
import PeriodicAcoustic.Class53GraphCoercivity
import PeriodicAcoustic.Class52FiniteInertia

/-! A finite-dimensional strictly negative weak trial survives
approximation on the Fourier core and gives the same lower bound on the
negative inertia of every sufficiently large upper comparison matrix. -/

noncomputable section

open Set UnitAddTorus Matrix
open scoped InnerProductSpace Matrix Topology

namespace PeriodicAcoustic.Class53

private theorem re_inner_real_scale {G : Type*} [NormedAddCommGroup G] [InnerProductSpace ℂ G]
    (A : G →L[ℂ] G) (a : ℝ) (u : G) :
    (inner ℂ ((a : ℂ) • u) (A ((a : ℂ) • u))).re =
      a ^ 2 * (inner ℂ u (A u)).re := by
  simp only [map_smul, inner_smul_left, inner_smul_right, Complex.conj_ofReal, Complex.mul_re,
    Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, add_zero]
  ring

set_option maxHeartbeats 450000 in
/-- A finite strict trial can be moved into the span of finitely many
points of any dense set, without losing a negative direction. -/
theorem exists_strictNegativeMap_of_dense
    {G : Type*} [NormedAddCommGroup G] [InnerProductSpace ℂ G]
    (A : G →L[ℂ] G) (W : Submodule ℂ G) [FiniteDimensional ℂ W]
    (s : Set G) (hs : Dense s)
    (hW : ∀ u ∈ W, u ≠ 0 → (inner ℂ u (A u)).re < 0) :
    ∃ p : Fin (Module.finrank ℂ W) → G, (∀ i, p i ∈ s) ∧
      ∃ J : W →L[ℂ] G, (∀ u, J u ∈ Submodule.span ℂ (range p)) ∧
        ∀ u ≠ 0, (inner ℂ (J u) (A (J u))).re < 0 := by
  let d := Module.finrank ℂ W
  let b := Module.finBasis ℂ W
  let c (i : Fin d) : W →L[ℂ] ℂ := (b.coord i).toContinuousLinearMap
  let J (p : Fin d → G) : W →L[ℂ] G :=
    ∑ i, ContinuousLinearMap.smulRightL ℂ W G (c i) (p i)
  let p₀ (i : Fin d) : G := b i
  have hJ (p : Fin d → G) (u : W) : J p u = ∑ i, (b.repr u i) • p i := by
    simp [J, c, ContinuousLinearMap.smulRightL, ContinuousLinearMap.smulRight_apply,
      Module.Basis.coord_apply]
    rfl
  have hJ₀ (u : W) : J p₀ u = (u : G) := by
    rw [hJ]
    simpa only [p₀, Submodule.coe_sum, Submodule.coe_smul] using
      congrArg Subtype.val (b.sum_repr u)
  have hcontJ : Continuous J :=
    continuous_finsetSum _ fun i _ =>
      (ContinuousLinearMap.smulRightL ℂ W G (c i)).continuous.comp (continuous_apply i)
  let q (pu : (Fin d → G) × W) : ℝ :=
    (inner ℂ (J pu.1 pu.2) (A (J pu.1 pu.2))).re
  have hcontQ : Continuous q := by
    have hval : Continuous (fun pu : (Fin d → G) × W => J pu.1 pu.2) :=
      (hcontJ.comp continuous_fst).clm_apply continuous_snd
    exact Complex.continuous_re.comp (hval.inner (A.continuous.comp hval))
  let Z := Metric.sphere (0 : W) 1
  have hTube : ({p₀} : Set (Fin d → G)) ×ˢ Z ⊆ {pu | q pu < 0} := by
    rintro ⟨p,u⟩ ⟨hp,hu⟩
    change p = p₀ at hp
    subst p
    have huNorm : ‖u‖ = 1 := by simpa [Z] using hu
    have hunz : (u : G) ≠ 0 := by
      intro h
      have hzero : u = 0 := Subtype.ext h
      simp [hzero] at huNorm
    change (inner ℂ (J p₀ u) (A (J p₀ u))).re < 0
    rw [hJ₀]
    exact hW u u.property hunz
  obtain ⟨O, U, hO, _, hpO, hZU, hOU⟩ :=
    generalized_tube_lemma isCompact_singleton (isCompact_sphere (0 : W) 1)
      (isOpen_lt hcontQ continuous_const) hTube
  have hDense : Dense (Set.pi (Set.univ : Set (Fin d)) fun _ => s) :=
    dense_pi _ fun _ _ => hs
  obtain ⟨p, hp, hpO'⟩ := hDense.exists_mem_open hO ⟨p₀, hpO rfl⟩
  refine ⟨p, fun i => hp i (Set.mem_univ i), J p, ?_, ?_⟩
  · intro u
    rw [hJ]
    exact Submodule.sum_mem _ fun i _ =>
      Submodule.smul_mem _ _ (Submodule.subset_span (mem_range_self i))
  · intro u hu
    have hnorm : 0 < ‖u‖ := norm_pos_iff.mpr hu
    let a : ℝ := ‖u‖⁻¹
    let v : W := (a : ℂ) • u
    have hvZ : v ∈ Z := by
      rw [show Z = Metric.sphere (0 : W) 1 from rfl, Metric.mem_sphere, dist_zero_right]
      change ‖((a : ℂ) • u)‖ = 1
      rw [norm_smul, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (inv_nonneg.mpr hnorm.le)]
      exact inv_mul_cancel₀ hnorm.ne'
    have hv₀ : (p, v) ∈ {pu | q pu < 0} :=
      hOU (show (p, v) ∈ O ×ˢ U from ⟨hpO', hZU hvZ⟩)
    have hv : (inner ℂ (J p v) (A (J p v))).re < 0 := hv₀
    have hscale : J p v = (a : ℂ) • J p u := (J p).map_smul _ _
    rw [hscale, re_inner_real_scale] at hv
    have hapos : 0 < a ^ 2 := sq_pos_of_pos (inv_pos.mpr hnorm)
    by_contra! hn
    exact (not_lt_of_ge (mul_nonneg hapos.le hn)) hv

/-- A Hermitian matrix has at least as many negative eigenvalues as
the dimension of any strictly negative finite trial. -/
theorem finrank_le_matrix_negative_count_of_trialMap
    {ι V : Type*} [Fintype ι] [DecidableEq ι] [AddCommGroup V] [Module ℂ V]
    {M : Matrix ι ι ℂ} (hM : M.IsHermitian) (J : V →ₗ[ℂ] (ι → ℂ))
    (hJ : ∀ x ≠ 0, (star (J x) ⬝ᵥ M *ᵥ J x).re < 0) :
    Module.finrank ℂ V ≤ {i | hM.eigenvalues i < 0}.ncard := by
  classical
  let S := {i // hM.eigenvalues i < 0}
  let O : V →ₗ[ℂ] (S → ℂ) :=
    LinearMap.pi fun i => (LinearMap.proj (i.val : ι)).comp
      ((Inertia.eigenCoordinates hM).toLinearMap.comp J)
  have hinj : Function.Injective O := by
    apply (injective_iff_map_eq_zero O).mpr
    intro x hx
    by_contra hn
    have hNonneg : 0 ≤ (star (J x) ⬝ᵥ M *ᵥ J x).re := by
      rw [Inertia.hermitian_quadratic_eq_sum_eigenCoordinates hM]
      apply Finset.sum_nonneg
      intro i _
      by_cases hi : hM.eigenvalues i < 0
      · have hz : Inertia.eigenCoordinates hM (J x) i = 0 := congrFun hx ⟨i, hi⟩
        simp [hz]
      · exact mul_nonneg (le_of_not_gt hi) (sq_nonneg _)
    exact (not_lt_of_ge hNonneg) (hJ x hn)
  have hdim : Module.finrank ℂ (S → ℂ) = {i | hM.eigenvalues i < 0}.ncard := by
    rw [Module.finrank_fintype_fun_eq_card, Set.ncard_eq_toFinset_card', Set.toFinset_card]
    exact Fintype.card_congr (Equiv.refl S)
  exact (LinearMap.finrank_le_finrank_of_injective hinj).trans_eq hdim

attribute [local instance] circleHaarMeasureSpace

private theorem coeff_zero_of_mem_trial_span {k : Phase} {ι : Type*} (p : ι → formGraph k)
    (u : formGraph k) (hu : u ∈ Submodule.span ℂ (range p)) (r : Index)
    (hp : ∀ i, mFourierCoeff (formGraphValue k (p i)) r = 0) :
    mFourierCoeff (formGraphValue k u) r = 0 := by
  let C := (coefficientCLM r).comp (formGraphValue k)
  have hspan : Submodule.span ℂ (range p) ≤ LinearMap.ker C.toLinearMap := by
    apply Submodule.span_le.mpr
    rintro _ ⟨i, rfl⟩
    apply LinearMap.mem_ker.mpr
    change coefficientCLM r (formGraphValue k (p i)) = 0
    rw [coefficientCLM_apply]
    exact hp i
  rw [← coefficientCLM_apply]
  exact LinearMap.mem_ker.mp (hspan hu)

/-- A finite-dimensional strict negative weak trial at energy E forces
at least its dimension in negative inertia of every sufficiently
large finite upper matrix. -/
theorem exists_upperMatrix_negative_count_ge_trial {ι : Type*} [Fintype ι]
    (D : WeightedMatrixSquares ι) (k : Phase) (E : ℝ)
    (W : Submodule ℂ (formGraph k)) [FiniteDimensional ℂ W]
    (hW : ∀ u ∈ W, u ≠ 0 →
      matrixWeakEnergy D.field (formGraphEquiv k u) - E * ‖formGraphValue k u‖ ^ 2 < 0) :
    ∃ P : Finset Index, ∀ F : Finset Index, P ⊆ F →
      let hM := finiteMatrixSquareMatrix_isHermitian D k E F
        (fun j => matrixReachedOutputs (D.factor j) F)
      Module.finrank ℂ W ≤ {i | hM.eigenvalues i < 0}.ncard := by
  let A := matrixGraphOperator D k (-E)
  have hneg : ∀ u ∈ W, u ≠ 0 → (inner ℂ u (A u)).re < 0 := by
    intro u hu hne
    simpa only [A, matrixGraphOperator_quadratic, neg_mul, sub_eq_add_neg] using hW u hu hne
  obtain ⟨p, hp, J, hJspan, hJneg⟩ := exists_strictNegativeMap_of_dense A W
    (finiteMatrixGraphCore k) (dense_finiteMatrixGraphCore k) hneg
  change ∀ i, ∃ S : Finset Index, ∀ r ∉ S, mFourierCoeff (formGraphValue k (p i)) r = 0 at hp
  choose S hS using hp
  let P := Finset.univ.biUnion S
  refine ⟨P, fun F hPF => ?_⟩
  let JF : W →ₗ[ℂ] (F → ℂ) :=
    LinearMap.pi fun r => ((coefficientCLM r).comp ((formGraphValue k).comp J)).toLinearMap
  let O := fun j => matrixReachedOutputs (D.factor j) F
  apply finrank_le_matrix_negative_count_of_trialMap (finiteMatrixSquareMatrix_isHermitian D k E F O) JF
  intro u hu
  have hsupport (r : Index) (hr : r ∉ F) : mFourierCoeff (formGraphValue k (J u)) r = 0 := by
    apply coeff_zero_of_mem_trial_span p (J u) (hJspan u)
    intro i
    exact hS i r fun hm => hr (hPF (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, hm⟩))
  have hEq := matrixWeakEnergy_eq_upper_of_supported D E (formGraphEquiv k (J u)) F hsupport
  have hJF : JF u = fun r : F => mFourierCoeff (formGraphEquiv k (J u)).val r := by
    funext r
    change coefficientCLM r (formGraphValue k (J u)) = _
    rw [coefficientCLM_apply]
    rfl
  rw [finiteMatrixSquareMatrix_quadratic]
  rw [hJF, ← hEq]
  rw [show (formGraphEquiv k (J u)).val = formGraphValue k (J u) from rfl]
  simpa only [A, matrixGraphOperator_quadratic, neg_mul, sub_eq_add_neg] using hJneg u hu

end PeriodicAcoustic.Class53
