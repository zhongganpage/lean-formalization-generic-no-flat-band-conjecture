import PeriodicAcoustic.ResidualLeastSquares
import Mathlib.Analysis.InnerProductSpace.Spectrum
import Mathlib.Analysis.InnerProductSpace.Adjoint

/-! Gram dominance and threshold multiplicity for finite least-squares
residuals, using the mass Hilbert space of the observed kernel. -/

noncomputable section

open Set ContinuousLinearMap
open scoped BigOperators InnerProductSpace

namespace PeriodicAcoustic.ResidualLeastSquares

variable {X Y H N : Type*}
  [NormedAddCommGroup X] [NormedSpace ℂ X] [FiniteDimensional ℂ X]
  [NormedAddCommGroup Y] [InnerProductSpace ℂ Y] [CompleteSpace Y] [FiniteDimensional ℂ Y]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup N] [InnerProductSpace ℂ N] [CompleteSpace N]

/-- Squared Gram operator in the finite observation space. -/
def residualGram (R : Y →L[ℂ] H) : Y →L[ℂ] Y := R.adjoint.comp R

omit [FiniteDimensional ℂ Y] in
theorem residualGram_isSymmetric (R : Y →L[ℂ] H) : (residualGram R).toLinearMap.IsSymmetric := by
  intro x y
  change inner ℂ (R.adjoint (R x)) y = inner ℂ x (R.adjoint (R y))
  rw [adjoint_inner_left, adjoint_inner_right]

omit [FiniteDimensional ℂ Y] in
theorem residualGram_form (R : Y →L[ℂ] H) (y : Y) :
    (inner ℂ y (residualGram R y)).re = ‖R y‖ ^ 2 := by
  change (inner ℂ y (R.adjoint (R y))).re = _
  rw [adjoint_inner_right]
  exact (norm_sq_eq_re_inner (𝕜 := ℂ) (R y)).symm

omit [CompleteSpace Y] in
/-- A form lower bound on a subspace counts eigenvalues with multiplicity,
including equality at the threshold. -/
theorem finrank_le_count_ge_of_form_lower (T : Y →L[ℂ] Y) (hT : T.toLinearMap.IsSymmetric)
    (W : Submodule ℂ Y) (η : ℝ) (hW : ∀ y ∈ W, η * ‖y‖^2 ≤ (inner ℂ y (T y)).re) :
    Module.finrank ℂ W ≤ {i : Fin (Module.finrank ℂ Y) | η ≤ hT.eigenvalues rfl i}.ncard := by
  classical
  let b := hT.eigenvectorBasis rfl
  let eigenvalue := hT.eigenvalues rfl
  let hi := {i : Fin (Module.finrank ℂ Y) | η ≤ eigenvalue i}
  let P : W →ₗ[ℂ] (hi → ℂ) := LinearMap.pi fun i =>
    ((PiLp.proj 2 (fun _ : Fin (Module.finrank ℂ Y) => ℂ) i.val).toLinearMap.comp
      b.repr.toLinearEquiv.toLinearMap).comp W.subtype
  have hker : ∀ x : W, P x = 0 → x = 0 := by
    intro x hx
    let y : Y := x
    let c := b.repr y
    have hc (i : Fin (Module.finrank ℂ Y)) (hi' : η ≤ eigenvalue i) : c i = 0 :=
      congrFun hx ⟨i,hi'⟩
    have hn : ‖y‖^2 = ∑ i, ‖c i‖^2 := calc
      _ = ‖c‖^2 := by rw [show ‖c‖ = ‖y‖ from b.repr.norm_map y]
      _ = _ := EuclideanSpace.norm_sq_eq c
    have hform : (inner ℂ y (T y)).re = ∑ i, eigenvalue i * ‖c i‖^2 := by
      rw [← b.repr.inner_map_map y (T y), PiLp.inner_apply, Complex.re_sum]
      apply Finset.sum_congr rfl
      intro i _
      rw [show b.repr (T y) i = (eigenvalue i : ℂ) * c i from hT.eigenvectorBasis_apply_self_apply rfl y i]
      rw [RCLike.inner_apply, Complex.sq_norm]
      simp only [Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
        Complex.conj_re, Complex.conj_im, zero_mul, sub_zero]
      simp only [Complex.normSq_apply,c]
      ring
    have hnonpos (i : Fin (Module.finrank ℂ Y)) : (eigenvalue i-η) * ‖c i‖^2 ≤ 0 := by
      by_cases hi' : η ≤ eigenvalue i
      · rw [hc i hi', norm_zero]; simp
      · exact mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (le_of_not_ge hi')) (sq_nonneg _)
    have hsum : ∑ i, (eigenvalue i-η)*‖c i‖^2 = 0 := by
      apply le_antisymm (Finset.sum_nonpos fun i _ => hnonpos i)
      have hh := hW y x.property
      rw [hn,hform,Finset.mul_sum] at hh
      simpa only [sub_mul, Finset.sum_sub_distrib, sub_nonneg] using hh
    have hcz (i : Fin (Module.finrank ℂ Y)) : c i = 0 := by
      by_cases hi' : η ≤ eigenvalue i
      · exact hc i hi'
      · have hzi := (Finset.sum_eq_zero_iff_of_nonpos (fun i _ => hnonpos i)).mp hsum i (Finset.mem_univ i)
        exact norm_eq_zero.mp (sq_eq_zero_iff.mp ((mul_eq_zero.mp hzi).resolve_left (sub_ne_zero.mpr (ne_of_lt (lt_of_not_ge hi')))))
    have hy₀ : y = 0 := by
      apply b.repr.injective
      rw [map_zero]
      ext i
      change c i = 0
      exact hcz i
    exact Subtype.ext hy₀
  have hP : Function.Injective P := LinearMap.ker_eq_bot.mp ((LinearMap.ker_eq_bot').mpr hker)
  have hfin := LinearMap.finrank_le_finrank_of_injective hP
  rwa [Module.finrank_fintype_fun_eq_card, Set.fintypeCard_eq_ncard] at hfin

omit [FiniteDimensional ℂ Y] in
/-- If the adjoint observation has lower squared gain η, its image has
dimension equal to that of the kernel and satisfies the same lower bound
for the compressed projection. -/
theorem exists_observation_range_with_lower (B : Y →L[ℂ] N) {η : ℝ} (hη : 0 < η)
    (hobs : ∀ v : N, η * ‖v‖^2 ≤ ‖B.adjoint v‖^2) :
    ∃ W : Submodule ℂ Y, Module.finrank ℂ W = Module.finrank ℂ N ∧
      ∀ y ∈ W, η * ‖y‖^2 ≤ ‖B y‖^2 := by
  let Q := B.adjoint
  have hQ : Function.Injective Q := LinearMap.ker_eq_bot.mp ((LinearMap.ker_eq_bot').mpr (fun v hv => by
    have h := hobs v
    change η*‖v‖^2 ≤ ‖Q v‖^2 at h
    change Q v = 0 at hv
    rw [hv,norm_zero] at h
    norm_num at h
    exact norm_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm (nonpos_of_mul_nonpos_right h hη) (sq_nonneg _)))))
  refine ⟨Q.toLinearMap.range,(LinearEquiv.ofInjective Q.toLinearMap hQ).finrank_eq.symm,?_⟩
  rintro y ⟨v,rfl⟩
  change η*‖Q v‖^2 ≤ ‖B (Q v)‖^2
  have hinner : ‖Q v‖^2 ≤ ‖v‖ * ‖B (Q v)‖ := calc
    _ = ‖inner ℂ (Q v) (Q v)‖ := by simp [inner_self_eq_norm_sq_to_K, pow_two]
    _ = ‖inner ℂ (B (Q v)) v‖ := by rw [show inner ℂ (Q v) (Q v) = inner ℂ (B (Q v)) v from
      adjoint_inner_right B (Q v) v]
    _ ≤ ‖v‖ * ‖B (Q v)‖ := (norm_inner_le_norm _ _).trans (by rw [mul_comm])
  have hC := sq_le_sq₀ (by positivity) (by positivity) |>.mpr hinner
  have hD : η*(‖Q v‖^2)^2 ≤ ‖Q v‖^2 * ‖B (Q v)‖^2 := calc
    _ ≤ η*(‖v‖*‖B (Q v)‖)^2 := mul_le_mul_of_nonneg_left hC hη.le
    _ = (η*‖v‖^2)*‖B (Q v)‖^2 := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (hobs v) (sq_nonneg _)
  by_cases hy : ‖Q v‖ = 0
  · rw [hy]; simp
  · apply le_of_mul_le_mul_left _ (sq_pos_of_ne_zero hy)
    calc
      ‖Q v‖^2*(η*‖Q v‖^2) = η*(‖Q v‖^2)^2 := by ring
      _ ≤ _ := hD

/-- Squared Gram dominance carries the dimension of a well-observed kernel
into the eigenvalue count of the residual Gram. -/
theorem finrank_le_residualGram_count_ge (B : Y →L[ℂ] N) (R : Y →L[ℂ] H) {η : ℝ} (hη : 0 < η)
    (hobs : ∀ v : N, η * ‖v‖^2 ≤ ‖B.adjoint v‖^2)
    (hdom : ∀ y : Y, ‖B y‖^2 ≤ ‖R y‖^2) :
    Module.finrank ℂ N ≤ {i : Fin (Module.finrank ℂ Y) |
      η ≤ (residualGram_isSymmetric R).eigenvalues rfl i}.ncard := by
  obtain ⟨W,hr,hW⟩ := exists_observation_range_with_lower B hη hobs
  rw [← hr]
  exact finrank_le_count_ge_of_form_lower _ (residualGram_isSymmetric R) W η
    (fun y hy => (hW y hy).trans ((hdom y).trans_eq (residualGram_form R y).symm))

/-- The actual least-squares residual sends the target to the component
orthogonal to the range of the shifted trial operator. -/
def optimalOperatorResidual (D : X →L[ℂ] H) (I : Y →L[ℂ] H) : Y →L[ℂ] H :=
  I - D.toLinearMap.range.starProjection.comp I

omit [CompleteSpace Y] [FiniteDimensional ℂ Y] [CompleteSpace H] in
theorem optimalOperatorResidual_attained (D : X →L[ℂ] H) (I : Y →L[ℂ] H) :
    ∃ U : Y →L[ℂ] X, D.comp U - I = -optimalOperatorResidual D I ∧
      ∀ V : Y →L[ℂ] X, ‖optimalOperatorResidual D I‖ ≤ ‖D.comp V - I‖ := by
  obtain ⟨U,hU⟩ := exists_projected_trial D I
  exact ⟨U,by rw [hU,optimalOperatorResidual,neg_sub],fun V => orthogonal_residual_le D I V⟩

/-- Compression of the orthogonal projection onto the true kernel. -/
def kernelCompression (K : Submodule ℂ H) [CompleteSpace K] (I : Y →L[ℂ] H) : Y →L[ℂ] Y :=
  residualGram (K.orthogonalProjectionOnto.comp I)

omit [FiniteDimensional ℂ Y] in
theorem kernelCompression_eq (K : Submodule ℂ H) [CompleteSpace K] (I : Y →L[ℂ] H) :
    kernelCompression K I = I.adjoint.comp (K.starProjection.comp I) := by
  simp only [kernelCompression,residualGram,adjoint_comp,Submodule.adjoint_orthogonalProjectionOnto,
    Submodule.starProjection,comp_assoc]

omit [FiniteDimensional ℂ Y] in
/-- Orthogonal compression to the actual kernel is bounded above in form
order by the squared optimal finite-section residual. -/
theorem kernelCompression_form_le_optimalGram (D : X →L[ℂ] H) (I : Y →L[ℂ] H)
    (K : Submodule ℂ H) [CompleteSpace K] (hK : K ≤ D.toLinearMap.rangeᗮ) (y : Y) :
    (inner ℂ y (kernelCompression K I y)).re ≤ (inner ℂ y (residualGram (optimalOperatorResidual D I) y)).re := by
  let V := D.toLinearMap.range
  have hV : V ≤ Kᗮ := V.le_orthogonal_orthogonal.trans (Submodule.orthogonal_le hK)
  have hp : K.orthogonalProjectionOnto (V.starProjection (I y)) = 0 :=
    Submodule.orthogonalProjectionOnto_eq_zero_iff.mpr (hV (V.orthogonalProjectionOnto (I y)).property)
  have hproj : K.orthogonalProjectionOnto (optimalOperatorResidual D I y) = K.orthogonalProjectionOnto (I y) := by
    change K.orthogonalProjectionOnto (I y - V.starProjection (I y)) = _
    rw [map_sub,hp,sub_zero]
  unfold kernelCompression
  rw [residualGram_form,residualGram_form]
  exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mpr <|
    hproj ▸ K.norm_orthogonalProjectionOnto_apply_le (optimalOperatorResidual D I y)

/-- Both the traceable kernel compression and the optimal residual Gram
have at least the whole kernel dimension of eigenvalues at least η. -/
theorem kernel_and_optimalGram_count_ge (D : X →L[ℂ] H) (I : Y →L[ℂ] H)
    (K : Submodule ℂ H) [CompleteSpace K] (hK : K ≤ D.toLinearMap.rangeᗮ)
    {η : ℝ} (hη : 0 < η) (hobs : ∀ v : K, η * ‖v‖^2 ≤ ‖I.adjoint v.1‖^2) :
    Module.finrank ℂ K ≤ {i : Fin (Module.finrank ℂ Y) | η ≤
      (residualGram_isSymmetric (K.orthogonalProjectionOnto.comp I)).eigenvalues rfl i}.ncard ∧
    Module.finrank ℂ K ≤ {i : Fin (Module.finrank ℂ Y) | η ≤
      (residualGram_isSymmetric (optimalOperatorResidual D I)).eigenvalues rfl i}.ncard := by
  let B := K.orthogonalProjectionOnto.comp I
  have hobs' (v : K) : η * ‖v‖^2 ≤ ‖B.adjoint v‖^2 := by
    change η * ‖v‖^2 ≤ ‖(K.orthogonalProjectionOnto.comp I).adjoint v‖^2
    rw [adjoint_comp,Submodule.adjoint_orthogonalProjectionOnto,comp_apply]
    exact hobs v
  refine ⟨finrank_le_residualGram_count_ge B B hη hobs' (fun _ => le_rfl),?_⟩
  apply finrank_le_residualGram_count_ge B _ hη hobs'
  intro y
  rw [← residualGram_form B, ← residualGram_form (optimalOperatorResidual D I)]
  exact kernelCompression_form_le_optimalGram D I K hK y

end PeriodicAcoustic.ResidualLeastSquares
