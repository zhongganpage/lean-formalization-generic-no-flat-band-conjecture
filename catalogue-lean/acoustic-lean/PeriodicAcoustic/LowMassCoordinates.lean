import PeriodicAcoustic.ComplexFourierBandwidth

/-! The retained Fourier coefficients identify the low graph space with a
finite Euclidean space. Its Euclidean norm is the physical L² mass norm. -/

noncomputable section

open UnitAddTorus
open scoped BigOperators InnerProductSpace

namespace PeriodicAcoustic

attribute [local instance] circleHaarMeasureSpace

/-- The retained Fourier coordinates equipped with their Euclidean norm. -/
def lowMassCoordinates (S : Finset Index) : lowGraph 0 S ≃L[ℂ] EuclideanSpace ℂ S :=
  ((lowGraphCoordinateEquiv 0 S).toLinearEquiv.trans
    (WithLp.linearEquiv 2 ℂ (S → ℂ)).symm).toContinuousLinearEquiv

@[simp] theorem lowMassCoordinates_apply (S : Finset Index) (u : lowGraph 0 S) (n : S) :
    lowMassCoordinates S u n = mFourierCoeff (formGraphValue 0 u.1) n.1 :=
  coefficientCLM_apply _ _

/-- Synthesis of a low graph vector from mass coordinates. -/
def lowMassChart (S : Finset Index) : EuclideanSpace ℂ S ≃L[ℂ] lowGraph 0 S :=
  (lowMassCoordinates S).symm

/-- The physical graph vector has exactly the prescribed retained Fourier
coefficients, extended by zero. -/
theorem lowMassChart_coeff (S : Finset Index) (c : EuclideanSpace ℂ S) (n : Index) :
    mFourierCoeff (formGraphValue 0 (lowMassChart S c).1) n = if hn : n ∈ S then c ⟨n, hn⟩ else 0 := by
  classical
  by_cases hn : n ∈ S
  · rw [dite_eq_left hn]
    have h := congrArg (fun d : EuclideanSpace ℂ S => d ⟨n, hn⟩) ((lowMassCoordinates S).apply_symm_apply c)
    exact (lowMassCoordinates_apply S (lowMassChart S c) ⟨n, hn⟩).symm.trans h
  · rw [dite_eq_right hn]
    exact (fourierGraphSupported_iff_mem_lowGraph S _).mpr (lowMassChart S c).property n hn

/-- The Euclidean low-coordinate norm squared equals the physical mass. -/
theorem lowMassCoordinates_norm_sq (S : Finset Index) (u : lowGraph 0 S) :
    ‖lowMassCoordinates S u‖ ^ 2 = ‖formGraphValue 0 u.1‖ ^ 2 := by
  classical
  let f (n : Index) := ‖mFourierCoeff (formGraphValue 0 u.1) n‖ ^ 2
  have hu := (fourierGraphSupported_iff_mem_lowGraph S u.1).mpr u.property
  rw [EuclideanSpace.norm_sq_eq, ← mass_eq_norm]
  calc
    _ = ∑ n : S, f n.1 := Finset.sum_congr rfl (fun n _ => by rw [lowMassCoordinates_apply])
    _ = ∑' n : S, f n.1 := by simp [tsum_fintype]
    _ = ∑' n, Set.indicator (S : Set Index) f n := tsum_subtype (S : Set Index) f
    _ = _ := tsum_congr fun n => by
      by_cases hn : n ∈ S
      · simp [f, hn]
      · simp [f, hn, hu n hn]

/-- Low Fourier synthesis is an isometry for the physical mass norm. -/
theorem lowMassChart_norm (S : Finset Index) (c : EuclideanSpace ℂ S) :
    ‖formGraphValue 0 (lowMassChart S c).1‖ = ‖c‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  have h := lowMassCoordinates_norm_sq S (lowMassChart S c)
  rw [lowMassChart, (lowMassCoordinates S).apply_symm_apply] at h
  exact h.symm

/-- An elementary Euclidean mass coordinate synthesizes the corresponding
unscaled physical Fourier plane wave. -/
theorem lowMassChart_single (S : Finset Index) (n : S) :
    (lowMassChart S (EuclideanSpace.single n (1 : ℂ))).1 = fourierGraphMode n.1 := by
  classical
  apply (formGraphEquiv 0).injective
  apply FormVector.val_injective 0
  apply mFourierBasis.repr.injective
  apply lp.ext
  funext m
  change mFourierBasis.repr (formGraphValue 0 (lowMassChart S (EuclideanSpace.single n (1 : ℂ))).1) m =
    mFourierBasis.repr (mFourierBasis n.1) m
  rw [mFourierBasis_repr, lowMassChart_coeff, HilbertBasis.repr_apply_apply,
    orthonormal_iff_ite.mp mFourierBasis.orthonormal]
  by_cases hm : m ∈ S
  · rw [dite_eq_left hm, PiLp.single_apply]
    by_cases he : m = n.1
    · simp [he]
    · have hn : (⟨m, hm⟩ : S) ≠ n := fun hn => he (congrArg Subtype.val hn)
      simp [he, hn]
  · have he : m ≠ n.1 := fun he => hm (he.symm ▸ n.2)
    simp [hm, he]

private theorem euclidean_adjoint_coord {I H : Type*} [Fintype I] [DecidableEq I]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (L : EuclideanSpace ℂ I →L[ℂ] H) (p : H) (n : I) :
    (L.adjoint p) n = inner ℂ (L (EuclideanSpace.single n (1 : ℂ))) p := by
  calc
    _ = inner ℂ (EuclideanSpace.single n (1 : ℂ)) (L.adjoint p) := by
      simp only [EuclideanSpace.inner_single_left, map_one, one_mul]
    _ = _ := ContinuousLinearMap.adjoint_inner_right L _ _

set_option maxHeartbeats 1000000 in
/-- After low orthogonal projection, each Euclidean adjoint coefficient
is exactly the physical weak pairing against its retained Fourier mode. -/
theorem lowMassChart_adjoint_projection_coeff (S : Finset Index) (w : formGraph 0) (n : S) :
    (ContinuousLinearMap.adjoint (𝕜 := ℂ) (E := EuclideanSpace ℂ S) (F := lowGraph 0 S)
      (lowMassChart S).toContinuousLinearMap ((lowGraph 0 S).orthogonalProjectionOnto w)) n =
      inner ℂ (fourierGraphMode n.1) w := by
  let L := (lowMassChart S).toContinuousLinearMap
  let e := EuclideanSpace.single n (1 : ℂ)
  let p := (lowGraph 0 S).orthogonalProjectionOnto w
  calc
    _ = inner ℂ (L e) p := @euclidean_adjoint_coord S (lowGraph 0 S) _ _ _
      (Submodule.innerProductSpace (lowGraph 0 S)) _ L p n
    _ = inner ℂ (L e).1 w := by
      change inner ℂ (L e) ((lowGraph 0 S).orthogonalProjectionOnto w) = _
      rw [(lowGraph 0 S).inner_orthogonalProjectionOnto_eq_of_mem_left]
    _ = _ := congrArg (fun v : formGraph 0 => inner ℂ v w) (lowMassChart_single S n)

/-- The projected low dual norm is the Euclidean norm of the physical
tested rows. -/
theorem lowMassChart_adjoint_projection_norm_sq (S : Finset Index) (w : formGraph 0) :
    ‖ContinuousLinearMap.adjoint (𝕜 := ℂ) (E := EuclideanSpace ℂ S) (F := lowGraph 0 S)
      (lowMassChart S).toContinuousLinearMap ((lowGraph 0 S).orthogonalProjectionOnto w)‖ ^ 2 =
      ∑ n : S, ‖inner ℂ (fourierGraphMode n.1) w‖ ^ 2 := by
  simp only [EuclideanSpace.norm_sq_eq, lowMassChart_adjoint_projection_coeff]

end PeriodicAcoustic
