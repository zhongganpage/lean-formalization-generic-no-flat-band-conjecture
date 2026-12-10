import PeriodicAcoustic.PeriodicShearProfile
import PeriodicAcoustic.ShearFiniteWindows

/-! Explicit periodic and antiperiodic comparison for an integer-mean
profile, and the bounded-window finite exception theorem. -/

noncomputable section
open Set MeasureTheory
open scoped ContDiff Matrix Interval
namespace PeriodicAcoustic

def periodicShearMatrix (m : ℤ) (i j : Fin 3) : ℝ :=
  (periodicShearMark m i:ℝ)*(periodicShearMark m j:ℝ)

theorem periodicShearMatrix_symm (m : ℤ) (i j : Fin 3) :
    periodicShearMatrix m i j=periodicShearMatrix m j i := mul_comm _ _

theorem periodicShearMatrix_psd (m : ℤ) :
    RealElliptic (constantTensor (periodicShearMatrix m) (periodicShearMatrix_symm m)).field 0 := by
  intro x v
  simp only [constantTensor_field,periodicShearMatrix,periodicShearMark,Fin.sum_univ_three]
  simp
  nlinarith only [sq_nonneg ((m:ℝ)*v 0+v 1)]

/-- The constant comparison energies have the two axial square lists,
since the axial integer index is m n₀ + n₁. -/
theorem periodicShearMatrix_spectral_gap (m : ℤ) (E : ℝ) :
    eitherSpectralGap (range (constantModeEnergy (periodicShearMatrix m) 0))
      (range (constantModeEnergy (periodicShearMatrix m) (axialComparisonPhase 1))) E (Real.pi^2/2) := by
  have hzero (n : Index) : constantModeEnergy (periodicShearMatrix m) 0 n ∈ axialSquareValues 0 := by
    refine ⟨m*n 0+n 1,?_⟩
    simp [constantModeEnergy,periodicShearMatrix,periodicShearMark,Fin.sum_univ_three,momentum]
    ring
  have hpi (n : Index) : constantModeEnergy (periodicShearMatrix m) (axialComparisonPhase 1) n ∈ axialSquareValues Real.pi := by
    refine ⟨m*n 0+n 1,?_⟩
    simp [constantModeEnergy,periodicShearMatrix,periodicShearMark,Fin.sum_univ_three,momentum,axialComparisonPhase,
      Function.update_apply]
    ring
  rcases one_axialSquareValues_uniform_gap E with h|h
  · exact Or.inl (fun _ ⟨n,hn⟩ => hn ▸ h _ (hzero n))
  · exact Or.inr (fun _ ⟨n,hn⟩ => hn ▸ h _ (hpi n))

private theorem profile_as_pullback (b : ℝ → ℝ) (hb : ContDiff ℝ ∞ b)
    (hp : Function.Periodic b 1) (m : ℤ) (hm : (∫ t in (0:ℝ)..1,b t)=(m:ℝ)) :
    ∃ ψ : Cell → ℝ, TransverseFunction ψ ∧ ContDiff ℝ ∞ (ψ ∘ torusProjection) ∧
      shearPullbackField ψ (constantTensor (periodicShearMatrix m) (periodicShearMatrix_symm m)).field =
        fun x i j => periodicShearDirection hp x i * periodicShearDirection hp x j := by
  obtain ⟨ψ,htr,hψ,hP⟩ := periodicShearProfile_as_rankOne b hb hp m hm
  refine ⟨ψ,htr,hψ,?_⟩
  have he : (constantTensor (periodicShearMatrix m) (periodicShearMatrix_symm m)).field =
      fun _ i j => (periodicShearMark m i:ℝ)*(periodicShearMark m j:ℝ) :=
    funext fun x => funext fun i => funext fun j => constantTensor_field _ _ x i j
  rw [he,shearPullbackField_rankOne]
  exact hP

theorem periodicShearProfile_collisions_countable (b : ℝ → ℝ) (hb : ContDiff ℝ ∞ b)
    (hp : Function.Periodic b 1) (m : ℤ) (hm : (∫ t in (0:ℝ)..1,b t)=(m:ℝ))
    (A : Field) (hA : BoundedField A) (hs : ∀ x i j,A x i j=A x j i) :
    let P : Field := fun x i j => periodicShearDirection hp x i * periodicShearDirection hp x j
    {s : ℝ | (∃ a>0,RealElliptic (affineField A P s) a) ∧ ∃ E,
      Present (affineField A P s) 0 E ∧ Present (affineField A P s) (axialComparisonPhase 1) E}.Countable := by
  obtain ⟨ψ,htr,hψ,hP⟩ := profile_as_pullback b hb hp m hm
  have h := physicalShearAdjustment_collisions_countable htr hψ A hA hs _ _ (periodicShearMatrix_psd m)
    0 (axialComparisonPhase 1) (fun M _ => ⟨Real.pi^2/2,by positivity,fun E _ => periodicShearMatrix_spectral_gap m E⟩)
  dsimp only at h
  rwa [hP] at h

theorem periodicShearProfile_collisions_finite_below (b : ℝ → ℝ) (hb : ContDiff ℝ ∞ b)
    (hp : Function.Periodic b 1) (m : ℤ) (hm : (∫ t in (0:ℝ)..1,b t)=(m:ℝ))
    (A : Field) (hA : BoundedField A) (hs : ∀ x i j,A x i j=A x j i) (s₀ s₁ M : ℝ) :
    let P : Field := fun x i j => periodicShearDirection hp x i * periodicShearDirection hp x j
    (∀ s∈Icc s₀ s₁,∃ a>0,RealElliptic (affineField A P s) a) →
    {s ∈ Icc s₀ s₁ | ∃ E ≤ M,
      Present (affineField A P s) 0 E ∧ Present (affineField A P s) (axialComparisonPhase 1) E}.Finite := by
  obtain ⟨ψ,htr,hψ,hP⟩ := profile_as_pullback b hb hp m hm
  have h := physicalShearAdjustment_collisions_finite_below htr hψ A hA hs _ _ (periodicShearMatrix_psd m)
    0 (axialComparisonPhase 1) (fun N _ => ⟨Real.pi^2/2,by positivity,fun E _ => periodicShearMatrix_spectral_gap m E⟩)
    s₀ s₁ M
  dsimp only at h
  rwa [hP] at h

end PeriodicAcoustic
