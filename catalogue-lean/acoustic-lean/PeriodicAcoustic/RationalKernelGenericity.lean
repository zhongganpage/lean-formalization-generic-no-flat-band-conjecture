import PeriodicAcoustic.RationalKernelFactor
import PeriodicAcoustic.ConstantIncrementGenericity

/-! The generic constant-increment result for a nonzero PSD matrix with
rational kernel, stated directly in terms of the entries of the increment. -/

noncomputable section
open Matrix Set
open scoped BigOperators
namespace PeriodicAcoustic

theorem real_psd_symmetric {B : Matrix (Fin 3) (Fin 3) ℝ} (hB : B.PosSemidef) :
    ∀ i j, B i j = B j i := by
  intro i j
  simpa only [Matrix.conjTranspose_apply, star_trivial] using (congrFun (congrFun hB.isHermitian.eq j) i)

/-- Fix a first phase and prescribe any open region for the second phase.
One comparison phase in that region works for all admissible parameters
outside a countable set, simultaneously at every energy. -/
theorem rationalKernelAdjustment_collisions_countable_in_open
    (A : Field) (hA : BoundedField A) (hAs : ∀ x i j,A x i j = A x j i)
    (B : Matrix (Fin 3) (Fin 3) ℝ) (hB : B.PosSemidef) (hn : B ≠ 0) (hker : HasRationalKernel B)
    (k₀ : Phase) (U : Set Phase) (hU : IsOpen U) (hU₀ : U.Nonempty) :
    ∃ k ∈ U, {s ∈ constantAdjustmentDomain A B (real_psd_symmetric hB) |
      ∃ E, Present (affineField A (constantTensor B (real_psd_symmetric hB)).field s) k₀ E ∧
           Present (affineField A (constantTensor B (real_psd_symmetric hB)).field s) k E}.Countable := by
  obtain ⟨_,L,hL,H,hfac,a,ha,hH⟩ := rationalKernel_quadratic_factor B hB hn hker
  obtain ⟨k,hk,hgap⟩ := nonzero_integerFactor_compact_gaps B L hL H hfac a ha hH k₀ U hU hU₀
  have hPSD : RealElliptic (constantTensor B (real_psd_symmetric hB)).field 0 := by
    intro x v
    have hentry (i j : Fin 3) : (constantTensor B (real_psd_symmetric hB)).field x i j = B i j :=
      constantTensor_field (fun i j => B i j) _ x i j
    simp only [hentry, zero_mul]
    rw [hfac]
    exact (mul_nonneg ha.le (Finset.sum_nonneg fun _ _ => sq_nonneg _)).trans (hH _)
  exact ⟨k,hk,constantAdjustment_collisions_countable A hA hAs B (real_psd_symmetric hB)
    hPSD k₀ k (fun M _ => hgap (Icc 0 M) isCompact_Icc)⟩

/-- For every bounded real symmetric base field, the flat-band parameters
inside the uniformly elliptic parameter domain form a countable set. -/
theorem rationalKernelAdjustment_flat_parameters_countable
    (A : Field) (hA : BoundedField A) (hAs : ∀ x i j,A x i j = A x j i)
    (B : Matrix (Fin 3) (Fin 3) ℝ) (hB : B.PosSemidef) (hn : B ≠ 0) (hker : HasRationalKernel B) :
    {s ∈ constantAdjustmentDomain A B (real_psd_symmetric hB) |
      ¬ NoFlatOn (affineField A (constantTensor B (real_psd_symmetric hB)).field s) univ}.Countable := by
  obtain ⟨_,L,hL,H,hfac,a,ha,hH⟩ := rationalKernel_quadratic_factor B hB hn hker
  exact integerFactorAdjustment_flat_parameters_countable A hA hAs B (real_psd_symmetric hB)
    L hL H hfac a ha hH

end PeriodicAcoustic
