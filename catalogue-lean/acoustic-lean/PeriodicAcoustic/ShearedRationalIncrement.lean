import PeriodicAcoustic.RationalKernelGenericity
import PeriodicAcoustic.ShearFiniteWindows

/-! A smooth volume-preserving shear of a nonzero constant positive
semidefinite matrix with rational kernel gives generic material parameters.
The physical increment may have any rank. -/

noncomputable section

open Matrix Set
open scoped ContDiff Matrix

namespace PeriodicAcoustic

/-- Choose a comparison phase for the actual sheared family, with countably
many all-energy collisions and compact-window finiteness at the same phases.
In particular this covers the ordinary-mass shear construction of Class 199. -/
theorem shearedRationalIncrement_comparison {ψ : Cell → ℝ} (hp : TransverseFunction ψ)
    (hψ : ContDiff ℝ ∞ (ψ ∘ torusProjection)) (A : Field) (hA : BoundedField A)
    (hAs : ∀ x i j, A x i j = A x j i) (B : Matrix (Fin 3) (Fin 3) ℝ)
    (hB : B.PosSemidef) (hn : B ≠ 0) (hker : HasRationalKernel B)
    (k₀ : Phase) (U : Set Phase) (hU : IsOpen U) (hU₀ : U.Nonempty) :
    let P := shearPullbackField ψ (constantTensor B (real_psd_symmetric hB)).field
    ∃ k ∈ U,
      {s : ℝ | (∃ a > 0, RealElliptic (affineField A P s) a) ∧
        ∃ E, Present (affineField A P s) k₀ E ∧ Present (affineField A P s) k E}.Countable ∧
      ∀ s₀ s₁ M : ℝ, (∀ s ∈ Icc s₀ s₁, ∃ a > 0, RealElliptic (affineField A P s) a) →
        {s ∈ Icc s₀ s₁ | ∃ E ≤ M, Present (affineField A P s) k₀ E ∧
          Present (affineField A P s) k E}.Finite := by
  obtain ⟨_,L,hL,H,hfac,a,ha,hH⟩ := rationalKernel_quadratic_factor B hB hn hker
  obtain ⟨k,hk,hgap⟩ := nonzero_integerFactor_compact_gaps B L hL H hfac a ha hH k₀ U hU hU₀
  have hgap' (M : ℝ) (_ : 0 < M) := hgap (Icc 0 M) isCompact_Icc
  have hPSD : RealElliptic (constantTensor B (real_psd_symmetric hB)).field 0 := by
    intro x v
    have hentry (i j : Fin 3) : (constantTensor B (real_psd_symmetric hB)).field x i j = B i j :=
      constantTensor_field (fun i j => B i j) _ x i j
    simp only [hentry, zero_mul]
    rw [hfac]
    exact (mul_nonneg ha.le (Finset.sum_nonneg fun _ _ => sq_nonneg _)).trans (hH _)
  exact ⟨k,hk,physicalShearAdjustment_collisions_countable hp hψ A hA hAs B (real_psd_symmetric hB)
    hPSD k₀ k hgap', physicalShearAdjustment_collisions_finite_below hp hψ A hA hAs B
    (real_psd_symmetric hB) hPSD k₀ k hgap'⟩

/-- The exact sheared increment is flat-band-free outside a countable set
of admissible parameters. -/
theorem shearedRationalIncrement_flat_parameters_countable {ψ : Cell → ℝ} (hp : TransverseFunction ψ)
    (hψ : ContDiff ℝ ∞ (ψ ∘ torusProjection)) (A : Field) (hA : BoundedField A)
    (hAs : ∀ x i j, A x i j = A x j i) (B : Matrix (Fin 3) (Fin 3) ℝ)
    (hB : B.PosSemidef) (hn : B ≠ 0) (hker : HasRationalKernel B) :
    let P := shearPullbackField ψ (constantTensor B (real_psd_symmetric hB)).field
    {s : ℝ | (∃ a > 0, RealElliptic (affineField A P s) a) ∧
      ¬ NoFlatOn (affineField A P s) univ}.Countable := by
  obtain ⟨k,_,hcount,_⟩ := shearedRationalIncrement_comparison hp hψ A hA hAs B hB hn hker 0 univ
    isOpen_univ univ_nonempty
  refine hcount.mono ?_
  rintro s ⟨hs,hbad⟩
  refine ⟨hs,?_⟩
  by_contra hno
  exact hbad (SeparatedFibres.noFlatOn fun E hE => hno ⟨E,hE⟩)

/-- An integer active-coordinate map can be followed by any positive
definite real matrix. Coordinate projections recover the active blocks
of the ordinary-mass construction. -/
def integerActiveIncrement {r : ℕ} (L : Matrix (Fin r) (Fin 3) ℤ)
    (C : Matrix (Fin r) (Fin r) ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  let M := L.map (fun a => (a : ℝ))
  Mᴴ * C * M

theorem integerActiveIncrement_psd {r : ℕ} (L : Matrix (Fin r) (Fin 3) ℤ)
    {C : Matrix (Fin r) (Fin r) ℝ} (hC : C.PosDef) : (integerActiveIncrement L C).PosSemidef :=
  hC.posSemidef.conjTranspose_mul_mul_same _

theorem integerActiveIncrement_kernel {r : ℕ} (L : Matrix (Fin r) (Fin 3) ℤ)
    {C : Matrix (Fin r) (Fin r) ℝ} (hC : C.PosDef) (v : Phase) :
    integerActiveIncrement L C *ᵥ v = 0 ↔ (L.map (fun a => (a : ℝ))) *ᵥ v = 0 := by
  let M := L.map (fun a => (a : ℝ))
  change (Mᴴ * C * M) *ᵥ v = 0 ↔ M *ᵥ v = 0
  constructor
  · intro hz
    by_contra hMv
    have hp := hC.dotProduct_mulVec_pos hMv
    have h := congrArg (fun w => star v ⬝ᵥ w) hz
    rw [dotProduct_zero] at h
    have h' : 0 < star v ⬝ᵥ ((Mᴴ * C * M) *ᵥ v) := by
      simpa only [star_mulVec, dotProduct_mulVec, vecMul_vecMul, Matrix.mul_assoc] using hp
    exact (lt_irrefl 0) (h ▸ h')
  · intro hz
    rw [← mulVec_mulVec, hz, mulVec_zero]

theorem integerActiveIncrement_nonzero {r : ℕ} {L : Matrix (Fin r) (Fin 3) ℤ}
    (hL : ∃ i j, L i j ≠ 0) {C : Matrix (Fin r) (Fin r) ℝ} (hC : C.PosDef) :
    integerActiveIncrement L C ≠ 0 := by
  obtain ⟨i,j,hij⟩ := hL
  intro hzero
  have h := (integerActiveIncrement_kernel L hC (Pi.single j 1)).mp (by rw [hzero, zero_mulVec])
  have hi := congrFun h i
  have hL0 : (L i j : ℝ) = 0 := by
    simpa only [Matrix.mulVec_single_one, Matrix.col_apply, Matrix.map_apply, Pi.zero_apply] using hi
  exact hij (by exact_mod_cast hL0)

theorem integerActiveIncrement_hasRationalKernel {r : ℕ} (L : Matrix (Fin r) (Fin 3) ℤ)
    {C : Matrix (Fin r) (Fin r) ℝ} (hC : C.PosDef) : HasRationalKernel (integerActiveIncrement L C) := by
  refine ⟨r,L,fun v => ?_⟩
  rw [integerActiveIncrement_kernel L hC]
  rfl

/-- Smooth shears permit coupled geometry while keeping the active block's
full positive definite stiffness. -/
theorem shearedIntegerActiveIncrement_flat_parameters_countable {ψ : Cell → ℝ} (hp : TransverseFunction ψ)
    (hψ : ContDiff ℝ ∞ (ψ ∘ torusProjection)) (A : Field) (hA : BoundedField A)
    (hAs : ∀ x i j, A x i j = A x j i) {r : ℕ} (L : Matrix (Fin r) (Fin 3) ℤ)
    (hL : ∃ i j, L i j ≠ 0) (C : Matrix (Fin r) (Fin r) ℝ) (hC : C.PosDef) :
    let B := integerActiveIncrement L C
    let P := shearPullbackField ψ (constantTensor B (real_psd_symmetric (integerActiveIncrement_psd L hC))).field
    {s : ℝ | (∃ a > 0, RealElliptic (affineField A P s) a) ∧
      ¬ NoFlatOn (affineField A P s) univ}.Countable :=
  shearedRationalIncrement_flat_parameters_countable hp hψ A hA hAs _ (integerActiveIncrement_psd L hC)
    (integerActiveIncrement_nonzero hL hC) (integerActiveIncrement_hasRationalKernel L hC)

end PeriodicAcoustic
