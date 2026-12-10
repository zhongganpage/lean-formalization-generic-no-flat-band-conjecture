import PeriodicAcoustic.Class39ShellMatrix
import PeriodicAcoustic.Class39OmittedAxialEnvelope
import PeriodicAcoustic.Class37AxialSliceFourier

/-! Exact transverse matrix of a finite compression of the omitted axial
principal and potential terms. -/

noncomputable section

open Set UnitAddTorus
open scoped BigOperators Classical InnerProductSpace

namespace PeriodicAcoustic.Class39

open Class31 Class37 Class38 Class43

attribute [local instance] circleHaarMeasureSpace

/-- The omitted terms involving only the indicated axial rows and columns. -/
def finiteOmittedAxialMatrix (N : ℕ) (rows : Finset ℤ) (W : AxialBlockFamily) :
    CellL2 →L[ℂ] CellL2 :=
  ∑ r ∈ rows, ∑ m ∈ rows, if IsOmittedAxialPair N r m then projectedAxialBlock W r m else 0

private theorem axialL2Projection_shellMatrixMode (r m : ℤ) (t : TransverseIndex) :
    axialL2Projection r (mFourierBasis (shellMatrixMode m t)) =
      if r = m then mFourierBasis (shellMatrixMode m t) else 0 := by
  apply mFourierBasis.repr.injective
  apply lp.ext
  funext n
  simp only [mFourierBasis_repr,axialL2Projection_coeff]
  by_cases hn : n = shellMatrixMode m t
  · subst n
    change (if m = r then _ else _) = _
    by_cases hr : r = m
    · subst r
      simp only [ite_true]
    · rw [ite_eq_right (Ne.symm hr),ite_eq_right hr,← coefficientCLM_apply,map_zero]
  · have hc : mFourierCoeff (mFourierBasis (shellMatrixMode m t)) n = 0 := by
      rw [← mFourierBasis_repr,HilbertBasis.repr_self,lp.single_apply,Pi.single_apply,
        ite_eq_right hn]
    rw [hc,ite_self]
    split_ifs with hr
    · exact hc.symm
    · rw [← coefficientCLM_apply,map_zero]

private theorem projectedAxialBlock_shellMatrixMode
    (W : AxialBlockFamily) (r s h k : ℤ) (n m : TransverseIndex) :
    mFourierCoeff (projectedAxialBlock W h k (mFourierBasis (shellMatrixMode s m)))
      (shellMatrixMode r n) =
      if h = r ∧ k = s then
        mFourierCoeff (W h k (mFourierBasis (shellMatrixMode s m))) (shellMatrixMode r n) else 0 := by
  simp only [projectedAxialBlock,ContinuousLinearMap.comp_apply,axialL2Projection_coeff,
    axialL2Projection_shellMatrixMode]
  change (if r = h then _ else _) = _
  by_cases hh : h = r
  · subst h
    by_cases hk : k = s
    · subst k
      simp only [ite_true,and_self]
    · rw [ite_eq_left rfl,ite_eq_right hk,map_zero,ite_eq_right (by simp [hk]),
        ← coefficientCLM_apply,map_zero]
  · simp only [hh,Ne.symm hh,false_and,ite_false]

/-- A source and target row in the finite matrix pick out their one
physical block exactly. -/
theorem finiteOmittedAxialMatrix_coeff
    (N : ℕ) (rows : Finset ℤ) (W : AxialBlockFamily)
    {r s : ℤ} (hr : r ∈ rows) (hs : s ∈ rows) (n m : TransverseIndex) :
    mFourierCoeff (finiteOmittedAxialMatrix N rows W (mFourierBasis (shellMatrixMode s m)))
      (shellMatrixMode r n) =
      if IsOmittedAxialPair N r s then
        mFourierCoeff (W r s (mFourierBasis (shellMatrixMode s m))) (shellMatrixMode r n) else 0 := by
  let f : CellL2 := mFourierBasis (shellMatrixMode s m)
  let C := coefficientCLM (shellMatrixMode r n)
  rw [← coefficientCLM_apply]
  change C (finiteOmittedAxialMatrix N rows W f) = _
  have hEval (G : Finset ℤ) (B : ℤ → CellL2 →L[ℂ] CellL2) :
      (∑ k ∈ G, B k) f = ∑ k ∈ G, B k f := sum_apply ..
  have hh (h k : ℤ) : C ((if IsOmittedAxialPair N h k then projectedAxialBlock W h k else 0) f) =
      if h = r ∧ k = s then
        (if IsOmittedAxialPair N h k then mFourierCoeff (W h k f) (shellMatrixMode r n) else 0)
      else 0 := by
    by_cases hm : IsOmittedAxialPair N h k
    · rw [ite_eq_left hm,ite_eq_left hm]
      rw [show C (projectedAxialBlock W h k f) = mFourierCoeff (projectedAxialBlock W h k f)
        (shellMatrixMode r n) from coefficientCLM_apply _ _]
      exact projectedAxialBlock_shellMatrixMode W r s h k n m
    · simp only [hm,ite_false,zero_apply,map_zero,ite_self]
  unfold finiteOmittedAxialMatrix
  simp only [hEval,map_sum,hh]
  rw [Finset.sum_eq_single_of_mem r hr]
  · rw [Finset.sum_eq_single_of_mem s hs]
    · simp only [true_and,ite_true,f]
    · intro k _ hk
      simp only [hk,and_false,ite_false]
  · intro h _ hh
    simp only [hh,false_and,ite_false,Finset.sum_const_zero]

private theorem shellMatrixMode_sub (r s : ℤ) (n m : TransverseIndex) :
    shellMatrixMode r n - shellMatrixMode s m = shellMatrixMode (r-s) (n-m) := by
  funext j
  refine Fin.cases ?_ (fun k => ?_) j <;> rfl

private theorem axialProfileMultiplier_shellMatrixMode_coeff (d : Cell → ℝ) (hd : Continuous d)
    (r s : ℤ) (n m : TransverseIndex) :
    mFourierCoeff (axialProfileMultiplier d hd (mFourierBasis (shellMatrixMode s m)))
      (shellMatrixMode r n) = mFourierCoeff (fun y => axialSliceFourierCoeff d y (r-s)) (n-m) := by
  rw [← mFourierBasis_repr,HilbertBasis.repr_apply_apply,inner_axialProfileMultiplier_modes,
    shellMatrixMode_sub]
  exact (mFourierCoeff_axialSliceFourierCoeff d hd (r-s) (n-m)).symm

/-- Transverse coefficients of the finite omitted physical principal and
potential matrix at complex axial phase `z`. -/
def omittedShellMatrixCoeff (N : ℕ) (z : ℂ) (d U : Cell → ℝ)
    (r s : ℤ) (q : TransverseIndex) : ℂ :=
  if IsOmittedAxialPair N r s then
    (class39ShiftedAxialMomentum z r * class39ShiftedAxialMomentum z s) *
      mFourierCoeff (fun y => axialSliceFourierCoeff d y (r-s)) q +
      mFourierCoeff (fun y => axialSliceFourierCoeff U y (r-s)) q
  else 0

/-- Actual Fourier entries of the finite omitted principal and potential
operator depend on transverse labels only through their difference. -/
theorem finiteOmittedAxialMatrix_physical_coeff
    (N : ℕ) (rows : Finset ℤ) (z : ℂ)
    (d U : Cell → ℝ) (hd : Continuous d) (hU : Continuous U)
    {r s : ℤ} (hr : r ∈ rows) (hs : s ∈ rows) (n m : TransverseIndex) :
    mFourierCoeff
      (finiteOmittedAxialMatrix N rows
        (class39OmittedBlocks z (axialProfileMultiplier d hd) (axialProfileMultiplier U hU))
        (mFourierBasis (shellMatrixMode s m))) (shellMatrixMode r n) =
      omittedShellMatrixCoeff N z d U r s (n-m) := by
  rw [finiteOmittedAxialMatrix_coeff _ _ _ hr hs]
  unfold omittedShellMatrixCoeff
  split_ifs with h
  · simp only [class39OmittedBlocks,add_apply,smul_apply]
    rw [← coefficientCLM_apply,map_add,map_smul]
    simp only [coefficientCLM_apply,smul_eq_mul,axialProfileMultiplier_shellMatrixMode_coeff]
  · rfl

/-- Squared norm bound for the actual finite omitted operator compressed
to a common transverse free shell in all retained axial rows. -/
theorem constantZeroSlope_omittedShellMatrix_opNorm_sq_le
    (G : Matrix (Fin 2) (Fin 2) ℝ) (E L : ℝ) (b : TransversePhase)
    (N : ℕ) (rows : Finset ℤ) (S : Finset TransverseIndex) (z : ℂ)
    (d U : Cell → ℝ) (hd : Continuous d) (hU : Continuous U)
    (hS : ∀ n, n ∈ S ↔ n ∈ freeTransverseShell G (2*Real.pi) E L b) :
    let χ := constantFiniteHopShellProjection G E L b 0 rows
    let K := finiteOmittedAxialMatrix N rows
      (class39OmittedBlocks z (axialProfileMultiplier d hd) (axialProfileMultiplier U hU))
    ‖χ.comp (K.comp χ)‖^2 ≤
      ∑ n ∈ S, ∑ m ∈ S, shellMatrixCoefficientMass rows (omittedShellMatrixCoeff N z d U) (n-m) := by
  dsimp only
  apply constantZeroSlope_shellMatrix_opNorm_sq_le _ _ _ _ _ _ _ _ hS
  intro r hr s hs n _ m _
  exact finiteOmittedAxialMatrix_physical_coeff N rows z d U hd hU hr hs n m

end PeriodicAcoustic.Class39
