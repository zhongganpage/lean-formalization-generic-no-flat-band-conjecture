import PeriodicAcoustic.Class38ConstantPhasePanel
import PeriodicAcoustic.Class38DegreeTwoBridge
import PeriodicAcoustic.DirectionProjection
import PeriodicAcoustic.SmoothFourierDecay

/-! The actual bridge vanishes between retained constant-transverse
shells when the chosen phase excludes each of its Fourier shifts. -/

noncomputable section

open MeasureTheory Set UnitAddTorus
open scoped Classical ComplexConjugate InnerProductSpace

namespace PeriodicAcoustic.Class38

open Class37 Class43
attribute [local instance] circleHaarMeasureSpace

/-- The retained physical Fourier labels on the two crossing axial rows. -/
def constantDegreeTwoBridgeShell (M : Matrix (Fin 2) (Fin 2) ℝ) (E L : ℝ)
    (b c : TransversePhase) : Set Index :=
  {n | (n 0 = -1 ∨ n 0 = 1) ∧ (fun j => n j.succ) ∈
    freeTransverseShell M (2*Real.pi) E L (shiftedTransversePhase b c (n 0))}

/-- The orthogonal projection onto the retained physical shell. -/
def constantDegreeTwoBridgeShellProjection (M : Matrix (Fin 2) (Fin 2) ℝ) (E L : ℝ)
    (b c : TransversePhase) : CellL2 →L[ℂ] CellL2 := by
  classical
  exact labelL2Projection (fun n => if n ∈ constantDegreeTwoBridgeShell M E L b c then 1 else 0) 1

theorem constantDegreeTwoBridgeShellProjection_coeff (M : Matrix (Fin 2) (Fin 2) ℝ) (E L : ℝ)
    (b c : TransversePhase) (u : CellL2) (n : Index) :
    mFourierCoeff (constantDegreeTwoBridgeShellProjection M E L b c u) n =
      if n ∈ constantDegreeTwoBridgeShell M E L b c then mFourierCoeff u n else 0 := by
  rw [constantDegreeTwoBridgeShellProjection,labelL2Projection_coeff]
  split_ifs <;> simp_all

theorem constantDegreeTwoBridgeShellProjection_norm_le (M : Matrix (Fin 2) (Fin 2) ℝ) (E L : ℝ)
    (b c : TransversePhase) : ‖constantDegreeTwoBridgeShellProjection M E L b c‖ ≤ 1 := by
  classical
  apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
  intro f
  rw [one_mul,← (mFourierBasis (d := Fin 3)).repr.norm_map (constantDegreeTwoBridgeShellProjection M E L b c f),
    ← (mFourierBasis (d := Fin 3)).repr.norm_map f]
  apply lp.norm_mono (by norm_num)
  intro n
  rw [mFourierBasis_repr,mFourierBasis_repr,constantDegreeTwoBridgeShellProjection_coeff]
  split_ifs <;> simp

theorem constantDegreeTwoBridgeShellProjection_adjoint (M : Matrix (Fin 2) (Fin 2) ℝ) (E L : ℝ)
    (b c : TransversePhase) :
    (constantDegreeTwoBridgeShellProjection M E L b c).adjoint =
      constantDegreeTwoBridgeShellProjection M E L b c := by
  unfold constantDegreeTwoBridgeShellProjection labelL2Projection
  exact isSelfAdjoint_starProjection _

private theorem degreeTwoBridge_shift_coeff_zero (α : Cell → ℝ) (hα : Continuous α)
    {S : Finset TransverseIndex}
    (hα₂ : ∀ q ∉ S, mFourierCoeff (fun y => axialSliceFourierCoeff α y 2) q = 0)
    {n m : Index} (hn : n 0 = 1) (hm : m 0 = -1)
    (hsep : (fun j : Fin 2 => n j.succ)-(fun j : Fin 2 => m j.succ) ∉ S) :
    axialProfileCoeff α (n-m) = 0 := by
  let q : TransverseIndex := (fun j => n j.succ)-(fun j => m j.succ)
  have he : (n-m) = Fin.cases 2 q := by
    funext j
    refine Fin.cases ?_ (fun j => rfl) j
    change n 0-m 0 = 2
    rw [hn,hm]
    norm_num
  rw [he,← mFourierCoeff_axialSliceFourierCoeff α hα]
  exact hα₂ q hsep

/-- Fourier support of the second axial coefficient and simultaneous shell
avoidance give exact annihilation of the compressed physical bridge. -/
theorem constantDegreeTwoBridge_shellCompression_eq_zero
    (α : Cell → ℝ) (hα : Continuous α) (τ : ℝ) (M : Matrix (Fin 2) (Fin 2) ℝ) (E L : ℝ)
    (b c : TransversePhase) (S : Finset TransverseIndex)
    (hα₂ : ∀ q ∉ S, mFourierCoeff (fun y => axialSliceFourierCoeff α y 2) q = 0)
    (havoid : ∀ q ∈ S, ∀ m n,
      m ∈ freeTransverseShell M (2*Real.pi) E L (shiftedTransversePhase b c (-1)) →
      n ∈ freeTransverseShell M (2*Real.pi) E L (shiftedTransversePhase b c 1) → n-m ≠ q) :
    let χ := constantDegreeTwoBridgeShellProjection M E L b c
    χ.comp ((degreeTwoAxialBridge α hα τ).comp χ) = 0 := by
  classical
  let χ := constantDegreeTwoBridgeShellProjection M E L b c
  let T := axialProfileMultiplier α hα
  let B := constantDegreeTwoBridgeShell M E L b c
  have hzeroPlus {n m : Index} (hn : n ∈ B) (hm : m ∈ B)
      (hr : n 0 = 1) (ht : m 0 = -1) : axialProfileCoeff α (n-m) = 0 := by
    have hx := hn.2
    have hy := hm.2
    rw [hr] at hx
    rw [ht] at hy
    apply degreeTwoBridge_shift_coeff_zero α hα hα₂ hr ht
    intro hq
    exact havoid _ hq _ _ hy hx rfl
  have hzeroMinus {n m : Index} (hn : n ∈ B) (hm : m ∈ B)
      (hr : n 0 = -1) (ht : m 0 = 1) : axialProfileCoeff α (n-m) = 0 := by
    have hh := hzeroPlus hm hn ht hr
    change mFourierCoeff (fun x => (α x : ℂ)) (m-n) = 0 at hh
    change mFourierCoeff (fun x => (α x : ℂ)) (n-m) = 0
    rw [show n-m = -(m-n) by abel,← mFourierCoeff_conj_of_real,hh,map_zero]
  have hrow (r : ℤ) (n : Index) (f : CellL2)
      (hz : ∀ m ∈ B, m 0 = r → axialProfileCoeff α (n-m) = 0) :
      mFourierCoeff (T (axialL2Projection r (χ f))) n = 0 := by
    have hsum := axialMultiplier_coeff_hasSum α hα (axialL2Projection r (χ f)) n
    have hterm (m : Index) :
        mFourierCoeff (axialL2Projection r (χ f)) m*axialProfileCoeff α (n-m) = 0 := by
      rw [axialL2Projection_coeff,constantDegreeTwoBridgeShellProjection_coeff]
      by_cases hm : m ∈ B <;> by_cases hr : m 0 = r <;> simp [hm,hr,B,hz]
    simpa only [hterm,tsum_zero] using hsum.tsum_eq.symm
  ext f : 1
  apply mFourierBasis.repr.injective
  apply lp.ext
  funext n
  simp only [ContinuousLinearMap.comp_apply,zero_apply,mFourierBasis_repr,
    constantDegreeTwoBridgeShellProjection_coeff]
  rw [← coefficientCLM_apply n (0 : CellL2),map_zero]
  by_cases hn : n ∈ B
  · rw [ite_eq_left hn]
    rw [degreeTwoAxialBridge,smul_apply,add_apply,← coefficientCLM_apply,map_smul,map_add]
    simp only [coefficientCLM_apply,ContinuousLinearMap.comp_apply,axialL2Projection_coeff]
    rcases hn.1 with hr | hr
    · rw [ite_eq_right (by omega : n 0 ≠ 1),ite_eq_left hr,zero_add,hrow 1 n f
        (fun m hm hh => hzeroMinus hn hm hr hh),smul_zero]
    · rw [ite_eq_left hr,ite_eq_right (by omega : n 0 ≠ -1),add_zero,hrow (-1) n f
        (fun m hm hh => hzeroPlus hn hm hr hh),smul_zero]
  · exact ite_eq_right hn

end PeriodicAcoustic.Class38
