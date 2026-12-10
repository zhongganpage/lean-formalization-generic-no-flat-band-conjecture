import PeriodicAcoustic.Class63PhysicalCoreFourier
import PeriodicAcoustic.Class63LiftExteriorInverse

/-! A bounded diagonal normalization implements the strong Fourier
domain of the literal four-row core. -/

noncomputable section

open scoped BigOperators

namespace PeriodicAcoustic.Class63

open Class56 Class59

private def coreScalarDiagonal (w : TransverseIndex → ℝ) (h : ∀ m, |w m| ≤ 1) :
    TransverseBlockL2 ℂ →L[ℂ] TransverseBlockL2 ℂ :=
  transverseBlockShift 0 (fun m => (w m : ℂ) • (1 : ℂ →L[ℂ] ℂ)) 1 fun m => by
    rw [norm_smul,Complex.norm_real,Real.norm_eq_abs]
    exact (mul_le_mul_of_nonneg_left ContinuousLinearMap.norm_id_le (abs_nonneg _)).trans
      (by rw [mul_one]; exact h m)

def coreDiagonal (w : TransverseIndex → ℝ) (h : ∀ m, |w m| ≤ 1) :
    CoreTransverseRows →L[ℂ] CoreTransverseRows :=
  blockRowOperator fun i j => if j = i then coreScalarDiagonal w h else 0

theorem coreDiagonal_apply (w : TransverseIndex → ℝ) (h : ∀ m, |w m| ≤ 1)
    (f : CoreTransverseRows) (i : Fin 4) (m : TransverseIndex) :
    coreDiagonal w h f i m = (w m : ℂ)*f i m := by
  rw [coreDiagonal,blockRowOperator_apply]
  simp only [lp.coeFn_sum,Finset.sum_apply]
  rw [Finset.sum_eq_single i]
  · simp only [ite_true,coreScalarDiagonal,transverseBlockShift_apply,sub_zero,smul_apply,
      one_apply_eq_self,smul_eq_mul]
  · intro j _ hj
    simp [hj]
  · simp

theorem coreDiagonal_norm_le (w : TransverseIndex → ℝ) (h : ∀ m, |w m| ≤ 1) :
    ‖coreDiagonal w h‖ ≤ 1 := by
  unfold coreDiagonal
  apply norm_blockRowOperator_le _ (fun (i j : Fin 4) => if j = i then 1 else 0) zero_le_one
  · intro i j
    split
    · exact transverseBlockShift_opNorm_le _ _ _ _
    · simp
  · intro i
    simp
  · intro j
    simp

def coreKineticParameter (i : Fin 7) (e : ℝ) (m : TransverseIndex) : ℝ :=
  transverseEnergy (windowRow i) m-e

def coreInverseWeight (d : ℝ) : ℝ := (1+|d|)⁻¹
def coreScaledKineticWeight (d : ℝ) : ℝ := d*coreInverseWeight d

private theorem abs_coreInverseWeight_le_one (d : ℝ) : |coreInverseWeight d| ≤ 1 := by
  have h : 0 < 1+|d| := by positivity
  rw [coreInverseWeight,abs_of_nonneg (inv_nonneg.mpr h.le),inv_le_one₀ h]
  exact le_add_of_nonneg_right (abs_nonneg d)

private theorem abs_coreScaledKineticWeight_le_one (d : ℝ) : |coreScaledKineticWeight d| ≤ 1 := by
  rw [coreScaledKineticWeight,coreInverseWeight,abs_mul,abs_inv,abs_of_pos (by positivity : 0 < 1+|d|),
    ← div_eq_mul_inv]
  exact (div_le_one (by positivity : 0 < 1+|d|)).mpr (le_add_of_nonneg_left zero_le_one)

def coreWeightInverse (i : Fin 7) (e : ℝ) : CoreTransverseRows →L[ℂ] CoreTransverseRows :=
  coreDiagonal (fun m => coreInverseWeight (coreKineticParameter i e m))
    (fun _ => abs_coreInverseWeight_le_one _)

def coreWeightedKinetic (i : Fin 7) (e : ℝ) : CoreTransverseRows →L[ℂ] CoreTransverseRows :=
  coreDiagonal (fun m => coreScaledKineticWeight (coreKineticParameter i e m))
    (fun _ => abs_coreScaledKineticWeight_le_one _)

def preconditionedCore (i : Fin 7) (e : ℝ) (B : CoreTransverseRows →L[ℂ] CoreTransverseRows) :
    CoreTransverseRows →L[ℂ] CoreTransverseRows :=
  coreWeightedKinetic i e+B.comp (coreWeightInverse i e)

theorem coreWeightedKinetic_apply (i : Fin 7) (e : ℝ)
    (v : CoreTransverseRows) (r : Fin 4) (m : TransverseIndex) :
    coreWeightedKinetic i e v r m = (coreKineticParameter i e m : ℂ)*coreWeightInverse i e v r m := by
  rw [coreWeightedKinetic,coreWeightInverse,coreDiagonal_apply,coreDiagonal_apply,coreScaledKineticWeight,
    Complex.ofReal_mul,mul_assoc]

/-- The bounded solution supplies both the value and its kinetic part,
so the exact strong equation holds on all transverse labels. -/
theorem preconditionedCore_solves_strong_rows (i : Fin 7) (e : ℝ)
    (B : CoreTransverseRows →L[ℂ] CoreTransverseRows)
    (f v : CoreTransverseRows) (h : preconditionedCore i e B v = f) :
    let u := coreWeightInverse i e v
    ∀ r m, (coreKineticParameter i e m : ℂ)*u r m+B u r m = f r m := by
  intro u r m
  have hr := congrArg (fun z : CoreTransverseRows => z r m) h
  change (coreWeightedKinetic i e v+B u) r m = f r m at hr
  simpa only [PiLp.add_apply,lp.coeFn_add,Pi.add_apply,coreWeightedKinetic_apply,u] using hr

end PeriodicAcoustic.Class63
