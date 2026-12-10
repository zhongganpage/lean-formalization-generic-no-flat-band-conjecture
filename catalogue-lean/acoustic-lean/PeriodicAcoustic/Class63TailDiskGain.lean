import PeriodicAcoustic.Class63WindowData

/-! The Class 63 trace-to-disk inequality and the small-gain argument
that removes the exterior correction from the physical kernel test. -/

noncomputable section

open UnitAddTorus
open scoped InnerProductSpace

namespace PeriodicAcoustic.Class63

attribute [local instance] circleHaarMeasureSpace

section Disk

variable {X Y : Type*} [NormedAddCommGroup X] [InnerProductSpace ℂ X]
  [NormedAddCommGroup Y] [InnerProductSpace ℂ Y] [CompleteSpace X] [CompleteSpace Y]

omit [CompleteSpace Y] in
/-- The boundary compression lies in the disk of radius 1/2 centered
at the signed imaginary half-identity. -/
theorem tailDisk_of_signed_trace (C S : Y →L[ℂ] Y)
    (hS : ∀ f, ‖S f‖ = ‖f‖)
    (hTrace : ∀ f, ‖C f‖^2 ≤ -(inner ℂ (S f) (C f)).im) :
    ‖C+(Complex.I/2 : ℂ) • S‖ ≤ (1/2 : ℝ) := by
  apply ContinuousLinearMap.opNorm_le_bound _ (by norm_num)
  intro f
  change ‖C f+(Complex.I/2 : ℂ) • S f‖ ≤ (1/2 : ℝ)*‖f‖
  apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
  have hCross : 2*(inner ℂ (C f) ((Complex.I/2 : ℂ) • S f)).re =
      (inner ℂ (S f) (C f)).im := by
    rw [inner_smul_right]
    norm_num [Complex.mul_re, Complex.div_re, Complex.div_im, Complex.normSq_apply,
      Complex.conj_re, Complex.conj_im, Complex.I_re, Complex.I_im]
    have h := congrArg Complex.im (inner_conj_symm (C f) (S f))
    rw [Complex.conj_im] at h
    linarith only [h]
  have hN : ‖(Complex.I/2 : ℂ) • S f‖^2 = (1/4 : ℝ)*‖f‖^2 := by
    rw [norm_smul, norm_div, Complex.norm_I, hS]
    norm_num
    ring
  rw [norm_add_sq (𝕜 := ℂ), RCLike.re_eq_complex_re, hCross, hN]
  nlinarith only [hTrace f]

/-- The signed-trace form bound yields the disk for the exact
compressed tail inverse, provided the boundary intertwines the signs. -/
theorem compressedTailInverse_disk (A : X ≃L[ℂ] X) (P : X →L[ℂ] Y)
    (Sx : X →L[ℂ] X) (Sy : Y →L[ℂ] Y) (hSym : IsSelfAdjoint Sy)
    (hSign : ∀ f, ‖Sy f‖ = ‖f‖) (hIntertwine : ∀ u, P (Sx u) = Sy (P u))
    (hTrace : ∀ u, ‖P u‖^2 ≤ (inner ℂ (Sx u) (A u)).im) :
    ‖P.comp (A.symm.toContinuousLinearMap.comp P.adjoint)+(Complex.I/2 : ℂ) • Sy‖ ≤
      (1/2 : ℝ) := by
  apply tailDisk_of_signed_trace _ _ hSign
  intro f
  let u := A.symm (P.adjoint f)
  have h := hTrace u
  have hu : A u = P.adjoint f := A.apply_symm_apply _
  rw [hu, ContinuousLinearMap.adjoint_inner_right, hIntertwine] at h
  have hs := (ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp hSym) (P u) f
  change inner ℂ (Sy (P u)) f = inner ℂ (P u) (Sy f) at hs
  rw [hs, ← inner_conj_symm (P u) (Sy f), Complex.conj_im] at h
  exact h

end Disk

section Gain

variable {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
  [NormedAddCommGroup Y] [NormedSpace ℂ Y]

/-- A radius-1/2 correction on the boundary cannot create a kernel
when the exact return gain is strictly below 2. -/
theorem schur_injective_of_disk_gain (M : X ≃L[ℂ] X) (L : Y →L[ℂ] X) (R : X →L[ℂ] Y)
    (D : Y →L[ℂ] Y) (hD : ‖D‖ ≤ (1/2 : ℝ))
    (hGain : ‖R.comp (M.symm.toContinuousLinearMap.comp L)‖ < (2 : ℝ)) :
    Function.Injective (M.toContinuousLinearMap-L.comp (D.comp R)) := by
  apply (injective_iff_map_eq_zero _).mpr
  intro u hu
  change M u-L (D (R u)) = 0 at hu
  have hMu : M u = L (D (R u)) := sub_eq_zero.mp hu
  have hInv : u = M.symm (L (D (R u))) := by
    rw [← hMu, M.symm_apply_apply]
  let G := R.comp (M.symm.toContinuousLinearMap.comp L)
  have hReturn : R u = G (D (R u)) := congrArg R hInv
  have hDNorm : ‖D (R u)‖ ≤ ‖D‖*‖R u‖ := D.le_opNorm _
  have hNorm : ‖R u‖ ≤ (‖G‖*‖D‖)*‖R u‖ := by
    calc
      ‖R u‖ = ‖G (D (R u))‖ := congrArg norm hReturn
      _ ≤ ‖G‖*‖D (R u)‖ := G.le_opNorm _
      _ ≤ (‖G‖*‖D‖)*‖R u‖ := by
        rw [mul_assoc]
        exact mul_le_mul_of_nonneg_left hDNorm (norm_nonneg _)
  have hSmall : ‖G‖*‖D‖ < 1 := by
    calc
      _ ≤ ‖G‖*(1/2 : ℝ) := mul_le_mul_of_nonneg_left hD (norm_nonneg _)
      _ < 2*(1/2 : ℝ) := mul_lt_mul_of_pos_right hGain (by norm_num)
      _ = 1 := by norm_num
  have hZ : R u = 0 := norm_eq_zero.mp (by nlinarith only [hNorm,hSmall,norm_nonneg (R u)])
  rw [hZ, map_zero, map_zero, map_zero] at hInv
  exact hInv

/-- The same Schur gain closes the middle physical window once the
actual pencil kernel restricts to the specified four-row Schur form
and restriction detects any such kernel. -/
theorem noFlatOn_middle_of_disk_gain
    (M : Fin 7 → ℝ → X ≃L[ℂ] X) (L : Fin 7 → Y →L[ℂ] X) (R : Fin 7 → X →L[ℂ] Y)
    (D : Fin 7 → ℝ → Y →L[ℂ] Y) (P : Fin 7 → formGraph 0 →L[ℂ] X)
    (hDisk : ∀ i e, e ∈ Set.Icc ((windowRow i).lower : ℝ) ((windowRow i).upper : ℝ) →
      ‖D i e‖ ≤ (1/2 : ℝ))
    (hGain : ∀ i e, e ∈ Set.Icc ((windowRow i).lower : ℝ) ((windowRow i).upper : ℝ) →
      ‖(R i).comp ((M i e).symm.toContinuousLinearMap.comp (L i))‖ < (2 : ℝ))
    (hSchur : ∀ i e u, Class56.normalizedPencil e (windowRow i).transversePhase u = 0 →
      ((M i e).toContinuousLinearMap-(L i).comp ((D i e).comp (R i))) (P i u) = 0)
    (hDetect : ∀ i e u, Class56.normalizedPencil e (windowRow i).transversePhase u = 0 →
      P i u = 0 → u = 0) :
    NoFlatOn Class49.tensor.field
      (Set.Icc (Class56.physicalScale*(718/100)) (Class56.physicalScale*(1238/100))) := by
  apply noFlatOn_middle_of_normalizedPencil_injective
  intro i e he
  apply (injective_iff_map_eq_zero _).mpr
  intro u hu
  apply hDetect i e u hu
  exact (injective_iff_map_eq_zero _).mp
    (schur_injective_of_disk_gain (M i e) (L i) (R i) (D i e) (hDisk i e he) (hGain i e he))
    (P i u) (hSchur i e u hu)

end Gain

end PeriodicAcoustic.Class63
