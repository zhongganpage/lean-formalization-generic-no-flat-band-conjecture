import PeriodicAcoustic.TwoModeNonvanishing
import PeriodicAcoustic.ShellGradientPrescribedMode
import PeriodicAcoustic.ContrastJoinMomentum

/-! A half-period shell wave whose momenta lie on a prescribed line
gives an eigenvector of the material at almost every point. -/

noncomputable section

open MeasureTheory UnitAddTorus
open scoped BigOperators

namespace PeriodicAcoustic

attribute [local instance] circleHaarMeasureSpace

private theorem halfShiftMomentumIndex_injective (axes : Finset (Fin 3)) :
    Function.Injective (halfShiftMomentumIndex axes) := by
  intro n m h
  funext i
  have hi := congrFun h i
  simp only [halfShiftMomentumIndex] at hi
  omega

private def halfShiftOpposite (axes : Finset (Fin 3)) (n : Index) : Index :=
  fun i => -n i - if i ∈ axes then 1 else 0

private theorem halfShiftMomentumIndex_opposite (axes : Finset (Fin 3)) (n : Index) :
    halfShiftMomentumIndex axes (halfShiftOpposite axes n) = -halfShiftMomentumIndex axes n := by
  funext i
  simp only [halfShiftMomentumIndex,halfShiftOpposite,Pi.neg_apply]
  omega

private theorem halfShiftOpposite_sub (axes : Finset (Fin 3)) (n : Index) :
    halfShiftOpposite axes n - n = -halfShiftMomentumIndex axes n := by
  funext i
  simp only [halfShiftMomentumIndex,halfShiftOpposite,Pi.neg_apply,Pi.sub_apply]
  omega

private theorem ae_material_rows_of_signed_modes {A : Field} {a : ℝ}
    {axes : Finset (Fin 3)} (u : FormVector (halfShiftAxesPhase axes)) (n : Index)
    (hn : mFourierCoeff u.val n ≠ 0) (j : Fin 3)
    (hj : (halfShiftMomentumIndex axes n j).natAbs = 1)
    (hs : ∀ m ∉ ({n,halfShiftOpposite axes n} : Finset Index), mFourierCoeff u.val m = 0)
    (hmat : ∀ᵐ x ∂(volume : Measure Cell), ∀ i,
      (∑ l, (A x i l : ℂ) * u.grad l x) = (a : ℂ) * u.grad i x) :
    ∀ᵐ x ∂(volume : Measure Cell), ∀ i,
      (∑ l, A x i l * (halfShiftMomentumIndex axes n l : ℝ)) =
        a * (halfShiftMomentumIndex axes n i : ℝ) := by
  let m := halfShiftOpposite axes n
  let p := halfShiftMomentumIndex axes n
  let c := mFourierCoeff u.val n
  let d := mFourierCoeff u.val m
  have hnm : n ≠ m := by
    intro he
    have hp : p = -p := (congrArg (halfShiftMomentumIndex axes) he).trans
      (halfShiftMomentumIndex_opposite axes n)
    have h := congrFun hp j
    change p j = -p j at h
    change (p j).natAbs = 1 at hj
    omega
  have hdiff : ((m-n) j).natAbs = 1 := by
    rw [show m-n = -p from halfShiftOpposite_sub axes n,Pi.neg_apply,Int.natAbs_neg]
    exact hj
  have hne := ae_two_mode_polynomial_ne_zero n m j hdiff c (-d) hn
  filter_upwards [ae_all_iff.mpr (shiftedGradient_finite_fourier_ae u {n,m} hs), hne, hmat]
    with x hg hne hmat
  let w := (Real.pi : ℂ) * (c * mFourier n x + (-d) * mFourier m x)
  have hw : w ≠ 0 := mul_ne_zero (by exact_mod_cast Real.pi_ne_zero) hne
  have hgrad (i : Fin 3) : u.grad i x = (p i : ℂ) * w := by
    rw [hg i, Finset.sum_insert (by simpa using hnm), Finset.sum_singleton,
      halfShiftAxes_momentum, halfShiftAxes_momentum,
      show halfShiftMomentumIndex axes n = p from rfl,
      show halfShiftMomentumIndex axes m = -p from halfShiftMomentumIndex_opposite axes n]
    push_cast
    simp only [w,c,d,Pi.neg_apply,Int.cast_neg]
    ring
  intro i
  have hm := hmat i
  simp only [hgrad,← mul_assoc,← Finset.sum_mul] at hm
  have he := mul_right_cancel₀ hw hm
  simpa [Complex.mul_re] using congrArg Complex.re he

/-- Saturation of a wave with normalized momenta on `±q` forces `q` to
be a material eigenvector, provided one coordinate of `q` is a unit. -/
theorem ae_material_rows_of_halfShift_shell_line {A : Field} {a : ℝ}
    {axes : Finset (Fin 3)} (u : FormVector (halfShiftAxesPhase axes)) (S : Finset Index)
    (hu : u.val ≠ 0) (hS : ∀ n ∉ S, mFourierCoeff u.val n = 0)
    (q : Index) (j : Fin 3) (hj : (q j).natAbs = 1)
    (hline : ∀ n, mFourierCoeff u.val n ≠ 0 →
      halfShiftMomentumIndex axes n = q ∨ halfShiftMomentumIndex axes n = -q)
    (hmat : ∀ᵐ x ∂(volume : Measure Cell), ∀ i,
      (∑ l, (A x i l : ℂ) * u.grad l x) = (a : ℂ) * u.grad i x) :
    ∀ᵐ x ∂(volume : Measure Cell), ∀ i,
      (∑ l, A x i l * (q l : ℝ)) = a * (q i : ℝ) := by
  obtain ⟨n,_,hn⟩ := exists_mem_fourier_support_coeff_ne_zero hu S hS
  let p := halfShiftMomentumIndex axes n
  have hp : p = q ∨ p = -q := hline n hn
  have hj' : (p j).natAbs = 1 := by
    rcases hp with hp | hp <;> simpa only [hp,Pi.neg_apply,Int.natAbs_neg]
  have htwo : ∀ m ∉ ({n,halfShiftOpposite axes n} : Finset Index),
      mFourierCoeff u.val m = 0 := by
    intro m hm
    by_contra hmne
    have hmp : halfShiftMomentumIndex axes m = p ∨ halfShiftMomentumIndex axes m = -p := by
      rcases hline m hmne with hmq | hmq <;> rcases hp with hp | hp <;>
        simp only [hp,hmq,neg_neg,true_or,or_true]
    apply hm
    rcases hmp with hpos | hneg
    · rw [halfShiftMomentumIndex_injective axes hpos]
      simp
    · rw [halfShiftMomentumIndex_injective axes (hneg.trans
        (halfShiftMomentumIndex_opposite axes n).symm)]
      simp
  have h := ae_material_rows_of_signed_modes u n hn j hj' htwo hmat
  rcases hp with hp | hp
  · simpa only [show halfShiftMomentumIndex axes n = p from rfl,hp] using h
  · simpa only [show halfShiftMomentumIndex axes n = p from rfl,hp,Pi.neg_apply,Int.cast_neg,
      mul_neg,Finset.sum_neg_distrib,neg_inj] using h

end PeriodicAcoustic
