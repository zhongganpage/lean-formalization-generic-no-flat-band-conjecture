import PeriodicAcoustic.Class50PhysicalParityAllocation
import PeriodicAcoustic.Class50WindowAssembly

/-! The Class 51 separated lower comparison uses a smaller odd potential
than the one retained in the physical Class 50 allocation. -/

noncomputable section

open MeasureTheory UnitAddTorus

namespace PeriodicAcoustic.Class51

open Class49 Class50

attribute [local instance] circleHaarMeasureSpace

/-- The potential retained in the odd parity of the Class 51 comparison. -/
def uniformOddPotential (x : Cell) : ℝ :=
  (47/30)*(1-cosine (g 0 1 0) x)

private theorem one_sub_cosine_nonneg (r : Index) (x : Cell) : 0 ≤ 1-cosine r x := by
  exact sub_nonneg.mpr ((Complex.re_le_norm _).trans
    (((mFourier r).norm_coe_le_norm x).trans_eq mFourier_norm))

theorem uniformOddPotential_le_oddRetainedPotential (x : Cell) :
    uniformOddPotential x ≤ oddRetainedPotential x := by
  dsimp only [uniformOddPotential,oddRetainedPotential]
  linarith only [one_sub_cosine_nonneg (g 0 1 0) x,one_sub_cosine_nonneg (g 0 1 1) x]

private theorem one_sub_cosine_weight_integrable (r : Index) (f : CellL2) :
    Integrable (fun x => (1-cosine r x)*‖f x‖^2) := by
  have h := ((Lp.memLp f).integrable_norm_pow (by decide : 2 ≠ 0)).sub (Transverse.cos_integrable r f)
  exact h.congr (Filter.Eventually.of_forall (fun x => by simp only [Pi.sub_apply]; ring))

theorem uniformOddPotential_integrable (f : CellL2) :
    Integrable (fun x => uniformOddPotential x*‖f x‖^2) := by
  simpa only [uniformOddPotential,mul_assoc] using
    (one_sub_cosine_weight_integrable (g 0 1 0) f).const_mul (47/30 : ℝ)

private theorem oddRetainedPotential_integrable (f : CellL2) :
    Integrable (fun x => oddRetainedPotential x*‖f x‖^2) := by
  have h := ((one_sub_cosine_weight_integrable (g 0 1 0) f).const_mul (403/220 : ℝ)).add
    ((one_sub_cosine_weight_integrable (g 0 1 1) f).const_mul (1/5 : ℝ))
  exact h.congr (Filter.Eventually.of_forall (fun x => by simp only [oddRetainedPotential,Pi.add_apply]; ring))

/-- The exact Class 51 retained potential on the physical odd projection,
in units of the original weak form. -/
theorem uniform_oddPotential_physical (u : FormVector sidePhase) :
    Real.pi^2*(∫ x, uniformOddPotential x*‖axialParityL2 1 u.val x‖^2) ≤
      (∫ x, alpha x*‖u.grad 0 x‖^2) - (∫ x, alpha2 x*‖u.grad 0 x‖^2) := by
  refine (mul_le_mul_of_nonneg_left ?_ (sq_nonneg Real.pi)).trans (firstHarmonic_oddPotential_physical u)
  exact integral_mono (uniformOddPotential_integrable _) (oddRetainedPotential_integrable _)
    (fun x => mul_le_mul_of_nonneg_right (uniformOddPotential_le_oddRetainedPotential x) (sq_nonneg _))

/-- The mean-zero physical form is bounded below by the separated
Class 51 comparison on the even and odd axial sectors. -/
theorem uniformSeparatedComparison_lower (u : FormVector sidePhase) (hm : ZeroAxialMean u.val) :
    let e := axialParityFormVector 0 u
    let o := axialParityFormVector 1 u
    (tiltedReferenceForm e+‖e.grad 1‖^2) +
      (tiltedReferenceForm o+‖o.grad 1‖^2+
        Real.pi^2*(∫ x, uniformOddPotential x*‖o.val x‖^2)) ≤
      (weakForm tensor.field u u).re := by
  dsimp only
  rw [diagonal_energy]
  have hTilt := tiltedReferenceForm_parity_split u hm
  have hGrad := axialParityL2_norm_sq (u.grad 1)
  have hAlloc := uniform_oddPotential_physical u
  simp only [tiltedReferenceForm,axialParityFormVector] at hTilt ⊢
  linarith only [hTilt,hGrad,hAlloc]

end PeriodicAcoustic.Class51
