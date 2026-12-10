import PeriodicAcoustic.AxialResistanceFibre
import PeriodicAcoustic.AxialKernel
import PeriodicAcoustic.FieldMultiplier

/-! A bounded coefficient independent of the axial variable acts
independently on all axial Fourier sectors. -/

noncomputable section
open MeasureTheory Set Filter UnitAddTorus
open scoped ComplexConjugate BigOperators
namespace PeriodicAcoustic
attribute [local instance] circleHaarMeasureSpace
local instance : (volume : Measure UnitAddCircle).IsAddHaarMeasure :=
  inferInstanceAs AddCircle.haarAddCircle.IsAddHaarMeasure
local instance : IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (IsProbabilityMeasure AddCircle.haarAddCircle)

/-- Independence along the first coordinate, up to sets of Haar measure
zero which may depend on the translation. -/
def AxiallyInvariant (A : Field) : Prop :=
  ∀ t : UnitAddCircle, ∀ᵐ x : Cell ∂volume, ∀ i j, A (x+Pi.single 0 t) i j = A x i j

theorem axiallyInvariant_of_independent (A : Field)
    (h : ∀ x y : Cell, (∀ j : Fin 3, j ≠ 0 → x j = y j) → A x = A y) : AxiallyInvariant A := by
  intro t
  apply Eventually.of_forall
  intro x i j
  exact congrFun (congrFun (h (x+Pi.single 0 t) x (fun k hk => by simp [Pi.single_eq_of_ne hk])) i) j

private theorem offAxisIntegral (a : Cell → ℂ) (ha : ∀ t : UnitAddCircle, ∀ᵐ x : Cell ∂volume, a (x+Pi.single 0 t) = a x)
    (g : Index) (hg : g 0 ≠ 0) : (∫ x : Cell, a x*mFourier g x) = 0 := by
  let t : UnitAddCircle := ((1/2/(g 0 : ℝ) : ℝ) : UnitAddCircle)
  have ht : fourier (g 0) t = -1 := by
    simpa only [zero_add, fourier_eval_zero,t] using fourier_add_half_inv_index hg (by norm_num : (0:ℝ)<1) 0
  let F := fun x : Cell => a x * mFourier g x
  have hshift : ∫ x : Cell, F (x+Pi.single 0 t) = ∫ x, -F x := by
    apply integral_congr_ae
    filter_upwards [ha t] with x hx
    change a (x+Pi.single 0 t)*mFourier g (AxialResistance.orbit x t) = -(a x * mFourier g x)
    rw [hx,AxialResistance.mode_orbit,ht]; ring
  rw [integral_add_right_eq_self,integral_neg] at hshift
  change (∫x, F x) = 0
  linear_combination hshift / 2

private theorem entryCoeff_offAxis (A : Field) (hA : BoundedField A) (hi : AxiallyInvariant A)
    (i j : Fin 3) (n m : Index) (hnm : m 0 ≠ n 0) :
    mFourierCoeff (fieldEntryCLM A hA i j (mFourierBasis m)) n = 0 := by
  have h := offAxisIntegral (fun x => (A x i j : ℂ))
    (fun t => (hi t).mono (fun x hx => congrArg Complex.ofReal (hx i j))) (m-n) (sub_ne_zero.mpr hnm)
  refine Eq.trans (b := ∫ x : Cell, (A x i j : ℂ) * mFourier (m-n) x) ?_ h
  unfold mFourierCoeff
  apply integral_congr_ae
  filter_upwards [fieldEntryCLM_ae A hA i j (mFourierBasis m),coeFn_mFourierLp (d := Fin 3) 2 m] with x he hf
  rw [he,coe_mFourierBasis,hf,sub_eq_add_neg,mFourier_add,smul_eq_mul]
  ring

private theorem l2_ext {f g : CellL2} (h : ∀ n, mFourierCoeff f n = mFourierCoeff g n) : f = g := by
  apply mFourierBasis.repr.injective
  apply lp.ext
  funext n
  simpa only [mFourierBasis_repr] using h n

theorem fieldEntryCLM_commutes_axial (A : Field) (hA : BoundedField A) (hi : AxiallyInvariant A)
    (i j : Fin 3) (r : ℤ) (f : CellL2) :
    fieldEntryCLM A hA i j (axialL2Projection r f) = axialL2Projection r (fieldEntryCLM A hA i j f) := by
  let T := fieldEntryCLM A hA i j
  let P := axialL2Projection r
  have hmode (m : Index) : T (P (mFourierBasis m)) = P (T (mFourierBasis m)) := by
    have hP : P (mFourierBasis m) = if m 0=r then mFourierBasis m else 0 := by
      apply l2_ext; intro n
      change mFourierCoeff (axialL2Projection r (mFourierBasis m)) n = _
      rw [axialL2Projection_coeff]
      have hdelta : mFourierCoeff (mFourierBasis m : CellL2) n = if n=m then 1 else 0 := by
        rw [← mFourierBasis_repr,HilbertBasis.repr_self,lp.single_apply]
        by_cases hn : n=m <;> simp [hn,Pi.single_eq_of_ne]
      have hzero : mFourierCoeff (0:CellL2) n = 0 := by rw [← coefficientCLM_apply,map_zero]
      by_cases hm : m 0 = r <;> by_cases hn : n=m
      · subst n; simp only [hm,ite_true,hdelta]
      · simp only [hm,hn,ite_true,ite_false,hdelta,ite_self]
      · subst n; simp only [hm,ite_false,hzero]
      · simp only [hm,hn,ite_false,hdelta,ite_self,hzero]
    rw [hP]
    apply l2_ext; intro n
    change _ = mFourierCoeff (axialL2Projection r (T (mFourierBasis m))) n
    rw [axialL2Projection_coeff]
    by_cases hm : m 0 = r <;> by_cases hn : n 0 = r
    all_goals simp only [hm,hn,ite_true,ite_false,map_zero,← coefficientCLM_apply]
    · rw [coefficientCLM_apply]; exact entryCoeff_offAxis A hA hi i j n m (hm ▸ Ne.symm hn)
    · rw [coefficientCLM_apply]; exact (entryCoeff_offAxis A hA hi i j n m (hn ▸ hm)).symm
  have hL := ((T.comp P).hasSum (mFourierBasis.hasSum_repr f))
  have hR := ((P.comp T).hasSum (mFourierBasis.hasSum_repr f))
  apply hL.unique
  apply hR.congr_fun
  intro m
  simpa only [ContinuousLinearMap.comp_apply,map_smul] using congrArg (fun x : CellL2 => (mFourierBasis.repr f m) • x) (hmode m)

theorem axialL2Projection_idempotent (r : ℤ) (f : CellL2) :
    axialL2Projection r (axialL2Projection r f) = axialL2Projection r f := by
  apply l2_ext; intro n
  by_cases hn : n 0 = r <;> simp [axialL2Projection_coeff,hn]

theorem axialL2Projection_norm_hasSum (f : CellL2) :
    HasSum (fun r : ℤ => ‖axialL2Projection r f‖^2) (‖f‖^2) := by
  have h : HasSum (fun n : Index => ‖mFourierCoeff f n‖^2) (‖f‖^2) := by
    exact (AxialResistance.norm_sq_physical f).symm ▸ hasSum_sq_mFourierCoeff f
  apply (h.tsum_fiberwise (fun n => n 0)).congr_fun
  intro r
  rw [← mass_eq_norm, mass,tsum_subtype ((fun n : Index => n 0) ⁻¹' {r}) (fun n : Index => ‖mFourierCoeff f n‖^2)]
  apply tsum_congr
  intro n
  by_cases hn : n 0 = r <;> simp [axialL2Projection_coeff,Set.indicator,hn]

end PeriodicAcoustic
