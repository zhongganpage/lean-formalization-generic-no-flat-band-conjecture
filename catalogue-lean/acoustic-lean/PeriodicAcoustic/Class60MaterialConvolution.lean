import PeriodicAcoustic.Class60StationaryCentralShell
import PeriodicAcoustic.Class60FourierMassBound
import PeriodicAcoustic.Class37FiniteOuterEstimate

/-! The exact physical material convolution has the lower bound of its
positive axial coefficient. -/

noncomputable section

open UnitAddTorus
open scoped BigOperators ComplexConjugate InnerProductSpace ENNReal

namespace PeriodicAcoustic.Class60

open Class43

attribute [local instance] circleHaarMeasureSpace

theorem stationaryCoefficient_eq_zero_outside (A : TrigTensor) (g : Index)
    (hg : g ∉ stationaryShifts A) : A.coefficient g 0 0 = 0 := by
  have hz : g ≠ 0 := by
    intro h
    exact hg (h ▸ Finset.mem_insert_self _ _)
  have hp : g ∉ A.frequencies := fun h =>
    hg (Finset.mem_insert_of_mem (Finset.mem_union_left _ h))
  have hn : -g ∉ A.frequencies := fun h =>
    hg (Finset.mem_insert_of_mem
      (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨_, h, neg_neg _⟩)))
  exact A.coefficient_eq_zero_of_outside g 0 0 hz hp hn

/-- Multiplication by the physical axial entry gives exactly its finite
Fourier convolution on every physical L² vector. -/
theorem stationaryMaterialMultiplier_coeff (A : TrigTensor) (f : CellL2) (n : Index) :
    mFourierCoeff (axialProfileMultiplier (fun x => A.field x 0 0) (A.field_continuous 0 0) f) n =
      ∑ g ∈ stationaryShifts A, A.coefficient g 0 0 * mFourierCoeff f (n - g) := by
  let T := axialProfileMultiplier (fun x => A.field x 0 0) (A.field_continuous 0 0)
  let L := (coefficientCLM n).comp T
  have hs := L.hasSum ((mFourierBasis (d := Fin 3)).hasSum_repr f)
  rw [show L f = mFourierCoeff (T f) n from coefficientCLM_apply _ _] at hs
  have hSum : HasSum (fun m : Index => mFourierCoeff f m * A.coefficient (n - m) 0 0)
      (mFourierCoeff (T f) n) := by
    apply hs.congr_fun
    intro m
    rw [map_smul, mFourierBasis_repr]
    simp only [L, ContinuousLinearMap.comp_apply, coefficientCLM_apply, smul_eq_mul]
    congr 1
    rw [← mFourierBasis_repr, HilbertBasis.repr_apply_apply]
    exact ((inner_axialProfileMultiplier_modes (fun x => A.field x 0 0)
      (A.field_continuous 0 0) n m).trans (A.coefficient_eq_integral (n - m) 0 0)).symm
  rw [← hSum.tsum_eq, tsum_eq_sum (s := A.outgoing n)]
  · rw [← stationaryShifts_image, Finset.sum_image (fun _ _ _ _ h => sub_right_inj.mp h)]
    exact Finset.sum_congr rfl fun g _ => by rw [sub_sub_cancel, mul_comm]
  · intro m hm
    have hg : n - m ∉ stationaryShifts A := by
      intro h
      apply hm
      rw [← stationaryShifts_image]
      exact Finset.mem_image.mpr ⟨n - m, h, sub_sub_cancel _ _⟩
    rw [stationaryCoefficient_eq_zero_outside A _ hg, mul_zero]

def stationaryMaterialFourierForm (A : TrigTensor) (f : Index → ℂ) : ℝ :=
  ∑ g ∈ stationaryShifts A, ∑' n : Index,
    (conj (f n) * A.coefficient g 0 0 * f (n - g)).re

private theorem stationaryMaterialHop_real_summable (A : TrigTensor) (f : CellL2) (g : Index) :
    Summable fun n : Index =>
      (conj (mFourierCoeff f n) * A.coefficient g 0 0 * mFourierCoeff f (n - g)).re := by
  let c := mFourierCoeff f
  let z := A.coefficient g 0 0
  have h : Summable fun n : Index => ‖c n‖ ^ 2 := (hasSum_sq_mFourierCoeff f).summable
  have hg : Summable fun n : Index => ‖c (n - g)‖ ^ 2 :=
    h.comp_injective (fun _ _ he => sub_left_inj.mp he)
  apply ((h.add hg).mul_left (‖z‖ / 2)).of_norm_bounded
  intro n
  calc
    _ ≤ ‖conj (c n) * z * c (n - g)‖ := Complex.abs_re_le_norm _
    _ = ‖z‖ * (‖c n‖ * ‖c (n - g)‖) := by rw [norm_mul, norm_mul, Complex.norm_conj]; ring
    _ ≤ ‖z‖ * ((‖c n‖ ^ 2 + ‖c (n - g)‖ ^ 2) / 2) :=
      mul_le_mul_of_nonneg_left (by nlinarith only [sq_nonneg (‖c n‖ - ‖c (n - g)‖)]) (norm_nonneg _)
    _ = _ := by ring

theorem stationaryMaterialFourierForm_eq_pairing (A : TrigTensor) (f : CellL2) :
    stationaryMaterialFourierForm A (mFourierCoeff f) =
      (inner ℂ f (axialProfileMultiplier (fun x => A.field x 0 0) (A.field_continuous 0 0) f)).re := by
  let T := axialProfileMultiplier (fun x => A.field x 0 0) (A.field_continuous 0 0)
  let E := (mFourierBasis (d := Fin 3)).repr
  unfold stationaryMaterialFourierForm
  rw [← Summable.tsum_finsetSum (fun g _ => stationaryMaterialHop_real_summable A f g)]
  have h := Complex.reCLM.hasSum (lp.hasSum_inner (𝕜 := ℂ) (E f) (E (T f)))
  rw [E.inner_map_map] at h
  apply HasSum.tsum_eq
  apply h.congr_fun
  intro n
  symm
  change (inner ℂ (E f n) (E (T f) n)).re = _
  change (inner ℂ (mFourierBasis.repr f n) (mFourierBasis.repr (T f) n)).re = _
  rw [mFourierBasis_repr, mFourierBasis_repr, RCLike.inner_apply]
  rw [show mFourierCoeff (T f) n =
      ∑ g ∈ stationaryShifts A, A.coefficient g 0 0 * mFourierCoeff f (n - g)
    from stationaryMaterialMultiplier_coeff A f n]
  rw [mul_comm, Finset.mul_sum, Complex.re_sum]
  apply Finset.sum_congr rfl
  intro g _
  rw [mul_assoc]

theorem stationaryMaterialFourierForm_lower (A : TrigTensor) (c : ℝ)
    (hc : ∀ x, c ≤ A.field x 0 0) (f : CellL2) :
    c * ‖f‖ ^ 2 ≤ stationaryMaterialFourierForm A (mFourierCoeff f) := by
  rw [stationaryMaterialFourierForm_eq_pairing]
  exact Class37.axialProfileMultiplier_re_lower (fun x => A.field x 0 0)
    (A.field_continuous 0 0) hc f

theorem stationaryMaterialFourierForm_lower_of_summable (A : TrigTensor) (c : ℝ)
    (hc : ∀ x, c ≤ A.field x 0 0) (f : Index → ℂ)
    (hf : Summable fun n : Index => ‖f n‖ ^ 2) :
    c * fourierSquareMass f ≤ stationaryMaterialFourierForm A f := by
  let E := (mFourierBasis (d := Fin 3)).repr
  let w : lp (fun _ : Index => ℂ) 2 := ⟨f, memℓp_gen (by
    simpa only [ENNReal.toReal_ofNat, Real.rpow_two] using hf)⟩
  let v := E.symm w
  have hv : mFourierCoeff v = f := by
    funext n
    rw [← mFourierBasis_repr]
    exact congrArg (fun x : lp (fun _ : Index => ℂ) 2 => x n) (E.apply_symm_apply w)
  rw [← hv, fourierSquareMass_coeff]
  exact stationaryMaterialFourierForm_lower A c hc v

end PeriodicAcoustic.Class60
