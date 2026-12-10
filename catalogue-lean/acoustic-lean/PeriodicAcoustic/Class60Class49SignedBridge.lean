import PeriodicAcoustic.Class60SignedFiniteLimit
import PeriodicAcoustic.Class59LiteralHighEnergy

/-! The finite Class 60 signed Fourier form of the benchmark is the
original Class 59 polarized physical graph form at its literal phase. -/

noncomputable section

open UnitAddTorus
open scoped BigOperators ComplexConjugate InnerProductSpace

namespace PeriodicAcoustic.Class60

attribute [local instance] circleHaarMeasureSpace

def literalFourierGraph (F : Finset Index) (f : Index → ℂ) : formGraph 0 :=
  ∑ n ∈ F, f n • fourierGraphMode n

theorem literalFourierGraph_coeff (F : Finset Index) (f : Index → ℂ) (n : Index) :
    mFourierCoeff (formGraphValue 0 (literalFourierGraph F f)) n =
      if n ∈ F then f n else 0 := by
  classical
  have hmode (m : Index) : mFourierCoeff (mFourierBasis (d := Fin 3) m) n =
      if n = m then 1 else 0 := by
    rw [← mFourierBasis_repr, HilbertBasis.repr_self]
    simp [lp.single_apply, Pi.single, Function.update_apply]
  rw [← coefficientCLM_apply]
  simp only [literalFourierGraph, map_sum, map_smul, coefficientCLM_apply, fourierGraphMode_value,
    hmode, smul_eq_mul, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq]

private theorem literalHalfShiftSign (n : ℤ) :
    axialMomentumSign (1 / 2) n = Class39.halfShiftSign n := by
  by_cases h : 0 ≤ n
  · have hn : 0 ≤ (n : ℝ) := by exact_mod_cast h
    have hp : 0 ≤ axialMomentum (1 / 2) n := by unfold axialMomentum; linarith
    simp only [axialMomentumSign, Class39.halfShiftSign, ite_eq_left hp, ite_eq_left h]
  · have hn : (n : ℝ) ≤ -1 := by exact_mod_cast (show n ≤ -1 by omega)
    have hp : ¬ 0 ≤ axialMomentum (1 / 2) n := by unfold axialMomentum; linarith
    simp only [axialMomentumSign, Class39.halfShiftSign, ite_eq_right hp, ite_eq_right h]

private theorem literalHalfShiftGraphSign (F : Finset Index) (f : Index → ℂ) :
    Class48.halfShiftGraphSign (literalFourierGraph F f) =
      literalFourierGraph F (fun n => (axialMomentumSign (1 / 2) (n 0) : ℂ) * f n) := by
  apply sub_eq_zero.mp
  apply formGraph_zero_of_value_zero 0
  rw [map_sub, sub_eq_zero]
  apply mFourierBasis.repr.injective
  apply lp.ext
  funext n
  simp only [mFourierBasis_repr, Class48.halfShiftGraphSign_coeff, literalFourierGraph_coeff,
    literalHalfShiftSign, mul_ite, mul_zero]

private theorem normalizedClass49_inner_row (e : ℝ) (β : Class59.TransversePhase)
    (u : formGraph 0) (n : Index) :
    inner ℂ (fourierGraphMode n) (Class59.normalizedPencil e β u) =
      (∑ m ∈ Class49.tensor.outgoing n,
        normalizedStationaryAxialEntry Class49.tensor (1 / 2) Class59.theta n m *
          mFourierCoeff (formGraphValue 0 u) m) +
        ((Class59.freeTransverseEnergy β (Fin.tail n) - e : ℝ) : ℂ) *
          mFourierCoeff (formGraphValue 0 u) n := by
  let f := mFourierCoeff (formGraphValue 0 u)
  let d : ℂ := Class59.freeTransverseEnergy β (Fin.tail n)
  let A := Class49.tensor
  let p (m : Index) := normalizedStationaryAxialEntry A (1 / 2) Class59.theta n m
  have hS : (Class56.physicalScale : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr Class56.physicalScale_pos.ne'
  have hEntry (m : Index) :
      A.complexBlochEntry (Class59.normalizedPhase β) n m * f m =
        (Class56.physicalScale : ℂ) * (p m * f m + (if n = m then d else 0) * f m) := by
    rw [Class59.tensor_blochEntry_normalizedPhase]
    have he : Class59.normalizedAxialEntry n m = p m := by
      simp only [Class59.normalizedAxialEntry, p, normalizedStationaryAxialEntry,
        Class59.normalizedAxialMomentum_eq, Class59.axialMomentumReal, normalizedAxialComplexMomentum, A]
    rw [he]
    change (Class56.physicalScale : ℂ) * (p m + (if n = m then d else 0)) * f m = _
    ring
  have hnn : n ∈ A.outgoing n := Finset.mem_insert_self _ _
  have hDiag : (∑ m ∈ A.outgoing n, (if n = m then d else 0) * f m) = d * f n := by
    simp only [ite_mul, zero_mul, Finset.sum_ite_eq, hnn, ite_true]
  unfold Class59.normalizedPencil
  rw [smul_apply, inner_smul_right, A.inner_complexFormPencil_fourierRow]
  change (Class56.physicalScale : ℂ)⁻¹ *
    ((∑ m ∈ A.outgoing n, A.complexBlochEntry (Class59.normalizedPhase β) n m * f m) -
      ((Class56.physicalScale * e : ℝ) : ℂ) * f n) = _
  simp only [hEntry, ← Finset.mul_sum, Complex.ofReal_mul, mul_assoc]
  rw [← mul_sub, inv_mul_cancel_left₀ hS, Finset.sum_add_distrib, hDiag]
  change _ = (∑ m ∈ A.outgoing n, p m * f m) + (↑(Class59.freeTransverseEnergy β (Fin.tail n) - e)
    : ℂ) * f n
  rw [Complex.ofReal_sub]
  ring

private theorem class49_normalizedAxialEntry_eq_zero_of_outside (a θ : ℝ) (n m : Index)
    (h : m ∉ Class49.tensor.outgoing n) :
    normalizedStationaryAxialEntry Class49.tensor a θ n m = 0 := by
  have hg : n - m ∉ stationaryShifts Class49.tensor := by
    intro hg
    apply h
    rw [← stationaryShifts_image]
    exact Finset.mem_image.mpr ⟨n - m, hg, sub_sub_cancel _ _⟩
  rw [normalizedStationaryAxialEntry, stationaryCoefficient_eq_zero_outside _ _ hg, mul_zero, zero_mul]

theorem stationarySignedFiniteForm_eq_class49_dividedSignedForm
    (e : ℝ) (β : Class59.TransversePhase) (F : Finset Index) (f : Index → ℂ) :
    stationarySignedFiniteForm Class49.tensor (1 / 2) Class59.theta F f =
      Class59.dividedSignedForm e β (literalFourierGraph F f) := by
  classical
  let u := literalFourierGraph F f
  let d (n : Index) := Class59.freeTransverseEnergy β (Fin.tail n) - e
  let s (n : Index) := axialMomentumSign (1 / 2) (n 0)
  let p (n m : Index) := normalizedStationaryAxialEntry Class49.tensor (1 / 2) Class59.theta n m
  have hθ : Class59.theta ≠ 0 := by norm_num [Class59.theta]
  have hrows (n : Index) (hn : n ∈ F) :
      inner ℂ (fourierGraphMode n) (Class59.normalizedPencil e β u) =
        (∑ m ∈ F, p n m * f m) + (d n : ℂ) * f n := by
    rw [normalizedClass49_inner_row, literalFourierGraph_coeff F f n, ite_eq_left hn]
    let G := Class49.tensor.outgoing n
    have h₁ : (∑ m ∈ G ∩ F, p n m * (if m ∈ F then f m else 0)) =
        ∑ m ∈ G, p n m * (if m ∈ F then f m else 0) := by
      apply Finset.sum_subset Finset.inter_subset_left
      intro m hm hmf
      have hm' := fun he => hmf (Finset.mem_inter.mpr ⟨hm, he⟩)
      simp only [ite_eq_right hm', mul_zero]
    have h₂ : (∑ m ∈ G ∩ F, p n m * f m) = ∑ m ∈ F, p n m * f m := by
      apply Finset.sum_subset Finset.inter_subset_right
      intro m hm hmf
      have hm' := fun he => hmf (Finset.mem_inter.mpr ⟨he, hm⟩)
      simp only [p, class49_normalizedAxialEntry_eq_zero_of_outside _ _ _ _ hm', zero_mul]
    rw [show (∑ m ∈ G, p n m * mFourierCoeff (formGraphValue 0 u) m) =
        ∑ m ∈ G, p n m * (if m ∈ F then f m else 0) from
          Finset.sum_congr rfl (fun m _ => by rw [literalFourierGraph_coeff F f m]), ← h₁, ← h₂]
    exact congrArg (· + (d n : ℂ) * f n) (Finset.sum_congr rfl fun m hm => by
      rw [ite_eq_left (Finset.mem_inter.mp hm).2])
  have hdiag (n : Index) : ((s n : ℂ) * conj (f n) * ((d n : ℂ) * f n)).im = 0 := by
    rw [show (s n : ℂ) * conj (f n) * ((d n : ℂ) * f n) =
      ((s n * d n : ℝ) : ℂ) * (f n * conj (f n)) by push_cast; ring,
      Complex.mul_conj, ← Complex.ofReal_mul, Complex.ofReal_im]
  rw [stationarySignedFiniteForm_eq_dividedImag _ _ _ hθ]
  unfold Class59.dividedSignedForm
  rw [literalHalfShiftGraphSign, literalFourierGraph, sum_inner]
  simp only [Complex.im_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro n hn
  change _ = (inner ℂ (((s n : ℂ) * f n) • fourierGraphMode n) (Class59.normalizedPencil e β u)).im
  rw [inner_smul_left (𝕜 := ℂ) (fourierGraphMode n) (Class59.normalizedPencil e β u)]
  simp only [map_mul, Complex.conj_ofReal]
  rw [hrows n hn]
  change (∑ m ∈ F, (stationarySignedRawPair Class49.tensor _ _ f n m).im) =
    ((s n : ℂ) * conj (f n) * ((∑ m ∈ F, p n m * f m) + (d n : ℂ) * f n)).im
  rw [mul_add, Complex.add_im, hdiag, add_zero, Finset.mul_sum, Complex.im_sum]
  apply Finset.sum_congr rfl
  intro m _
  unfold stationarySignedRawPair
  congr 1
  dsimp only [p, s]
  ring

end PeriodicAcoustic.Class60
