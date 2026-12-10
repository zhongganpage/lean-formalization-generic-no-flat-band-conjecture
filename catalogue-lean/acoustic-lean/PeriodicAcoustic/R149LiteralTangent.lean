import PeriodicAcoustic.EtaBalancedRayModes
import PeriodicAcoustic.TimeAveragedCurrentUniform
import PeriodicAcoustic.FourierChartPullback
import PeriodicAcoustic.CoordinateReflection
import Mathlib.Analysis.Calculus.Deriv.Mul

/-! Exact Fourier rows of both tangent derivatives at the literal balanced crossing. -/

noncomputable section

open UnitAddTorus
open scoped BigOperators InnerProductSpace ComplexConjugate

namespace PeriodicAcoustic.Remark149

open Inertia.R159
open private axialHarmonic eta_coeff_offDiagonal eta_coeff_transverse from PeriodicAcoustic.EtaBalancedRayModes

open private formVector_eq_of_value_eq from PeriodicAcoustic.CoordinateReflection

private def signedTangent (negative : Bool) (q : ℝ) : Phase :=
  ![0, q, if negative then q else -q]

private theorem eta_plane_derivative (η : ℝ) (k d : Phase) (m : Index) :
    HasDerivAt (fun t : ℝ => weakForm (etaField η)
      (modeVector (k+t • d) m) (modeVector (k+t • d) 0))
      (∑ i, (etaRealTensor η).coefficient m i i *
        ((d i : ℂ) * (k i : ℂ) + (momentum k m i : ℂ) * (d i : ℂ))) 0 := by
  have hf (t : ℝ) : weakForm (etaField η)
        (modeVector (k+t • d) m) (modeVector (k+t • d) 0) =
      ∑ i, (etaRealTensor η).coefficient m i i *
        ((momentum (k+t • d) m i : ℂ) * (momentum (k+t • d) 0 i : ℂ)) := by
    rw [← etaRealTensor_field_eq, weakForm_matrix_element, sub_zero]
    apply Finset.sum_congr rfl
    intro i _
    rw [Finset.sum_eq_single i]
    · ring
    · intro j _ hij
      simp [eta_coeff_offDiagonal η m i j hij.symm]
    · simp
  simp_rw [hf]
  apply HasDerivAt.fun_sum
  intro i _
  have hM (r : Index) : HasDerivAt (fun t : ℝ => (momentum (k+t • d) r i : ℂ))
      (d i : ℂ) 0 := by
    have h := ((((hasDerivAt_id (0 : ℝ)).mul_const (d i)).const_add
      (2*Real.pi*(r i : ℝ)+k i)).ofReal_comp)
    simpa only [id_eq, one_mul, momentum, Pi.add_apply, Pi.smul_apply, smul_eq_mul, add_assoc] using h
  have h := ((hM m).mul (hM 0)).const_mul ((etaRealTensor η).coefficient m i i)
  simpa [momentum] using h

/-- The axial row is the Fourier realization of the physical derivative
minus i times the axial derivative of the coefficient. -/
theorem eta_constant_plane_axial_derivative (η b : ℝ) (negative : Bool) (m : Index) :
    let k := etaBalancedPhase negative b
    let d : Phase := ![1,0,0]
    HasDerivAt (fun t : ℝ => weakForm (etaField η)
      (modeVector (k+t • d) m) (modeVector (k+t • d) 0))
      ((2*Real.pi*(m 0 : ℝ) : ℝ) * (etaRealTensor η).coefficient m 0 0) 0 := by
  dsimp only
  convert eta_plane_derivative η (etaBalancedPhase negative b) ![1,0,0] m using 1
  simp [Fin.sum_univ_three, etaBalancedPhase, momentum, Complex.ofReal_mul, mul_comm]

private theorem axialHarmonic_ne_zero : axialHarmonic ≠ (0 : Index) := by decide +kernel

private theorem eta_tangent_coefficient (η b q : ℝ) (negative : Bool) (m : Index) :
    ∑ i, (etaRealTensor η).coefficient m i i *
      ((signedTangent negative q i : ℂ) * (etaBalancedPhase negative b i : ℂ) +
        (momentum (etaBalancedPhase negative b) m i : ℂ) * (signedTangent negative q i : ℂ)) =
      (if axialHarmonic = m then (2*b*q*η : ℝ) else 0) +
        (if -axialHarmonic = m then (2*b*q*η : ℝ) else 0) := by
  classical
  have hnot : -axialHarmonic ≠ (0 : Index) := neg_ne_zero.mpr axialHarmonic_ne_zero
  rcases eq_or_ne m 0 with rfl | hm
  · cases negative <;>
      simp [Fin.sum_univ_three, signedTangent, etaBalancedPhase, momentum,
        eta_coeff_transverse η _ 1 (by decide), eta_coeff_transverse η _ 2 (by decide),
        axialHarmonic_ne_zero, hnot] <;> ring
  rcases eq_or_ne m axialHarmonic with rfl | hp
  · cases negative <;>
      simp [Fin.sum_univ_three, signedTangent, etaBalancedPhase, momentum,
        eta_coeff_transverse η _ 1 (by decide), eta_coeff_transverse η _ 2 (by decide),
        Class49.g] <;> ring
  rcases eq_or_ne m (-axialHarmonic) with rfl | hn
  · cases negative <;>
      simp [Fin.sum_univ_three, signedTangent, etaBalancedPhase, momentum,
        eta_coeff_transverse η _ 1 (by decide), eta_coeff_transverse η _ 2 (by decide),
        Class49.g] <;> ring
  · simp [Fin.sum_univ_three, signedTangent, hm, hp.symm, hn.symm,
      eta_coeff_transverse η _ 1 (by decide), eta_coeff_transverse η _ 2 (by decide)]

/-- The angular tangent derivative on the constant state is the cosine
at the first axial harmonic. The unit tangent uses q = 1 / √2. -/
theorem eta_constant_plane_tangent_derivative (η b q : ℝ) (negative : Bool) (m : Index) :
    let k := etaBalancedPhase negative b
    let d := signedTangent negative q
    HasDerivAt (fun t : ℝ => weakForm (etaField η)
      (modeVector (k+t • d) m) (modeVector (k+t • d) 0))
      ((if axialHarmonic = m then (2*b*q*η : ℝ) else 0) +
        (if -axialHarmonic = m then (2*b*q*η : ℝ) else 0)) 0 := by
  dsimp only
  rw [← eta_tangent_coefficient]
  exact eta_plane_derivative η _ _ _

private def conjugateDerivative (η : ℝ) (k d : Phase) (u : formGraph 0) :
    formGraph 0 →L[ℂ] ℂ :=
  ∑ i, ∑ j,
    ((innerSL ℂ (fieldEntryCLM (etaField η) (etaField_bounded η) i j
      ((d j : ℂ) • formGraphValue 0 u))).comp (shiftedFormGrad k i) +
    (innerSL ℂ (fieldEntryCLM (etaField η) (etaField_bounded η) i j
      (shiftedFormGrad k j u))).comp ((d i : ℂ) • formGraphValue 0))

private theorem conjugateDerivative_apply (η : ℝ) (k d : Phase) (u v : formGraph 0) :
    conjugateDerivative η k d u v =
      conj (deriv (fun t : ℝ => weakForm (etaField η)
        (fibreChart (k+t • d) v) (fibreChart (k+t • d) u)) 0) := by
  rw [(hasDerivAt_weakForm_along_direction (etaField η) (etaField_bounded η) k d v u).deriv]
  simp only [conjugateDerivative, sum_apply, add_apply,
    ContinuousLinearMap.comp_apply, smul_apply, innerSL_apply_apply,
    map_sum, map_add, inner_conj_symm]

private theorem fibreChart_mode (k : Phase) (m : Index) :
    fibreChart k (phaseGraphMode 0 m) = modeVector k m := by
  apply formVector_eq_of_value_eq
  rw [chart_value, phaseGraphMode_value]
  rfl

/-- Verifying the outgoing tangent on Fourier rows suffices for all form
test vectors by density in the Sobolev graph norm. -/
theorem eta_plane_derivative_of_fourier_rows (η : ℝ) (k d : Phase) (f : CellL2)
    (hf : ∀ m : Index, HasDerivAt (fun t : ℝ => weakForm (etaField η)
      (modeVector (k+t • d) m) (modeVector (k+t • d) 0))
      (inner ℂ (mFourierBasis m) f) 0) (v : formGraph 0) :
    HasDerivAt (fun t : ℝ => weakForm (etaField η)
      (fibreChart (k+t • d) v) (modeVector (k+t • d) 0))
      (inner ℂ (formGraphValue 0 v) f) 0 := by
  let u := phaseGraphMode 0 (0 : Index)
  let D := conjugateDerivative η k d u
  let F := (innerSL ℂ f).comp (formGraphValue 0)
  have hm (m : Index) : D (phaseGraphMode 0 m) = F (phaseGraphMode 0 m) := by
    rw [show D (phaseGraphMode 0 m) = _ from conjugateDerivative_apply η k d u _]
    simp only [u, fibreChart_mode, (hf m).deriv, F, ContinuousLinearMap.comp_apply,
      innerSL_apply_apply, phaseGraphMode_value, inner_conj_symm]
  have hD := (hasSum_phaseGraphMode 0 v).mapL D
  have hF := (hasSum_phaseGraphMode 0 v).mapL F
  simp only [map_smul, hm] at hD hF
  have hv := hD.unique hF
  rw [show D v = _ from conjugateDerivative_apply η k d u v] at hv
  have hd := hasDerivAt_weakForm_along_direction (etaField η) (etaField_bounded η) k d v u
  have he : deriv (fun t : ℝ => weakForm (etaField η)
      (fibreChart (k+t • d) v) (fibreChart (k+t • d) u)) 0 =
      inner ℂ (formGraphValue 0 v) f :=
    (starRingEnd ℂ).injective (by rw [inner_conj_symm]; exact hv)
  have hExact : HasDerivAt (fun t : ℝ => weakForm (etaField η)
      (fibreChart (k+t • d) v) (fibreChart (k+t • d) u))
      (inner ℂ (formGraphValue 0 v) f) 0 := by
    rw [← he, hd.deriv]
    exact hd
  simpa only [u, fibreChart_mode] using hExact

/-- The torus L² vector with the Fourier coefficients of the first
axial derivative of the literal axial profile in the D=-i∂ convention. -/
def axialTangentOutput (η : ℝ) : CellL2 :=
  let A := etaRealTensor η
  let S := insert 0 (A.frequencies ∪ A.frequencies.image (fun n => -n))
  ∑ n ∈ S, (((2*Real.pi*(n 0 : ℝ) : ℝ) : ℂ) * A.coefficient n 0 0) • mFourierBasis n

/-- The cosine-mode vector at the literal angular tangent. -/
def angularTangentOutput (η b q : ℝ) : CellL2 :=
  (((2*b*q*η : ℝ) : ℂ)) • mFourierBasis axialHarmonic +
    (((2*b*q*η : ℝ) : ℂ)) • mFourierBasis (-axialHarmonic)

private theorem inner_mode_mode (m n : Index) :
    inner ℂ (mFourierBasis (d := Fin 3) m) (mFourierBasis n) = if m = n then 1 else 0 :=
  (orthonormal_iff_ite.mp (mFourierBasis (d := Fin 3)).orthonormal) m n

theorem inner_axialTangentOutput (η : ℝ) (m : Index) :
    inner ℂ (mFourierBasis m) (axialTangentOutput η) =
      (((2*Real.pi*(m 0 : ℝ) : ℝ) : ℂ) * (etaRealTensor η).coefficient m 0 0) := by
  classical
  let A := etaRealTensor η
  let S := insert 0 (A.frequencies ∪ A.frequencies.image (fun n => -n))
  change inner ℂ (mFourierBasis m)
    (∑ n ∈ S, (((2*Real.pi*(n 0 : ℝ) : ℝ) : ℂ) * A.coefficient n 0 0) •
      mFourierBasis n) = _
  simp only [inner_sum, inner_smul_right, inner_mode_mode]
  by_cases hm : m ∈ S
  · rw [Finset.sum_eq_single_of_mem m hm]
    · simp [A]
    · intro n _ hn
      simp [Ne.symm hn]
  · have h0 : m ≠ 0 := fun h => hm (h ▸ Finset.mem_insert_self _ _)
    have hp : m ∉ A.frequencies := fun h => hm (Finset.mem_insert_of_mem (Finset.mem_union_left _ h))
    have hn : -m ∉ A.frequencies := fun h =>
      hm (Finset.mem_insert_of_mem (Finset.mem_union_right _
        (Finset.mem_image.mpr ⟨-m, h, neg_neg m⟩)))
    rw [A.coefficient_eq_zero_of_outside m 0 0 h0 hp hn, mul_zero]
    apply Finset.sum_eq_zero
    intro n hnS
    have hne : m ≠ n := fun h => hm (h ▸ hnS)
    simp [hne]

theorem inner_angularTangentOutput (η b q : ℝ) (m : Index) :
    inner ℂ (mFourierBasis m) (angularTangentOutput η b q) =
      (if axialHarmonic = m then (2*b*q*η : ℝ) else 0) +
        (if -axialHarmonic = m then (2*b*q*η : ℝ) else 0) := by
  rw [angularTangentOutput, inner_add_right, inner_smul_right, inner_smul_right,
    inner_mode_mode, inner_mode_mode]
  have hdistinct : axialHarmonic ≠ -axialHarmonic := by decide +kernel
  by_cases hp : m = axialHarmonic <;> by_cases hn : m = -axialHarmonic <;>
    simp [hp, hn, hdistinct, eq_comm]

theorem eta_constant_plane_axial_pairing (η b : ℝ) (negative : Bool) (v : formGraph 0) :
    let k := etaBalancedPhase negative b
    let d : Phase := ![1,0,0]
    HasDerivAt (fun t : ℝ => weakForm (etaField η)
      (fibreChart (k+t • d) v) (modeVector (k+t • d) 0))
      (inner ℂ (formGraphValue 0 v) (axialTangentOutput η)) 0 := by
  dsimp only
  apply eta_plane_derivative_of_fourier_rows
  intro m
  rw [inner_axialTangentOutput]
  exact eta_constant_plane_axial_derivative η b negative m

theorem eta_constant_plane_angular_pairing (η b q : ℝ) (negative : Bool) (v : formGraph 0) :
    let k := etaBalancedPhase negative b
    let d := signedTangent negative q
    HasDerivAt (fun t : ℝ => weakForm (etaField η)
      (fibreChart (k+t • d) v) (modeVector (k+t • d) 0))
      (inner ℂ (formGraphValue 0 v) (angularTangentOutput η b q)) 0 := by
  dsimp only
  apply eta_plane_derivative_of_fourier_rows
  intro m
  rw [inner_angularTangentOutput]
  exact eta_constant_plane_tangent_derivative η b q negative m

end PeriodicAcoustic.Remark149
