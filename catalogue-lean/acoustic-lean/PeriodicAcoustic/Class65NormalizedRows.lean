import PeriodicAcoustic.Class59NormalizedRows
import PeriodicAcoustic.Class65DetuningCertificate

/-! Exact Fourier equations of the literal Class 49 pencil at both
Class 65 imaginary phase heights. Energies are normalized by 4π². -/

noncomputable section

open UnitAddTorus
open scoped BigOperators InnerProductSpace

namespace PeriodicAcoustic.Class65.DetuningRegime

open Class59 (TransversePhase transverseMomentum freeTransverseEnergy)

attribute [local instance] circleHaarMeasureSpace

def normalizedAxialMomentum (p : DetuningRegime) (n : ℤ) : ℂ :=
  (n : ℂ)+1/2+((p.theta : ℝ) : ℂ)*Complex.I

theorem axialMomentum_toComplex (p : DetuningRegime) (n : ℤ) :
    GaussianRat.toComplex (p.axialMomentum n) = p.normalizedAxialMomentum n := by
  apply Complex.ext <;> norm_num [GaussianRat.toComplex_eq, axialMomentum, normalizedAxialMomentum,
    Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im, Complex.div_re, Complex.div_im]

def normalizedPhase (p : DetuningRegime) (β : TransversePhase) : Fin 3 → ℂ :=
  Fin.cons (((2*Real.pi : ℝ) : ℂ) * p.normalizedAxialMomentum 0)
    (fun j => ((2*Real.pi*β j : ℝ) : ℂ))

def normalizedPencil (p : DetuningRegime) (e : ℝ) (β : TransversePhase) :
    formGraph 0 →L[ℂ] formGraph 0 :=
  ((Class56.physicalScale : ℂ)⁻¹) • complexFormPencil Class49.tensor.field
    Class49.tensor.boundedField (Class56.physicalScale*e) (p.normalizedPhase β)

theorem normalizedPencil_pointSeven (e : ℝ) (β : TransversePhase) :
    pointSeven.normalizedPencil e β = Class59.normalizedPencil e β := by
  unfold normalizedPencil Class59.normalizedPencil
  congr 2
  unfold normalizedPhase Class59.normalizedPhase
  congr 2
  norm_num [normalizedAxialMomentum, Class59.normalizedAxialMomentum, theta, Class59.theta]

private def normalizedMomentum (p : DetuningRegime) (β : TransversePhase)
    (n : Index) : Fin 3 → ℂ :=
  Fin.cons (p.normalizedAxialMomentum (n 0))
    (fun j => ((transverseMomentum β (Fin.tail n) j : ℝ) : ℂ))

private theorem complexMomentum_normalizedPhase (p : DetuningRegime) (β : TransversePhase)
    (n : Index) (i : Fin 3) :
    complexMomentum (p.normalizedPhase β) n i =
      ((2*Real.pi : ℝ) : ℂ)*p.normalizedMomentum β n i := by
  refine Fin.cases ?_ (fun j => ?_) i
  · simp [complexMomentum,normalizedPhase,normalizedMomentum,normalizedAxialMomentum]
    ring
  · simp [complexMomentum,normalizedPhase,normalizedMomentum,transverseMomentum,Fin.tail]
    ring

private theorem tensor_coeff_not_axial (q : Index) (i j : Fin 3) (h : ¬ (i = 0 ∧ j = 0)) :
    Class49.tensor.coefficient q i j = if q = 0 ∧ i = j then 1 else 0 := by
  by_cases hq : q = 0
  · subst q
    by_cases hij : i = j
    · subst j
      simp [TrigTensor.coefficient,Class49.tensor,show i ≠ 0 from fun hi => h ⟨hi,hi⟩]
    · simp [TrigTensor.coefficient,Class49.tensor,hij,h]
  · simp [TrigTensor.coefficient,Class49.tensor,h,hq]

def normalizedAxialEntry (p : DetuningRegime) (n m : Index) : ℂ :=
  p.normalizedAxialMomentum (n 0)*Class49.tensor.coefficient (n-m) 0 0*p.normalizedAxialMomentum (m 0)

theorem tensor_blochEntry_normalizedPhase (p : DetuningRegime) (β : TransversePhase) (n m : Index) :
    Class49.tensor.complexBlochEntry (p.normalizedPhase β) n m =
      (Class56.physicalScale : ℂ)*(p.normalizedAxialEntry n m +
        if n = m then (freeTransverseEnergy β (Fin.tail n) : ℂ) else 0) := by
  unfold TrigTensor.complexBlochEntry
  simp only [complexMomentum_normalizedPhase]
  have hf (i j : Fin 3) :
      ((2*Real.pi : ℝ) : ℂ)*p.normalizedMomentum β n i*
          Class49.tensor.coefficient (n-m) i j*
          (((2*Real.pi : ℝ) : ℂ)*p.normalizedMomentum β m j) =
        (Class56.physicalScale : ℂ)*(p.normalizedMomentum β n i*
          Class49.tensor.coefficient (n-m) i j*p.normalizedMomentum β m j) := by
    unfold Class56.physicalScale
    push_cast
    ring
  simp only [hf,← Finset.mul_sum]
  congr 1
  have h02 (q : Index) := tensor_coeff_not_axial q 0 2 (by decide)
  have h20 (q : Index) := tensor_coeff_not_axial q 2 0 (by decide)
  have h22 (q : Index) := tensor_coeff_not_axial q 2 2 (by decide)
  by_cases hnm : n = m
  · subst m
    simp only [Fin.sum_univ_succ,Fin.sum_univ_zero,normalizedAxialEntry,normalizedMomentum,
      Fin.cons_zero,Fin.cons_succ,sub_self,ite_true,freeTransverseEnergy,Class59.transverseRadiusSq]
    norm_num [tensor_coeff_not_axial,h02,h20,h22]
    push_cast
    ring
  · have hDiff : n-m ≠ 0 := sub_ne_zero.mpr hnm
    simp only [hnm,ite_false,add_zero]
    simp only [Fin.sum_univ_succ,Fin.sum_univ_zero,normalizedAxialEntry,normalizedMomentum,
      Fin.cons_zero,Fin.cons_succ]
    norm_num [tensor_coeff_not_axial,hDiff,h02,h20,h22]

set_option maxHeartbeats 700000 in
/-- At each height the exact normalized kernel equation holds on every
physical Fourier row with the original Class 49 tensor. -/
theorem normalizedAxialRow_of_kernel (p : DetuningRegime) (e : ℝ) (β : TransversePhase)
    (u : formGraph 0) (hu : p.normalizedPencil e β u = 0) (n : Index) :
    (∑ m ∈ Class49.tensor.outgoing n, p.normalizedAxialEntry n m *
        mFourierCoeff (formGraphValue 0 u) m) +
      ((freeTransverseEnergy β (Fin.tail n)-e : ℝ) : ℂ)*mFourierCoeff (formGraphValue 0 u) n = 0 := by
  let P := complexFormPencil Class49.tensor.field Class49.tensor.boundedField
    (Class56.physicalScale*e) (p.normalizedPhase β)
  have hScale : (Class56.physicalScale : ℂ) ≠ 0 := by
    exact_mod_cast Class56.physicalScale_pos.ne'
  have hPu : P u = 0 := by
    change ((Class56.physicalScale : ℂ)⁻¹) • P u = 0 at hu
    exact (smul_eq_zero.mp hu).resolve_left (inv_ne_zero hScale)
  have h := Class49.tensor.complexFourierRow_of_kernel _ _ u hPu n
  let c (m : Index) := mFourierCoeff (formGraphValue 0 u) m
  let d : ℂ := freeTransverseEnergy β (Fin.tail n)
  change ∑ m ∈ Class49.tensor.outgoing n, Class49.tensor.complexBlochEntry (p.normalizedPhase β) n m*c m =
    ((Class56.physicalScale*e : ℝ) : ℂ)*c n at h
  have hMul (m : Index) : Class49.tensor.complexBlochEntry (p.normalizedPhase β) n m*c m =
      (Class56.physicalScale : ℂ)*(p.normalizedAxialEntry n m*c m +
        (if n = m then d else 0)*c m) := by
    rw [p.tensor_blochEntry_normalizedPhase]
    change (Class56.physicalScale : ℂ)*(p.normalizedAxialEntry n m + (if n = m then d else 0))*c m = _
    ring
  simp only [hMul,← Finset.mul_sum,Complex.ofReal_mul,mul_assoc] at h
  have hDiag : n ∈ Class49.tensor.outgoing n := Finset.mem_insert_self _ _
  have hh := mul_left_cancel₀ hScale h
  have hDiagSum : (∑ m ∈ Class49.tensor.outgoing n, (if n = m then d else 0)*c m) = d*c n := by
    simp only [ite_mul,zero_mul,Finset.sum_ite_eq,hDiag,ite_true]
  rw [Finset.sum_add_distrib,hDiagSum] at hh
  change (∑ m ∈ Class49.tensor.outgoing n, p.normalizedAxialEntry n m*c m) +
    ((freeTransverseEnergy β (Fin.tail n)-e : ℝ) : ℂ)*c n = 0
  rw [Complex.ofReal_sub]
  linear_combination hh

end PeriodicAcoustic.Class65.DetuningRegime
