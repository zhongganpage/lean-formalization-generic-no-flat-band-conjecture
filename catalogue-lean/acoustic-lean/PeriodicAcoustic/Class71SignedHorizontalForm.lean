import PeriodicAcoustic.Class71WeightedHorizontalForm

/-! The signed horizontal pairing on the physical graph has a single
weighted commutator cost. -/

noncomputable section

open UnitAddTorus
open scoped BigOperators ComplexConjugate InnerProductSpace

namespace PeriodicAcoustic.Class71

open Class43

attribute [local instance] circleHaarMeasureSpace

abbrev OpticalHorizontalRows := PiLp 2 (fun _ : Fin 2 => CellL2)

def opticalHorizontalFactor (H : Fin 2 → Fin 2 → C(Cell,ℝ))
    (z : Fin 2 → CellL2) : OpticalHorizontalRows :=
  WithLp.toLp 2 (fun i => ∑ j, realProfileMul (H i j) (z j))

/-- Two square root factors recover the bilinear horizontal tensor. -/
theorem inner_opticalHorizontalFactor
    (H K : Fin 2 → Fin 2 → C(Cell,ℝ)) (z q : Fin 2 → CellL2) :
    inner ℂ (opticalHorizontalFactor H z) (opticalHorizontalFactor K q) =
      ∑ j, ∑ k, inner ℂ (z j)
        (realProfileMul (∑ i, H i j * K i k) (q k)) := by
  rw [PiLp.inner_apply]
  change (∑ i, inner ℂ (∑ j, realProfileMul (H i j) (z j))
    (∑ k, realProfileMul (K i k) (q k))) = _
  let F (i j k : Fin 2) := inner ℂ (z j) (realProfileMul (H i j * K i k) (q k))
  calc
    _ = ∑ i, ∑ j, ∑ k, F i j k := by
      apply Finset.sum_congr rfl
      intro i _
      rw [sum_inner]
      apply Finset.sum_congr rfl
      intro j _
      rw [inner_sum]
      apply Finset.sum_congr rfl
      intro k _
      calc
        _ = inner ℂ (z j) (realProfileMul (H i j) (realProfileMul (K i k) (q k))) :=
          (realProfileMul_isSymmetric (H i j)) (z j) (realProfileMul (K i k) (q k))
        _ = F i j k := by rw [← realProfileMul_product]
    _ = ∑ j, ∑ k, ∑ i, F i j k := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro j _
      exact Finset.sum_comm
    _ = _ := by simp only [F,realProfileMul_finset_sum,inner_sum]

private theorem opticalMatrixFactor_mul
    (H : Fin 2 → Fin 2 → C(Cell,ℝ)) (r s : C(Cell,ℝ)) (j k : Fin 2) :
    (∑ i, (r * H i j) * (s * H i k)) = (r * s) * ∑ i, H i j * H i k := by
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  ring

theorem opticalWeightedHorizontalForm_re_eq_norm_sq
    (G H : Fin 2 → Fin 2 → C(Cell,ℝ)) (hG : ∀ j k, G j k = ∑ i, H i j * H i k)
    (w s : C(Cell,ℝ)) (hs : s * s = w) (c β : TransversePhase) (u : formGraph 0) :
    (weightedOpticalHorizontalForm (fun j k => G j k*w) c β u u).re =
      ‖opticalHorizontalFactor (fun i j => s * H i j)
        (fun j => linkedHorizontalMomentum c β j u)‖^2 := by
  rw [norm_sq_eq_re_inner (𝕜 := ℂ),RCLike.re_eq_complex_re,inner_opticalHorizontalFactor]
  simp only [weightedOpticalHorizontalForm,opticalMatrixFactor_mul,hs,← hG]
  simp only [mul_comm w]

/-- The physical covariant commutator with an axial sign. -/
def opticalHorizontalCommutator (J : CellL2 →L[ℂ] CellL2)
    (JG : formGraph 0 →L[ℂ] formGraph 0) (c β : TransversePhase)
    (u : formGraph 0) (i : Fin 2) : CellL2 :=
  linkedHorizontalMomentum c β i (JG u) - J (linkedHorizontalMomentum c β i u)

theorem opticalHorizontalComm_independent_phase
    (J : CellL2 →L[ℂ] CellL2) (JG : formGraph 0 →L[ℂ] formGraph 0)
    (hJ : ∀ u, formGraphValue 0 (JG u) = J (formGraphValue 0 u))
    (c β β' : TransversePhase) (u : formGraph 0) (i : Fin 2) :
    opticalHorizontalCommutator J JG c β u i =
      opticalHorizontalCommutator J JG c β' u i := by
  simp only [opticalHorizontalCommutator,linkedHorizontalMomentum,hJ,map_add,map_smul]
  abel

private theorem opticalHorizontal_principal_im_zero
    (J : CellL2 →L[ℂ] CellL2) (hJ : J.toLinearMap.IsSymmetric)
    (G : Fin 2 → Fin 2 → C(Cell,ℝ)) (hG : ∀ i j, G i j = G j i)
    (hComm : ∀ i j f, J (realProfileMul (G i j) f) = realProfileMul (G i j) (J f))
    (z : Fin 2 → CellL2) :
    (∑ i, ∑ j, inner ℂ (J (z i)) (realProfileMul (G i j) (z j))).im = 0 := by
  let F := ∑ i, ∑ j, inner ℂ (J (z i)) (realProfileMul (G i j) (z j))
  have h : conj F = F := by
    simp only [F,map_sum,inner_conj_symm]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    rw [hG j i]
    calc
      _ = inner ℂ (z i) (realProfileMul (G i j) (J (z j))) :=
        (realProfileMul_isSymmetric (G i j)) (z i) (J (z j))
      _ = inner ℂ (z i) (J (realProfileMul (G i j) (z j))) := by rw [hComm]
      _ = _ := (hJ (z i) (realProfileMul (G i j) (z j))).symm
  have hi := congrArg Complex.im h
  rw [Complex.conj_im] at hi
  exact neg_eq_self.mp hi

theorem weightedOpticalHorizontalForm_signed_im
    (G H : Fin 2 → Fin 2 → C(Cell,ℝ)) (hG : ∀ i j, G i j = G j i)
    (hFact : ∀ j k, G j k = ∑ i, H i j * H i k)
    (r s : C(Cell,ℝ)) (hrs : r * s = 1)
    (J : CellL2 →L[ℂ] CellL2) (JG : formGraph 0 →L[ℂ] formGraph 0)
    (hJ : J.toLinearMap.IsSymmetric)
    (hComm : ∀ i j f, J (realProfileMul (G i j) f) = realProfileMul (G i j) (J f))
    (c β : TransversePhase) (u : formGraph 0) :
    (weightedOpticalHorizontalForm G c β (JG u) u).im =
      (inner ℂ (opticalHorizontalFactor (fun i j => r * H i j)
        (opticalHorizontalCommutator J JG c β u))
        (opticalHorizontalFactor (fun i j => s * H i j)
          (fun j => linkedHorizontalMomentum c β j u))).im := by
  let z := fun i => linkedHorizontalMomentum c β i u
  let K := opticalHorizontalCommutator J JG c β u
  have hsplit (i : Fin 2) : linkedHorizontalMomentum c β i (JG u) = J (z i) + K i := by
    dsimp only [K,z,opticalHorizontalCommutator]
    abel
  rw [inner_opticalHorizontalFactor]
  simp only [opticalMatrixFactor_mul,hrs,one_mul,← hFact,
    weightedOpticalHorizontalForm,hsplit,inner_add_left,Finset.sum_add_distrib,Complex.add_im]
  rw [opticalHorizontal_principal_im_zero J hJ G hG hComm z,zero_add]

/-- Weighted signed commutator bound with leading factor one. -/
theorem abs_weightedOpticalHorizontalForm_signed_im_le
    (G H : Fin 2 → Fin 2 → C(Cell,ℝ)) (hG : ∀ i j, G i j = G j i)
    (hFact : ∀ j k, G j k = ∑ i, H i j * H i k)
    (r s : C(Cell,ℝ)) (hrs : r * s = 1)
    (J : CellL2 →L[ℂ] CellL2) (JG : formGraph 0 →L[ℂ] formGraph 0)
    (hJ : J.toLinearMap.IsSymmetric)
    (hComm : ∀ i j f, J (realProfileMul (G i j) f) = realProfileMul (G i j) (J f))
    (c β : TransversePhase) (u : formGraph 0) :
    |(weightedOpticalHorizontalForm G c β (JG u) u).im| ≤
      ‖opticalHorizontalFactor (fun i j => r * H i j)
        (opticalHorizontalCommutator J JG c β u)‖ *
      ‖opticalHorizontalFactor (fun i j => s * H i j)
        (fun j => linkedHorizontalMomentum c β j u)‖ := by
  rw [weightedOpticalHorizontalForm_signed_im G H hG hFact r s hrs J JG hJ hComm]
  exact (Complex.abs_im_le_norm _).trans (norm_inner_le_norm _ _)

end PeriodicAcoustic.Class71
