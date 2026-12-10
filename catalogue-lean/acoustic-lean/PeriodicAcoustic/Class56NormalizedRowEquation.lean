import PeriodicAcoustic.Class56PhysicalBandRows
import PeriodicAcoustic.Class56CrossingShell
import PeriodicAcoustic.Class38ConstantRowShellTail
import PeriodicAcoustic.Class38HalfAdjoint

/-! A normalized physical Fourier row leaves the free transverse
denominator explicit at either conjugate axial height. -/

noncomputable section

open MeasureTheory Set UnitAddTorus
open scoped BigOperators InnerProductSpace ComplexConjugate

namespace PeriodicAcoustic.Class56

open Class31 Class37 Class38 Class43 Class49

attribute [local instance] circleHaarMeasureSpace

def sourceTransverseIdentity (_ : TransverseCell) : Fin 2 → Fin 2 → ℝ :=
  (1 : Matrix (Fin 2) (Fin 2) ℝ)

theorem sourceTransverseIdentity_symmetric (y : TransverseCell) (i j : Fin 2) :
    sourceTransverseIdentity y i j = sourceTransverseIdentity y j i := by
  simp only [sourceTransverseIdentity,Matrix.one_apply,eq_comm (a := i) (b := j)]

private theorem sourceTransverseBounded (a : ℝ) :
    BoundedField (stationaryField (fun _ => a) sourceTransverseIdentity 0) :=
  continuous_boundedField (stationaryField_continuous _ _ _ continuous_const (fun _ _ => continuous_const))

private theorem sourceActualBounded : BoundedField (stationaryField alpha sourceTransverseIdentity 0) :=
  rawSign_tensor_stationary ▸ tensor.boundedField

def sourcePhysicalPhase (s : ℂ) (β : TransversePhase) : Fin 3 → ℂ :=
  alignedShift (linkedPhase (fun j => 2*Real.pi*β j) 0 0) (linkedDirection 0) s

def sourceAxialHeight : ℂ := (Real.pi:ℂ)+(Real.pi:ℂ)*Complex.I

def sourceStationaryNormalizedPencil (s : ℂ) (e : ℝ) (β : TransversePhase) :
    formGraph 0 →L[ℂ] formGraph 0 :=
  ((physicalScale:ℂ)⁻¹) • complexFormPencil (stationaryField alpha sourceTransverseIdentity 0)
    sourceActualBounded (physicalScale*e) (sourcePhysicalPhase s β)

private theorem complexPencil_field_congr {A B : Field} (h : A = B)
    (hA : BoundedField A) (hB : BoundedField B) (E : ℝ) (z : Fin 3 → ℂ) :
    complexFormPencil A hA E z = complexFormPencil B hB E z := by
  subst B
  rfl

theorem sourceStationaryNormalizedPencil_plus (e : ℝ) (β : TransversePhase) :
    sourceStationaryNormalizedPencil sourceAxialHeight e β = normalizedPencil e β := by
  have hPhase : sourcePhysicalPhase sourceAxialHeight β = comparisonPhase β := by
    funext j
    refine Fin.cases ?_ (fun i => ?_) j
    · simp [sourcePhysicalPhase,sourceAxialHeight,comparisonPhase,alignedShift,linkedPhase,linkedDirection]
    · have h (i : Fin 2) : comparisonPhase β i.succ = ((2*Real.pi*β i:ℝ):ℂ) := by
        fin_cases i <;> rfl
      rw [h]
      simp [sourcePhysicalPhase,alignedShift,linkedPhase,linkedDirection]
  rw [sourceStationaryNormalizedPencil,normalizedPencil,hPhase]
  have hField : tensor.field = stationaryField alpha sourceTransverseIdentity 0 := rawSign_tensor_stationary
  exact congrArg (fun P : formGraph 0 →L[ℂ] formGraph 0 => ((physicalScale:ℂ)⁻¹) • P)
    (complexPencil_field_congr hField tensor.boundedField sourceActualBounded _ _).symm

theorem sourcePhysicalPhase_conj (s : ℂ) (β : TransversePhase) :
    (fun j => conj (sourcePhysicalPhase s β j)) = sourcePhysicalPhase (conj s) β := by
  funext j
  simp only [sourcePhysicalPhase,alignedShift,map_add,map_mul,Complex.conj_ofReal]

set_option maxHeartbeats 800000 in
theorem sourceStationaryNormalizedPencil_adjoint (s : ℂ) (e : ℝ) (β : TransversePhase) :
    (sourceStationaryNormalizedPencil s e β).adjoint =
      sourceStationaryNormalizedPencil (conj s) e β := by
  let A := stationaryField alpha sourceTransverseIdentity 0
  let E := physicalScale*e
  let P := complexFormPencil A sourceActualBounded E (sourcePhysicalPhase s β)
  let P' := complexFormPencil A sourceActualBounded E (sourcePhysicalPhase (conj s) β)
  have hP : P.adjoint = P' := by
    ext u : 1
    apply ext_inner_left ℂ
    intro v
    change inner ℂ v (P.adjoint u) = inner ℂ v (P' u)
    rw [ContinuousLinearMap.adjoint_inner_right,← inner_conj_symm (P v) u]
    have h := congrArg (fun z : ℂ => conj z) (complexFormPencil_conjugate_pairing A sourceActualBounded
      (stationaryField_symmetric alpha sourceTransverseIdentity 0 sourceTransverseIdentity_symmetric)
      E (sourcePhysicalPhase s β) u v)
    rw [sourcePhysicalPhase_conj] at h
    change conj (inner ℂ u (P v)) = conj (conj (inner ℂ v (P' u))) at h
    rwa [Complex.conj_conj] at h
  unfold sourceStationaryNormalizedPencil
  change (((physicalScale:ℂ)⁻¹) • P).adjoint = ((physicalScale:ℂ)⁻¹) • P'
  rw [map_smulₛₗ,map_inv₀,Complex.conj_ofReal,hP]

theorem alpha_has_axialDegree_two : AxialProfileDegree 2 alpha := by
  intro n hn
  have h0 : n 0 ≠ 0 := by intro h; simp [h] at hn
  have h1 : n 0 ≠ 1 := by intro h; norm_num [h] at hn
  have hm1 : n 0 ≠ -1 := by intro h; norm_num [h] at hn
  have h2 : n 0 ≠ 2 := by intro h; norm_num [h] at hn
  have hm2 : n 0 ≠ -2 := by intro h; norm_num [h] at hn
  have hz (y : TransverseCell) : axialSliceFourierCoeff alpha y (n 0) = 0 := by
    simp [axialSliceFourierCoeff_alpha_explicit,h0,h1,hm1,h2,hm2]
  have he : Fin.cases (n 0) (fun i => n i.succ) = n := by funext j; refine Fin.cases ?_ (fun _ => ?_) j <;> rfl
  rw [← he,← mFourierCoeff_axialSliceFourierCoeff alpha rawSign_alpha_continuous]
  simp [mFourierCoeff,hz]

theorem sourceStationaryNormalizedRow_equation (s : ℂ) (e : ℝ) (β : TransversePhase)
    (u : formGraph 0) (f : CellL2)
    (hWeak : sourceStationaryNormalizedPencil s e β u = (formGraphValue 0).adjoint f)
    (n : Index) (hn : n 0 ∈ crossingReferenceRows) :
    ((freeTransverseEnergy 1 1 β (fun i => n i.succ)-e:ℝ):ℂ)*
        mFourierCoeff (formGraphValue 0 u) n =
      mFourierCoeff (f-((physicalScale:ℂ)⁻¹) •
        finiteDegreeAxialRowCoupling 3 2 s alpha rawSign_alpha_continuous (formGraphValue 0 u)) n := by
  let A := stationaryField alpha sourceTransverseIdentity 0
  let E := physicalScale*e
  let b : TransversePhase := fun j => 2*Real.pi*β j
  let P := complexFormPencil A sourceActualBounded E (sourcePhysicalPhase s β)
  let C := finiteDegreeAxialRowCoupling 3 2 s alpha rawSign_alpha_continuous
  let V := formGraphValue 0
  have hScale : (physicalScale:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr physicalScale_pos.ne'
  have hP : P u = V.adjoint ((physicalScale:ℂ) • f) := by
    rw [map_smul]
    change ((physicalScale:ℂ)⁻¹) • P u = V.adjoint f at hWeak
    rw [← hWeak,smul_smul,mul_inv_cancel₀ hScale,one_smul]
  have hPair (v : formGraph 0) (_hv : axialProjection (n 0) v = v) :
      inner ℂ v (P u) = inner ℂ (V v) ((physicalScale:ℂ) • f) := by
    rw [hP,ContinuousLinearMap.adjoint_inner_right]
  have hN : |n 0| ≤ (3:ℤ) := by
    obtain ⟨hL,hU⟩ := Finset.mem_Icc.mp hn
    exact abs_le.mpr ⟨hL,hU.trans (by decide)⟩
  have h := constant_finiteDegree_axialRow_fourier_equation alpha rawSign_alpha_continuous
    (1 : Matrix (Fin 2) (Fin 2) ℝ) (sourceTransverseIdentity_symmetric 0) b 0 sourceActualBounded
    (sourceTransverseBounded 0) E s alpha_has_axialDegree_two (n 0) hN u
    ((physicalScale:ℂ) • f) hPair n rfl
  have hPhase : shiftedTransversePhase b 0 (n 0) = b := by
    funext j
    simp [shiftedTransversePhase]
  rw [hPhase,freeTransverseEnergy_physical_scale] at h
  change ((physicalScale*freeTransverseEnergy 1 1 β (fun i => n i.succ)-physicalScale*e:ℝ):ℂ)*
    mFourierCoeff (V u) n = mFourierCoeff ((physicalScale:ℂ) • f-C (V u)) n at h
  have hDiff : (physicalScale:ℂ) • (f-((physicalScale:ℂ)⁻¹) • C (V u)) =
      (physicalScale:ℂ) • f-C (V u) := by
    rw [smul_sub,smul_smul,mul_inv_cancel₀ hScale,one_smul]
  rw [← hDiff,← mul_sub,Complex.ofReal_mul,mul_assoc] at h
  simp only [← coefficientCLM_apply n,map_smul,smul_eq_mul] at h
  simpa only [coefficientCLM_apply] using mul_left_cancel₀ hScale h

end PeriodicAcoustic.Class56
