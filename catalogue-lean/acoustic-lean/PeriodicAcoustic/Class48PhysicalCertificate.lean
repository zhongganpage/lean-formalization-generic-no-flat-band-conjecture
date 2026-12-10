import PeriodicAcoustic.Class48PhysicalRowBounds
import PeriodicAcoustic.Class48SignedGraphLimit
import PeriodicAcoustic.Class37SmoothOuterCross
import PeriodicAcoustic.Class35Crossing
import PeriodicAcoustic.Class36SliceEnvelope
import PeriodicAcoustic.AxialProductInvariance
import PeriodicAcoustic.ComplexPencilInvertibility

/-! The weighted Class 48 row comparison in the physical weak graph,
and the resulting no-flat certificate at the original benchmark. -/

noncomputable section

open MeasureTheory Set UnitAddTorus
open scoped BigOperators ComplexConjugate InnerProductSpace

namespace PeriodicAcoustic.Class48

open Class31 Class35 Class36 Class37 Class38 Class39 Class43

attribute [local instance] circleHaarMeasureSpace

theorem frozenMean_continuous : Continuous frozenMean := by
  have h : Continuous (fun y : TransverseCell => y 0+y 1) :=
    (continuous_apply 0).add (continuous_apply 1)
  exact continuous_const.add (continuous_const.mul (Complex.continuous_re.comp ((fourier 1).continuous.comp h)))

theorem frozenProfile_continuous : Continuous frozenProfile := by
  have h : Continuous (fun y : TransverseCell => y 0+y 1) :=
    (continuous_apply 0).add (continuous_apply 1)
  have h₁ : Continuous frozenFirst := by
    unfold frozenFirst
    exact (continuous_const.mul ((fourier 1).continuous.comp (continuous_apply (0 : Fin 2)))).sub
      (continuous_const.mul ((fourier 1).continuous.comp h))
  have h₂ : Continuous frozenSecond := continuous_const.mul ((fourier 1).continuous.comp (continuous_apply 1))
  exact twoHarmonicProfile_continuous _ _ _ frozenMean_continuous h₁ h₂

theorem twoHarmonicProfile_sameRow_multiplier_lower
    (a : TransverseCell → ℝ) (β₁ β₂ : TransverseCell → ℂ)
    (ha : Continuous a) (hCont : Continuous (twoHarmonicProfile a β₁ β₂))
    (haFloor : ∀ y, (19/20:ℝ) ≤ a y) (r : ℤ) (f : CellL2)
    (hf : AxialL2SupportedOn ({r} : Set ℤ) f) :
    (19/20:ℝ)*‖f‖^2 ≤ (inner ℂ f (axialProfileMultiplier (twoHarmonicProfile a β₁ β₂) hCont f)).re := by
  let A := a ∘ transversePoint
  have hA : Continuous A := ha.comp (continuous_pi fun i => continuous_apply i.succ)
  have hProfile : A = twoHarmonicProfile a 0 0 := by
    funext x
    simp [A,twoHarmonicProfile]
  have he (y : TransverseCell) : axialSliceFourierCoeff (twoHarmonicProfile a β₁ β₂) y 0 =
      axialSliceFourierCoeff A y 0 := by
    rw [hProfile]
    simp only [axialSliceFourierCoeff_twoHarmonicProfile]
    norm_num
  have hInner : inner ℂ f (axialProfileMultiplier (twoHarmonicProfile a β₁ β₂) hCont f) =
      inner ℂ f (axialProfileMultiplier A hA f) := by
    rw [axialProfileMultiplier_pair_eq_slice _ _ hf hf,axialProfileMultiplier_pair_eq_slice _ _ hf hf,sub_self]
    simp only [he]
  rw [hInner]
  exact axialProfileMultiplier_floor_of_pointwise hA (fun x => haFloor (transversePoint x)) f

private theorem crossRow_multiplier_le (α : Cell → ℝ) (hα : Continuous α)
    (hLag : ∀ y j, j ≠ 0 → ‖axialSliceFourierCoeff α y j‖ ≤ degreeTwoLagCap j)
    {r m : ℤ} (hrm : r ≠ m) (f g : CellL2)
    (hf : AxialL2SupportedOn ({r} : Set ℤ) f) (hg : AxialL2SupportedOn ({m} : Set ℤ) g) :
    ‖inner ℂ f (axialProfileMultiplier α hα g)‖ ≤
      degreeTwoLagCap (r-m)*‖f‖*‖g‖ := by
  let e (n : ℤ) := if n = 0 then axialSliceEnvelope α hα 0 else degreeTwoLagCap n
  have he (y : TransverseCell) (n : ℤ) : ‖axialSliceFourierCoeff α y n‖ ≤ e n := by
    by_cases hn : n = 0
    · subst n
      simpa [e] using axialSliceFourierCoeff_norm_le_envelope α hα y 0
    · simpa only [e,ite_eq_right hn] using hLag y n hn
  have h := axialProfileMultiplier_inner_le_axialSliceEnvelope α hα e he hf hg
  simpa only [e,ite_eq_right (sub_ne_zero.mpr hrm)] using h

private def signedEntry (P : formGraph 0 →L[ℂ] formGraph 0) (u : formGraph 0) (r m : ℤ) : ℂ :=
  ((halfShiftSign r:ℂ)*inner ℂ (axialProjection r u) (P (axialProjection m u))-
    (halfShiftSign m:ℂ)*conj (inner ℂ (axialProjection m u) (P (axialProjection r u))))/(2*Complex.I)

private theorem signedEntry_re (P : formGraph 0 →L[ℂ] formGraph 0) (u : formGraph 0) (r m : ℤ) :
    (signedEntry P u r m).re = (halfShiftSign r*(inner ℂ (axialProjection r u) (P (axialProjection m u))).im+
      halfShiftSign m*(inner ℂ (axialProjection m u) (P (axialProjection r u))).im)/2 := by
  unfold signedEntry
  simp only [Complex.div_re,Complex.normSq_apply,Complex.mul_re,Complex.mul_im,Complex.sub_re,
    Complex.sub_im,Complex.ofReal_re,Complex.ofReal_im,Complex.I_re,Complex.I_im,
    Complex.conj_re,Complex.conj_im,Complex.re_ofNat,Complex.im_ofNat]
  ring

private theorem signedEntry_sum (P : formGraph 0 →L[ℂ] formGraph 0) (u : formGraph 0) (J : Finset ℤ)
    (hu : AxialL2SupportedOn (J : Set ℤ) (formGraphValue 0 u)) :
    (inner ℂ (halfShiftGraphSign u) (P u)).im = ∑ r ∈ J, ∑ m ∈ J, (signedEntry P u r m).re := by
  have hSum : ∑ r ∈ J, axialProjection r u = u := by
    apply sub_eq_zero.mp
    apply formGraph_zero_of_value_zero 0
    rw [map_sub,sub_eq_zero,map_sum]
    simp only [axialProjection_value]
    exact sum_axialL2Projection_of_support J hu
  have hForm : (inner ℂ (halfShiftGraphSign u) (P u)).im =
      ∑ r ∈ J, ∑ m ∈ J, halfShiftSign r*(inner ℂ (axialProjection r u) (P (axialProjection m u))).im := by
    have hP : P u = ∑ r ∈ J, P (axialProjection r u) := by rw [← map_sum,hSum]
    rw [halfShiftGraphSign_finite_axial J u hu,hP]
    simp only [sum_inner,inner_sum]
    change Complex.imCLM (∑ m ∈ J, ∑ r ∈ J,
      inner ℂ ((halfShiftSign r:ℂ) • axialProjection r u) (P (axialProjection m u))) = _
    rw [Finset.sum_comm]
    simp only [map_sum,Complex.imCLM_apply]
    refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun m _ => ?_
    have he := inner_smul_left (axialProjection r u) (P (axialProjection m u)) (halfShiftSign r:ℂ)
    rw [he]
    simp only [Complex.conj_ofReal,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,zero_mul,add_zero]
  let a (r m : ℤ) := halfShiftSign r*(inner ℂ (axialProjection r u) (P (axialProjection m u))).im
  rw [hForm]
  simp only [signedEntry_re]
  change (∑ r ∈ J, ∑ m ∈ J, a r m) = ∑ r ∈ J, ∑ m ∈ J, (a r m+a m r)/2
  simp only [← Finset.sum_div,Finset.sum_add_distrib]
  rw [show (∑ r ∈ J, ∑ m ∈ J, a m r) = ∑ r ∈ J, ∑ m ∈ J, a r m from Finset.sum_comm]
  ring

private def linkedCertificatePhase (b c : TransversePhase) : Fin 3 → ℂ :=
  alignedShift (linkedPhase b c 0) (linkedDirection c) ((Real.pi:ℂ)+(certificateHeight:ℂ)*Complex.I)

private theorem signedDiag
    (α : Cell → ℝ) (hα : Continuous α)
    (hMean : ∀ (r : ℤ) (f : CellL2), AxialL2SupportedOn ({r} : Set ℤ) f →
      (19/20:ℝ)*‖f‖^2 ≤ (inner ℂ f (axialProfileMultiplier α hα f)).re)
    (G : TransverseCell → Fin 2 → Fin 2 → ℝ) (hG : ∀ y i j, G y i j = G y j i)
    (b c : TransversePhase) (hA : BoundedField (stationaryField α G c))
    (hB : BoundedField (stationaryField 0 G c)) (E : ℝ) (u : formGraph 0) (r : ℤ) :
    let P := complexFormPencil (stationaryField α G c) hA E (linkedCertificatePhase b c)
    certificateHeight*Real.pi*(signedRowDiagonal r*‖formGraphValue 0 (axialProjection r u)‖^2) ≤
      (signedEntry P u r r).re := by
  dsimp only
  let v := axialProjection r u
  let f := formGraphValue 0 v
  let R := formPencil (stationaryField 0 G c) hB E (linkedPhase b c 0)
  let M := axialProfileMultiplier α hα
  have hR := (Inertia.formPencil_symmetric _ hB (stationaryField_symmetric 0 G c hG) E
    (linkedPhase b c 0)) v v
  have hM := (ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp
    (axialProfileMultiplier_isSelfAdjoint α hα)) f f
  change inner ℂ (R v) v = inner ℂ v (R v) at hR
  change inner ℂ (M f) f = inner ℂ f (M f) at hM
  have hRi : (inner ℂ v (R v)).im = 0 := by
    have hh := congrArg Complex.im ((inner_conj_symm (R v) v).trans hR)
    simp only [Complex.conj_im] at hh
    linarith only [hh]
  have hMi : (inner ℂ f (M f)).im = 0 := by
    have hh := congrArg Complex.im ((inner_conj_symm (M f) f).trans hM)
    simp only [Complex.conj_im] at hh
    linarith only [hh]
  have hP : inner ℂ v (complexFormPencil (stationaryField α G c) hA E
      (linkedCertificatePhase b c) v) = inner ℂ v (R v)+
        (((halfShiftRowMomentum r:ℂ)+(certificateHeight:ℂ)*Complex.I)^2)*inner ℂ f (M f) := by
    rw [linkedCertificatePhase,stationaryField_linkedPencil_axial_split α hα G hG b c hA hB E]
    dsimp only [v,f,M,R]
    rw [axialShiftedMomentum_axialProjection,axialShiftedMomentum_axialProjection,
      map_smul,inner_smul_left,inner_smul_right]
    simp only [halfShiftRowMomentum,map_add,Complex.conj_ofReal,Complex.conj_conj]
    push_cast
    ring
  rw [signedEntry_re]
  change certificateHeight*Real.pi*(signedRowDiagonal r*‖f‖^2) ≤
    (halfShiftSign r*(inner ℂ v (complexFormPencil _ hA E (linkedCertificatePhase b c) v)).im+
      halfShiftSign r*(inner ℂ v (complexFormPencil _ hA E (linkedCertificatePhase b c) v)).im)/2
  rw [hP]
  simp only [Complex.add_im,hRi,zero_add,Complex.mul_im,hMi,mul_zero,zero_add,pow_two,
    Complex.add_re,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,Complex.I_re,Complex.I_im]
  have he : (halfShiftSign r*((halfShiftRowMomentum r*certificateHeight+
      certificateHeight*halfShiftRowMomentum r)*(inner ℂ f (M f)).re)+
      halfShiftSign r*((halfShiftRowMomentum r*certificateHeight+
        certificateHeight*halfShiftRowMomentum r)*(inner ℂ f (M f)).re))/2 =
      certificateHeight*Real.pi*(2*signedRowOddMomentum r*(inner ℂ f (M f)).re) := by
    have hm := halfShiftRowMomentum_signed r
    linear_combination (2*certificateHeight*(inner ℂ f (M f)).re)*hm
  simp only [sub_zero,add_zero,mul_one]
  rw [he]
  unfold signedRowDiagonal
  have hFloor := hMean r f (axialProjection_supported r u)
  calc
    _ = (2*certificateHeight*Real.pi*signedRowOddMomentum r)*((19/20)*‖f‖^2) := by ring
    _ ≤ (2*certificateHeight*Real.pi*signedRowOddMomentum r)*(inner ℂ f (M f)).re :=
      mul_le_mul_of_nonneg_left hFloor (by positivity [certificateHeight_pos,signedRowOddMomentum_pos r])
    _ = _ := by ring

private theorem signedOffDiag
    (α : Cell → ℝ) (hα : Continuous α)
    (hLag : ∀ y j, j ≠ 0 → ‖axialSliceFourierCoeff α y j‖ ≤ degreeTwoLagCap j)
    (G : TransverseCell → Fin 2 → Fin 2 → ℝ) (hG : ∀ y i j, G y i j = G y j i)
    (b c : TransversePhase) (hA : BoundedField (stationaryField α G c))
    (hB : BoundedField (stationaryField 0 G c)) (E : ℝ) (u : formGraph 0)
    {r m : ℤ} (hrm : r ≠ m) :
    let P := complexFormPencil (stationaryField α G c) hA E (linkedCertificatePhase b c)
    Neg.neg (certificateHeight*Real.pi*(signedRowEdge r m*‖formGraphValue 0 (axialProjection r u)‖*
      ‖formGraphValue 0 (axialProjection m u)‖)) ≤ (signedEntry P u r m).re := by
  dsimp only
  let f := formGraphValue 0 (axialProjection r u)
  let g := formGraphValue 0 (axialProjection m u)
  let Z := signedEntry (complexFormPencil (stationaryField α G c) hA E (linkedCertificatePhase b c)) u r m
  let s := signedRowFactor (halfShiftSign r) (halfShiftSign m)
    (halfShiftRowMomentum r) (halfShiftRowMomentum m) certificateHeight
  have hZ : Z = s*inner ℂ f (axialProfileMultiplier α hα g) :=
    linked_halfShiftRow_signed_offDiagonal α hα G hG b c hA hB E certificateHeight r m hrm u u
  have hNorm : ‖Z‖ ≤ certificateHeight*Real.pi*(signedRowEdge r m*‖f‖*‖g‖) := by
    rw [hZ,norm_mul]
    have hLag := crossRow_multiplier_le α hα hLag hrm f g
      (axialProjection_supported r u) (axialProjection_supported m u)
    calc
      _ ≤ ‖s‖*(degreeTwoLagCap (r-m)*‖f‖*‖g‖) := mul_le_mul_of_nonneg_left hLag (norm_nonneg _)
      _ = (‖s‖*degreeTwoLagCap (r-m))*‖f‖*‖g‖ := by ring
      _ = _ := by dsimp only [s]; rw [signedRowFactor_mul_lagCap]; ring
  exact (neg_le_neg hNorm).trans (abs_le.mp (Complex.abs_re_le_norm Z)).1

private theorem finite_axial_norm_sq (J : Finset ℤ) (u : formGraph 0)
    (hu : AxialL2SupportedOn (J : Set ℤ) (formGraphValue 0 u)) :
    (∑ r ∈ J, ‖formGraphValue 0 (axialProjection r u)‖^2) = ‖formGraphValue 0 u‖^2 := by
  have hzero (r : ℤ) (hr : r ∉ J) : axialL2Projection r (formGraphValue 0 u) = 0 := by
    apply mFourierBasis.repr.injective
    apply lp.ext
    funext n
    simp only [mFourierBasis_repr,axialL2Projection_coeff,map_zero]
    by_cases he : n 0 = r
    · rw [ite_eq_left he,hu n (he.symm ▸ hr)]
      rfl
    · exact ite_eq_right he
  simp only [axialProjection_value]
  rw [← (axialL2Projection_norm_hasSum (formGraphValue 0 u)).tsum_eq,tsum_eq_sum (s := J)]
  intro r hr
  rw [hzero r hr,norm_zero,zero_pow (by decide : 2 ≠ 0)]

/-- The exact weighted inequality for finitely many physical axial
rows, with no cutoff of their transverse Fourier components. -/
theorem signedHalfShiftPencil_finiteWeighted_lower
    (α : Cell → ℝ) (hα : Continuous α)
    (hMean : ∀ (r : ℤ) (f : CellL2), AxialL2SupportedOn ({r} : Set ℤ) f →
      (19/20:ℝ)*‖f‖^2 ≤ (inner ℂ f (axialProfileMultiplier α hα f)).re)
    (hLag : ∀ y j, j ≠ 0 → ‖axialSliceFourierCoeff α y j‖ ≤ degreeTwoLagCap j)
    (G : TransverseCell → Fin 2 → Fin 2 → ℝ) (hG : ∀ y i j, G y i j = G y j i)
    (b c : TransversePhase) (hA : BoundedField (stationaryField α G c))
    (hB : BoundedField (stationaryField 0 G c)) (E : ℝ)
    (J : Finset ℤ) (u : formGraph 0) (hu : AxialL2SupportedOn (J : Set ℤ) (formGraphValue 0 u)) :
    let P := complexFormPencil (stationaryField α G c) hA E
      (alignedShift (linkedPhase b c 0) (linkedDirection c) ((Real.pi:ℂ)+(certificateHeight:ℂ)*Complex.I))
    (certificateHeight*Real.pi)*(∑ r ∈ J, signedRowMargin r*‖formGraphValue 0 (axialProjection r u)‖^2) ≤
      (inner ℂ (halfShiftGraphSign u) (P u)).im := by
  let P := complexFormPencil (stationaryField α G c) hA E (linkedCertificatePhase b c)
  let C := certificateHeight*Real.pi
  have hC : 0 < C := mul_pos certificateHeight_pos Real.pi_pos
  let x (r : ℤ) := ‖formGraphValue 0 (axialProjection r u)‖
  let t (r m : ℤ) := (signedEntry P u r m).re/C
  have hD (r : ℤ) (_ : r ∈ J) : signedRowDiagonal r*(x r)^2 ≤ t r r := by
    apply (le_div_iff₀ hC).mpr
    simpa only [x,C,mul_comm (signedRowDiagonal r * ‖formGraphValue 0 (axialProjection r u)‖ ^ 2)] using
      signedDiag α hα hMean G hG b c hA hB E u r
  have hOff (r : ℤ) (_ : r ∈ J) (m : ℤ) (_ : m ∈ J) (hrm : r ≠ m) :
      -(signedRowEdge r m*x r*x m) ≤ t r m := by
    apply (le_div_iff₀ hC).mpr
    simpa only [x,C,neg_mul,mul_comm (signedRowEdge r m*‖formGraphValue 0 (axialProjection r u)‖*
      ‖formGraphValue 0 (axialProjection m u)‖)] using signedOffDiag α hα hLag G hG b c hA hB E u hrm
  have hRows := finite_signedRows_lower_of_entry_bounds J x t hD hOff
  have hForm : (∑ r ∈ J, ∑ m ∈ J, t r m) = (inner ℂ (halfShiftGraphSign u) (P u)).im/C := by
    simp only [t,← Finset.sum_div,signedEntry_sum P u J hu]
  have hh := (le_div_iff₀ hC).mp (hRows.trans hForm.le)
  calc
    _ = (∑ r ∈ J, signedRowMargin r*(x r)^2)*C := mul_comm _ _
    _ ≤ _ := hh

/-- The degree-two slice-cap certificate gives injectivity at the
explicit half-shifted complex phase for each real energy. -/
theorem signedHalfShiftPencil_injective_of_degreeTwoCaps
    (α : Cell → ℝ) (hα : Continuous α)
    (hMean : ∀ (r : ℤ) (f : CellL2), AxialL2SupportedOn ({r} : Set ℤ) f →
      (19/20:ℝ)*‖f‖^2 ≤ (inner ℂ f (axialProfileMultiplier α hα f)).re)
    (hLag : ∀ y j, j ≠ 0 → ‖axialSliceFourierCoeff α y j‖ ≤ degreeTwoLagCap j)
    (G : TransverseCell → Fin 2 → Fin 2 → ℝ) (hG : ∀ y i j, G y i j = G y j i)
    (b c : TransversePhase) (hA : BoundedField (stationaryField α G c))
    (hB : BoundedField (stationaryField 0 G c)) (E : ℝ) :
    Function.Injective (complexFormPencil (stationaryField α G c) hA E
      (alignedShift (linkedPhase b c 0) (linkedDirection c) ((Real.pi:ℂ)+(certificateHeight:ℂ)*Complex.I))) := by
  let P := complexFormPencil (stationaryField α G c) hA E (linkedCertificatePhase b c)
  let C := certificateHeight*Real.pi
  have hC : 0 < C := mul_pos certificateHeight_pos Real.pi_pos
  apply complexPencil_injective_of_finite_signedGraph P (δ := C/100) (by positivity)
  intro J u hu
  have hMass : (1/100:ℝ)*‖formGraphValue 0 u‖^2 ≤
      ∑ r ∈ J, signedRowMargin r*‖formGraphValue 0 (axialProjection r u)‖^2 := by
    rw [← finite_axial_norm_sq J u hu,Finset.mul_sum]
    exact Finset.sum_le_sum fun r _ => mul_le_mul_of_nonneg_right (signedRowMargin_lower r) (sq_nonneg _)
  calc
    _ = C*((1/100:ℝ)*‖formGraphValue 0 u‖^2) := by ring
    _ ≤ _ := (mul_le_mul_of_nonneg_left hMass hC.le).trans
      (signedHalfShiftPencil_finiteWeighted_lower α hα hMean hLag G hG b c hA hB E J u hu)

/-- The signed complex phase gives a genuinely invertible weak pencil. -/
theorem signedHalfShiftPencil_isUnit_of_degreeTwoCaps
    (α : Cell → ℝ) (hα : Continuous α)
    (hMean : ∀ (r : ℤ) (f : CellL2), AxialL2SupportedOn ({r} : Set ℤ) f →
      (19/20:ℝ)*‖f‖^2 ≤ (inner ℂ f (axialProfileMultiplier α hα f)).re)
    (hLag : ∀ y j, j ≠ 0 → ‖axialSliceFourierCoeff α y j‖ ≤ degreeTwoLagCap j)
    (G : TransverseCell → Fin 2 → Fin 2 → ℝ) (hG : ∀ y i j, G y i j = G y j i)
    (b c : TransversePhase) (hA : BoundedField (stationaryField α G c))
    (hB : BoundedField (stationaryField 0 G c)) {a : ℝ} (ha : 0 < a)
    (hell : RealElliptic (stationaryField α G c) a) (E : ℝ) :
    IsUnit (complexFormPencil (stationaryField α G c) hA E
      (alignedShift (linkedPhase b c 0) (linkedDirection c) ((Real.pi:ℂ)+(certificateHeight:ℂ)*Complex.I))) := by
  let A := stationaryField α G c
  let z := linkedCertificatePhase b c
  have hP : Function.Injective (complexFormPencil A hA E z) :=
    signedHalfShiftPencil_injective_of_degreeTwoCaps α hα hMean hLag G hG b c hA hB E
  apply (isUnit_complexFormPencil_iff_omitted A hA ha hell E z).2
  rintro ⟨u,hu,hKernel⟩
  exact hu (hP (hKernel.trans ((complexFormPencil A hA E z).map_zero).symm))

/-- All-energy omission in the stationary horizontal geometry, given
the exact degree-two coefficient caps and a positive axial profile. -/
theorem noFlatOn_univ_of_degreeTwoCaps
    (α : Cell → ℝ) (hα : Continuous α) (hαpos : ∀ x, 0 < α x)
    (hMean : ∀ (r : ℤ) (f : CellL2), AxialL2SupportedOn ({r} : Set ℤ) f →
      (19/20:ℝ)*‖f‖^2 ≤ (inner ℂ f (axialProfileMultiplier α hα f)).re)
    (hLag : ∀ y j, j ≠ 0 → ‖axialSliceFourierCoeff α y j‖ ≤ degreeTwoLagCap j)
    (G : TransverseCell → Fin 2 → Fin 2 → ℝ)
    (hG : ∀ i j, Continuous fun y => G y i j) (hGsym : ∀ y i j, G y i j = G y j i)
    (hGpos : ∀ y (v : TransversePhase), v ≠ 0 → 0 < ∑ i, ∑ j, G y i j*(v i*v j)) (c : TransversePhase) :
    NoFlatOn (stationaryField α G c) univ := by
  intro E _
  let hA := continuous_boundedField (stationaryField_continuous α G c hα hG)
  let hB := continuous_boundedField (stationaryField_continuous 0 G c continuous_const hG)
  obtain ⟨a,ha,hell⟩ := (positiveField_iff_uniform (stationaryField_continuous α G c hα hG)).1
    (stationaryField_positive α G c hαpos hGpos)
  have hnot := not_flat_of_complex_injective (stationaryField α G c) hA a ha hell E
    (linkedCertificatePhase 0 c)
    (signedHalfShiftPencil_injective_of_degreeTwoCaps α hα hMean hLag G hGsym 0 c hA hB E)
  exact not_forall.mp hnot

end PeriodicAcoustic.Class48
