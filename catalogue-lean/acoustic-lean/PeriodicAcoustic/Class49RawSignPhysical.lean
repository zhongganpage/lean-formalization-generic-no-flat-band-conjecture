import PeriodicAcoustic.Class49RawSignPhysicalRows
import PeriodicAcoustic.Class49TransverseSignLocalization

/-! The negative slice density is an exact physical weak-graph trial
after multiplying by a common transverse trigonometric polynomial. -/

noncomputable section

open Filter MeasureTheory Set UnitAddTorus
open scoped BigOperators ComplexConjugate InnerProductSpace

namespace PeriodicAcoustic.Class49

open Class31 Class37 Class38 Class39 Class43

attribute [local instance] circleHaarMeasureSpace
local instance rawSignPhysicalCircleProbability : IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (IsProbabilityMeasure AddCircle.haarAddCircle)

private def rawSignTransverseIdentity : TransverseCell → Fin 2 → Fin 2 → ℝ :=
  fun _ => (1 : Matrix (Fin 2) (Fin 2) ℝ)

private theorem rawSignTransverseIdentity_symm :
    ∀ y i j, rawSignTransverseIdentity y i j = rawSignTransverseIdentity y j i := by
  intro y i j
  simp [rawSignTransverseIdentity,Matrix.one_apply,eq_comm]

theorem rawSign_tensor_stationary :
    tensor.field = stationaryField alpha rawSignTransverseIdentity 0 := by
  funext x i j
  rw [field_eq]
  refine Fin.cases ?_ (fun l => ?_) i
  · refine Fin.cases ?_ (fun m => ?_) j
    · simp [stationaryField,horizontalLift]
    · simp [stationaryField,horizontalLift,Ne.symm (Fin.succ_ne_zero m)]
  · refine Fin.cases ?_ (fun m => ?_) j
    · simp [stationaryField,horizontalLift,Fin.succ_ne_zero]
    · simp only [stationaryField,horizontalLift,Fin.cases_succ,Fin.succ_inj,Fin.succ_ne_zero,
        ite_false,false_and,zero_add]
      fin_cases l <;> fin_cases m <;> norm_num [rawSignTransverseIdentity,Matrix.one_apply,
        Fin.sum_univ_two,show (0 : Fin 2) ≠ 1 by decide,show (1 : Fin 2) ≠ 0 by decide]

/-- The linked complex phase with zero slope and real transverse part b. -/
def rawSignComplexPhase (s τ : ℝ) (b : TransversePhase) : Fin 3 → ℂ :=
  alignedShift (linkedPhase b 0 0) (linkedDirection 0) ((s:ℂ)+(τ:ℂ)*Complex.I)

private theorem complexFormPencil_eq_of_field_eq {A B : Field} (h : A = B)
    (hA : BoundedField A) (hB : BoundedField B) (E : ℝ) (z : Fin 3 → ℂ) :
    complexFormPencil A hA E z = complexFormPencil B hB E z := by
  subst B
  rfl

private theorem signedRowFactor_mul_re (σ σ' p q τ : ℝ) (D : ℂ) :
    (Class48.signedRowFactor σ σ' p q τ * D).re =
      (σ*(((p:ℂ)+(τ:ℂ)*Complex.I)*((q:ℂ)+(τ:ℂ)*Complex.I)*D).im+
        σ'*(((p:ℂ)+(τ:ℂ)*Complex.I)*((q:ℂ)+(τ:ℂ)*Complex.I)*conj D).im)/2 := by
  rw [Class48.signedRowFactor_eq]
  simp [Complex.mul_re,Complex.mul_im,-Complex.ofReal_pow]
  ring

private theorem rawSignPairDensity_continuous (s τ : ℝ) (r m : ℤ) (a b : ℂ) :
    Continuous (rawSignPairDensity s τ r m a b) :=
  Complex.continuous_re.comp
    (((axialSliceFourierCoeff_continuous alpha rawSign_alpha_continuous (r-m)).mul
      (continuous_const : Continuous fun _ : TransverseCell => conj a*b)).const_mul
        (Class48.signedRowFactor (rawSignRowSign s r) (rawSignRowSign s m)
          (rawSignMomentum s r) (rawSignMomentum s m) τ))

private theorem rawSignTransversePolynomial_continuous (Q : Finset TransverseIndex)
    (c : TransverseIndex → ℂ) : Continuous (rawSignTransversePolynomial Q c) :=
  continuous_finsetSum _ fun q _ => (mFourier q).continuous.const_mul (c q)

private theorem rawSignPairDensity_integral (Q : Finset TransverseIndex)
    (c : TransverseIndex → ℂ) (s τ : ℝ) (r m : ℤ) (a b : ℂ) :
    (Class48.signedRowFactor (rawSignRowSign s r) (rawSignRowSign s m)
      (rawSignMomentum s r) (rawSignMomentum s m) τ *
      inner ℂ (formGraphValue 0 (a • rawSignTrialRow Q c r))
        (axialProfileMultiplier alpha rawSign_alpha_continuous
          (formGraphValue 0 (b • rawSignTrialRow Q c m)))).re =
      ∫ y : TransverseCell, rawSignPairDensity s τ r m a b y * ‖rawSignTransversePolynomial Q c y‖^2 := by
  let Z := Class48.signedRowFactor (rawSignRowSign s r) (rawSignRowSign s m)
    (rawSignMomentum s r) (rawSignMomentum s m) τ * (conj a*b)
  let W (y : TransverseCell) := Z*(axialSliceFourierCoeff alpha y (r-m)*
    (‖rawSignTransversePolynomial Q c y‖^2 : ℝ))
  have hc : Continuous W := by
    apply Continuous.const_mul
    exact (axialSliceFourierCoeff_continuous alpha rawSign_alpha_continuous (r-m)).mul
      (Complex.continuous_ofReal.comp ((rawSignTransversePolynomial_continuous Q c).norm.pow 2))
  have hi : Integrable W := hc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  rw [map_smul,map_smul,map_smul,inner_smul_left,inner_smul_right,rawSignTrialRow_multiplierPair]
  have he : (Class48.signedRowFactor (rawSignRowSign s r) (rawSignRowSign s m)
      (rawSignMomentum s r) (rawSignMomentum s m) τ *
      (conj a * (b * ∫ y : TransverseCell, axialSliceFourierCoeff alpha y (r-m)*
        (‖rawSignTransversePolynomial Q c y‖^2 : ℝ)))) = ∫ y : TransverseCell, W y := by
    rw [show (∫ y : TransverseCell, W y) = Z * ∫ y : TransverseCell, axialSliceFourierCoeff alpha y (r-m)*
      (‖rawSignTransversePolynomial Q c y‖^2 : ℝ) from integral_const_mul _ _]
    dsimp only [Z]
    ring
  rw [he]
  have hReal := (integral_re hi).symm
  change (∫ y : TransverseCell, W y).re = _ at hReal
  rw [hReal]
  apply integral_congr_ae
  exact Eventually.of_forall fun y => by
    dsimp only [W,Z,rawSignPairDensity]
    rw [show Class48.signedRowFactor (rawSignRowSign s r) (rawSignRowSign s m)
      (rawSignMomentum s r) (rawSignMomentum s m) τ * (conj a*b) *
      (axialSliceFourierCoeff alpha y (r-m)*(‖rawSignTransversePolynomial Q c y‖^2 : ℝ)) =
      (Class48.signedRowFactor (rawSignRowSign s r) (rawSignRowSign s m)
        (rawSignMomentum s r) (rawSignMomentum s m) τ *
        (axialSliceFourierCoeff alpha y (r-m)*(conj a*b))) *
          (‖rawSignTransversePolynomial Q c y‖^2 : ℝ) by ring]
    change (Class48.signedRowFactor (rawSignRowSign s r) (rawSignRowSign s m)
      (rawSignMomentum s r) (rawSignMomentum s m) τ *
      (axialSliceFourierCoeff alpha y (r-m)*(conj a*b)) *
        (‖rawSignTransversePolynomial Q c y‖^2 : ℝ)).re = _
    simp only [Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,mul_zero,sub_zero]

set_option maxHeartbeats 2700000 in
/-- The actual normalized signed pairing of a finite physical graph trial
equals the integral of its axial density against the transverse envelope. -/
theorem rawSignGraph_trial_pairing {ι : Type*} [Fintype ι]
    (Q : Finset TransverseIndex) (c : TransverseIndex → ℂ) (r : ι → ℤ) (a : ι → ℂ)
    (hr : Function.Injective r) (s τ E : ℝ) (b : TransversePhase) :
    let u := rawSignTrialGraph Q c r a
    (inner ℂ (rawSignGraph s u) (complexFormPencil tensor.field tensor.boundedField E
      (rawSignComplexPhase s τ b) u)).im =
      ∫ y : TransverseCell, (∑ i, ∑ j, rawSignPairDensity s τ (r i) (r j) (a i) (a j) y) *
        ‖rawSignTransversePolynomial Q c y‖^2 := by
  classical
  dsimp only
  let G := rawSignTransverseIdentity
  let hA : BoundedField (stationaryField alpha G 0) := rawSign_tensor_stationary ▸ tensor.boundedField
  let hB := continuous_boundedField
    (stationaryField_continuous 0 G 0 continuous_const (fun _ _ => continuous_const))
  rw [complexFormPencil_eq_of_field_eq rawSign_tensor_stationary _ hA]
  let P := complexFormPencil (stationaryField alpha G 0) hA E (rawSignComplexPhase s τ b)
  let R := formPencil (stationaryField 0 G 0) hB E (linkedPhase b 0 0)
  let M := axialProfileMultiplier alpha rawSign_alpha_continuous
  let U (i : ι) := a i • rawSignTrialRow Q c (r i)
  let f (i : ι) := formGraphValue 0 (U i)
  let K (i j : ι) := inner ℂ (f i) (M (f j))
  let z (i : ι) := (rawSignMomentum s (r i) : ℂ)+(τ:ℂ)*Complex.I
  let σ (i : ι) := rawSignRowSign s (r i)
  let T (i j : ι) := inner ℂ (U i) (P (U j))
  have hProjection (i : ι) : axialProjection (r i) (U i) = U i := by
    simp only [U,map_smul,rawSignTrialRow_projection]
  have hSup (i : ι) : AxialL2SupportedOn ({r i} : Set ℤ) (f i) := by
    change AxialL2SupportedOn ({r i} : Set ℤ) (formGraphValue 0 (U i))
    rw [← hProjection i]
    exact axialProjection_supported _ _
  have hP (i j : ι) : T i j = inner ℂ (U i) (R (U j))+z i*z j*K i j := by
    simp only [T,P,rawSignComplexPhase,stationaryField_linkedPencil_axial_split alpha
      rawSign_alpha_continuous G rawSignTransverseIdentity_symm b 0 hA hB E]
    have hAx (w : ℂ) (k : ι) :
        axialShiftedMomentum w (U k) = (((2*Real.pi*(r k : ℝ) : ℝ) : ℂ)+w) • f k := by
      conv_lhs => rw [← hProjection k,axialShiftedMomentum_axialProjection,hProjection k]
    simp only [hAx,map_smul]
    rw [inner_smul_left]
    simp_rw [inner_smul_right]
    simp only [R,K,M,z,rawSignMomentum,Complex.conj_ofReal,map_add,Complex.conj_conj]
    push_cast
    ring
  have hR (i j : ι) : (inner ℂ (U i) (R (U j))).im = 0 := by
    by_cases h : i = j
    · subst j
      have hS := (Inertia.formPencil_symmetric _ hB (stationaryField_symmetric 0 G 0 rawSignTransverseIdentity_symm)
        E (linkedPhase b 0 0)) (U i) (U i)
      have hh := congrArg Complex.im ((inner_conj_symm (R (U i)) (U i)).trans hS)
      simp only [Complex.conj_im] at hh
      change -(inner ℂ (U i) (R (U i))).im = (inner ℂ (U i) (R (U i))).im at hh
      linarith only [hh]
    · have hDisj : Disjoint ({r i} : Set ℤ) {r j} :=
        Set.disjoint_singleton.mpr (fun hE => h (hr hE))
      rw [show inner ℂ (U i) (R (U j)) = 0 from
        transverseReference_pairing_eq_zero_of_disjoint_axialSupport G 0 hB E (linkedPhase b 0 0)
          hDisj (hSup i) (hSup j),Complex.zero_im]
  have hK (i j : ι) : K j i = conj (K i j) := by
    have hM := ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp
      (axialProfileMultiplier_isSelfAdjoint alpha rawSign_alpha_continuous)
    unfold K
    rw [inner_conj_symm]
    exact (hM (f j) (f i)).symm
  have hEntry (i j : ι) :
      (σ i*(T i j).im+σ j*(T j i).im)/2 =
        ∫ y : TransverseCell, rawSignPairDensity s τ (r i) (r j) (a i) (a j) y *
          ‖rawSignTransversePolynomial Q c y‖^2 := by
    rw [hP i j,hP j i,Complex.add_im,Complex.add_im,hR i j,hR j i,zero_add,zero_add,hK i j]
    rw [mul_comm (z j) (z i)]
    rw [← signedRowFactor_mul_re]
    exact rawSignPairDensity_integral Q c s τ (r i) (r j) (a i) (a j)
  have hIntegrable (i j : ι) : Integrable (fun y : TransverseCell =>
      rawSignPairDensity s τ (r i) (r j) (a i) (a j) y * ‖rawSignTransversePolynomial Q c y‖^2) :=
    ((rawSignPairDensity_continuous s τ (r i) (r j) (a i) (a j)).mul
      ((rawSignTransversePolynomial_continuous Q c).norm.pow 2)).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
  have hSum : (inner ℂ (rawSignGraph s (rawSignTrialGraph Q c r a)) (P (rawSignTrialGraph Q c r a))).im =
      ∑ i, ∑ j, σ i*(T i j).im := by
    rw [rawSignGraph_trial]
    change (inner ℂ (∑ i, (σ i : ℂ) • U i) (P (∑ j, U j))).im = _
    have hRow (i j : ι) : (inner ℂ ((σ i : ℂ) • U i) (P (U j))).im = σ i*(T i j).im := by
      have he := inner_smul_left (U i) (P (U j)) (σ i : ℂ)
      rw [he,Complex.conj_ofReal]
      simp only [T,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,zero_mul,add_zero]
    simp only [map_sum,inner_sum,sum_inner,Complex.im_sum,hRow]
    exact Finset.sum_comm
  rw [hSum]
  have hSwap : (∑ i, ∑ j, σ j*(T j i).im) = ∑ i, ∑ j, σ i*(T i j).im := Finset.sum_comm
  calc
    _ = ∑ i, ∑ j, (σ i*(T i j).im+σ j*(T j i).im)/2 := by
      simp only [← Finset.sum_div,Finset.sum_add_distrib]
      rw [hSwap]
      ring
    _ = _ := by
      simp_rw [hEntry,Finset.sum_mul]
      rw [integral_finsetSum _ (fun i _ => integrable_finsetSum _ fun j _ => hIntegrable i j)]
      apply Finset.sum_congr rfl
      intro i _
      rw [integral_finsetSum _ (fun j _ => hIntegrable i j)]

/-- For the literal Class 49 tensor at every real axial and transverse
phase and every nonzero imaginary height, the raw signed imaginary
physical pairing has a strictly negative direction at every energy. -/
theorem exists_rawSignGraph_pairing_neg (s τ E : ℝ) (hτ : τ ≠ 0) (b : TransversePhase) :
    ∃ u : formGraph 0, (inner ℂ (rawSignGraph s u)
      (complexFormPencil tensor.field tensor.boundedField E (rawSignComplexPhase s τ b) u)).im < 0 := by
  obtain ⟨r,x,y,hneg⟩ := exists_parityTrialDensity_zero_neg s τ hτ
  have hc : Continuous (parityTrialDensity s τ r x y) := by
    unfold parityTrialDensity
    exact continuous_finsetSum _ fun e _ => continuous_finsetSum _ fun n _ =>
      continuous_finsetSum _ fun f _ => continuous_finsetSum _ fun m _ =>
        rawSignPairDensity_continuous s τ _ _ _ _
  obtain ⟨Q,c,hn⟩ := exists_transverseFourier_sum_integral_neg _ hc hneg
  let row (p : Fin 2 × Fin 5) := parityTrialRow r p.1 p.2
  let a (p : Fin 2 × Fin 5) := parityTrialAmplitude x y p.1 p.2
  refine ⟨rawSignTrialGraph Q c row a,?_⟩
  rw [rawSignGraph_trial_pairing Q c row a (parityTrialRow_injective r)]
  simpa only [Fintype.sum_prod_type,row,a,parityTrialDensity,rawSignTransversePolynomial] using hn

end PeriodicAcoustic.Class49
