import PeriodicAcoustic.Class71OpticalPhaseGradient
import PeriodicAcoustic.Class71OpticalTorusSign

/-! In optical coordinates the linked horizontal commutator reduces
to axial first-order coefficients. Ordinary transverse derivatives
and constant phases commute with the axial Fourier sign. -/

noncomputable section

open Filter MeasureTheory UnitAddTorus
open scoped BigOperators ContDiff Matrix

namespace PeriodicAcoustic.Class71

open Class43 Class66

attribute [local instance] circleHaarMeasureSpace

private theorem opticalLinkedMomentum_eq (c β : TransversePhase) (j : Fin 2) (u : formGraph 0) :
    linkedHorizontalMomentum c β j u =
      opticalPhaseGradient j.succ u + (c j : ℂ) • opticalPhaseGradient 0 u +
        ((β j-c j*Real.pi : ℝ) : ℂ) • formGraphValue 0 u := by
  rw [opticalPhaseGradient_transverse,opticalPhaseGradient_axial,opticalAxialMomentum,
    linkedHorizontalMomentum,Complex.ofReal_sub,sub_smul,Complex.ofReal_mul]
  simp only [smul_add,smul_smul]
  abel

private def opticalChartAxialDerivative {b : C(Cell,ℝ)} (D : HarmonicAxialOpticalSignData b)
    (j : Fin 2) : C(Cell,ℝ) :=
  ⟨fun x => displacementMatrix D.forward x 0 j.succ,D.hSmoothForward.matrix_continuous 0 j.succ⟩

def opticalHorizontalAxialCoefficient {b : C(Cell,ℝ)} (D : HarmonicAxialOpticalSignData b)
    (c : TransversePhase) (j : Fin 2) : C(Cell,ℝ) :=
  let J : C(Cell,ℝ) := ⟨fun x => displacementMatrix D.forward x 0 0,
    D.hSmoothForward.matrix_continuous 0 0⟩
  D.transportedProfile (opticalChartAxialDerivative D j + (c j) • J)

def opticalHorizontalDensityCoefficient {b : C(Cell,ℝ)} (D : HarmonicAxialOpticalSignData b)
    (c : TransversePhase) (j : Fin 2) : C(Cell,ℝ) :=
  let a := realProfileDerivative D.g D.hg j.succ + (c j) • realProfileDerivative D.g D.hg 0
  D.transportedProfile ⟨fun x => a x/D.g x,a.continuous.div D.g.continuous (fun x => (D.hgPos x).ne')⟩

def opticalTransformedHorizontalGradient {b : C(Cell,ℝ)} (D : HarmonicAxialOpticalSignData b)
    (c β : TransversePhase) (j : Fin 2) (u : formGraph 0) : CellL2 :=
  (formGraphGrad 0 j.succ u + realProfileMul (opticalHorizontalAxialCoefficient D c j)
      (opticalAxialMomentum u)) +
    (((β j-c j*Real.pi : ℝ) : ℂ) • formGraphValue 0 u +
      (-Complex.I) • realProfileMul (opticalHorizontalDensityCoefficient D c j) (formGraphValue 0 u))

set_option maxHeartbeats 1000000 in
theorem harmonicOptical_linkedMomentum_pullback
    {b : C(Cell,ℝ)} (D : HarmonicAxialOpticalSignData b)
    (c β : TransversePhase) (j : Fin 2) (u : formGraph 0) :
    linkedHorizontalMomentum c β j (D.UG u) = D.U (opticalTransformedHorizontalGradient D c β j u) := by
  let F := displacementMap D.forward
  let v := formGraphValue 0 u
  let p := opticalAxialMomentum u
  let y := formGraphGrad 0 j.succ u
  let W := opticalHalfDensityPullback D.P D.g D.hg u
  let z := formGraphValue 0 W
  let p₀ := opticalAxialMomentum W
  let y₀ := opticalPhaseGradient j.succ W
  let k : ℂ := ((β j-c j*Real.pi : ℝ) : ℂ)
  let t := opticalHorizontalAxialCoefficient D c j
  let q := opticalHorizontalDensityCoefficient D c j
  let a := realProfileMul t p
  let e := realProfileMul q v
  let n := y+a+(k • v+(-Complex.I) • e)
  let yG := realProfileDerivative D.g D.hg j.succ
  let pG := realProfileDerivative D.g D.hg 0
  have ht (x : Cell) : t (F x) =
      displacementMatrix D.forward x 0 j.succ+c j*displacementMatrix D.forward x 0 0 := by
    dsimp only [F,t,opticalHorizontalAxialCoefficient]
    rw [D.transportedProfile_at_forward]
    rfl
  have hq (x : Cell) : q (F x) = (yG x+c j*pG x)/D.g x := by
    dsimp only [F,q,opticalHorizontalDensityCoefficient]
    rw [D.transportedProfile_at_forward]
    rfl
  have hRow (x : Cell) :
      (∑ i, (displacementMatrix D.forward x i j.succ : ℂ)*opticalPhaseGradient i u (F x)) =
        (displacementMatrix D.forward x 0 j.succ : ℂ)*p (F x)+y (F x) := by
    rw [Fin.sum_univ_succ,Finset.sum_eq_single j]
    · have hj : displacementMatrix D.forward x j.succ j.succ = 1 :=
        (D.hRows x j j.succ).trans (ite_eq_left rfl)
      simp only [hj,Complex.ofReal_one,one_mul,opticalPhaseGradient_axial,opticalPhaseGradient_transverse,p,y]
    · intro i _ hi
      have h'i : i.succ ≠ j.succ := fun h => hi (Fin.succ_injective _ h)
      simp only [D.hRows,ite_eq_right h'i,Complex.ofReal_zero,zero_mul]
    · simp
  have hP := opticalHalfDensityPullback_axialMomentum_ae_from_phase D.P
    (fun x => opticalHarmonicTorusValue b x/b x) D.hColumn D.g D.hg u
  have hy := opticalHalfDensityPullback_phaseGradient_ae D.P D.g D.hg j.succ u
  have hz := opticalHalfDensityPullback_value_ae D.P D.g D.hg u
  have hN : ∀ᵐ x ∂(volume : Measure Cell),
      n x = y x+(t x : ℂ)*p x+(k*v x-Complex.I*(q x : ℂ)*v x) := by
    filter_upwards [Lp.coeFn_add (y+a) (k • v+(-Complex.I) • e),Lp.coeFn_add y a,
      Lp.coeFn_add (k • v) ((-Complex.I) • e),Lp.coeFn_smul k v,Lp.coeFn_smul (-Complex.I) e,
      realProfileMul_ae t p,realProfileMul_ae q v] with x h1 h2 h3 h4 h5 h6 h7
    change (y+a+(k • v+(-Complex.I) • e)) x = _
    change a x = _ at h6
    change e x = _ at h7
    rw [h1,Pi.add_apply,h2,Pi.add_apply,h3,Pi.add_apply,h4,h5,Pi.smul_apply,Pi.smul_apply,
      smul_eq_mul,smul_eq_mul,h6,h7]
    ring
  rw [D.hUG,opticalLinkedMomentum_eq,opticalPhaseGradient_axial]
  apply Lp.ext
  change ∀ᵐ x ∂(volume : Measure Cell), (y₀+(c j : ℂ) • p₀+k • z) x = D.U n x
  filter_upwards [hP,hy,hz,D.hF.ae hN,D.hU n,
    Lp.coeFn_add (y₀+(c j : ℂ) • p₀) (k • z),Lp.coeFn_add y₀ ((c j : ℂ) • p₀),
    Lp.coeFn_smul (c j : ℂ) p₀,Lp.coeFn_smul k z] with x h1 h2 h3 h4 h5 h6 h7 h8 h9
  change p₀ x = _ at h1
  change y₀ x = _ at h2
  change z x = _ at h3
  change n (F x) = _ at h4
  change D.U n x = D.P.phase x*(D.g x : ℂ)*n (F x) at h5
  rw [h6,Pi.add_apply,h7,Pi.add_apply,h8,h9,Pi.smul_apply,Pi.smul_apply,smul_eq_mul,smul_eq_mul,
    h1,h2,h3,h5,h4,ht,hq]
  have hRow' := hRow x
  change (∑ i, (displacementMatrix D.forward x i j.succ : ℂ)*opticalPhaseGradient i u (F x)) = _
    at hRow'
  rw [hRow']
  have hJ : displacementMatrix D.forward x 0 0 = opticalHarmonicTorusValue b x/b x :=
    (D.hColumn x 0).trans (ite_eq_left rfl)
  rw [hJ]
  change D.P.phase x * ((D.g x : ℂ) *
      ((displacementMatrix D.forward x 0 j.succ : ℂ)*p (F x)+y (F x)) -
      Complex.I*(yG x : ℂ)*v (F x)) +
    (c j : ℂ)*(D.P.phase x*((D.g x : ℂ)*((opticalHarmonicTorusValue b x/b x : ℝ) : ℂ)*p (F x) -
      Complex.I*(pG x : ℂ)*v (F x))) + k*(D.P.phase x*(D.g x:ℂ)*v (F x)) =
    D.P.phase x*(D.g x:ℂ)*(y (F x) +
      ((displacementMatrix D.forward x 0 j.succ+c j*(opticalHarmonicTorusValue b x/b x) : ℝ) : ℂ)*p (F x) +
      (k*v (F x)-Complex.I*(((yG x+c j*pG x)/D.g x : ℝ) : ℂ)*v (F x)))
  simp only [Complex.ofReal_add,Complex.ofReal_mul,Complex.ofReal_div]
  have hgn : (D.g x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (D.hgPos x).ne'
  field_simp [hgn]
  ring

private theorem opticalFourierSign_commutes_graphGrad (i : Fin 3) (u : formGraph 0) :
    formGraphGrad 0 i (matchedAxialGraphSign (1/2) u) =
      opticalFourierSignL2 (formGraphGrad 0 i u) := by
  apply mFourierBasis.repr.injective
  apply lp.ext
  funext n
  simp only [mFourierBasis_repr,opticalFourierSignL2_coeff]
  have hGrad (w : formGraph 0) : mFourierCoeff (formGraphGrad 0 i w) n =
      (momentum 0 n i : ℂ)*mFourierCoeff (formGraphValue 0 w) n :=
    (mem_formGraph 0 _).mp w.property i n
  rw [hGrad,hGrad,matchedAxialGraphSign_coeff]
  ring

def opticalAxialFirstOrderTerm (a q : C(Cell,ℝ)) (u : formGraph 0) : CellL2 :=
  realProfileMul a (opticalAxialMomentum u) + (-Complex.I) • realProfileMul q (formGraphValue 0 u)

theorem harmonicOptical_horizontalComm_pullback
    {b : C(Cell,ℝ)} (D : HarmonicAxialOpticalSignData b)
    (c β : TransversePhase) (j : Fin 2) (u : formGraph 0) :
    opticalHorizontalCommutator (opticalConjugatedSign D.U) (opticalConjugatedSignGraph D.UG) c β (D.UG u) j =
      D.U (opticalAxialFirstOrderTerm (opticalHorizontalAxialCoefficient D c j)
        (opticalHorizontalDensityCoefficient D c j) (matchedAxialGraphSign (1/2) u) -
        opticalFourierSignL2 (opticalAxialFirstOrderTerm (opticalHorizontalAxialCoefficient D c j)
          (opticalHorizontalDensityCoefficient D c j) u)) := by
  rw [opticalHorizontalCommutator,opticalConjugatedSignGraph_apply_equiv,
    harmonicOptical_linkedMomentum_pullback,harmonicOptical_linkedMomentum_pullback,
    opticalConjugatedSign_apply_equiv,← map_sub]
  apply congrArg D.U
  simp only [opticalTransformedHorizontalGradient,opticalAxialFirstOrderTerm,map_add,map_smul,
    opticalFourierSign_commutes_graphGrad,opticalFourierSign_matches_value]
  abel

end PeriodicAcoustic.Class71

