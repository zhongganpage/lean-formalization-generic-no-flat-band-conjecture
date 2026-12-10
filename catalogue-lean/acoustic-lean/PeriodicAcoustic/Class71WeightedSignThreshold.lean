import PeriodicAcoustic.Class71MatchedGraphPairing
import PeriodicAcoustic.Class71SignedHorizontalForm
import PeriodicAcoustic.Class71WeightedOpticalBudget

/-! The weighted real and signed tests give a strict high-energy
threshold on the actual matched weak graph. -/

noncomputable section

open MeasureTheory Set UnitAddTorus
open scoped BigOperators ComplexConjugate ContDiff InnerProductSpace

namespace PeriodicAcoustic.Class71

open Class37 Class43

attribute [local instance] circleHaarMeasureSpace

private theorem opticalWeightedMass_const (r : ℝ) (f : CellL2) :
    opticalWeightedMass (ContinuousMap.const _ r) f = r * ‖f‖^2 := by
  have hn : (∫ x, ‖f x‖^2) = ‖f‖^2 := by
    rw [norm_sq_eq_re_inner (𝕜 := ℂ), L2.inner_def, ← integral_re (L2.integrable_inner f f)]
    apply integral_congr_ae
    exact Filter.Eventually.of_forall (fun x =>
      (norm_sq_eq_re_inner (𝕜 := ℂ) (f x)))
  rw [opticalWeightedMass]
  simp only [ContinuousMap.const_apply,integral_const_mul,hn]

theorem opticalWeightedMass_eq_zero_iff (b : C(Cell,ℝ))
    (hb : ∀ x, 0 < b x) (f : CellL2) :
    opticalWeightedMass b f = 0 ↔ f = 0 := by
  obtain ⟨x₀,_,hmin⟩ := isCompact_univ.exists_isMinOn (univ_nonempty : (univ : Set Cell).Nonempty)
    b.continuous.continuousOn
  have h := opticalWeightedMass_mono (ContinuousMap.const _ (b x₀)) b
    (fun x => hmin (mem_univ x)) f
  rw [opticalWeightedMass_const] at h
  constructor
  · intro h0
    rw [h0] at h
    by_contra hne
    exact (mul_pos (hb x₀) (sq_pos_of_pos (norm_pos_iff.mpr hne))).not_ge h
  · intro hf
    rw [hf,← Complex.ofReal_inj,← inner_realProfileMul_self,inner_zero_left,Complex.ofReal_zero]

private theorem opticalSignedMass_im_zero
    (ρ₀ : C(Cell,ℝ)) (J : CellL2 →L[ℂ] CellL2)
    (hJ : J.toLinearMap.IsSymmetric)
    (hComm : ∀ f, J (realProfileMul ρ₀ f) = realProfileMul ρ₀ (J f))
    (f : CellL2) :
    (inner ℂ (J f) (realProfileMul ρ₀ f)).im = 0 := by
  have hC : conj (inner ℂ (J f) (realProfileMul ρ₀ f)) =
      inner ℂ (J f) (realProfileMul ρ₀ f) := by
    rw [inner_conj_symm]
    calc
      _ = inner ℂ f (realProfileMul ρ₀ (J f)) :=
        (realProfileMul_isSymmetric ρ₀) f (J f)
      _ = inner ℂ f (J (realProfileMul ρ₀ f)) := by rw [hComm]
      _ = _ := (hJ f (realProfileMul ρ₀ f)).symm
  have hI := congrArg Complex.im hC
  rw [Complex.conj_im] at hI
  linarith

def opticalAxialTransportPairing (b : C(Cell,ℝ)) (v u : formGraph 0) : ℂ :=
  inner ℂ (opticalAxialMomentum v) (realProfileMul b (formGraphValue 0 u)) +
    inner ℂ (formGraphValue 0 v) (realProfileMul b (opticalAxialMomentum u))

/-- The exact signed test isolates the imaginary axial supply. -/
theorem opticalMatchedPairing_signed_im
    (b ρ₀ W : C(Cell,ℝ)) (G : Fin 2 → Fin 2 → C(Cell,ℝ))
    (c β : TransversePhase) (d τ E : ℝ)
    (J : CellL2 →L[ℂ] CellL2) (JG : formGraph 0 →L[ℂ] formGraph 0)
    (hJ : J.toLinearMap.IsSymmetric)
    (hV : ∀ u, formGraphValue 0 (JG u) = J (formGraphValue 0 u))
    (hComm : ∀ f, J (realProfileMul ρ₀ f) = realProfileMul ρ₀ (J f))
    (u : formGraph 0) :
    (weightedOpticalMatchedPairing b ρ₀ W G c β d τ E (JG u) u).im =
      (inner ℂ (opticalAxialMomentum (JG u)) (realProfileMul b (opticalAxialMomentum u))).im +
      d^2 * (weightedOpticalHorizontalForm G c β (JG u) u).im +
      (inner ℂ (formGraphValue 0 (JG u)) (realProfileMul W (formGraphValue 0 u))).im +
      τ * (opticalAxialTransportPairing b (JG u) u).re := by
  unfold weightedOpticalMatchedPairing opticalAxialTransportPairing
  simp only [Complex.add_im,Complex.sub_im,Complex.mul_im,Complex.mul_re,← Complex.ofReal_pow,
    Complex.ofReal_re,Complex.ofReal_im,Complex.I_re,Complex.I_im,mul_zero,zero_mul,
    add_zero,zero_add,one_mul,sub_zero]
  have hZ := opticalSignedMass_im_zero ρ₀ J hJ hComm (formGraphValue 0 u)
  rw [← hV u] at hZ
  rw [hZ,mul_zero,sub_zero]

/-- An optical sign with the stated physical supply, pointwise weighted
commutator bound in (L^2), and bounded real axial and scalar commutator
costs rules out kernels at an explicit high-energy threshold. -/
theorem opticalMatchedGraphPencil_injective_of_sign_bounds
    (b ρ₀ W bbar w r s : C(Cell,ℝ))
    (G : TransverseCell → Fin 2 → Fin 2 → ℝ)
    (hGc : ∀ i j, Continuous (fun y => G y i j)) (hGsym : ∀ y i j, G y i j = G y j i)
    (hG : ∀ i j, ContDiff ℝ ∞ (opticalTransverseProfile G hGc i j ∘ torusProjection))
    (hGs : ∀ i j, AxiallyStationary (opticalTransverseProfile G hGc i j))
    (H : Fin 2 → Fin 2 → C(Cell,ℝ))
    (hFact : ∀ j k, opticalTransverseProfile G hGc j k = ∑ i, H i j * H i k)
    (hw : ContDiff ℝ ∞ (w ∘ torusProjection)) (hws : AxiallyStationary w)
    (hMass : w * ρ₀ = bbar) (hSq : s * s = w) (hRs : r * s = 1)
    (hb : ∀ x, 0 ≤ b x) (hbar : ∀ x, 0 < bbar x) (hwpos : ∀ x, 0 ≤ w x)
    (Cdiv CW K Ca Cp : ℝ) (hCdiv : 0 ≤ Cdiv) (hCW : 0 ≤ CW) (hK : 0 ≤ K)
    (hCa : 0 ≤ Ca) (hCp : 0 ≤ Cp)
    (hDiv : ∀ x, horizontalWeightDivergence (opticalTransverseProfile G hGc) hG w hw x ≤ Cdiv*bbar x)
    (hW : ∀ x, (-CW)*bbar x ≤ w x*W x)
    (c β : TransversePhase) (d γ E : ℝ) (hd : 0 ≤ d) (hγ : 0 < γ)
    (hB : BoundedField (stationaryField b (scaleTransverseTensor G (d^2)) c))
    (J : CellL2 →L[ℂ] CellL2) (JG : formGraph 0 →L[ℂ] formGraph 0)
    (hJ : J.toLinearMap.IsSymmetric)
    (hV : ∀ u, formGraphValue 0 (JG u) = J (formGraphValue 0 u))
    (hρ : ∀ f, J (realProfileMul ρ₀ f) = realProfileMul ρ₀ (J f))
    (hJG : ∀ i j f, J (realProfileMul (opticalTransverseProfile G hGc i j) f) =
      realProfileMul (opticalTransverseProfile G hGc i j) (J f))
    (hAx : ∀ u, 2*Real.pi*opticalWeightedMass bbar (formGraphValue 0 u) ≤
      (opticalAxialTransportPairing b (JG u) u).re)
    (hAxCost : ∀ u, |(inner ℂ (opticalAxialMomentum (JG u))
      (realProfileMul b (opticalAxialMomentum u))).im| ≤ Ca * opticalWeightedMass bbar (formGraphValue 0 u))
    (hPotCost : ∀ u, |(inner ℂ (formGraphValue 0 (JG u))
      (realProfileMul W (formGraphValue 0 u))).im| ≤ Cp * opticalWeightedMass bbar (formGraphValue 0 u))
    (hCom : ∀ u, ‖opticalHorizontalFactor (fun i j => r * H i j)
      (opticalHorizontalCommutator J JG c β u)‖ ≤
      K * Real.sqrt (opticalWeightedMass bbar (formGraphValue 0 u)))
    (hGap : d*K < 2*Real.pi*Real.sqrt γ)
    (hE : ((d*K*Real.sqrt (d^2*Cdiv/2+CW)+(Ca+Cp)+1)/(2*Real.pi*Real.sqrt γ-d*K))^2 ≤ E) :
    Function.Injective (opticalMatchedGraphPencil b ρ₀ W G c β d (Real.sqrt (γ*E)) E hB) := by
  let R := opticalTransverseProfile G hGc
  let P := opticalMatchedGraphPencil b ρ₀ W G c β d (Real.sqrt (γ*E)) E hB
  have hGs' (i j : Fin 2) : R i j = R j i := by
    ext x
    exact hGsym (transversePoint x) i j
  have hE0 : 0 ≤ E := (sq_nonneg _).trans hE
  let C₀ := d^2*Cdiv/2+CW
  have hC₀ : 0 ≤ C₀ := by dsimp only [C₀]; positivity
  suffices hKer : ∀ u, P u = 0 → u = 0 by
    intro u v h
    exact sub_eq_zero.mp (hKer _ ((map_sub P u v).trans (sub_eq_zero.mpr h)))
  intro u hu
  let m := opticalWeightedMass bbar (formGraphValue 0 u)
  have hm : 0 ≤ m := opticalWeightedMass_nonneg bbar (fun x => (hbar x).le) _
  have hTest (v : formGraph 0) :
      weightedOpticalMatchedPairing b ρ₀ W R c β d (Real.sqrt (γ*E)) E v u = 0 := by
    rw [← opticalMatchedGraphPencil_pairing b ρ₀ W G hGc hGsym c β d _ E hB]
    change inner ℂ v (P u) = 0
    rw [hu,inner_zero_right]
  let Z := opticalHorizontalFactor (fun i j => s * H i j) (fun j => linkedHorizontalMomentum c β j u)
  let X := opticalHorizontalFactor (fun i j => r * H i j) (opticalHorizontalCommutator J JG c β u)
  have hSqBound := weightedOpticalKernel_horizontal_sq_le b ρ₀ W bbar R hG hGs hGs' w hw hws
    hMass hb hwpos Cdiv CW hDiv hW c β d (Real.sqrt (γ*E)) E u (hTest (realProfileGraphMul w hw u))
  rw [opticalWeightedHorizontalForm_re_eq_norm_sq R H hFact w s hSq] at hSqBound
  have hReal : d * ‖Z‖ ≤ Real.sqrt (E+C₀) * Real.sqrt m := by
    have h := sqrt_horizontal_bound_of_sq_bound d E C₀ (‖Z‖^2) m hd
      (add_nonneg hE0 hC₀) (sq_nonneg _) hm
      (by simpa only [Z,C₀,← add_assoc] using hSqBound)
    simpa only [Real.sqrt_sq (norm_nonneg Z)] using h
  have hHoriz := abs_weightedOpticalHorizontalForm_signed_im_le R H hGs' hFact r s hRs J JG hJ hJG c β u
  have hCost :
      d^2 * |(weightedOpticalHorizontalForm R c β (JG u) u).im| ≤
      (d*K)*Real.sqrt (E+C₀)*m := by
    calc
      _ ≤ d^2 * (‖X‖ * ‖Z‖) := mul_le_mul_of_nonneg_left hHoriz (sq_nonneg _)
      _ = d * ((d*‖Z‖)*‖X‖) := by ring
      _ ≤ d * ((Real.sqrt (E+C₀)*Real.sqrt m)*(K*Real.sqrt m)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul hReal (hCom u) (norm_nonneg _)
          (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))) hd
      _ = _ := by
        rw [show d*((Real.sqrt (E+C₀)*Real.sqrt m)*(K*Real.sqrt m)) =
          (d*K)*Real.sqrt (E+C₀)*(Real.sqrt m)^2 by ring,Real.sq_sqrt hm]
  have hSigned := opticalMatchedPairing_signed_im b ρ₀ W R c β d (Real.sqrt (γ*E)) E J JG hJ hV hρ u
  rw [hTest (JG u),Complex.zero_im] at hSigned
  have hSupply := mul_le_mul_of_nonneg_left (hAx u) (Real.sqrt_nonneg (γ*E))
  rw [Real.sqrt_mul hγ.le] at hSupply
  have h1 := (neg_le_abs _).trans (hAxCost u)
  have h2 := (neg_le_abs _).trans (hPotCost u)
  have h3 := mul_le_mul_of_nonneg_left (neg_le_abs (weightedOpticalHorizontalForm R c β (JG u) u).im)
    (sq_nonneg d)
  have hKernel : (2*Real.pi*Real.sqrt γ)*Real.sqrt E*m ≤
      (d*K*Real.sqrt (E+C₀)+(Ca+Cp))*m := by
    rw [Real.sqrt_mul hγ.le] at hSigned
    change Real.sqrt γ * Real.sqrt E * (2*Real.pi*m) ≤ _ at hSupply
    change -_ ≤ Ca*m at h1
    change -_ ≤ Cp*m at h2
    let A := (inner ℂ (opticalAxialMomentum (JG u)) (realProfileMul b (opticalAxialMomentum u))).im
    let Hc := (weightedOpticalHorizontalForm R c β (JG u) u).im
    let Wc := (inner ℂ (formGraphValue 0 (JG u)) (realProfileMul W (formGraphValue 0 u))).im
    change 0 = A+d^2*Hc+Wc+
      (Real.sqrt γ*Real.sqrt E)*(opticalAxialTransportPairing b (JG u) u).re at hSigned
    calc
      _ = Real.sqrt γ * Real.sqrt E * (2*Real.pi*m) := by ring
      _ ≤ (Real.sqrt γ*Real.sqrt E)*(opticalAxialTransportPairing b (JG u) u).re := hSupply
      _ = -A+d^2*(-Hc)+(-Wc) := by linarith only [hSigned]
      _ ≤ Ca*m+(d*K)*Real.sqrt (E+C₀)*m+Cp*m :=
        add_le_add (add_le_add h1 (h3.trans hCost)) h2
      _ = _ := by ring
  have hZero := opticalWeightedMass_eq_zero (d*K) (2*Real.pi*Real.sqrt γ) C₀ (Ca+Cp) E m
    (mul_nonneg hd hK) hGap hC₀ (add_nonneg hCa hCp) hE hm hKernel
  exact formGraph_zero_of_value_zero 0 u ((opticalWeightedMass_eq_zero_iff bbar hbar _).mp hZero)

end PeriodicAcoustic.Class71
