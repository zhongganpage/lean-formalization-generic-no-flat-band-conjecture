import PeriodicAcoustic.Class71WeightedHorizontalForm

/-! The stationary test against w u cancels the imaginary axial term
and gives the pointwise weighted optical energy bound on the actual
closed physical graph. -/

noncomputable section

open MeasureTheory Filter UnitAddTorus
open scoped BigOperators InnerProductSpace ComplexConjugate ContDiff

namespace PeriodicAcoustic.Class71

open Class43

attribute [local instance] circleHaarMeasureSpace

def opticalWeightedMass (f : C(Cell,ℝ)) (u : CellL2) : ℝ := ∫ x, f x*‖u x‖^2

theorem inner_realProfileMul_self (f : C(Cell,ℝ)) (u : CellL2) :
    inner ℂ u (realProfileMul f u) = (opticalWeightedMass f u:ℂ) := by
  rw [L2.inner_def,opticalWeightedMass,← integral_complex_ofReal]
  apply integral_congr_ae
  filter_upwards [realProfileMul_ae f u] with x hx
  rw [hx]
  change inner ℂ (u x) ((f x:ℂ) • u x) = _
  rw [inner_smul_right,inner_self_eq_norm_sq_to_K]
  push_cast
  rfl

theorem opticalWeightedMass_nonneg (f : C(Cell,ℝ)) (h : ∀ x, 0 ≤ f x) (u : CellL2) :
    0 ≤ opticalWeightedMass f u :=
  integral_nonneg fun x => mul_nonneg (h x) (sq_nonneg _)

private theorem opticalWeightedMass_integrable (f : C(Cell,ℝ)) (u : CellL2) :
    Integrable (fun x => f x*‖u x‖^2) (volume : Measure Cell) := by
  apply (L2.integrable_inner (𝕜 := ℂ) u (realProfileMul f u)).re.congr
  filter_upwards [realProfileMul_ae f u] with x hx
  change (inner ℂ (u x) (realProfileMul f u x)).re = _
  rw [hx]
  change (inner ℂ (u x) ((f x:ℂ) • u x)).re = _
  rw [inner_smul_right,inner_self_eq_norm_sq_to_K]
  simp [pow_two, Complex.mul_re]

theorem opticalWeightedMass_mono (f g : C(Cell,ℝ)) (h : ∀ x, f x ≤ g x) (u : CellL2) :
    opticalWeightedMass f u ≤ opticalWeightedMass g u :=
  integral_mono (opticalWeightedMass_integrable f u) (opticalWeightedMass_integrable g u)
    (fun x => mul_le_mul_of_nonneg_right (h x) (sq_nonneg _))

theorem opticalWeightedMass_smul (r : ℝ) (f : C(Cell,ℝ)) (u : CellL2) :
    opticalWeightedMass (r • f) u = r*opticalWeightedMass f u := by
  simp only [opticalWeightedMass,ContinuousMap.smul_apply,smul_eq_mul,mul_assoc,integral_const_mul]

/-- The axial half-period momentum in the periodic physical gauge. -/
def opticalAxialMomentum (u : formGraph 0) : CellL2 :=
  formGraphGrad 0 0 u+(Real.pi:ℂ) • formGraphValue 0 u

theorem linkedHorizontalMomentum_eq_axialHalfPeriod
    (c β : TransversePhase) (j : Fin 2) (u : formGraph 0) :
    linkedHorizontalMomentum c β j u = formGraphGrad 0 j.succ u+(β j:ℂ) • formGraphValue 0 u+
      (c j:ℂ) • (opticalAxialMomentum u-(Real.pi:ℂ) • formGraphValue 0 u) := by
  rw [opticalAxialMomentum,add_sub_cancel_right]
  simp only [linkedHorizontalMomentum]
  abel

theorem opticalAxialMomentum_stationary_mul (w : C(Cell,ℝ)) (hw : ContDiff ℝ ∞ (w ∘ torusProjection))
    (hws : AxiallyStationary w) (u : formGraph 0) :
    opticalAxialMomentum (realProfileGraphMul w hw u) = realProfileMul w (opticalAxialMomentum u) := by
  simp only [opticalAxialMomentum,realProfileGraphMul_grad,realProfileGraphMul_value,
    realProfileDerivative_axial_zero w hw hws,realProfileMul_zero,zero_apply,smul_zero,add_zero,map_add,map_smul]

private theorem inner_realProfileMul_move (w f : C(Cell,ℝ)) (v u : CellL2) :
    inner ℂ (realProfileMul w v) (realProfileMul f u) =
      inner ℂ v (realProfileMul (w*f) u) := by
  calc
    _ = inner ℂ v (realProfileMul w (realProfileMul f u)) :=
      (realProfileMul_isSymmetric w) v (realProfileMul f u)
    _ = _ := by rw [realProfileMul_product]

def weightedOpticalMatchedPairing (b ρ₀ W : C(Cell,ℝ)) (G : Fin 2 → Fin 2 → C(Cell,ℝ))
    (c β : TransversePhase) (d τ E : ℝ) (v u : formGraph 0) : ℂ :=
  inner ℂ (opticalAxialMomentum v) (realProfileMul b (opticalAxialMomentum u))+
    (d:ℂ)^2*weightedOpticalHorizontalForm G c β v u-
    (E:ℂ)*inner ℂ (formGraphValue 0 v) (realProfileMul ρ₀ (formGraphValue 0 u))+
    inner ℂ (formGraphValue 0 v) (realProfileMul W (formGraphValue 0 u))+
    (Complex.I*(τ:ℂ))*(inner ℂ (opticalAxialMomentum v) (realProfileMul b (formGraphValue 0 u))+
      inner ℂ (formGraphValue 0 v) (realProfileMul b (opticalAxialMomentum u)))

/-- The axial cross contributions are conjugates after stationary
weighting, so the imaginary transport has zero real pairing. -/
theorem weightedOpticalAxialTransport_test_real_zero
    (w b : C(Cell,ℝ)) (hw : ContDiff ℝ ∞ (w ∘ torusProjection)) (hws : AxiallyStationary w)
    (τ : ℝ) (u : formGraph 0) :
    ((Complex.I*(τ:ℂ))*
      (inner ℂ (opticalAxialMomentum (realProfileGraphMul w hw u)) (realProfileMul b (formGraphValue 0 u))+
        inner ℂ (formGraphValue 0 (realProfileGraphMul w hw u)) (realProfileMul b (opticalAxialMomentum u)))).re = 0 := by
  rw [opticalAxialMomentum_stationary_mul w hw hws u,realProfileGraphMul_value]
  let P := opticalAxialMomentum u
  let V := formGraphValue 0 u
  have hConj : conj (inner ℂ (realProfileMul w P) (realProfileMul b V)) =
      inner ℂ (realProfileMul w V) (realProfileMul b P) := by
    rw [inner_conj_symm,inner_realProfileMul_move,inner_realProfileMul_move,mul_comm b w]
  rw [← hConj]
  simp only [Complex.mul_re,Complex.mul_im,Complex.I_re,Complex.I_im,Complex.ofReal_re,
    Complex.ofReal_im,zero_mul,mul_zero,sub_zero,one_mul,zero_add,Complex.add_im,Complex.conj_im]
  ring

theorem weightedOpticalMatchedPairing_test_re
    (b ρ₀ W : C(Cell,ℝ)) (G : Fin 2 → Fin 2 → C(Cell,ℝ))
    (hG : ∀ i j, ContDiff ℝ ∞ (G i j ∘ torusProjection)) (hGs : ∀ i j, AxiallyStationary (G i j))
    (hGsym : ∀ i j, G i j = G j i) (w : C(Cell,ℝ)) (hw : ContDiff ℝ ∞ (w ∘ torusProjection)) (hws : AxiallyStationary w)
    (c β : TransversePhase) (d τ E : ℝ) (u : formGraph 0) :
    (weightedOpticalMatchedPairing b ρ₀ W G c β d τ E (realProfileGraphMul w hw u) u).re =
      opticalWeightedMass (w*b) (opticalAxialMomentum u)+
      d^2*((weightedOpticalHorizontalForm (fun i j => G i j*w) c β u u).re-
        opticalWeightedMass (horizontalWeightDivergence G hG w hw) (formGraphValue 0 u)/2)-
      E*opticalWeightedMass (w*ρ₀) (formGraphValue 0 u)+opticalWeightedMass (w*W) (formGraphValue 0 u) := by
  rw [weightedOpticalMatchedPairing,Complex.add_re,weightedOpticalAxialTransport_test_real_zero w b hw hws τ u,
    add_zero,opticalAxialMomentum_stationary_mul w hw hws u,realProfileGraphMul_value]
  simp only [inner_realProfileMul_move,inner_realProfileMul_self,Complex.add_re,Complex.sub_re,Complex.mul_re,
    Complex.ofReal_re,Complex.ofReal_im,← Complex.ofReal_pow,zero_mul,sub_zero]
  have hSwap : (weightedOpticalHorizontalForm G c β (realProfileGraphMul w hw u) u).re =
      (weightedOpticalHorizontalForm G c β u (realProfileGraphMul w hw u)).re := by
    rw [← Complex.conj_re (weightedOpticalHorizontalForm G c β (realProfileGraphMul w hw u) u),
      weightedOpticalHorizontalForm_conj_swap G hGsym]
  rw [hSwap,weightedOpticalHorizontalForm_real_ibp G hG hGs w hw hws c β u,inner_realProfileMul_self,Complex.ofReal_re]

/-- The exact weighted real test gives the squared Class 71 principal
bound with an explicit finite lower-order cost. -/
theorem weightedOpticalKernel_horizontal_sq_le
    (b ρ₀ W bbar : C(Cell,ℝ)) (G : Fin 2 → Fin 2 → C(Cell,ℝ))
    (hG : ∀ i j, ContDiff ℝ ∞ (G i j ∘ torusProjection)) (hGs : ∀ i j, AxiallyStationary (G i j))
    (hGsym : ∀ i j, G i j = G j i) (w : C(Cell,ℝ)) (hw : ContDiff ℝ ∞ (w ∘ torusProjection)) (hws : AxiallyStationary w)
    (hMass : w*ρ₀ = bbar) (hb : ∀ x, 0 ≤ b x) (hWgt : ∀ x, 0 ≤ w x)
    (Cdiv CW : ℝ) (hDiv : ∀ x, horizontalWeightDivergence G hG w hw x ≤ Cdiv*bbar x)
    (hW : ∀ x, (-CW)*bbar x ≤ w x*W x)
    (c β : TransversePhase) (d τ E : ℝ) (u : formGraph 0)
    (hZero : weightedOpticalMatchedPairing b ρ₀ W G c β d τ E (realProfileGraphMul w hw u) u = 0) :
    d^2*(weightedOpticalHorizontalForm (fun i j => G i j*w) c β u u).re ≤
      (E+d^2*Cdiv/2+CW)*opticalWeightedMass bbar (formGraphValue 0 u) := by
  have hE := weightedOpticalMatchedPairing_test_re b ρ₀ W G hG hGs hGsym w hw hws c β d τ E u
  rw [hZero,Complex.zero_re,hMass] at hE
  have hbW : 0 ≤ opticalWeightedMass (w*b) (opticalAxialMomentum u) :=
    opticalWeightedMass_nonneg _ (fun x => mul_nonneg (hWgt x) (hb x)) _
  have hD := opticalWeightedMass_mono _ (Cdiv • bbar) hDiv (formGraphValue 0 u)
  rw [opticalWeightedMass_smul] at hD
  have hW' := opticalWeightedMass_mono ((-CW) • bbar) (w*W) hW (formGraphValue 0 u)
  rw [opticalWeightedMass_smul] at hW'
  have hD' := mul_le_mul_of_nonneg_left hD (sq_nonneg d)
  nlinarith only [hE,hbW,hD',hW']

/-- Taking the positive square roots recovers the sharp leading factor
one in the weighted horizontal kernel estimate. -/
theorem sqrt_horizontal_bound_of_sq_bound (d E C H M : ℝ)
    (hd : 0 ≤ d) (hEC : 0 ≤ E+C) (hH : 0 ≤ H) (hM : 0 ≤ M)
    (h : d^2*H ≤ (E+C)*M) :
    d*Real.sqrt H ≤ Real.sqrt (E+C)*Real.sqrt M := by
  rw [← Real.sqrt_mul hEC]
  apply (Real.le_sqrt (mul_nonneg hd (Real.sqrt_nonneg H)) (mul_nonneg hEC hM)).mpr
  rwa [mul_pow,Real.sq_sqrt hH]

end PeriodicAcoustic.Class71

