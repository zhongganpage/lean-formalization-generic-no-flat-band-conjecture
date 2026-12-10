import PeriodicAcoustic.Class69ComplexDisplacementGauge
import PeriodicAcoustic.Class43EllipseCounting

/-! Stationary real multipliers obey the exact weighted integration by
parts identity on the physical linked transverse form graph. -/

noncomputable section

open MeasureTheory Filter UnitAddTorus
open scoped BigOperators Matrix InnerProductSpace ComplexConjugate ContDiff

namespace PeriodicAcoustic.Class71

open Class43 Class69

attribute [local instance] circleHaarMeasureSpace

def realComplexProfile (f : C(Cell,ℝ)) : C(Cell,ℂ) :=
  ⟨fun x => (f x:ℂ),Complex.continuous_ofReal.comp f.continuous⟩

theorem realComplexProfile_smooth (f : C(Cell,ℝ))
    (hf : ContDiff ℝ ∞ (f ∘ torusProjection)) : SmoothPeriodicScalar (realComplexProfile f) :=
  Complex.ofRealCLM.contDiff.comp hf

/-- The actual derivative on the torus, bundled with continuity. -/
def realProfileDerivative (f : C(Cell,ℝ)) (hf : ContDiff ℝ ∞ (f ∘ torusProjection))
    (j : Fin 3) : C(Cell,ℝ) :=
  ⟨realCoordinateDeriv j f, by
    have h := (realComplexProfile_smooth f hf).coordinateDerivative j
    change SmoothPeriodicScalar (coordinateDeriv j (fun x => (f x:ℂ))) at h
    rw [coordinateDeriv_ofReal _ (realComplexProfile_smooth f hf)] at h
    exact Complex.continuous_re.comp h.continuous⟩

theorem realProfileDerivative_smooth (f : C(Cell,ℝ)) (hf : ContDiff ℝ ∞ (f ∘ torusProjection))
    (j : Fin 3) : ContDiff ℝ ∞ (realProfileDerivative f hf j ∘ torusProjection) := by
  have h := (realComplexProfile_smooth f hf).coordinateDerivative j
  change SmoothPeriodicScalar (coordinateDeriv j (fun x => (f x:ℂ))) at h
  rw [coordinateDeriv_ofReal _ (realComplexProfile_smooth f hf)] at h
  exact Complex.reCLM.contDiff.comp h

theorem realProfileDerivative_axial_zero (f : C(Cell,ℝ)) (hf : ContDiff ℝ ∞ (f ∘ torusProjection))
    (h : ∀ x t, f (x+coordinateShift 0 t) = f x) :
    realProfileDerivative f hf 0 = 0 := by
  ext x
  change deriv (fun t => f (x+coordinateShift 0 t)) 0 = 0
  rw [show (fun t => f (x+coordinateShift 0 t)) = (fun _ : ℝ => f x) from funext (h x),deriv_const]

def realProfileMul (f : C(Cell,ℝ)) : CellL2 →L[ℂ] CellL2 :=
  continuousScalarL2Mul (realComplexProfile f)

theorem realProfileMul_ae (f : C(Cell,ℝ)) (u : CellL2) :
    ∀ᵐ x ∂(volume : Measure Cell), realProfileMul f u x = (f x:ℂ)*u x :=
  continuousScalarL2Mul_ae (realComplexProfile f) u

theorem realProfileMul_isSymmetric (f : C(Cell,ℝ)) : (realProfileMul f).toLinearMap.IsSymmetric := by
  intro v u
  change inner ℂ (realProfileMul f v) u = inner ℂ v (realProfileMul f u)
  rw [L2.inner_def,L2.inner_def]
  apply integral_congr_ae
  filter_upwards [realProfileMul_ae f v,realProfileMul_ae f u] with x hv hu
  rw [hv,hu]
  simp only [RCLike.inner_apply',map_mul,Complex.conj_ofReal]
  ring

theorem realProfileMul_zero : realProfileMul (0 : C(Cell,ℝ)) = 0 := by
  unfold realProfileMul
  rw [show realComplexProfile 0 = 0 from ContinuousMap.ext (fun _ => Complex.ofReal_zero),map_zero]

def realProfileGraphMul (f : C(Cell,ℝ)) (hf : ContDiff ℝ ∞ (f ∘ torusProjection))
    (u : formGraph 0) : formGraph 0 :=
  smoothScalarGraphMul (realComplexProfile f) (realComplexProfile_smooth f hf) u

theorem realProfileGraphMul_value (f : C(Cell,ℝ)) (hf : ContDiff ℝ ∞ (f ∘ torusProjection))
    (u : formGraph 0) :
    formGraphValue 0 (realProfileGraphMul f hf u) = realProfileMul f (formGraphValue 0 u) :=
  smoothScalarGraphMul_value _ _ u

theorem realProfileGraphMul_grad (f : C(Cell,ℝ)) (hf : ContDiff ℝ ∞ (f ∘ torusProjection))
    (u : formGraph 0) (j : Fin 3) :
    formGraphGrad 0 j (realProfileGraphMul f hf u) =
      realProfileMul f (formGraphGrad 0 j u)+
        (-Complex.I) • realProfileMul (realProfileDerivative f hf j) (formGraphValue 0 u) := by
  have hh := smoothScalarGraphMul_grad (realComplexProfile f) (realComplexProfile_smooth f hf) u j
  let d : C(Cell,ℂ) :=
    ⟨scalarMomentum j (realComplexProfile f),(smooth_scalarMomentum (realComplexProfile_smooth f hf) j).continuous⟩
  have hd : d = (-Complex.I) • realComplexProfile (realProfileDerivative f hf j) := by
    ext x
    change (-Complex.I)*coordinateDeriv j (fun y => (f y:ℂ)) x =
      (-Complex.I)*(realCoordinateDeriv j f x:ℂ)
    rw [coordinateDeriv_ofReal _ (realComplexProfile_smooth f hf)]
  change formGraphGrad 0 j (realProfileGraphMul f hf u) =
    realProfileMul f (formGraphGrad 0 j u)+continuousScalarL2Mul d (formGraphValue 0 u) at hh
  rw [hh,hd,map_smul,smul_apply]
  rfl

theorem formGraphGrad_value_symmetric (k : Phase) (j : Fin 3) (v u : formGraph k) :
    inner ℂ (formGraphGrad k j v) (formGraphValue k u) =
      inner ℂ (formGraphValue k v) (formGraphGrad k j u) := by
  let b := mFourierBasis (d := Fin 3)
  rw [← b.repr.inner_map_map (formGraphGrad k j v) (formGraphValue k u),
    ← b.repr.inner_map_map (formGraphValue k v) (formGraphGrad k j u),lp.inner_eq_tsum,lp.inner_eq_tsum]
  apply tsum_congr
  intro n
  have hv : mFourierCoeff (formGraphGrad k j v) n =
      (momentum k n j:ℂ)*mFourierCoeff (formGraphValue k v) n := (mem_formGraph k _).mp v.property j n
  have hu : mFourierCoeff (formGraphGrad k j u) n =
      (momentum k n j:ℂ)*mFourierCoeff (formGraphValue k u) n := (mem_formGraph k _).mp u.property j n
  simp only [b,mFourierBasis_repr,hv,hu,RCLike.inner_apply',map_mul,Complex.conj_ofReal]
  ring

/-- In periodic gauge this is the literal linked derivative
(D_{y_j}+eta_j+c_j(D_t-pi)). -/
def linkedHorizontalMomentum (c β : TransversePhase) (j : Fin 2) (u : formGraph 0) : CellL2 :=
  formGraphGrad 0 j.succ u+(c j:ℂ) • formGraphGrad 0 0 u+
    (β j:ℂ) • formGraphValue 0 u

theorem linkedHorizontalMomentum_symmetric (c β : TransversePhase) (j : Fin 2) (v u : formGraph 0) :
    inner ℂ (linkedHorizontalMomentum c β j v) (formGraphValue 0 u) =
      inner ℂ (formGraphValue 0 v) (linkedHorizontalMomentum c β j u) := by
  simp only [linkedHorizontalMomentum,inner_add_left,inner_add_right,inner_smul_left,inner_smul_right,
    Complex.conj_ofReal,formGraphGrad_value_symmetric]

theorem linkedHorizontalMomentum_stationary_leibniz (c β : TransversePhase) (j : Fin 2)
    (f : C(Cell,ℝ)) (hf : ContDiff ℝ ∞ (f ∘ torusProjection))
    (hax : ∀ x t, f (x+coordinateShift 0 t) = f x) (u : formGraph 0) :
    linkedHorizontalMomentum c β j (realProfileGraphMul f hf u) =
      realProfileMul f (linkedHorizontalMomentum c β j u)+
        (-Complex.I) • realProfileMul (realProfileDerivative f hf j.succ) (formGraphValue 0 u) := by
  have hz := realProfileDerivative_axial_zero f hf hax
  simp only [linkedHorizontalMomentum,realProfileGraphMul_grad,realProfileGraphMul_value,hz,
    realProfileMul_zero,zero_apply,smul_zero,add_zero,map_add,map_smul]
  abel

/-- The real contribution of a stationary multiplier's commutator
against a linked momentum is the exact zeroth-order derivative term. -/
theorem linkedHorizontalMomentum_real_weighted_ibp (c β : TransversePhase) (j : Fin 2)
    (f : C(Cell,ℝ)) (hf : ContDiff ℝ ∞ (f ∘ torusProjection))
    (hax : ∀ x t, f (x+coordinateShift 0 t) = f x) (u : formGraph 0) :
    (inner ℂ (linkedHorizontalMomentum c β j u) ((-Complex.I) • realProfileMul f (formGraphValue 0 u))).re =
      -(inner ℂ (formGraphValue 0 u)
        (realProfileMul (realProfileDerivative f hf j.succ) (formGraphValue 0 u))).re/2 := by
  let V := formGraphValue 0 u
  let Z := linkedHorizontalMomentum c β j u
  let B := realProfileMul f
  let H := realProfileMul (realProfileDerivative f hf j.succ)
  have hIB := linkedHorizontalMomentum_symmetric c β j u (realProfileGraphMul f hf u)
  rw [realProfileGraphMul_value,linkedHorizontalMomentum_stationary_leibniz c β j f hf hax u,
    inner_add_right,inner_smul_right] at hIB
  change inner ℂ Z (B V) = inner ℂ V (B Z)+(-Complex.I)*inner ℂ V (H V) at hIB
  have hSym : inner ℂ V (B Z) = conj (inner ℂ Z (B V)) := by
    rw [inner_conj_symm]
    exact ((realProfileMul_isSymmetric f) V Z).symm
  rw [hSym] at hIB
  have hIm := congrArg Complex.im hIB
  simp only [Complex.add_im,Complex.conj_im,Complex.mul_im,Complex.neg_re,Complex.neg_im,
    Complex.I_re,Complex.I_im,neg_zero,zero_mul,neg_one_mul,zero_add] at hIm
  change (inner ℂ Z ((-Complex.I) • B V)).re = -(inner ℂ V (H V)).re/2
  rw [inner_smul_right]
  simp only [Complex.mul_re,Complex.neg_re,Complex.neg_im,Complex.I_re,Complex.I_im,neg_zero,
    zero_mul,neg_one_mul,zero_sub,neg_neg]
  linarith only [hIm]

end PeriodicAcoustic.Class71

