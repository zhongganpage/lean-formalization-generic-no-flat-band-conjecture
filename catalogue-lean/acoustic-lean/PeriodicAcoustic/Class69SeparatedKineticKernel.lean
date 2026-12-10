import PeriodicAcoustic.Class69CoordinateMultiplierSupport
import PeriodicAcoustic.Class69WeakSeparatedCommutation

/-! Exact preservation of a separated transverse sum kernel from
commutation on physical Fourier test vectors. -/

noncomputable section

open MeasureTheory UnitAddTorus
open scoped BigOperators InnerProductSpace ComplexConjugate

namespace PeriodicAcoustic.Class69

open Class35 Class37 Class43 Class49

attribute [local instance] circleHaarMeasureSpace

def separatedTransversePartialPencil (j : Fin 2) (V : C(TransverseCell,ℝ)) :
    transverseKineticDomain →ₗ[ℂ] TransverseL2 :=
  transversePartialKinetic j + (transversePotential V V.continuous).toLinearMap.comp transverseKineticDomain.subtype

theorem separatedTransversePartialPencil_apply (j : Fin 2) (V : C(TransverseCell,ℝ))
    (f : transverseKineticDomain) :
    separatedTransversePartialPencil j V f = transversePartialKinetic j f+transversePotential V V.continuous f.val :=
  rfl

theorem separatedTransversePartialPencil_symmetric (j : Fin 2) (V : C(TransverseCell,ℝ))
    (f g : transverseKineticDomain) :
    inner ℂ (separatedTransversePartialPencil j V f) g.val =
      inner ℂ f.val (separatedTransversePartialPencil j V g) := by
  rw [separatedTransversePartialPencil_apply,separatedTransversePartialPencil_apply,inner_add_left,
    inner_add_right,transversePartialKinetic_symmetric]
  exact congrArg (_ + ·) ((transversePotential_isSymmetric V V.continuous) f.val g.val)

theorem transversePotential_commute (V W : C(TransverseCell,ℝ)) (f : TransverseL2) :
    transversePotential V V.continuous (transversePotential W W.continuous f) =
      transversePotential W W.continuous (transversePotential V V.continuous f) := by
  apply Lp.ext
  filter_upwards [transversePotential_ae V V.continuous (transversePotential W W.continuous f),
    transversePotential_ae W W.continuous (transversePotential V V.continuous f),
    transversePotential_ae V V.continuous f,transversePotential_ae W W.continuous f]
    with x hv hw hf hg
  rw [hv,hw,hf,hg]
  ring

theorem separatedTransversePartialPencil_mode_composition
    (V₀ V₁ : C(UnitAddCircle,ℝ)) (n : TransverseFrequency)
    (h₀ : transversePotential (transverseCoordinatePotential 0 V₀)
      (transverseCoordinatePotential 0 V₀).continuous (mFourierBasis n) ∈ transverseKineticDomain)
    (h₁ : transversePotential (transverseCoordinatePotential 1 V₁)
      (transverseCoordinatePotential 1 V₁).continuous (mFourierBasis n) ∈ transverseKineticDomain) :
    let P := separatedTransversePartialPencil 0 (transverseCoordinatePotential 0 V₀)
    let Q := separatedTransversePartialPencil 1 (transverseCoordinatePotential 1 V₁)
    ∃ hP : P (transverseKineticMode n) ∈ transverseKineticDomain,
      ∃ hQ : Q (transverseKineticMode n) ∈ transverseKineticDomain,
        P ⟨_,hQ⟩ = Q ⟨_,hP⟩ := by
  let v := transverseKineticMode n
  let A := transverseCoordinatePotential 0 V₀
  let B := transverseCoordinatePotential 1 V₁
  let a := (transversePartialKineticSymbol 0 n:ℂ)
  let b := (transversePartialKineticSymbol 1 n:ℂ)
  let u₀ : transverseKineticDomain := ⟨transversePotential A A.continuous (mFourierBasis n),h₀⟩
  let u₁ : transverseKineticDomain := ⟨transversePotential B B.continuous (mFourierBasis n),h₁⟩
  let P := separatedTransversePartialPencil 0 A
  let Q := separatedTransversePartialPencil 1 B
  have hP : P v = (a • v+u₀ : transverseKineticDomain).val := by
    rw [separatedTransversePartialPencil_apply,transversePartialKinetic_mode]
    rfl
  have hQ : Q v = (b • v+u₁ : transverseKineticDomain).val := by
    rw [separatedTransversePartialPencil_apply,transversePartialKinetic_mode]
    rfl
  have hp := hP.symm ▸ (a • v+u₀ : transverseKineticDomain).property
  have hq := hQ.symm ▸ (b • v+u₁ : transverseKineticDomain).property
  refine ⟨hp,hq,?_⟩
  have hp' : (⟨P v,hp⟩ : transverseKineticDomain) = a • v+u₀ := Subtype.ext hP
  have hq' : (⟨Q v,hq⟩ : transverseKineticDomain) = b • v+u₁ := Subtype.ext hQ
  change P ⟨Q v,hq⟩ = Q ⟨P v,hp⟩
  rw [hp',hq',map_add,map_add,map_smul,map_smul,hP,hQ,separatedTransversePartialPencil_apply,
    separatedTransversePartialPencil_apply]
  have hK₀ : transversePartialKinetic 0 u₁ = a • u₁.val :=
    transversePartialKinetic_coordinatePotential_mode 0 1 (by decide) V₁ n h₁
  have hK₁ : transversePartialKinetic 1 u₀ = b • u₀.val :=
    transversePartialKinetic_coordinatePotential_mode 1 0 (by decide) V₀ n h₀
  rw [hK₀,hK₁]
  have hc := transversePotential_commute A B (mFourierBasis n)
  change transversePotential A A.continuous u₁.val = transversePotential B B.continuous u₀.val at hc
  rw [hc]
  simp only [Submodule.coe_add,Submodule.coe_smul,smul_add,smul_smul,mul_comm a b]
  abel

/-- The first separated term of a cancellation solution is again a
cancellation solution on the complete transverse kinetic domain. -/
theorem separatedTransversePartialPencil_preserves_sum_kernel
    (V₀ V₁ : C(UnitAddCircle,ℝ))
    (h₀ : ∀ n, transversePotential (transverseCoordinatePotential 0 V₀)
      (transverseCoordinatePotential 0 V₀).continuous (mFourierBasis n) ∈ transverseKineticDomain)
    (h₁ : ∀ n, transversePotential (transverseCoordinatePotential 1 V₁)
      (transverseCoordinatePotential 1 V₁).continuous (mFourierBasis n) ∈ transverseKineticDomain)
    (f : transverseKineticDomain) :
    let P := separatedTransversePartialPencil 0 (transverseCoordinatePotential 0 V₀)
    let Q := separatedTransversePartialPencil 1 (transverseCoordinatePotential 1 V₁)
    P f+Q f = 0 →
      ∃ hdom : P f ∈ transverseKineticDomain, P ⟨_,hdom⟩+Q ⟨_,hdom⟩ = 0 := by
  let A := transverseCoordinatePotential 0 V₀
  let B := transverseCoordinatePotential 1 V₁
  let P := separatedTransversePartialPencil 0 A
  let Q := separatedTransversePartialPencil 1 B
  change P f+Q f = 0 → ∃ hdom : P f ∈ transverseKineticDomain, P ⟨_,hdom⟩+Q ⟨_,hdom⟩ = 0
  intro hf
  let u := P f
  let g := -(transversePotential A A.continuous u+transversePotential B B.continuous u)
  have hRes (n : TransverseFrequency) :
      (freeTransverseKinetic 0 n:ℂ)*mFourierCoeff u n = mFourierCoeff g n := by
    obtain ⟨hp,hq,hc⟩ := separatedTransversePartialPencil_mode_composition V₀ V₁ n (h₀ n) (h₁ n)
    have hh := symmetric_sum_kernel_image_test transverseKineticDomain P Q
      (separatedTransversePartialPencil_symmetric 0 A)
      (separatedTransversePartialPencil_symmetric 1 B)
      f (transverseKineticMode n) hf hp hq hc
    change inner ℂ (P (transverseKineticMode n)+Q (transverseKineticMode n)) u = 0 at hh
    rw [separatedTransversePartialPencil_apply,separatedTransversePartialPencil_apply,
      transversePartialKinetic_mode,transversePartialKinetic_mode] at hh
    have hA := (transversePotential_isSymmetric A A.continuous) (mFourierBasis n) u
    have hB := (transversePotential_isSymmetric B B.continuous) (mFourierBasis n) u
    change inner ℂ (transversePotential A A.continuous (mFourierBasis n)) u =
      inner ℂ (mFourierBasis n) (transversePotential A A.continuous u) at hA
    change inner ℂ (transversePotential B B.continuous (mFourierBasis n)) u =
      inner ℂ (mFourierBasis n) (transversePotential B B.continuous u) at hB
    simp only [transverseKineticMode,inner_add_left,inner_smul_left,Complex.conj_ofReal,hA,hB,
      ← HilbertBasis.repr_apply_apply,mFourierBasis_repr] at hh
    rw [show g = (-1:ℂ) • (transversePotential A A.continuous u+transversePotential B B.continuous u) by
      exact (neg_one_smul ℂ _).symm,transverseFourierCoeff_smul,transverseFourierCoeff_add]
    simp only [freeTransverseKinetic,Complex.ofReal_add]
    simp only [transversePartialKineticSymbol] at hh
    linear_combination hh
  have hd : u ∈ transverseKineticDomain := freeTransverseKineticDomain_of_coeff_eq 0 u g hRes
  let w : transverseKineticDomain := ⟨u,hd⟩
  refine ⟨hd,?_⟩
  change P w+Q w = 0
  apply transverseL2_eq_of_fourierCoeff_eq
  intro n
  rw [separatedTransversePartialPencil_apply,separatedTransversePartialPencil_apply]
  have hZero : mFourierCoeff (0 : TransverseL2) n = 0 := by
    simp only [← mFourierBasis_repr,map_zero,lp.coeFn_zero,Pi.zero_apply]
  simp only [transverseFourierCoeff_add,transversePartialKinetic_coeff,transversePartialKineticSymbol,hZero]
  have hh := hRes n
  rw [show g = (-1:ℂ) • (transversePotential A A.continuous u+transversePotential B B.continuous u) by
    exact (neg_one_smul ℂ _).symm,transverseFourierCoeff_smul,transverseFourierCoeff_add] at hh
  simp only [freeTransverseKinetic,Complex.ofReal_add] at hh
  change (_:ℂ)*mFourierCoeff u n+mFourierCoeff (transversePotential A A.continuous u) n+
    ((_:ℂ)*mFourierCoeff u n+mFourierCoeff (transversePotential B B.continuous u) n) = 0
  linear_combination hh

end PeriodicAcoustic.Class69

