import PeriodicAcoustic.Class38OuterReference

/-! Existence of the two signed outer references and the actual physical
adjoint relation at conjugate complex phase. -/

noncomputable section

open MeasureTheory UnitAddTorus
open scoped ComplexConjugate InnerProductSpace

namespace PeriodicAcoustic.Class38

open Class31 Class35 Class43 Class37

attribute [local instance] circleHaarMeasureSpace

theorem conj_alignedShift_imaginary (k w : Phase) (τ : ℝ) :
    (fun i => conj (alignedShift k w ((τ : ℂ)*Complex.I) i)) =
      alignedShift k w (((-τ : ℝ) : ℂ)*Complex.I) := by
  funext i
  simp only [alignedShift,map_add,map_mul,Complex.conj_ofReal,Complex.conj_I,Complex.ofReal_neg]
  ring

theorem exists_conjugateOuterReference (A : Field) (hA : BoundedField A)
    (hc : ∀ i j, Continuous fun x => A x i j) (hs : ∀ x i j, A x i j = A x j i)
    {a : ℝ} (ha : 0 < a) (hell : RealElliptic A a) (E : ℝ) (z : Fin 3 → ℂ)
    {γ : ℝ} (hγ : 0 < γ) :
    let T := complexFormPencil A hA E z
    let U := complexFormPencil A hA E (fun i => conj (z i))
    (∀ v : axialHalfGraph 1, γ*‖axialHalfValue 1 v‖^2 ≤ (inner ℂ v.1 (T v.1)).im) →
    (∀ v : axialHalfGraph (-1), γ*‖axialHalfValue (-1) v‖^2 ≤ -(inner ℂ v.1 (T v.1)).im) →
    ∃ (Splus : CellL2 →L[ℂ] axialHalfGraph 1) (Sminus : CellL2 →L[ℂ] axialHalfGraph (-1))
      (Rplus : CellL2 →L[ℂ] axialHalfGraph 1) (Rminus : CellL2 →L[ℂ] axialHalfGraph (-1)),
      IsAxialHalfWeakInverse 1 T Splus ∧ IsAxialHalfWeakInverse (-1) T Sminus ∧
      IsAxialHalfWeakInverse 1 U Rplus ∧ IsAxialHalfWeakInverse (-1) U Rminus ∧
      ‖(axialHalfValue 1).comp Splus‖ ≤ γ⁻¹ ∧ ‖(axialHalfValue (-1)).comp Sminus‖ ≤ γ⁻¹ ∧
      ‖(axialHalfValue 1).comp Rplus‖ ≤ γ⁻¹ ∧ ‖(axialHalfValue (-1)).comp Rminus‖ ≤ γ⁻¹ ∧
      ‖outerReferenceValue Splus Sminus‖ ≤ γ⁻¹ ∧
      (outerReferenceValue Splus Sminus).adjoint = outerReferenceValue Rplus Rminus := by
  dsimp only
  intro hp hm
  let T := complexFormPencil A hA E z
  let U := complexFormPencil A hA E (fun i => conj (z i))
  have ha' (v u : formGraph 0) : inner ℂ v (T u) = star (inner ℂ u (U v)) :=
    complexFormPencil_conjugate_pairing A hA hs E z v u
  have hIm (u : formGraph 0) : (inner ℂ u (T u)).im = -(inner ℂ u (U u)).im := by
    have h := congrArg Complex.im (ha' u u)
    change (inner ℂ u (T u)).im = (conj (inner ℂ u (U u))).im at h
    simpa only [Complex.conj_im] using h
  obtain ⟨Sp,hSp,hSnp,_⟩ := exists_axialHalfWeakInverse_complexFormPencil_signedOrientation
    A hA hc hs ha hell E z 1 1 (by norm_num) hγ (fun v => by simpa only [one_mul] using hp v)
  obtain ⟨Sm,hSm,hSnm,_⟩ := exists_axialHalfWeakInverse_complexFormPencil_signedOrientation
    A hA hc hs ha hell E z (-1) (-1) (by norm_num) hγ
      (fun v => by simpa only [neg_mul,one_mul] using hm v)
  obtain ⟨Rp,hRp,hRnp,_⟩ := exists_axialHalfWeakInverse_complexFormPencil_signedOrientation
    A hA hc hs ha hell E (fun i => conj (z i)) 1 (-1) (by norm_num) hγ
      (fun v => by
        change γ*‖axialHalfValue 1 v‖^2 ≤ (-1:ℝ)*(inner ℂ v.1 (U v.1)).im
        rw [neg_mul,one_mul,← hIm v.1]
        exact hp v)
  obtain ⟨Rm,hRm,hRnm,_⟩ := exists_axialHalfWeakInverse_complexFormPencil_signedOrientation
    A hA hc hs ha hell E (fun i => conj (z i)) (-1) 1 (by norm_num) hγ
      (fun v => by
        have h := hm v
        change γ*‖axialHalfValue (-1) v‖^2 ≤ -(inner ℂ v.1 (T v.1)).im at h
        rw [hIm v.1,neg_neg] at h
        simpa only [one_mul] using h)
  refine ⟨Sp,Sm,Rp,Rm,hSp,hSm,hRp,hRm,hSnp,hSnm,hRnp,hRnm,?_,?_⟩
  · exact outerReferenceValue_norm_le T Sp Sm hSp hSm hγ (s := 1) (by norm_num)
      (by simpa only [one_mul] using hp) (by simpa only [neg_mul,one_mul] using hm)
  · exact outerReferenceValue_adjoint T U ha' Sp Rp Sm Rm hSp hSm hRp hRm

end PeriodicAcoustic.Class38
