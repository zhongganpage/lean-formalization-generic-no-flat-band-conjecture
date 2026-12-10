import PeriodicAcoustic.Class20BoundedFourierArray
import PeriodicAcoustic.Class20FiniteShiftAlgebra

/-! The stretched homological step loses the weakest scale in the
generator bound, while its first commutator has no such loss. -/

noncomputable section

open scoped BigOperators

namespace PeriodicAcoustic.Class24

open Class20

variable {Γ : Type*} [AddCommGroup Γ]

def finiteBoundedFourierArray
    (support : Finset Γ) (A : Γ → Γ → ℂ) (M : Γ → ℝ)
    (hM : ∀ g ∈ support, 0 ≤ M g) (hA : ∀ n g, g ∈ support → ‖A n g‖ ≤ M g) :
    FourierCoefficients Γ →L[ℂ] FourierCoefficients Γ :=
  ∑ g ∈ support.attach, boundedFourierShift g (fun n => A n g) (M g)
    (hM g g.property) (fun n => hA n g g.property)

theorem finiteBoundedFourierArray_apply
    (support : Finset Γ) (A : Γ → Γ → ℂ) (M : Γ → ℝ)
    (hM : ∀ g ∈ support, 0 ≤ M g) (hA : ∀ n g, g ∈ support → ‖A n g‖ ≤ M g)
    (u : FourierCoefficients Γ) (n : Γ) :
    finiteBoundedFourierArray support A M hM hA u n = finiteShiftApply support A u n := by
  simp only [finiteBoundedFourierArray,sum_apply,lp.coeFn_sum,Finset.sum_apply,
    boundedFourierShift_apply,finiteShiftApply]
  exact Finset.sum_attach support (fun g : Γ => A n g*u (n-g))

theorem norm_finiteBoundedFourierArray_le
    (support : Finset Γ) (A : Γ → Γ → ℂ) (M : Γ → ℝ)
    (hM : ∀ g ∈ support, 0 ≤ M g) (hA : ∀ n g, g ∈ support → ‖A n g‖ ≤ M g) :
    ‖finiteBoundedFourierArray support A M hM hA‖ ≤ ∑ g ∈ support, M g := by
  unfold finiteBoundedFourierArray
  refine (norm_sum_le _ _).trans ?_
  rw [← Finset.sum_attach support M]
  apply Finset.sum_le_sum
  intro g _
  exact norm_boundedFourierShift_le (g : Γ) (fun n => A n g) (M g)
    (hM g g.property) (fun n => hA n g g.property)

theorem exists_finite_stretched_homological_operator_bounds
    (support : Finset Γ) (h δ : ℝ) (hh : 0 < h) (hδ : 0 < δ)
    (weight : Γ → ℝ) (hWeight : ∀ g ∈ support, δ ≤ weight g)
    (f : Γ → ℂ) (F : ℝ) (hF : 0 ≤ F) (hFcap : ∀ n, ‖f n‖ ≤ F)
    (U S₀ T : Γ → Γ → ℂ) (Ucap Scap Tcap : Γ → ℝ)
    (hU₀ : ∀ g ∈ support, 0 ≤ Ucap g) (hS₀ : ∀ g ∈ support, 0 ≤ Scap g)
    (hT₀ : ∀ g ∈ support, 0 ≤ Tcap g)
    (hU : ∀ n g, g ∈ support → ‖U n g‖ ≤ Ucap g)
    (hS : ∀ n g, g ∈ support → ‖S₀ n g‖ ≤ Scap g)
    (hT : ∀ n g, g ∈ support → ‖T n g‖ ≤ Tcap g)
    (hLocal : ∀ n g, g ∈ support →
      stageDivisor h weight f n g*S₀ n g = -U n g+f n*T n g) :
    let D := boundedFourierShift 0 f F hF hFcap
    ∃ S : FourierCoefficients Γ →L[ℂ] FourierCoefficients Γ,
      (∀ u n, S u n = finiteShiftApply support
        (fun j g => (S₀ j g/(weight g : ℂ))/(h : ℂ)) u n) ∧
      ‖S‖ ≤ (∑ g ∈ support, Scap g)/(δ*h) ∧
      ‖D.comp S-S.comp D‖ ≤ (∑ g ∈ support, Ucap g)+F*(∑ g ∈ support, Tcap g) := by
  intro D
  let A (n g : Γ) := (S₀ n g/(weight g : ℂ))/(h : ℂ)
  let E (g : Γ) := Scap g/(δ*h)
  have hE (g : Γ) (hg : g ∈ support) : 0 ≤ E g := div_nonneg (hS₀ g hg) (mul_nonneg hδ.le hh.le)
  have hW (g : Γ) (hg : g ∈ support) : 0 < weight g := hδ.trans_le (hWeight g hg)
  have hA (n g : Γ) (hg : g ∈ support) : ‖A n g‖ ≤ E g := by
    simp only [A,E,norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (hW g hg),abs_of_pos hh]
    rw [← div_div]
    exact div_le_div_of_nonneg_right (div_le_div₀ (hS₀ g hg) (hS n g hg) hδ (hWeight g hg)) hh.le
  let S := finiteBoundedFourierArray support A E hE hA
  let U' := finiteBoundedFourierArray support U Ucap hU₀ hU
  let T' := finiteBoundedFourierArray support T Tcap hT₀ hT
  have hSapply (u : FourierCoefficients Γ) (n : Γ) : S u n = finiteShiftApply support A u n :=
    finiteBoundedFourierArray_apply support A E hE hA u n
  have hDapply (u : FourierCoefficients Γ) (n : Γ) : D u n = f n*u n := by
    simp only [D,boundedFourierShift_apply,sub_zero]
  have hComm : D.comp S-S.comp D = -U'+D.comp T' := by
    apply ContinuousLinearMap.ext
    intro u
    apply lp.ext
    funext n
    simp only [sub_apply,ContinuousLinearMap.comp_apply,neg_apply,
      add_apply,lp.coeFn_sub,Pi.sub_apply,lp.coeFn_add,Pi.add_apply,lp.coeFn_neg,
      Pi.neg_apply,hDapply,hSapply,U',T',finiteBoundedFourierArray_apply]
    have hDu : (D u : Γ → ℂ) = fun j => f j*u j := funext (hDapply u)
    rw [hDu]
    exact finiteShift_homologicalIdentity support hh weight hW f U S₀ T hLocal u n
  refine ⟨S,hSapply,?_,?_⟩
  · have h := norm_finiteBoundedFourierArray_le support A E hE hA
    simpa only [S,E,Finset.sum_div] using h
  · have hD : ‖D‖ ≤ F := norm_boundedFourierShift_le _ _ _ _ _
    have hU' : ‖U'‖ ≤ ∑ g ∈ support, Ucap g :=
      norm_finiteBoundedFourierArray_le support U Ucap hU₀ hU
    have hT' : ‖T'‖ ≤ ∑ g ∈ support, Tcap g :=
      norm_finiteBoundedFourierArray_le support T Tcap hT₀ hT
    rw [hComm]
    calc
      _ ≤ ‖-U'‖+‖D.comp T'‖ := norm_add_le _ _
      _ ≤ ‖U'‖+‖D‖*‖T'‖ := by
        rw [norm_neg]
        exact add_le_add le_rfl (ContinuousLinearMap.opNorm_comp_le _ _)
      _ ≤ _ := add_le_add hU' (mul_le_mul hD hT' (norm_nonneg _) hF)

end PeriodicAcoustic.Class24
