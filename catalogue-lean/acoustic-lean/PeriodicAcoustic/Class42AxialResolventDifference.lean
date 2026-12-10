import PeriodicAcoustic.FibreResolventSymmetry
import PeriodicAcoustic.PotentialFibre

/-! The physical real fibre resolvent identity for replacement of the
axial coefficient, and the passage from its matrix elements to the
operator norm. -/

noncomputable section

open MeasureTheory UnitAddTorus
open scoped ComplexConjugate InnerProductSpace

namespace PeriodicAcoustic.Class42

attribute [local instance] circleHaarMeasureSpace

private theorem fieldEntryCLM_axialReplacement (A B : Field)
    (hA : BoundedField A) (hB : BoundedField B) (d : Cell → ℝ) (hd : BoundedPotential d)
    (hReplace : ∀ᵐ x : Cell ∂volume,
      ∀ i j, B x i j = A x i j + (if i = 0 ∧ j = 0 then d x else 0))
    (i j : Fin 3) (f : CellL2) :
    fieldEntryCLM B hB i j f = fieldEntryCLM A hA i j f +
      if i = 0 ∧ j = 0 then potentialOperator d hd f else 0 := by
  by_cases hij : i = 0 ∧ j = 0
  · rw [ite_eq_left hij]
    apply Lp.ext
    filter_upwards [fieldEntryCLM_ae A hA i j f,fieldEntryCLM_ae B hB i j f,
      potentialOperator_ae d hd f,Lp.coeFn_add (fieldEntryCLM A hA i j f)
        (potentialOperator d hd f),hReplace] with x hAx hBx hdx hs hRep
    rw [hBx,hs,Pi.add_apply,hAx,hdx,hRep i j,ite_eq_left hij,Complex.ofReal_add,add_mul]
  · rw [ite_eq_right hij,add_zero]
    apply Lp.ext
    filter_upwards [fieldEntryCLM_ae A hA i j f,fieldEntryCLM_ae B hB i j f,hReplace] with x hAx hBx hRep
    rw [hBx,hAx,hRep i j,ite_eq_right hij,add_zero]

/-- Replacing the axial coefficient changes exactly one term of the
physical weak form. The result also applies in the presence of mixed
axial and transverse entries. -/
theorem weakForm_axialReplacement_ae (A B : Field) (hA : BoundedField A) (hB : BoundedField B)
    (d : Cell → ℝ) (hd : BoundedPotential d)
    (hReplace : ∀ᵐ x : Cell ∂volume,
      ∀ i j, B x i j = A x i j + (if i = 0 ∧ j = 0 then d x else 0))
    {k : Phase} (v u : FormVector k) :
    weakForm B v u = weakForm A v u + inner ℂ (v.grad 0) (potentialOperator d hd (u.grad 0)) := by
  rw [weakForm_eq_fieldEntryCLM B hB,weakForm_eq_fieldEntryCLM A hA]
  simp only [fieldEntryCLM_axialReplacement A B hA hB d hd hReplace,inner_add_right,
    Finset.sum_add_distrib]
  congr 1
  simp [Fin.sum_univ_three]

/-- The pointwise axial replacement identity. -/
theorem weakForm_axialReplacement (A B : Field) (hA : BoundedField A) (hB : BoundedField B)
    (d : Cell → ℝ) (hd : BoundedPotential d)
    (hReplace : ∀ x i j, B x i j = A x i j + (if i = 0 ∧ j = 0 then d x else 0))
    {k : Phase} (v u : FormVector k) :
    weakForm B v u = weakForm A v u + inner ℂ (v.grad 0) (potentialOperator d hd (u.grad 0)) :=
  weakForm_axialReplacement_ae A B hA hB d hd (Filter.Eventually.of_forall hReplace) v u

/-- Matrix element of the difference of the physical resolvents at
energy −1. Its only coefficient difference acts on the two axial
covariant derivatives. -/
theorem fibreResolvent_axialReplacement_pairing (A B : Field)
    (hA : BoundedField A) (hB : BoundedField B)
    (hAs : ∀ x i j, A x i j = A x j i)
    {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hellA : RealElliptic A a) (hellB : RealElliptic B b)
    (d : Cell → ℝ) (hd : BoundedPotential d)
    (hReplace : ∀ x i j, B x i j = A x i j + (if i = 0 ∧ j = 0 then d x else 0))
    (k : Phase) (f g : CellL2) :
    ∃ u v : FormVector k,
      u.val = fibreResolvent B hB b hb hellB k f ∧
      v.val = fibreResolvent A hA a ha hellA k g ∧
      (∀ z : FormVector k, weakForm B z u + inner ℂ z.val u.val = inner ℂ z.val f) ∧
      (∀ z : FormVector k, weakForm A z v + inner ℂ z.val v.val = inner ℂ z.val g) ∧
      inner ℂ g ((fibreResolvent A hA a ha hellA k-fibreResolvent B hB b hb hellB k) f) =
        inner ℂ (v.grad 0) (potentialOperator d hd (u.grad 0)) := by
  obtain ⟨u,hu,hwu⟩ := fibreResolvent_weak_equation B hB b hb hellB k f
  obtain ⟨v,hv,hwv⟩ := fibreResolvent_weak_equation A hA a ha hellA k g
  refine ⟨u,v,hu,hv,hwu,hwv,?_⟩
  have hAsym := ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp
    (fibreResolvent_isSelfAdjoint A hA hAs a ha hellA k)
  have hwvc := congrArg (conj : ℂ → ℂ) (hwv u)
  rw [map_add,Inertia.weakForm_conjugate hAs,inner_conj_symm,inner_conj_symm] at hwvc
  calc
    _ = inner ℂ v.val f-inner ℂ g u.val := by
      rw [sub_apply,inner_sub_right,← hu,hv]
      exact congrArg (fun z : ℂ => z-inner ℂ g u.val) (hAsym g f).symm
    _ = weakForm B v u-weakForm A v u := by rw [← hwu v,← hwvc]; ring
    _ = _ := by rw [weakForm_axialReplacement A B hA hB d hd hReplace,add_sub_cancel_left]

/-- A uniform bound for the axial replacement pairing on weak solutions
gives the same bound on the norm of the resolvent difference. -/
theorem fibreResolvent_axialReplacement_opNorm_le (A B : Field)
    (hA : BoundedField A) (hB : BoundedField B)
    (hAs : ∀ x i j, A x i j = A x j i)
    {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hellA : RealElliptic A a) (hellB : RealElliptic B b)
    (d : Cell → ℝ) (hd : BoundedPotential d)
    (hReplace : ∀ x i j, B x i j = A x i j + (if i = 0 ∧ j = 0 then d x else 0))
    (k : Phase) {C : ℝ} (hC : 0 ≤ C)
    (hPair : ∀ (f g : CellL2) (u v : FormVector k),
      (∀ z : FormVector k, weakForm B z u + inner ℂ z.val u.val = inner ℂ z.val f) →
      (∀ z : FormVector k, weakForm A z v + inner ℂ z.val v.val = inner ℂ z.val g) →
      ‖inner ℂ (v.grad 0) (potentialOperator d hd (u.grad 0))‖ ≤ C*‖g‖*‖f‖) :
    ‖fibreResolvent A hA a ha hellA k-fibreResolvent B hB b hb hellB k‖ ≤ C := by
  let T := fibreResolvent A hA a ha hellA k-fibreResolvent B hB b hb hellB k
  apply ContinuousLinearMap.opNorm_le_bound T hC
  intro f
  by_cases ht : T f = 0
  · simp [ht,mul_nonneg hC (norm_nonneg f)]
  obtain ⟨u,v,_,_,hwu,hwv,he⟩ := fibreResolvent_axialReplacement_pairing
    A B hA hB hAs ha hb hellA hellB d hd hReplace k f (T f)
  have h := hPair f (T f) u v hwu hwv
  rw [← he] at h
  change ‖inner ℂ (T f) (T f)‖ ≤ _ at h
  have hs : ‖T f‖^2 ≤ C*‖T f‖*‖f‖ := by
    rw [norm_sq_eq_re_inner (𝕜 := ℂ)]
    exact (Complex.re_le_norm _).trans h
  exact le_of_mul_le_mul_left (by nlinarith only [hs]) (norm_pos_iff.mpr ht)

end PeriodicAcoustic.Class42
