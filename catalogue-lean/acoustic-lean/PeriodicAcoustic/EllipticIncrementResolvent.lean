import PeriodicAcoustic.ResolventIncrementGenericity
import PeriodicAcoustic.PhysicalResolventSpectrum
import PeriodicAcoustic.SeparatedAnchor

/-! An actual resolvent lift for uniformly elliptic increment tensors. -/

noncomputable section

open Set
open scoped InnerProductSpace BigOperators

namespace PeriodicAcoustic

/-- The bounded physical increment lift is available whenever the
increment itself is uniformly elliptic. -/
def ellipticIncrementGraphResolvent (K : Field) (hK : BoundedField K) {a : ℝ}
    (ha : 0 < a) (hell : RealElliptic K a) (k : Phase) : IncrementGraphResolvent K k 1 where
  physical := fibreResolvent K hK a ha hell k
  graph := (formGraphShift 0 k).toContinuousLinearMap.comp
    ((fibreResolventGraph K hK a ha hell k).comp (formGraphValue k))
  value_graph := by
    intro u
    change formGraphValue k (formGraphShift 0 k (fibreResolventGraph K hK a ha hell k (formGraphValue k u))) = _
    rw [formGraphValue_shift]
    rfl
  weak_equation := by
    intro v u
    let V := formGraphValue 0
    let w := fibreResolventGraph K hK a ha hell k (formGraphValue k u)
    let v₀ := formGraphShift k 0 v
    have hv : formGraphShift 0 k v₀ = v := by
      change formGraphShift 0 k (formGraphShift k 0 v) = v
      exact (formGraphShift k 0).symm_apply_apply v
    have h := inner_formPencil_physical K hK (-1) k v₀ w
    have hw : formPencil K hK (-1) k w = V.adjoint (formGraphValue k u) :=
      referenceFibreInverse_right K hK a ha hell k _
    rw [hw,ContinuousLinearMap.adjoint_inner_right,hv] at h
    change weakForm K (formGraphEquiv k v) (formGraphEquiv k (formGraphShift 0 k w)) +
      ((1 : ℝ) : ℂ) * inner ℂ (formGraphValue k v) (formGraphValue k (formGraphShift 0 k w)) = _
    simp only [formGraphValue_shift] at ⊢
    have hv₀ : V v₀ = formGraphValue k v := formGraphValue_shift k 0 v
    rw [hv₀] at h
    simpa only [Complex.ofReal_neg,Complex.ofReal_one,neg_mul,one_mul,sub_neg_eq_add,V] using h.symm

/-- A nonflat elliptic increment admits a two-phase reference-resolvent
comparison, so every bounded symmetric base has only countably many
exceptional scale adjustments on its full ellipticity domain. -/
theorem positiveEllipticDirection_flat_parameters_countable (A K : Field)
    (hA : BoundedField A) (hK : BoundedField K)
    (hAs : ∀ x i j, A x i j = A x j i) (hKs : ∀ x i j, K x i j = K x j i)
    {a : ℝ} (ha : 0 < a) (hell : RealElliptic K a) (hnf : NoFlatOn K univ)
    {B : ℝ} (hB : 0 ≤ B)
    (hKbound : ∀ x (v : Phase), |∑ i, ∑ j, K x i j*(v i*v j)| ≤ B * (∑ i, v i^2)) :
    {s ∈ incrementEllipticityDomain A K | ¬ NoFlatOn (affineField A K s) univ}.Countable := by
  obtain ⟨k₁,_,hsep⟩ := exists_separatedFibres_in_open_of_noFlat K hK hKs ha hell hnf 0 univ
    isOpen_univ univ_nonempty
  let k : Fin 2 → Phase := ![0,k₁]
  let R (j : Fin 2) := ellipticIncrementGraphResolvent K hK ha hell (k j)
  have hsep' : IncrementPanelSeparates R := by
    apply incrementPanelSeparates_of_resolventSpectrum zero_lt_one
    intro μ hμ
    have hμ₁ : μ+1 ≠ 0 := (add_pos_of_nonneg_of_pos hμ zero_lt_one).ne'
    have h (j : Fin 2) : (μ+1)⁻¹ ∈ spectrum ℝ (R j).physical ↔ Present K (k j) μ := by
      change (μ+1)⁻¹ ∈ spectrum ℝ (fibreResolvent K hK a ha hell (k j)) ↔ _
      rw [mem_fibreResolvent_spectrum_iff_present K hK a ha hell (k j) (inv_ne_zero hμ₁), inv_inv, add_sub_cancel_right]
    by_cases hp : Present K 0 μ
    · exact ⟨1, fun hbad => hsep μ ⟨hp,by simpa [k] using (h 1).mp hbad⟩⟩
    · exact ⟨0, fun hbad => hp (by simpa [k] using (h 0).mp hbad)⟩
  have hpsd : RealElliptic K 0 := by
    intro x v
    rw [zero_mul]
    exact (mul_nonneg ha.le (Finset.sum_nonneg fun _ _ => sq_nonneg _)).trans (hell x v)
  exact increment_flat_parameters_countable_of_resolvent A K hA hK hAs hKs hpsd hB hKbound k 0 zero_lt_one R hsep'

end PeriodicAcoustic
