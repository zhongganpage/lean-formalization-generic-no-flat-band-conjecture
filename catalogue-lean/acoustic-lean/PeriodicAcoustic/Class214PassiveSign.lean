import PeriodicAcoustic.AxialSlopeSign
import PeriodicAcoustic.ConstantTensor

/-! The normalized passive block costs exactly its diagonal energy in the
Fourier sign test, independently of its ellipticity constant. -/

noncomputable section

open Set UnitAddTorus
open scoped ComplexConjugate InnerProductSpace

namespace PeriodicAcoustic.Class214

attribute [local instance] circleHaarMeasureSpace

private theorem constantForm_hasSum (P : Fin 3 → Fin 3 → ℝ) (hSym : ∀ i j, P i j = P j i)
    (k : Phase) (v u : formGraph k) :
    HasSum (fun n => (conj (mFourierCoeff (formGraphValue k v) n) *
      ((constantModeEnergy P k n : ℂ) * mFourierCoeff (formGraphValue k u) n)).re)
      (weakForm (constantTensor P hSym).field (formGraphEquiv k v) (formGraphEquiv k u)).re := by
  refine (Complex.hasSum_re (weakForm_mode_hasSum (constantTensor P hSym).boundedField
    (formGraphEquiv k v) (formGraphEquiv k u))).congr_fun fun n => ?_
  rw [constantTensor_mode_test]
  have hinner : inner ℂ (modeVector k n).val (formGraphEquiv k u).val =
      mFourierCoeff (formGraphValue k u) n := by
    change inner ℂ (mFourierBasis n) (formGraphValue k u) = _
    rw [← HilbertBasis.repr_apply_apply,mFourierBasis_repr]
  rw [hinner]
  rfl

theorem constantPassive_fourierSign_bound (P : Fin 3 → Fin 3 → ℝ) (hSym : ∀ i j, P i j = P j i)
    (hP : RealElliptic (constantTensor P hSym).field 0)
    (k : Phase) (s : Index → Bool) (u : formGraph k) :
    -(weakForm (constantTensor P hSym).field
      (formGraphEquiv k (fourierSignGraph k s u)) (formGraphEquiv k u)).re ≤
        (weakForm (constantTensor P hSym).field (formGraphEquiv k u) (formGraphEquiv k u)).re := by
  apply hasSum_le _ (constantForm_hasSum P hSym k _ u).neg (constantForm_hasSum P hSym k u u)
  intro n
  have hE : 0 ≤ constantModeEnergy P k n := by
    have h := hP (0 : Cell) (momentum k n)
    simpa only [constantModeEnergy,constantTensor_field,zero_mul,mul_assoc] using h
  simp only [fourierSignGraph_value_coeff]
  let z := mFourierCoeff (formGraphValue k u) n
  let E := constantModeEnergy P k n
  have he : (conj z * ((E : ℂ)*z)).re = E*Complex.normSq z := by
    rw [show conj z * ((E : ℂ)*z) = (E:ℂ)*(conj z*z) by ring,
      ← Complex.normSq_eq_conj_mul_self, Complex.re_ofReal_mul, Complex.ofReal_re]
  change -(conj (if s n then -z else z) * ((E : ℂ)*z)).re ≤ (conj z * ((E : ℂ)*z)).re
  cases s n
  · simp only [Bool.false_eq_true,ite_false,he]
    exact neg_le_self (mul_nonneg hE (Complex.normSq_nonneg z))
  · simp

/-- Exact physical version of the passive comparison for the weak graph
operator, including arbitrarily degenerate nonnegative constant blocks. -/
theorem constantPassive_graph_fourierSign_bound (P : Fin 3 → Fin 3 → ℝ)
    (hSym : ∀ i j, P i j = P j i) (hP : RealElliptic (constantTensor P hSym).field 0)
    (k : Phase) (s : Index → Bool) (u : formGraph k) :
    let H := axialBackgroundOperator (constantTensor P hSym).field
      (constantTensor P hSym).boundedField 0 k;
    -(inner ℂ (fourierSignGraph k s u) (H u)).re ≤ (inner ℂ u (H u)).re := by
  dsimp only
  simp only [inner_axialBackgroundOperator,zero_apply,inner_zero_right,add_zero]
  exact constantPassive_fourierSign_bound P hSym hP k s u

end PeriodicAcoustic.Class214
