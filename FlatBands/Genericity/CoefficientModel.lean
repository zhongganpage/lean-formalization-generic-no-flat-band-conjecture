import FlatBands.TorusFibre
import Mathlib.MeasureTheory.Function.Holder
import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm

open MeasureTheory UnitAddTorus
open scoped MeasureTheory ENNReal ComplexConjugate
noncomputable section
local instance genericCoefficientModelMeasureSpace : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩

namespace FlatBands.TorusFibre
open FourierTorus

abbrev Entry (n : ℕ) := Lp ℂ ⊤ (volume : Measure (T n))

/-- Real symmetric tensor fields, with the subspace topology of the product of L∞ spaces. -/
abbrev SymField (n : ℕ) :=
  {A : Fin n → Fin n → Entry n // (∀ i j, ∀ᵐ x, conj (A i j x) = A i j x) ∧
      ∀ i j, A i j = A j i}

abbrev RealPotential (n : ℕ) := {V : Entry n // ∀ᵐ x, conj (V x) = V x}

private theorem ae_nnnorm_entry_le {n : ℕ} (g : Entry n) : ∀ᵐ x, ‖g x‖₊ ≤ ‖g‖₊ := by
  filter_upwards [ae_le_lpNorm_exponent_top (Lp.memLp g)] with x hx
  exact_mod_cast (show ‖g x‖ ≤ ‖g‖ by
    simpa only [Lp.norm_def, ← toReal_eLpNorm (Lp.memLp g).aestronglyMeasurable] using hx)

def ofField {n : ℕ} (V : RealPotential n) (A : SymField n) : Coefficients n where
  A i j := (A.1 i j).val
  V := V.1.val
  boundA := ‖A.1‖₊
  boundV := ‖V.1‖₊
  boundedA i j := (ae_nnnorm_entry_le (A.1 i j)).mono fun _ hx =>
    hx.trans <| NNReal.coe_le_coe.mp <| (norm_le_pi_norm (A.1 i) j).trans (norm_le_pi_norm A.1 i)
  boundedV := ae_nnnorm_entry_le V.1
  realA := A.2.1
  realV := V.2
  symmA i j := congrArg Subtype.val (A.2.2 i j)

private def entryMul (n : ℕ) : Entry n →L[ℂ] L2T n →L[ℂ] L2T n :=
  (ContinuousLinearMap.mul ℂ ℂ).holderL volume ⊤ 2 2

private lemma mulA_ofField {n : ℕ} (V : RealPotential n) (A : SymField n) (i j : Fin n) :
    (ofField V A).mulA i j = entryMul n (A.1 i j) := by
  apply ContinuousLinearMap.ext
  intro f
  apply Lp.ext
  exact (mulCLM_coeFn _ _ _ f).trans ((ContinuousLinearMap.mul ℂ ℂ).coeFn_holder (A.1 i j) f).symm

private def sandwich {n : ℕ} (L K : H1Torus n →L[ℂ] L2T n) :
    (L2T n →L[ℂ] L2T n) →L[ℂ] Form n :=
  LinearMap.mkContinuous
    { toFun := fun B => sesqFromInner L (B.comp K)
      map_add' := by intro B C; ext v u; simp [sesqFromInner_apply, inner_add_right]
      map_smul' := by intro c B; ext v u; simp [sesqFromInner_apply, inner_smul_right] }
    (‖L‖ * ‖K‖) (by
      intro B
      apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
      intro v
      apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
      intro u
      change ‖inner ℂ (L v) (B (K u))‖ ≤ _
      calc
        _ ≤ ‖L v‖ * ‖B (K u)‖ := norm_inner_le_norm _ _
        _ ≤ (‖L‖ * ‖v‖) * (‖B‖ * (‖K‖ * ‖u‖)) := by
          gcongr
          · exact L.le_opNorm v
          · exact (B.le_opNorm _).trans (mul_le_mul_of_nonneg_left (K.le_opNorm u) (norm_nonneg _))
        _ = _ := by ring)

theorem continuous_blochForm_ofField {n : ℕ} (V : RealPotential n) (k : Fin n → ℝ) :
    Continuous (fun A : SymField n => blochForm (ofField V A) k) := by
  let : ContinuousAdd (Form n) := (inferInstance : IsTopologicalAddGroup (Form n)).toContinuousAdd
  have h : Continuous (fun A : SymField n => principalForm k (ofField V A).mulA) := by
    unfold principalForm
    apply continuous_finsetSum
    intro p _
    simp_rw [mulA_ofField]
    change Continuous (fun A : SymField n => sandwich (covariantDerivative k p.1)
      (covariantDerivative k p.2) (entryMul n (A.1 p.1 p.2)))
    exact (sandwich _ _).continuous.comp <| (entryMul n).continuous.comp <|
      (continuous_apply p.2).comp ((continuous_apply p.1).comp continuous_subtype_val)
  exact h.add (continuous_const (y := sesqFromInner h1TorusToL2
    ((mulCLM V.1.val ‖V.1‖₊ (ae_nnnorm_entry_le V.1)).comp h1TorusToL2)))

end FlatBands.TorusFibre
