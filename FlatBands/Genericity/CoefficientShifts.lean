import FlatBands.Genericity.CoefficientModel
import FlatBands.IdentityAdmissible

open Filter Set MeasureTheory UnitAddTorus
open scoped Topology InnerProductSpace ComplexConjugate

noncomputable section

namespace FlatBands.TorusFibre

open FourierTorus

local instance genericCoefficientShiftsMeasureSpace : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩

variable {n : ℕ}

private def unitEntry (n : ℕ) : Entry n := (memLp_top_const (1 : ℂ)).toLp _

private lemma unitEntry_ae : (unitEntry n : T n → ℂ) =ᵐ[volume] fun _ => 1 :=
  MemLp.coeFn_toLp _

private def addDiagonal (A : Fin n → Fin n → Entry n) (s : ℝ) (i j : Fin n) : Entry n :=
  if i = j then A i j + (s : ℂ) • unitEntry n else A i j

private lemma addDiagonal_ae (A : Fin n → Fin n → Entry n) (s : ℝ) (i j : Fin n) :
    (addDiagonal A s i j : T n → ℂ) =ᵐ[volume]
      (fun x => A i j x + if i = j then (s : ℂ) else 0) := by
  by_cases h : i = j
  · filter_upwards [Lp.coeFn_add (A i j) ((s : ℂ) • unitEntry n),
      Lp.coeFn_smul (s : ℂ) (unitEntry n), unitEntry_ae (n := n)] with x ha hb hc
    rw [addDiagonal, ite_eq_left h, ite_eq_left h]
    change (A i j + (s : ℂ) • unitEntry n) x = A i j x + s
    change (A i j + (s : ℂ) • unitEntry n) x = A i j x + ((s : ℂ) • unitEntry n) x at ha
    rw [ha, hb]
    simp [Pi.smul_apply, hc, smul_eq_mul]
  · simp [addDiagonal, h]

/-- Add a spatially constant scalar to every diagonal entry. -/
def shiftField (A : SymField n) (s : ℝ) : SymField n := by
  refine ⟨addDiagonal A.1 s, ?_, ?_⟩
  · intro i j
    filter_upwards [addDiagonal_ae A.1 s i j, A.2.1 i j] with x hx hr
    rw [hx, map_add, hr]
    split <;> simp
  · intro i j
    by_cases h : i = j
    · subst j; rfl
    · simp [addDiagonal, h, Ne.symm h, A.2.2 i j]

theorem shiftField_ae (A : SymField n) (s : ℝ) (i j : Fin n) :
    ((shiftField A s).1 i j : T n → ℂ) =ᵐ[volume]
      (fun x => A.1 i j x + if i = j then (s : ℂ) else 0) := addDiagonal_ae A.1 s i j

@[simp] theorem shiftField_zero (A : SymField n) : shiftField A 0 = A := by
  apply Subtype.ext
  funext i j
  by_cases h : i = j <;> simp [shiftField, addDiagonal, h]

theorem continuous_shiftField (A : SymField n) : Continuous (shiftField A) := by
  apply Continuous.subtype_mk
  apply continuous_pi
  intro i
  apply continuous_pi
  intro j
  by_cases h : i = j
  · change Continuous (fun s : ℝ => addDiagonal A.1 s i j)
    simp only [addDiagonal, h, ite_true]
    fun_prop
  · change Continuous (fun s : ℝ => addDiagonal A.1 s i j)
    simp [addDiagonal, h, continuous_const]

private theorem mulA_shiftField (V : RealPotential n) (A : SymField n) (s : ℝ) (i j : Fin n) :
    (ofField V (shiftField A s)).mulA i j = identityMulA (ofField V A) (s : ℂ) i j := by
  apply ContinuousLinearMap.ext
  intro u
  apply Lp.ext
  filter_upwards [mulCLM_coeFn ((ofField V (shiftField A s)).A i j) _
    ((ofField V (shiftField A s)).boundedA i j) u,
    identityMulA_coeFn (ofField V A) (s : ℂ) i j u, addDiagonal_ae A.1 s i j] with x hl hr he
  exact hl.trans ((congrArg (fun z => z * u x) he).trans hr.symm)

theorem blochForm_shiftField (V : RealPotential n) (A : SymField n) (s : ℝ) (k : Fin n → ℝ) :
    blochForm (ofField V (shiftField A s)) k = identityBlochForm (ofField V A) k (s : ℂ) := by
  unfold blochForm identityBlochForm
  rw [show (ofField V (shiftField A s)).mulA = identityMulA (ofField V A) (s : ℂ) by
    funext i j; exact mulA_shiftField V A s i j]
  rfl

lemma diagEnergy (s : ℝ) (ξ : Fin n → ℂ) :
    (∑ p : Fin n × Fin n,
      (inner ℂ (ξ p.1) ((if p.1 = p.2 then (s : ℂ) else 0) * ξ p.2)).re) =
      s * ∑ i, ‖ξ i‖ ^ 2 := by
  rw [Fintype.sum_prod_type, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  have ht (j : Fin n) :
      (inner ℂ (ξ i) ((if i = j then (s : ℂ) else 0) * ξ j)).re =
        if i = j then s * ‖ξ i‖ ^ 2 else 0 := by
    by_cases h : i = j
    · subst j
      simp only [ite_true]
      change (inner ℂ (ξ i) ((s : ℂ) • ξ i)).re = _
      rw [inner_smul_right, inner_self_eq_norm_sq_to_K]
      change ((s : ℂ) * ((‖ξ i‖ : ℝ) : ℂ) ^ 2).re = _
      rw [← Complex.ofReal_pow, ← Complex.ofReal_mul, Complex.ofReal_re]
    · simp [h]
  simp_rw [ht]
  simp

theorem identityElliptic_shiftField (V : RealPotential n) (A : SymField n) (s a : ℝ) :
    IdentityElliptic (ofField V (shiftField A s)) 0 a ↔ IdentityElliptic (ofField V A) s a := by
  unfold IdentityElliptic
  apply Filter.eventually_congr
  have he : ∀ᵐ x, ∀ i j, (addDiagonal A.1 s i j) x =
      A.1 i j x + if i = j then (s : ℂ) else 0 :=
    ae_all_iff.mpr fun i => ae_all_iff.mpr fun j => addDiagonal_ae A.1 s i j
  filter_upwards [he] with x hx
  apply forall_congr'
  intro ξ
  simp only [zero_mul, add_zero]
  change (_ ≤ ∑ p : Fin n × Fin n, (inner ℂ (ξ p.1) (addDiagonal A.1 s p.1 p.2 x * ξ p.2)).re) ↔ _
  simp_rw [hx, add_mul, inner_add_right, Complex.add_re, Finset.sum_add_distrib, diagEnergy]
  rfl

theorem identityAdmissible_shiftField (V : RealPotential n) (A : SymField n) (s : ℝ) :
    0 ∈ identityAdmissible (ofField V (shiftField A s)) ↔ s ∈ identityAdmissible (ofField V A) := by
  change (∃ a > 0, IdentityElliptic _ 0 a) ↔ ∃ a > 0, IdentityElliptic _ s a
  simp_rw [identityElliptic_shiftField]

end FlatBands.TorusFibre
