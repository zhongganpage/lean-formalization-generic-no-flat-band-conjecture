import FlatBands.IdentityFibre
import FlatBands.WeakSlope

open Filter Set MeasureTheory UnitAddTorus
open scoped Topology InnerProductSpace

noncomputable section

namespace FlatBands.TorusFibre
open FourierTorus

local instance : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩

variable {n : ℕ}

/-- Pointwise uniform lower bound for the coefficient `A + s I`. -/
def IdentityElliptic (D : Coefficients n) (s a : ℝ) : Prop :=
  ∀ᵐ x, ∀ ξ : Fin n → ℂ, a * (∑ i, ‖ξ i‖ ^ 2) ≤
    (∑ p : Fin n × Fin n, (⟪ξ p.1, D.A p.1 p.2 x * ξ p.2⟫_ℂ).re) + s * (∑ i, ‖ξ i‖ ^ 2)

/-- Admissible identity-shift parameters. -/
def identityAdmissible (D : Coefficients n) : Set ℝ := {s | ∃ a > 0, IdentityElliptic D s a}

theorem identityAdmissible_isUpperSet (D : Coefficients n) : IsUpperSet (identityAdmissible D) := by
  intro s t hst hs
  obtain ⟨a, ha, h⟩ := hs
  refine ⟨a + (t - s), by linarith, ?_⟩
  filter_upwards [h] with x hx
  intro ξ
  have hξ := hx ξ
  nlinarith only [hξ]

theorem identityAdmissible_isOpen (D : Coefficients n) : IsOpen (identityAdmissible D) := by
  rw [Metric.isOpen_iff]
  intro s hs
  obtain ⟨a, ha, h⟩ := hs
  refine ⟨a, ha, ?_⟩
  intro t ht
  refine ⟨a + (t - s), by linarith [(abs_lt.mp (by simpa [Real.dist_eq] using ht : |t - s| < a)).1], ?_⟩
  filter_upwards [h] with x hx
  intro ξ
  have hξ := hx ξ
  nlinarith only [hξ]

theorem identityElliptic_iff_elliptic_base (D : Coefficients n) (j : Fin n) (s a : ℝ) :
    IdentityElliptic D s a ↔ Elliptic D j 0 (a - s) := by
  unfold IdentityElliptic Elliptic
  apply Filter.eventually_congr
  filter_upwards with x
  apply forall_congr'
  intro ξ
  simp only [Complex.ofReal_zero, ite_self, add_zero]
  constructor <;> intro h <;> nlinarith only [h]

/-- The shift used to keep all identity-path energy branches positive. -/
noncomputable def identityBase (D : Coefficients n) (k : Fin n → ℝ) : Form n :=
  blochForm D k + (commonMassShift D : ℂ) • massForm

theorem freeFibreForm_re (k : Fin n → ℝ) (u : H1Torus n) :
    (freeFibreForm k u u).re = ∑ i, ‖covariantDerivative k i u‖ ^ 2 := by
  rw [freeFibreForm_apply, Complex.re_sum]
  apply Finset.sum_congr rfl
  intro i _
  exact inner_self_eq_norm_sq (𝕜 := ℂ) (covariantDerivative k i u)

theorem freeFibreForm_nonneg (k : Fin n → ℝ) (u : H1Torus n) :
    0 ≤ (freeFibreForm k u u).re := by rw [freeFibreForm_re]; positivity

theorem freeFibreForm_hermitian (k : Fin n → ℝ) (v u : H1Torus n) :
    (freeFibreForm k v u) = star (freeFibreForm k u v) := by
  simp [freeFibreForm_apply, axialForm, inner_conj_symm]

theorem identityBase_hermitian (D : Coefficients n) (k : Fin n → ℝ) (v u : H1Torus n) :
    identityBase D k v u = star (identityBase D k u v) := by
  rw [identityBase]
  simp only [add_apply, smul_apply, smul_eq_mul, star_add, star_mul',
    Complex.star_def, Complex.conj_ofReal, ← blochForm_hermitian D k v u, massForm,
    sesqFromInner_apply, inner_conj_symm]

theorem re_smul_massForm (M : ℝ) (u : H1Torus n) :
    (((M : ℂ) • massForm (n := n)) u u).re = M * ‖h1TorusToL2 u‖ ^ 2 := by
  change ((M : ℂ) * ⟪h1TorusToL2 u, h1TorusToL2 u⟫_ℂ).re = _
  rw [inner_self_eq_norm_sq_to_K]
  change ((M : ℂ) * (‖h1TorusToL2 u‖ : ℂ) ^ 2).re = _
  rw [← Complex.ofReal_pow, ← Complex.ofReal_mul, Complex.ofReal_re]

/-- The shifted identity pencil is coercive across its whole admissible interval. -/
theorem identityBase_coercive (D : Coefficients n) (k : Fin n → ℝ) (j : Fin n) {s : ℝ}
    (hs : s ∈ identityAdmissible D) : ∃ a > 0, ∀ u : H1Torus n,
      a * ‖u‖ ^ 2 ≤ ((identityBase D k + (s : ℂ) • freeFibreForm k) u u).re := by
  obtain ⟨a, ha, he⟩ := hs
  let b := 1 + 2 * ∑ i : Fin n, k i ^ 2
  have hb : 0 < b := by dsimp [b]; positivity
  let c := min a (2 / b)
  have hc : 0 < c := lt_min ha (div_pos (by norm_num) hb)
  have hc' : c / 2 * b ≤ 1 := by
    have hh := mul_le_mul_of_nonneg_right (min_le_right a (2 / b)) hb.le
    rw [div_mul_cancel₀ _ hb.ne'] at hh
    change c * b ≤ 2 at hh
    linarith
  refine ⟨c / 2, by positivity, ?_⟩
  intro u
  have hbase := elliptic_le_principalForm D k j 0 (a - s)
    ((identityElliptic_iff_elliptic_base D j s a).mp he) u
  have hzero : shiftedMulA D j 0 = D.mulA := by
    funext i j'
    simp [shiftedMulA]
  simp only [Complex.ofReal_zero, hzero] at hbase
  let x := ‖(h1TorusToL2 (n := n)) u‖ ^ 2
  let y := ∑ i, ‖covariantDerivative k i u‖ ^ 2
  have hy : 0 ≤ y := by dsimp [y]; positivity
  have hx : 0 ≤ x := sq_nonneg _
  have hh := mul_le_mul_of_nonneg_left (norm_sq_le_covariant k u) (show 0 ≤ c / 2 by positivity)
  have hv := neg_boundV_le_potentialForm D u
  have hcy := mul_le_mul_of_nonneg_right (min_le_left a (2 / b)) hy
  have hcx := mul_le_mul_of_nonneg_right hc' hx
  have hfree : (((s : ℂ) • freeFibreForm k) u u).re = s * y := by
    simp only [smul_apply, smul_eq_mul, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      zero_mul, sub_zero, freeFibreForm_re, y]
  simp only [identityBase, blochForm, add_apply, Complex.add_re, re_smul_massForm, hfree, commonMassShift]
  change c / 2 * (b * x + 2 * y) ≥ _ at hh
  change (a - s) * y ≤ _ at hbase
  change -(D.boundV : ℝ) * x ≤ _ at hv
  change c / 2 * ‖u‖ ^ 2 ≤ _ + _ + ((D.boundV : ℝ) + 1) * x + s * y
  nlinarith only [hh, hbase, hv, hcy, hcx]

/-- The free form becomes coercive with a phase-dependent mass term. -/
noncomputable def freeMassShift (k : Fin n → ℝ) : ℝ := (1 + 2 * ∑ i, k i ^ 2) / 2

theorem shiftedFreeFibre_coercive (k : Fin n → ℝ) (u : H1Torus n) :
    1 / 2 * ‖u‖ ^ 2 ≤ ((freeFibreForm k + (freeMassShift k : ℂ) • massForm : Form n) u u).re := by
  simp only [add_apply, Complex.add_re, freeFibreForm_re, re_smul_massForm, freeMassShift]
  linarith only [mul_le_mul_of_nonneg_left (norm_sq_le_covariant k u) (by norm_num : 0 ≤ (1 : ℝ) / 2)]

theorem affineForm_hermitian {P Q : Form n} (s : ℝ)
    (hP : ∀ v u, P v u = star (P u v)) (hQ : ∀ v u, Q v u = star (Q u v))
    (v u : H1Torus n) : star ((P + (s : ℂ) • Q) u v) = (P + (s : ℂ) • Q) v u := by
  simp only [add_apply, smul_apply, smul_eq_mul, star_add, star_mul', ← hP, ← hQ]
  rw [show star (s : ℂ) = (s : ℂ) from Complex.conj_ofReal s]

theorem massForm_hermitian (v u : H1Torus n) :
    massForm v u = star (massForm u v) := by simp [massForm, inner_conj_symm]

end FlatBands.TorusFibre
