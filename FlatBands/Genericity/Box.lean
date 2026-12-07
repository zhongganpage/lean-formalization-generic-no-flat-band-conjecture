import FlatBands.Genericity.Genericity
import Mathlib.Topology.Algebra.Order.Field

/-! Relative density in a fixed ellipticity box. -/
open Filter Set MeasureTheory UnitAddTorus
open scoped Topology InnerProductSpace ComplexConjugate

noncomputable section
namespace FlatBands.TorusFibre
open FourierTorus
local instance genericBoxMeasureSpace : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩
variable {n : ℕ}

/-- Scalar multiplication by a real constant preserves real symmetric fields. -/
def scaleField (r : ℝ) (A : SymField n) : SymField n := by
  refine ⟨fun i j => (r : ℂ) • A.val i j, ?_, ?_⟩
  · intro i j
    filter_upwards [Lp.coeFn_smul (r : ℂ) (A.val i j), A.property.1 i j] with x hx hr
    rw [hx]
    simp [Pi.smul_apply, smul_eq_mul, hr]
  · intro i j
    exact congrArg (fun u : Entry n => (r : ℂ) • u) (A.property.2 i j)

@[simp] theorem scaleField_one (A : SymField n) : scaleField 1 A = A := by
  apply Subtype.ext
  funext i j
  change ((1 : ℝ) : ℂ) • A.val i j = A.val i j
  simp

private def vectorSq (ξ : Fin n → ℂ) := ∑ i, ‖ξ i‖ ^ 2
private def fieldQuadratic (A : SymField n) (x : T n) (ξ : Fin n → ℂ) : ℝ :=
  ∑ p : Fin n × Fin n, (inner ℂ (ξ p.1) (A.val p.1 p.2 x * ξ p.2)).re

/-- The pointwise quadratic inequalities defining the closed ellipticity box. -/
def FieldInBox (a b : ℝ) (A : SymField n) : Prop :=
  ∀ᵐ x, ∀ ξ, a * vectorSq ξ ≤ fieldQuadratic A x ξ ∧ fieldQuadratic A x ξ ≤ b * vectorSq ξ

private theorem affine_energy (A : SymField n) (r s : ℝ) :
    ∀ᵐ x, ∀ ξ, fieldQuadratic (shiftField (scaleField r A) s) x ξ =
      r * fieldQuadratic A x ξ + s * vectorSq ξ := by
  have hs : ∀ᵐ x, ∀ i j, (shiftField (scaleField r A) s).val i j x =
      (scaleField r A).val i j x + if i = j then (s : ℂ) else 0 :=
    ae_all_iff.mpr fun i => ae_all_iff.mpr fun j => shiftField_ae _ _ i j
  have hr : ∀ᵐ x, ∀ i j, (scaleField r A).val i j x = (r : ℂ) * A.val i j x := by
    refine ae_all_iff.mpr fun i => ae_all_iff.mpr fun j => ?_
    exact Lp.coeFn_smul (r : ℂ) (A.val i j)
  filter_upwards [hs, hr] with x hsx hrx
  intro ξ
  unfold fieldQuadratic vectorSq
  simp_rw [hsx, hrx, add_mul, inner_add_right, Complex.add_re, Finset.sum_add_distrib, diagEnergy]
  congr 1
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro p _
  rw [mul_assoc]
  change (inner ℂ (ξ p.1) ((r : ℂ) • (A.val p.1 p.2 x * ξ p.2))).re = _
  rw [inner_smul_right]
  simp

private theorem box_affine {a b : ℝ} {A : SymField n} (hA : FieldInBox a b A)
    {r : ℝ} (hr : 0 ≤ r) (s : ℝ) :
    FieldInBox (r*a+s) (r*b+s) (shiftField (scaleField r A) s) := by
  filter_upwards [hA, affine_energy A r s] with x hA hx
  intro ξ
  rw [hx, add_mul, add_mul]
  obtain ⟨hl, hu⟩ := hA ξ
  constructor <;> nlinarith [mul_le_mul_of_nonneg_left hl hr, mul_le_mul_of_nonneg_left hu hr]

private theorem box_mono {a b c d : ℝ} {A : SymField n} (hA : FieldInBox a b A)
    (hca : c ≤ a) (hbd : b ≤ d) : FieldInBox c d A := by
  filter_upwards [hA] with x hx
  intro ξ
  have hξ : 0 ≤ vectorSq ξ := Finset.sum_nonneg fun i _ => sq_nonneg _
  exact ⟨(mul_le_mul_of_nonneg_right hca hξ).trans (hx ξ).1,
    (hx ξ).2.trans (mul_le_mul_of_nonneg_right hbd hξ)⟩

theorem box_admissible (V : RealPotential n) {A : SymField n} {a b : ℝ}
    (ha : 0 < a) (hA : FieldInBox a b A) :
    0 ∈ identityAdmissible (ofField V A) := by
  refine ⟨a, ha, ?_⟩
  filter_upwards [hA] with x hx
  intro ξ
  simpa only [zero_mul, add_zero, fieldQuadratic, vectorSq, ofField] using (hx ξ).1

/-- The topology on a fixed box is induced by its original coefficient family. -/
abbrev BoxSpace {X : Type*} (field : X → SymField n) (a b : ℝ) := {x : X // FieldInBox a b (field x)}

private def clip (h t : ℝ) := max 0 (min t h)

private lemma clip_mem {h : ℝ} (hh : 0 ≤ h) (t : ℝ) : 0 ≤ clip h t ∧ clip h t ≤ h :=
  ⟨le_max_left _ _, max_le hh (min_le_right _ _)⟩

private lemma clip_eq {t h : ℝ} (ht : 0 ≤ t) (hh : t ≤ h) : clip h t = t := by
  simp [clip, min_eq_left hh, max_eq_right ht]

private lemma continuous_clip (h : ℝ) : Continuous (clip h) := by unfold clip; fun_prop

/-- Generic absence on a fixed box in any continuous family that admits scalar
affine deformations. The ellipticity comparison and the density at the two faces
are proved for the actual quadratic form of the coefficient. -/
theorem generic_noFlat_box {X : Type*} [TopologicalSpace X] (j : Fin n) (V : RealPotential n)
    (field : X → SymField n) (hc : Continuous field)
    (act : X → ℝ → ℝ → X)
    (hcont : ∀ x, Continuous (fun p : ℝ × ℝ => act x p.1 p.2))
    (hone : ∀ x, act x 1 0 = x)
    (hfield : ∀ x r s, field (act x r s) = shiftField (scaleField r (field x)) s)
    {a b : ℝ} (ha : 0 < a) (hab : a < b) :
    Dense (physicalNoFlat j V (fun x : BoxSpace field a b => field x.val)) ∧
    IsGδ (physicalNoFlat j V (fun x : BoxSpace field a b => field x.val)) := by
  let S : Set (BoxSpace field a b) := {x | ∃ r > 0, FieldInBox a (b-r) (field x.val)}
  have hS : Dense S := by
    rw [dense_iff_inter_open]
    intro U hU hne
    obtain ⟨x, hx⟩ := hne
    let shrink (t : ℝ) := act x.val (1-clip 1 t) (clip 1 t*a)
    have shrunk (t : ℝ) :
        FieldInBox a (b-(clip 1 t)*(b-a)) (field (shrink t)) := by
      dsimp [shrink]
      rw [hfield]
      have ht := clip_mem (h := 1) (by norm_num) t
      convert box_affine x.property (sub_nonneg.mpr ht.2) (clip 1 t*a) using 1 <;> ring
    let curve (t : ℝ) : BoxSpace field a b := ⟨shrink t,
      box_mono (shrunk t) le_rfl (by
        have := (clip_mem (h := 1) (by norm_num) t).1
        nlinarith [mul_nonneg this (sub_nonneg.mpr hab.le)])⟩
    have hcurve : Continuous curve := by
      apply Continuous.subtype_mk
      exact (hcont x.val).comp ((continuous_const.sub (continuous_clip 1)).prodMk
        ((continuous_clip 1).mul continuous_const))
    have h0 : curve 0 = x := by
      apply Subtype.ext
      change act x.val (1-clip 1 0) (clip 1 0*a) = x.val
      simp [clip, hone]
    have hnb : curve ⁻¹' U ∈ 𝓝 (0 : ℝ) := hcurve.continuousAt (hU.mem_nhds (h0.symm ▸ hx))
    obtain ⟨δ, hδ, hsub⟩ := Metric.mem_nhds_iff.mp hnb
    obtain ⟨t, ht, ht'⟩ := exists_between (lt_min hδ zero_lt_one)
    have htδ := ht'.trans_le (min_le_left δ 1)
    have ht1 := ht'.trans_le (min_le_right δ 1)
    have hball : t ∈ Metric.ball (0 : ℝ) δ := by
      simpa [Metric.mem_ball, Real.dist_eq, abs_of_pos ht] using htδ
    refine ⟨curve t, hsub hball, t*(b-a), mul_pos ht (sub_pos.mpr hab), ?_⟩
    simpa only [clip_eq ht.le ht1.le] using shrunk t
  apply generic_noFlat_of_field_lines j V _ (hc.comp continuous_subtype_val)
    (fun x => box_admissible V ha x.property) hS
  intro x hx
  obtain ⟨r, hr, hupper⟩ := hx
  let line (t : ℝ) : BoxSpace field a b :=
    ⟨act x.val 1 (clip r t), by
      rw [hfield]
      have hbnd := box_affine hupper (r := 1) (by norm_num) (clip r t)
      have ht := clip_mem hr.le t
      exact box_mono hbnd (by linarith) (by linarith)⟩
  refine ⟨line, r, ?_, ?_, hr, ?_⟩
  · apply Subtype.ext
    change act x.val 1 (clip r 0) = x.val
    rw [clip_eq le_rfl hr.le, hone]
  · apply Continuous.continuousAt
    apply Continuous.subtype_mk
    exact (hcont x.val).comp (continuous_const.prodMk (continuous_clip r))
  · intro t ht
    change field (act x.val 1 (clip r t)) = _
    rw [hfield, scaleField_one, clip_eq ht.1.le ht.2.le]
    rfl

theorem continuous_affineField (A : SymField n) :
    Continuous (fun p : ℝ × ℝ => shiftField (scaleField p.1 A) p.2) := by
  apply Continuous.subtype_mk
  apply continuous_pi
  intro i
  apply continuous_pi
  intro j
  let c : Entry n := (memLp_top_const (1 : ℂ)).toLp _
  change Continuous (fun p : ℝ × ℝ => if i = j then (p.1 : ℂ) • (A.val i j) + (p.2 : ℂ) • c
    else (p.1 : ℂ) • (A.val i j))
  by_cases hi : i=j <;> simp only [hi, ite_true, ite_false] <;> fun_prop

/-- Generic absence in the entrywise L∞ topology on a closed ellipticity box. -/
theorem generic_noFlat_Linfty_box (j : Fin n) (V : RealPotential n)
    {a b : ℝ} (ha : 0 < a) (hab : a < b) :
    Dense (physicalNoFlat j V (fun x : BoxSpace (id : SymField n → SymField n) a b => x.val)) ∧
    IsGδ (physicalNoFlat j V (fun x : BoxSpace (id : SymField n → SymField n) a b => x.val)) :=
  generic_noFlat_box j V id continuous_id (fun A r s => shiftField (scaleField r A) s)
    continuous_affineField (by intro A; simp) (by intros; rfl) ha hab

end FlatBands.TorusFibre
