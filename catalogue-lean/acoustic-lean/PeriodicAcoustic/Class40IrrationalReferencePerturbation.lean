import PeriodicAcoustic.Class40IrrationalReferenceZero
import Mathlib.Analysis.SpecificLimits.Normed

/-! The exact bounded zero-row correction at nonzero imaginary height. -/

noncomputable section

open Set UnitAddTorus
open scoped ComplexConjugate InnerProductSpace

namespace PeriodicAcoustic.Class40

open Class35 Class37 Class38 Class39 Class43
attribute [local instance] circleHaarMeasureSpace

set_option maxHeartbeats 550000 in
/-- A bounded correction in the physical value norm can be applied to a
weak inverse without requiring a graph-norm bound on the correction. -/
theorem exists_finiteBlockWeakInverse_of_bounded_correction
    (N : ℕ) (r : ℤ) (T U : formGraph 0 →L[ℂ] formGraph 0) (D : CellL2 →L[ℂ] CellL2)
    (hPair : ∀ v u : finiteBlockGraph N r, inner ℂ v.1 (U u.1) =
      inner ℂ v.1 (T u.1) - inner ℂ (finiteBlockValue N r v) (D (finiteBlockValue N r u)))
    {g : ℝ} (hg : 0 < g) (hD : ‖D‖ ≤ g/2)
    (S : CellL2 →L[ℂ] finiteBlockGraph N r) (hS : IsFiniteBlockWeakInverse N r T S)
    (hNorm : ‖(finiteBlockValue N r).comp S‖ ≤ g⁻¹)
    (hUnique : ∀ f (u : finiteBlockGraph N r),
      (∀ v : finiteBlockGraph N r, inner ℂ v.1 (T u.1) = inner ℂ (finiteBlockValue N r v) f) →
      u = S f) :
    ∃ S' : CellL2 →L[ℂ] finiteBlockGraph N r,
      IsFiniteBlockWeakInverse N r U S' ∧ ‖(finiteBlockValue N r).comp S'‖ ≤ (g/2)⁻¹ ∧
      ∀ f (u : finiteBlockGraph N r),
        (∀ v : finiteBlockGraph N r, inner ℂ v.1 (U u.1) = inner ℂ (finiteBlockValue N r v) f) →
        u = S' f := by
  let V := finiteBlockValue N r
  let R := V.comp S
  let L := 1-D.comp R
  have hDR : ‖D.comp R‖ ≤ 1/2 := calc
    _ ≤ ‖D‖*‖R‖ := D.opNorm_comp_le R
    _ ≤ (g/2)*g⁻¹ := mul_le_mul hD hNorm (norm_nonneg _) (by positivity)
    _ = _ := by field_simp
  have hL : IsUnit L := isUnit_one_sub_of_norm_lt_one <| hDR.trans_lt (by norm_num)
  let Y := Ring.inverse L
  let S' := S.comp Y
  have hY (f : CellL2) : Y f - D (R (Y f)) = f :=
    congrArg (fun P : CellL2 →L[ℂ] CellL2 => P f) (Ring.mul_inverse_cancel L hL)
  have hY' (f : CellL2) : Y (f-D (R f)) = f :=
    congrArg (fun P : CellL2 →L[ℂ] CellL2 => P f) (Ring.inverse_mul_cancel L hL)
  have hS' : IsFiniteBlockWeakInverse N r U S' := by
    intro f v
    rw [hPair]
    change inner ℂ v.1 (T (S (Y f)).1) - inner ℂ (V v) (D (R (Y f))) = _
    rw [hS,← inner_sub_right,hY]
  refine ⟨S',hS',?_,?_⟩
  · apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
    intro f
    change ‖R (Y f)‖ ≤ (g/2)⁻¹*‖f‖
    have h0 : g*‖R (Y f)‖ ≤ ‖Y f‖ := by
      have h := (R.le_opNorm (Y f)).trans (mul_le_mul_of_nonneg_right hNorm (norm_nonneg _))
      exact (le_inv_mul_iff₀ hg).mp h
    have h1 : ‖Y f‖ ≤ ‖f‖+(g/2)*‖R (Y f)‖ := calc
      _ = ‖f + D (R (Y f))‖ := congrArg norm (sub_eq_iff_eq_add.mp (hY f))
      _ ≤ ‖f‖+‖D (R (Y f))‖ := norm_add_le _ _
      _ ≤ _ := add_le_add le_rfl ((D.le_opNorm (R (Y f))).trans
        (mul_le_mul_of_nonneg_right hD (norm_nonneg (R (Y f)))))
    apply (le_inv_mul_iff₀ (by positivity : 0 < g/2)).mpr
    nlinarith only [h0,h1]
  · intro f u hu
    let y := f+D (V u)
    have h₀ : u = S y := hUnique y u (fun v => by
      have h := hu v
      rw [hPair] at h
      rw [show y = f+D (V u) from rfl,inner_add_right]
      exact sub_eq_iff_eq_add.mp h)
    have hy : y-D (R y) = f := by
      rw [show R y = V u from congrArg V h₀.symm]
      exact add_sub_cancel_right _ _
    change u = S (Y f)
    rw [← hy,hY']
    exact h₀

/-- The physical zero block at either height has inverse norm at most
`2/g` whenever the ordinary transverse gap is `g` and the axial correction
has norm at most `g/2`. -/
theorem exists_imaginaryLinkedPencil_zeroRow_inverse
    (C : Matrix (Fin 2) (Fin 2) ℝ) (hCsym : ∀ i j, C i j = C j i)
    (Vy : TransverseCell → ℝ) (hVy : Continuous Vy)
    (α : Cell → ℝ) (hα : Continuous α) (b c : TransversePhase)
    (hA : BoundedField (stationaryField α (fun _ => C) c))
    (hB : BoundedField (stationaryField 0 (fun _ => C) c)) (E τ : ℝ) (N : ℕ)
    {d : ℝ} (hd : 0 < d) (hell : RealElliptic (stationaryField α (fun _ => C) c) d)
    {g : ℝ} (hg : 0 < g) (hsmall : τ^2*‖axialProfileMultiplier α hα‖ ≤ g/2)
    (homit : ∀ F ∈ Icc (E-g) (E+g), ¬ TransverseSchrodingerPresent C Vy hVy b F) :
    let T := imaginaryLinkedPencil α (fun _ => C) b c hA (fullTransversePotential Vy hVy) E τ
    ∃ S : CellL2 →L[ℂ] finiteBlockGraph N 0,
      IsFiniteBlockWeakInverse N 0 T S ∧ ‖(finiteBlockValue N 0).comp S‖ ≤ (g/2)⁻¹ ∧
      ∀ f (u : finiteBlockGraph N 0),
        (∀ v : finiteBlockGraph N 0, inner ℂ v.1 (T u.1) = inner ℂ (finiteBlockValue N 0 v) f) →
        u = S f := by
  dsimp only
  let G : TransverseCell → Fin 2 → Fin 2 → ℝ := fun _ => C
  let V := fullTransversePotential Vy hVy
  let T := imaginaryLinkedPencil α G b c hA V E 0
  let U := imaginaryLinkedPencil α G b c hA V E τ
  let M := axialProfileMultiplier α hα
  let D := ((τ^2 : ℝ) : ℂ) • M
  obtain ⟨S,hS,hNS,hUS⟩ := exists_imaginaryLinkedPencil_zeroRow_baseline C hCsym Vy hVy α hα b c hA hB
    E N hd hell hg homit
  have hD : ‖D‖ ≤ g/2 := by
    rw [show D = ((τ^2 : ℝ) : ℂ) • M from rfl,norm_smul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (sq_nonneg τ)]
    exact hsmall
  have hPair (v u : finiteBlockGraph N 0) : inner ℂ v.1 (U u.1) =
      inner ℂ v.1 (T u.1) - inner ℂ (finiteBlockValue N 0 v) (D (finiteBlockValue N 0 u)) := by
    have hfix (w : finiteBlockGraph N 0) : axialProjection 0 w.1 = w.1 :=
      (finiteReferenceGraphProjection_central (N := N) (r := 0) (by omega) w.1).symm.trans
        (finiteBlockGraph_projection_self N 0 w)
    rw [show U = imaginaryLinkedPencil α G b c hA V E τ from rfl,
      show T = imaginaryLinkedPencil α G b c hA V E 0 from rfl,
      imaginaryLinkedPencil_axialRow_pairing α hα G (fun _ => hCsym) b c hA hB V E τ 0 v.1 u.1 (hfix v) (hfix u),
      imaginaryLinkedPencil_axialRow_pairing α hα G (fun _ => hCsym) b c hA hB V E 0 0 v.1 u.1 (hfix v) (hfix u)]
    simp only [D,M,finiteBlockValue_apply,smul_apply,inner_smul_right,axialLabelMomentum,Int.cast_zero,
      mul_zero,Complex.ofReal_zero,zero_mul,zero_add,zero_pow (by decide : (2 : ℕ) ≠ 0),add_zero,
      mul_pow,Complex.I_sq,Complex.ofReal_pow,mul_neg,mul_one]
    ring
  exact exists_finiteBlockWeakInverse_of_bounded_correction N 0 T U D hPair hg hD S hS hNS hUS

end PeriodicAcoustic.Class40
