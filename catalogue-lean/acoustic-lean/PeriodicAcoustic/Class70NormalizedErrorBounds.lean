import PeriodicAcoustic.Class70NormalizedEllipticity
import PeriodicAcoustic.Class70StretchedStrip

/-! The same entrywise size estimate on real material data gives a
joint perturbation radius for ellipticity of the normalized pencil. -/

noncomputable section

open UnitAddTorus Matrix
open scoped BigOperators

namespace PeriodicAcoustic.Class70

theorem abs_normalizedLayeredCorrection_le
    (α : Cell → ℝ) (a : UnitAddCircle → ℝ) (v : UnitAddCircle → Fin 2 → ℝ)
    (ψ : Fin 2 → UnitAddCircle → ℝ) (c : Fin 2 → ℝ) (d ν ε K m : ℝ) (R : Field)
    (hν : 0 ≤ ν) (hε : 0 ≤ ε) (hK : 0 ≤ K) (hm : 0 < m)
    (hα : ∀ y, m ≤ α y)
    (hJ : ∀ t i j, |layeredShearMatrix (fun j => c j-v t j/a t) i j| ≤ K)
    (hR : ∀ y i j, |R y i j| ≤ ε) (x : Cell) (i j : Fin 3) :
    |normalizedLayeredCorrection α a v ψ c d ν R x i j| ≤ (9*K^2/m)*(ν+ε) := by
  let y := displacementMap (stretchedLayeredDisplacement ψ (-d)) x
  let J := layeredShearMatrix (fun j => c j-v (y 0) j/a (y 0))
  let αC (_ : Fin 3 → ℂ) := (α y : ℂ)
  let JC (_ : Fin 3 → ℂ) := J.map Complex.ofReal
  let RC (_ : Fin 3 → ℂ) := (Matrix.of (R y)).map Complex.ofReal
  let ψC (_ : Fin 2) (_ : ℂ) := (0 : ℂ)
  have hSingle (p q : Fin 3) :
      ((Matrix.single (0 : Fin 3) (0 : Fin 3) (1 : ℝ) p q : ℝ) : ℂ) =
        Matrix.single (0 : Fin 3) (0 : Fin 3) (1 : ℂ) p q := by
    simp only [Matrix.single,Matrix.of_apply]
    split <;> simp
  have hCast : (normalizedLayeredCorrection α a v ψ c d ν R x i j : ℂ) =
      normalizedStretchedPerturbation αC JC RC ψC 0 ν 0 i j := by
    simp only [normalizedLayeredCorrection,normalizedStretchedPerturbation,
      αC,JC,RC,Matrix.smul_apply,smul_eq_mul,Matrix.mul_apply,Matrix.transpose_apply,
      Matrix.sub_apply,Matrix.map_apply,Matrix.of_apply,Complex.ofReal_mul,Complex.ofReal_add,
      Complex.ofReal_sub,Complex.ofReal_inv,Complex.ofReal_sum,hSingle,y,J]
  have h := norm_normalizedStretchedPerturbation_entry_le αC JC RC ψC 0 ν ε K m 0
    hν hε hK hm (by simpa only [αC,Complex.ofReal_re] using hα y)
    (fun p q => by simpa only [JC,Matrix.map_apply,Complex.norm_real,Real.norm_eq_abs,J] using hJ (y 0) p q)
    (fun p q => by simpa only [RC,Matrix.map_apply,Matrix.of_apply,Complex.norm_real,Real.norm_eq_abs] using hR y p q)
    i j
  rw [← hCast,Complex.norm_real,Real.norm_eq_abs] at h
  exact h

/-- The normalized stretched tensor remains elliptic on one common
order-d radius for the literal input perturbation. -/
theorem exists_normalizedStretchedEllipticity_radius
    (α : Cell → ℝ) (a : UnitAddCircle → ℝ)
    (v : UnitAddCircle → Fin 2 → ℝ) (G : UnitAddCircle → Fin 2 → Fin 2 → ℝ)
    (ψ : Fin 2 → UnitAddCircle → ℝ) (c : Fin 2 → ℝ) (b K m : ℝ)
    (hb : 0 < b) (hK : 0 ≤ K) (hm : 0 < m) (ha : ∀ t, a t ≠ 0)
    (hα : ∀ x, m ≤ α x)
    (hJ : ∀ t i j, |layeredShearMatrix (fun j => c j-v t j/a t) i j| ≤ K)
    (hSlope : ∀ (j : Fin 2) (y : Cell),
      realCoordinateDeriv 0 (fun z : Cell => ψ j (z 0)) y = c j-v (y 0) j/a (y 0))
    (hB : RealElliptic (normalizedLayeredReference a v G c) b) :
    ∃ r > 0, ∀ d ∈ Set.Ioc (0 : ℝ) 1, ∀ ν ε : ℝ, 0 ≤ ν → 0 ≤ ε → ν+ε ≤ r*d →
      ∀ (R : Field), (∀ x i j, |R x i j| ≤ ε) →
      RealElliptic (stretchedLayeredNormalizedField α ψ d ν
        (stretchedLayeredMatchedField α a v G d ν R)) ((b/2)*d^2) := by
  let C := 9*K^2/m
  have hC : 0 ≤ C := by dsimp only [C]; positivity
  let r := b/(6*(C+1))
  have hr : 0 < r := by dsimp only [r]; positivity
  refine ⟨r,hr,fun d hd ν ε hν hε hSmall R hR => ?_⟩
  have hνr : ν+ε ≤ r := hSmall.trans (mul_le_of_le_one_right hr.le hd.2)
  have hrB : r*(6*(C+1)) = b := by
    dsimp only [r]
    field_simp [show C+1 ≠ 0 by positivity]
  have hBudget : C*(ν+ε) ≤ b/6 := by
    have h := mul_le_mul_of_nonneg_left hνr hC
    nlinarith only [h,hrB,hr.le]
  exact stretchedLayeredNormalizedField_realElliptic_of_bounded_correction α a v G ψ c d ν b
    (C*(ν+ε)) R hd.1 hd.2 hb (mul_nonneg hC (add_nonneg hν hε)) hBudget ha
    (fun x => (add_pos_of_pos_of_nonneg (hm.trans_le (hα x)) hν).ne') hSlope hB
    (abs_normalizedLayeredCorrection_le α a v ψ c d ν ε K m R hν hε hK hm hα hJ hR)

end PeriodicAcoustic.Class70
