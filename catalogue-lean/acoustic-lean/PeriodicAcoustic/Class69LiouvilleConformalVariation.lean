import PeriodicAcoustic.Class69ProductConformalRigidity
import PeriodicAcoustic.Class69LiouvilleSliceMetric

/-! A varying Liouville weight ratio gives distinct conformal shapes in
the fixed transverse marking. -/

noncomputable section

open scoped ContDiff

namespace PeriodicAcoustic.Class69

/-- The three entries of the pulled-back product metric, with an
arbitrary positive conformal factor. -/
def ProductMetricConformalAt (p q P Q : PositiveMarkedAxis)
    (F : ℝ × ℝ → ℝ × ℝ) (z : ℝ × ℝ) : Prop :=
  let X := fderiv ℝ F z (1,0)
  let Y := fderiv ℝ F z (0,1)
  let a := P.profile (F z).1*X.1
  let b := Q.profile (F z).2*X.2
  let c := P.profile (F z).1*Y.1
  let d := Q.profile (F z).2*Y.2
  ∃ χ > 0, a^2+b^2 = χ*(p.profile z.1)^2 ∧ a*c+b*d = 0 ∧
    c^2+d^2 = χ*(q.profile z.2)^2

theorem product_marked_ratio_eq_of_metric
    (p q P Q : PositiveMarkedAxis)
    (F : ℝ × ℝ → ℝ × ℝ) (hF : ContDiff ℝ ∞ F)
    (hm₁ : ∀ z, F (z.1+1,z.2) = ((F z).1+1,(F z).2))
    (hm₂ : ∀ z, F (z.1,z.2+1) = ((F z).1,(F z).2+1))
    (hMetric : ∀ z, ProductMetricConformalAt p q P Q F z) :
    Q.length/P.length = q.length/p.length := by
  apply product_marked_ratio_eq p q P Q F hF hm₁ hm₂
  intro z
  obtain ⟨a,ha,hFirst,hOrth,hSecond⟩ := hMetric z
  dsimp only at hFirst hOrth hSecond ⊢
  refine ⟨by rw [hFirst]; exact mul_pos ha (sq_pos_of_pos (p.positive _)),hOrth,?_⟩
  rw [hFirst,hSecond]
  field_simp [(p.positive z.1).ne']

def liouvilleFirstAxis (u : ℝ → ℝ) (s : ℝ) (hu : ContDiff ℝ ∞ u)
    (huper : Function.Periodic u 1) (hs : ∀ x, u x < s) : PositiveMarkedAxis where
  profile x := Real.sqrt (s-u x)
  smooth := (contDiff_const.sub hu).sqrt (fun x => (sub_pos.mpr (hs x)).ne')
  positive x := Real.sqrt_pos.mpr (sub_pos.mpr (hs x))
  periodic x := congrArg (fun r => Real.sqrt (s-r)) (huper x)

def liouvilleSecondAxis (v : ℝ → ℝ) (s : ℝ) (hv : ContDiff ℝ ∞ v)
    (hvper : Function.Periodic v 1) (hs : ∀ x, 0 < s+v x) : PositiveMarkedAxis where
  profile x := Real.sqrt (s+v x)
  smooth := (contDiff_const.add hv).sqrt (fun x => (hs x).ne')
  positive x := Real.sqrt_pos.mpr (hs x)
  periodic x := congrArg (fun r => Real.sqrt (s+r)) (hvper x)

theorem liouville_no_marked_conformal_map_between_slices
    (u v : ℝ → ℝ) (hu : ContDiff ℝ ∞ u) (hv : ContDiff ℝ ∞ v)
    (huper : Function.Periodic u 1) (hvper : Function.Periodic v 1)
    (hupos : ∀ x, 0 < u x) (hvpos : ∀ y, 0 < v y)
    (a b : ℝ) (ha : 0 < a) (hab : a < b) (hFloor : ∀ x, u x < a) :
    let p := liouvilleFirstAxis u a hu huper hFloor
    let q := liouvilleSecondAxis v a hv hvper (fun y => add_pos ha (hvpos y))
    let P := liouvilleFirstAxis u b hu huper (fun x => (hFloor x).trans hab)
    let Q := liouvilleSecondAxis v b hv hvper (fun y => add_pos (ha.trans hab) (hvpos y))
    ¬ ∃ F : ℝ × ℝ → ℝ × ℝ, ContDiff ℝ ∞ F ∧
      (∀ z, F (z.1+1,z.2) = ((F z).1+1,(F z).2)) ∧
      (∀ z, F (z.1,z.2+1) = ((F z).1,(F z).2+1)) ∧
      (∀ z, ProductMetricConformalAt p q P Q F z) := by
  dsimp only
  rintro ⟨F,hF,hm₁,hm₂,hMetric⟩
  have he := product_marked_ratio_eq_of_metric _ _ _ _ F hF hm₁ hm₂ hMetric
  change liouvilleMarkedModulus u v b = liouvilleMarkedModulus u v a at he
  exact (liouvilleMarkedModulus_strict_decrease u v hu.continuous hv.continuous
    hupos hvpos ha hab hFloor).ne he

end PeriodicAcoustic.Class69

