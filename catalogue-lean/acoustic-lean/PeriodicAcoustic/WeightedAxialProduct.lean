import PeriodicAcoustic.ObliqueCoordinateConductivity

/-! The weighted-product branch of Class 06. The optical coordinate
turns its longitudinal coefficients into one positive scalar factor. -/

noncomputable section

open Set
open scoped ContDiff BigOperators

namespace PeriodicAcoustic

/-- A block diagonal conductivity with a scalar axial entry and a transverse
block. Only the transverse entries of `C` are used. -/
def axialBlockField (b : Cell → ℝ) (C : Field) : Field :=
  fun x i j => if i = 0 then if j = 0 then b x else 0 else if j = 0 then 0 else C x i j

def weightedAxialProductField (a c b f : Cell → ℝ) (C : Field) : Field :=
  fun x i j => axialBlockField (fun y => a y * b y) (fun y p q => c y * C y p q) x i j * f x ^ 2

theorem axialBlockField_elliptic (b : Cell → ℝ) (C : Field) (b₀ c₀ : ℝ)
    (hb : ∀ x, b₀ ≤ b x)
    (hc : ∀ x (v : Phase), v 0 = 0 → c₀ * (∑ i, v i ^ 2) ≤ ∑ i, ∑ j, C x i j * (v i * v j)) :
    RealElliptic (axialBlockField b C) (min b₀ c₀) := by
  intro x v
  let w := Function.update v 0 0
  have hw : w 0 = 0 := Function.update_self ..
  have h₁ := mul_le_mul_of_nonneg_right (min_le_left b₀ c₀) (sq_nonneg (v 0))
  have hb' := mul_le_mul_of_nonneg_right (hb x) (sq_nonneg (v 0))
  have h₂ := (mul_le_mul_of_nonneg_right (min_le_right b₀ c₀)
    (Finset.sum_nonneg fun i _ => sq_nonneg (w i))).trans (hc x w hw)
  have hsum : (∑ i, v i ^ 2) = v 0 ^ 2 + ∑ i, w i ^ 2 := by
    simp [Fin.sum_univ_three, w]; ring
  have hform : (∑ i, ∑ j, axialBlockField b C x i j * (v i * v j)) =
      b x * v 0 ^ 2 + ∑ i, ∑ j, C x i j * (w i * w j) := by
    simp [Fin.sum_univ_three, w, axialBlockField]; ring
  rw [hsum, hform, mul_add]
  exact add_le_add (h₁.trans hb') h₂

theorem weightedAxialProduct_optical_transform (χ : Fin 3 → Cell → ℝ) (J a c b f g : Cell → ℝ)
    (κ : ℝ) (C : Field) (hJac : ∀ x, displacementJacobian χ x = J x)
    (hmat : ∀ x i p, displacementMatrix χ x i p = if i = p then (if i = 0 then J x else 1) else 0)
    (hb : ∀ x, b (displacementMap χ x) = b x)
    (hC : ∀ x i j, C (displacementMap χ x) i j = C x i j)
    (hoptical : ∀ x, a x * J x ^ 2 = κ * c x) (hscalar : ∀ x, J x * g (displacementMap χ x) ^ 2 = c x * f x ^ 2)
    (x : Cell) (i j : Fin 3) :
    displacementJacobian χ x *
        (axialBlockField (fun y => κ * b y) C (displacementMap χ x) i j * g (displacementMap χ x)^2) =
      ∑ p, ∑ r, displacementMatrix χ x i p * weightedAxialProductField a c b f C x p r *
        displacementMatrix χ x j r := by
  classical
  let d (i : Fin 3) := if i = 0 then J x else 1
  have hm (i p : Fin 3) : displacementMatrix χ x i p = if i = p then d i else 0 := hmat x i p
  have hsum : (∑ p, ∑ r, displacementMatrix χ x i p * weightedAxialProductField a c b f C x p r *
        displacementMatrix χ x j r) = d i * weightedAxialProductField a c b f C x i j * d j := by
    simp only [hm, mul_ite, ite_mul, zero_mul, mul_zero]
    simp
  rw [hsum, hJac]
  by_cases hi : i = 0 <;> by_cases hj : j = 0
  · simp only [weightedAxialProductField, axialBlockField, d, hi, hj, ite_true, hb]
    calc
      _ = κ * b x * (J x * g (displacementMap χ x) ^ 2) := by ring
      _ = (κ * c x) * b x * f x ^ 2 := by rw [hscalar]; ring
      _ = _ := by rw [← hoptical]; ring
  · simp [weightedAxialProductField, axialBlockField, d, hi, hj]
  · simp [weightedAxialProductField, axialBlockField, d, hi, hj]
  · simp only [weightedAxialProductField, axialBlockField, d, hi, hj, ite_false, hC, one_mul, mul_one]
    calc
      _ = C x i j * (J x * g (displacementMap χ x) ^ 2) := by ring
      _ = _ := by rw [hscalar]; ring

/-- The transformed reference is block diagonal and axially invariant.
An optical chart with the exact scalar identity yields all-energy omission. -/
theorem weightedAxialProduct_omitted_in_open_of_optical_chart
    (χ ψ : Fin 3 → Cell → ℝ) (hχ : SmoothDisplacement χ) (hψ : SmoothDisplacement ψ)
    (hl : Function.LeftInverse (displacementLift ψ) (displacementLift χ))
    (hr : Function.RightInverse (displacementLift ψ) (displacementLift χ))
    (J a c b f g : Cell → ℝ) (κ : ℝ) (C : Field)
    (hJac : ∀ x, displacementJacobian χ x = J x)
    (hmat : ∀ x i p, displacementMatrix χ x i p = if i = p then (if i = 0 then J x else 1) else 0)
    (hb : ∀ x, b (displacementMap χ x) = b x)
    (hC : ∀ x i j, C (displacementMap χ x) i j = C x i j)
    (hoptical : ∀ x, a x * J x ^ 2 = κ * c x) (hscalar : ∀ x, J x * g (displacementMap χ x) ^ 2 = c x * f x ^ 2)
    (hCsym : ∀ x i j, C x i j = C x j i)
    (hrefSmooth : ∀ i j, SmoothPeriodicScalar (fun x => ((axialBlockField (fun y => κ * b y) C x i j : ℝ) : ℂ)))
    (hrefInv : AxiallyInvariant (axialBlockField (fun y => κ * b y) C))
    (α : ℝ) (hα : 0 < α) (hrefEll : RealElliptic (axialBlockField (fun y => κ * b y) C) α)
    (hg : ContDiff ℝ ∞ (g ∘ torusProjection)) (hgpos : ∀ x, 0 < g x)
    (E : ℝ) (U : Set Phase) (ho : IsOpen U) (hne : U.Nonempty) :
    ∃ k ∈ U, ¬ Present (weightedAxialProductField a c b f C) k E := by
  let B := axialBlockField (fun y => κ * b y) C
  let e₁ : Phase := fun j => if j = 0 then 1 else 0
  have hsym (x : Cell) (i j : Fin 3) : B x i j = B x j i := by
    by_cases hi : i = 0 <;> by_cases hj : j = 0 <;> simp [B, axialBlockField, hi, hj, hCsym]
  have hcol (x : Cell) (i : Fin 3) (hi : i ≠ 0) : ∑ j, e₁ j * B x i j = 0 := by
    apply Finset.sum_eq_zero
    intro j _
    by_cases hj : j = 0 <;> simp [e₁, B, axialBlockField, hi, hj]
  exact obliqueMetric_scalar_in_smooth_coordinates_omitted_in_open χ ψ hχ hψ hl hr B hrefSmooth hsym
    e₁ (by simp [e₁]) hrefInv hcol α hα hrefEll g hg hgpos _
    (weightedAxialProduct_optical_transform χ J a c b f g κ C hJac hmat hb hC hoptical hscalar) E U ho hne

/-- In the optical chart the target scalar has the explicit positive
factor `f sqrt(c/J)` composed with the inverse coordinates. -/
theorem weightedAxialProduct_omitted_in_open_of_smooth_optical_chart
    (χ ψ : Fin 3 → Cell → ℝ) (hχ : SmoothDisplacement χ) (hψ : SmoothDisplacement ψ)
    (hl : Function.LeftInverse (displacementLift ψ) (displacementLift χ))
    (hr : Function.RightInverse (displacementLift ψ) (displacementLift χ))
    (J a c b f : Cell → ℝ) (κ : ℝ) (C : Field)
    (hJac : ∀ x, displacementJacobian χ x = J x)
    (hmat : ∀ x i p, displacementMatrix χ x i p = if i = p then (if i = 0 then J x else 1) else 0)
    (hb : ∀ x, b (displacementMap χ x) = b x)
    (hC : ∀ x i j, C (displacementMap χ x) i j = C x i j)
    (hoptical : ∀ x, a x * J x ^ 2 = κ * c x)
    (hCsym : ∀ x i j, C x i j = C x j i)
    (hrefSmooth : ∀ i j, SmoothPeriodicScalar (fun x => ((axialBlockField (fun y => κ * b y) C x i j : ℝ) : ℂ)))
    (hrefInv : AxiallyInvariant (axialBlockField (fun y => κ * b y) C))
    (α : ℝ) (hα : 0 < α) (hrefEll : RealElliptic (axialBlockField (fun y => κ * b y) C) α)
    (hJ : ContDiff ℝ ∞ (J ∘ torusProjection)) (hc : ContDiff ℝ ∞ (c ∘ torusProjection))
    (hf : ContDiff ℝ ∞ (f ∘ torusProjection)) (hJpos : ∀ x, 0 < J x)
    (hcpos : ∀ x, 0 < c x) (hfpos : ∀ x, 0 < f x)
    (E : ℝ) (U : Set Phase) (ho : IsOpen U) (hne : U.Nonempty) :
    ∃ k ∈ U, ¬ Present (weightedAxialProductField a c b f C) k E := by
  let f₀ (x : Cell) := f x * Real.sqrt (c x / J x)
  let g := f₀ ∘ displacementMap ψ
  have hinv (x : Cell) : displacementMap ψ (displacementMap χ x) = x := by
    obtain ⟨y, rfl⟩ := torusProjection_quotient.surjective x
    rw [← displacementLift_descends, ← displacementLift_descends, hl]
  have hsmooth₀ : ContDiff ℝ ∞ (f₀ ∘ torusProjection) :=
    hf.mul ((hc.div hJ (fun x => (hJpos (torusProjection x)).ne')).sqrt
      (fun x => (div_pos (hcpos (torusProjection x)) (hJpos (torusProjection x))).ne'))
  have hsmooth : ContDiff ℝ ∞ (g ∘ torusProjection) := by
    have he : g ∘ torusProjection = (f₀ ∘ torusProjection) ∘ displacementLift ψ := by
      funext x
      change f₀ (displacementMap ψ (torusProjection x)) = f₀ (torusProjection (displacementLift ψ x))
      rw [displacementLift_descends]
    rw [he]
    exact hsmooth₀.comp hψ.lift
  have hgpos (x : Cell) : 0 < g x :=
    mul_pos (hfpos _) (Real.sqrt_pos_of_pos (div_pos (hcpos _) (hJpos _)))
  have hscalar (x : Cell) : J x * g (displacementMap χ x) ^ 2 = c x * f x ^ 2 := by
    change J x * f₀ (displacementMap ψ (displacementMap χ x)) ^ 2 = _
    rw [hinv, show f₀ x = f x * Real.sqrt (c x / J x) from rfl, mul_pow,
      Real.sq_sqrt (div_nonneg (hcpos x).le (hJpos x).le)]
    field_simp [(hJpos x).ne']
  exact weightedAxialProduct_omitted_in_open_of_optical_chart χ ψ hχ hψ hl hr J a c b f g κ C
    hJac hmat hb hC hoptical hscalar hCsym hrefSmooth hrefInv α hα hrefEll hsmooth hgpos E U ho hne

end PeriodicAcoustic
