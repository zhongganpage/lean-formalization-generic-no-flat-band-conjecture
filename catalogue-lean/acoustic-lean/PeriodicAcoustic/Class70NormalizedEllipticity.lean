import PeriodicAcoustic.Class70StretchedEllipticity
import PeriodicAcoustic.Class70StretchedGaugeTransfer
import PeriodicAcoustic.Class70SchurPositivity
import PeriodicAcoustic.Class69WeightedEllipticity

/-! The normalized layered reference has a uniform positive floor.
The physical normalized pencil retains half the stretched floor under
the explicit Schur-coordinate perturbation. -/

noncomputable section

open UnitAddTorus Matrix
open scoped BigOperators

namespace PeriodicAcoustic.Class70

open Class60

def normalizedLayeredReference (a : UnitAddCircle → ℝ)
    (v : UnitAddCircle → Fin 2 → ℝ) (G : UnitAddCircle → Fin 2 → Fin 2 → ℝ) (c : Fin 2 → ℝ) : Field :=
  fun x => layeredBlock 1 c (fun i j => transverseSchurShape (a (x 0)) (v (x 0)) (G (x 0)) i j+c i*c j)

theorem exists_realElliptic_normalizedLayeredReference (a : UnitAddCircle → ℝ)
    (v : UnitAddCircle → Fin 2 → ℝ) (G : UnitAddCircle → Fin 2 → Fin 2 → ℝ) (c : Fin 2 → ℝ)
    (ha : ∀ t, 0 < a t)
    (hA : Continuous a) (hV : ∀ i, Continuous (fun t => v t i))
    (hG : ∀ i j, Continuous (fun t => G t i j))
    (hB : ∀ t (z : Fin 3 → ℝ), z ≠ 0 →
      0 < ∑ i, ∑ j, layeredBlock (a t) (v t) (G t) i j*(z i*z j)) :
    ∃ b > 0, RealElliptic (normalizedLayeredReference a v G c) b := by
  apply Class69.exists_realElliptic_of_positive_continuous_field
  · intro i j
    refine Fin.cases ?_ (fun i => ?_) i <;> refine Fin.cases ?_ (fun j => ?_) j
    · exact continuous_const
    · exact continuous_const
    · exact continuous_const
    · have haC : Continuous (fun x : Cell => a (x 0)) := hA.comp (continuous_apply 0)
      have hvC (k : Fin 2) : Continuous (fun x : Cell => v (x 0) k) := (hV k).comp (continuous_apply 0)
      have hgC : Continuous (fun x : Cell => G (x 0) i j) := (hG i j).comp (continuous_apply 0)
      have ha₀ (x : Cell) : a (x 0) ≠ 0 := (ha _).ne'
      exact (((hgC.sub (((hvC i).mul (hvC j)).div haC ha₀)).div haC ha₀).add continuous_const)
  · intro x z hz
    let M := transverseSchurShape (a (x 0)) (v (x 0)) (G (x 0))
    let y := Fin.tail z
    let t := z 0
    let C := ∑ i, c i*y i
    have hVec : layeredVector t y = z := by
      funext i
      exact Fin.cases rfl (fun _ => rfl) i
    have hSquare : transverseBilinear (fun i j => M i j+c i*c j) y y =
        transverseBilinear M y y+C^2 := by
      simp only [transverseBilinear,C,Fin.sum_univ_two]
      ring
    change 0 < ∑ i, ∑ j, layeredBlock 1 c (fun i j => M i j+c i*c j) i j*(z i*z j)
    rw [← hVec,layeredBlock_quadratic,hSquare]
    change 0 < 1*t^2+2*t*C+(transverseBilinear M y y+C^2)
    have hQ : 1*t^2+2*t*C+(transverseBilinear M y y+C^2) =
        (t+C)^2+transverseBilinear M y y := by ring
    rw [hQ]
    by_cases hy : y = 0
    · have ht : t ≠ 0 := by
        intro h
        apply hz
        rw [← hVec,h,hy]
        funext i
        exact Fin.cases rfl (fun _ => rfl) i
      have hC₀ : C = 0 := by simp [C,hy]
      simpa [hC₀,hy,transverseBilinear] using sq_pos_of_ne_zero ht
    · have hM := transverseSchurShape_positive (a (x 0)) (v (x 0)) (G (x 0))
        (ha _) (hB _) y hy
      exact add_pos_of_nonneg_of_pos (sq_nonneg _) hM

def normalizedLayeredCorrection (α : Cell → ℝ)
    (a : UnitAddCircle → ℝ) (v : UnitAddCircle → Fin 2 → ℝ)
    (ψ : Fin 2 → UnitAddCircle → ℝ) (c : Fin 2 → ℝ) (d ν : ℝ) (R : Field) : Field :=
  fun x i j =>
    let y := displacementMap (stretchedLayeredDisplacement ψ (-d)) x
    let J := layeredShearMatrix (fun j => c j-v (y 0) j/a (y 0))
    let U : Matrix (Fin 3) (Fin 3) ℝ :=
      (α y+ν)⁻¹ • (J*(Matrix.of (R y)-ν • Matrix.single 0 0 1)*J.transpose)
    U i j

theorem stretchedLayeredNormalizedField_realElliptic_of_bounded_correction
    (α : Cell → ℝ) (a : UnitAddCircle → ℝ)
    (v : UnitAddCircle → Fin 2 → ℝ) (G : UnitAddCircle → Fin 2 → Fin 2 → ℝ)
    (ψ : Fin 2 → UnitAddCircle → ℝ) (c : Fin 2 → ℝ) (d ν b ε : ℝ) (R : Field)
    (hd : 0 < d) (hd₁ : d ≤ 1) (hb : 0 < b) (hε : 0 ≤ ε) (hSmall : ε ≤ b/6)
    (ha : ∀ t, a t ≠ 0) (hα : ∀ x, α x+ν ≠ 0)
    (hSlope : ∀ (j : Fin 2) (y : Cell),
      realCoordinateDeriv 0 (fun z : Cell => ψ j (z 0)) y = c j-v (y 0) j/a (y 0))
    (hRef : RealElliptic (normalizedLayeredReference a v G c) b)
    (hError : ∀ x i j, |normalizedLayeredCorrection α a v ψ c d ν R x i j| ≤ ε) :
    RealElliptic (stretchedLayeredNormalizedField α ψ d ν
      (stretchedLayeredMatchedField α a v G d ν R)) ((b/2)*d^2) := by
  let B := normalizedLayeredReference a v G c
  let U := normalizedLayeredCorrection α a v ψ c d ν R
  have hField : stretchedLayeredNormalizedField α ψ d ν (stretchedLayeredMatchedField α a v G d ν R) =
      stretchedTensorField d (fun x i j => B x i j+U x i j) := by
    funext x i j
    have h := stretchedLayeredNormalizedField_eq_reference_add α a v G ψ c d ν R ha hα hSlope x
    change Matrix.of (stretchedLayeredNormalizedField α ψ d ν
      (stretchedLayeredMatchedField α a v G d ν R) x) i j =
      (transverseStretch d*(Matrix.of (B x)+Matrix.of (U x))*transverseStretch d) i j
    exact congrArg (fun M : Matrix (Fin 3) (Fin 3) ℝ => M i j) h
  have hHalf : b/2 ≤ b-3*ε := by linarith only [hSmall]
  rw [hField]
  have h := realElliptic_stretchedTensorField_of_entry_bound B U d b ε hd.le hd₁ hε
    ((by positivity : 0 ≤ b/2).trans hHalf) hRef hError
  intro x z
  exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hHalf (sq_nonneg d))
    (Finset.sum_nonneg fun i _ => sq_nonneg (z i))).trans (h x z)

end PeriodicAcoustic.Class70
