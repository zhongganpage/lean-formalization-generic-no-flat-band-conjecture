import PeriodicAcoustic.Class70StretchedAnalyticBudget
import PeriodicAcoustic.Class70NormalizedEllipticity
import PeriodicAcoustic.Class70GaugeRealRestriction

/-! The complex inverse shear and principal perturbation agree with the
actual stretched coordinate change on the real torus. -/

noncomputable section

open Matrix UnitAddTorus Set
open scoped BigOperators

namespace PeriodicAcoustic.Class70

theorem inverseStretchedShear_lattice_add
    (ψ : Fin 2 → ℂ → ℂ) (d : ℝ) (w : Fin 3 → ℝ)
    (hψ : ∀ i t, |t.im| < w 0 → ∀ n : ℤ, ψ i (t+(n : ℂ)) = ψ i t)
    (z : Fin 3 → ℂ) (n : Fin 3 → ℤ) (hz : z ∈ coordinateStrip w) :
    inverseStretchedShear ψ d (z+(fun i => (n i : ℂ))) =
      inverseStretchedShear ψ d z+(fun i => (n i : ℂ)) := by
  funext i
  refine Fin.cases rfl (fun j => ?_) i
  change z j.succ+(n j.succ : ℂ)-(d : ℂ)*ψ j (z 0+(n 0 : ℂ)) =
    z j.succ-(d : ℂ)*ψ j (z 0)+(n j.succ : ℂ)
  rw [hψ j _ (hz 0)]
  ring

theorem inverseStretchedShear_agrees_real
    (ψ : Fin 2 → ℂ → ℂ) (ψreal : Fin 2 → UnitAddCircle → ℝ)
    (hψ : ∀ j (t : ℝ), ψ j t = (ψreal j t : ℂ))
    (d : ℝ) (x : Phase) :
    inverseStretchedShear ψ d (complexPhasePoint x) =
      complexPhasePoint (displacementLift (stretchedLayeredDisplacement ψreal (-d)) x) := by
  funext i
  refine Fin.cases ?_ (fun j => ?_) i
  · simp only [inverseStretchedShear,Fin.cases_zero,complexPhasePoint,displacementLift,
      stretchedLayeredDisplacement,add_zero]
  · simp only [inverseStretchedShear,Fin.cases_succ,complexPhasePoint,displacementLift,
      stretchedLayeredDisplacement,hψ,torusProjection,Complex.ofReal_add,Complex.ofReal_mul,
      Complex.ofReal_neg,neg_mul,sub_eq_add_neg]

theorem normalizedStretchedPerturbation_lattice_add
    (α : (Fin 3 → ℂ) → ℂ) (J R : (Fin 3 → ℂ) → Matrix (Fin 3) (Fin 3) ℂ)
    (ψ : Fin 2 → ℂ → ℂ) (d ν : ℝ) (w v : Fin 3 → ℝ)
    (hψ : ∀ i t, |t.im| < w 0 → ∀ n : ℤ, ψ i (t+(n : ℂ)) = ψ i t)
    (hMap : MapsTo (inverseStretchedShear ψ d) (coordinateStrip w) (coordinateStrip v))
    (hα : ∀ z (n : Fin 3 → ℤ), z ∈ coordinateStrip v →
      α (z+(fun i => (n i : ℂ))) = α z)
    (hJ : ∀ z (n : Fin 3 → ℤ), z ∈ coordinateStrip v →
      J (z+(fun i => (n i : ℂ))) = J z)
    (hR : ∀ z (n : Fin 3 → ℤ), z ∈ coordinateStrip v →
      R (z+(fun i => (n i : ℂ))) = R z)
    (z : Fin 3 → ℂ) (n : Fin 3 → ℤ) (hz : z ∈ coordinateStrip w) :
    normalizedStretchedPerturbation α J R ψ d ν (z+(fun i => (n i : ℂ))) =
      normalizedStretchedPerturbation α J R ψ d ν z := by
  have hy := hMap hz
  simp only [normalizedStretchedPerturbation,inverseStretchedShear_lattice_add ψ d w hψ z n hz,
    hα _ n hy,hJ _ n hy,hR _ n hy]

theorem normalizedStretchedPerturbation_agrees_real
    (α : (Fin 3 → ℂ) → ℂ) (J R : (Fin 3 → ℂ) → Matrix (Fin 3) (Fin 3) ℂ)
    (ψ : Fin 2 → ℂ → ℂ) (αreal : Cell → ℝ) (areal : UnitAddCircle → ℝ)
    (vreal : UnitAddCircle → Fin 2 → ℝ) (ψreal : Fin 2 → UnitAddCircle → ℝ)
    (c : Fin 2 → ℝ) (d ν : ℝ) (Rreal : Field)
    (hψ : ∀ j (t : ℝ), ψ j t = (ψreal j t : ℂ))
    (hα : ∀ x : Phase, α (complexPhasePoint x) = (αreal (torusProjection x) : ℂ))
    (hJ : ∀ x : Phase, ∀ i j, J (complexPhasePoint x) i j =
      (layeredShearMatrix (fun k => c k-vreal (torusProjection x 0) k/areal (torusProjection x 0)) i j : ℂ))
    (hR : ∀ x : Phase, ∀ i j, R (complexPhasePoint x) i j = (Rreal (torusProjection x) i j : ℂ))
    (x : Phase) (i j : Fin 3) :
    normalizedStretchedPerturbation α J R ψ d ν (complexPhasePoint x) i j =
      (normalizedLayeredCorrection αreal areal vreal ψreal c d ν Rreal (torusProjection x) i j : ℂ) := by
  let y := displacementLift (stretchedLayeredDisplacement ψreal (-d)) x
  let Jy := layeredShearMatrix (fun k => c k-vreal (torusProjection y 0) k/areal (torusProjection y 0))
  let Ry := Matrix.of (Rreal (torusProjection y))
  have hy : torusProjection y =
      displacementMap (stretchedLayeredDisplacement ψreal (-d)) (torusProjection x) :=
    displacementLift_descends _ _
  have hJy (k l : Fin 3) : J (complexPhasePoint y) k l = (Jy k l : ℂ) := hJ y k l
  have hRy (k l : Fin 3) : R (complexPhasePoint y) k l = (Ry k l : ℂ) := hR y k l
  have hSingle (k l : Fin 3) : (Matrix.single 0 0 (1 : ℂ) : Matrix (Fin 3) (Fin 3) ℂ) k l =
      ((Matrix.single 0 0 (1 : ℝ) : Matrix (Fin 3) (Fin 3) ℝ) k l : ℂ) := by
    simp only [Matrix.single,Matrix.of_apply]
    split <;> simp only [Complex.ofReal_one,Complex.ofReal_zero]
  unfold normalizedStretchedPerturbation normalizedLayeredCorrection
  rw [inverseStretchedShear_agrees_real ψ ψreal hψ d x,← hy]
  change (((α (complexPhasePoint y)+(ν : ℂ))⁻¹) • (J (complexPhasePoint y) *
      (R (complexPhasePoint y)-(ν : ℂ) • Matrix.single 0 0 1)*(J (complexPhasePoint y)).transpose)
       : Matrix (Fin 3) (Fin 3) ℂ) i j =
    ((((αreal (torusProjection y)+ν)⁻¹) • (Jy*(Ry-ν • Matrix.single 0 0 1)*Jy.transpose)
        : Matrix (Fin 3) (Fin 3) ℝ) i j : ℂ)
  simp only [Matrix.smul_apply,Matrix.mul_apply,Matrix.transpose_apply,Matrix.sub_apply,smul_eq_mul,
    hα,hJy,hRy,hSingle]
  push_cast
  rfl

end PeriodicAcoustic.Class70
