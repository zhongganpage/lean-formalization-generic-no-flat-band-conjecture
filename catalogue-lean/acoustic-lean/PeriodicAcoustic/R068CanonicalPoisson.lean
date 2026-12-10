import Mathlib.Analysis.Calculus.VectorField
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Tactic.Ring

/-! The local canonical bracket in two coordinates, with the frequency
derivative first. These statements use the actual Fréchet derivative. -/

noncomputable section

namespace PeriodicAcoustic.Remark068

abbrev LocalPlane := ℝ × ℝ
abbrev LocalPhase := LocalPlane × LocalPlane

def canonicalPoisson {K : Type*} [NormedCommRing K] [NormedAlgebra ℝ K]
    (F G : LocalPhase → K) (w : LocalPhase) : K :=
  fderiv ℝ F w (0,(1,0)) * fderiv ℝ G w ((1,0),0) -
  fderiv ℝ F w ((1,0),0) * fderiv ℝ G w (0,(1,0)) +
  fderiv ℝ F w (0,(0,1)) * fderiv ℝ G w ((0,1),0) -
  fderiv ℝ F w ((0,1),0) * fderiv ℝ G w (0,(0,1))

theorem canonicalPoisson_swap {K : Type*} [NormedCommRing K] [NormedAlgebra ℝ K]
    (F G : LocalPhase → K) (w : LocalPhase) :
    canonicalPoisson F G w = -canonicalPoisson G F w := by
  unfold canonicalPoisson
  ring

theorem canonicalPoisson_mul_right {K : Type*} [NormedCommRing K] [NormedAlgebra ℝ K]
    {F G H : LocalPhase → K} {w : LocalPhase} (hG : DifferentiableAt ℝ G w)
    (hH : DifferentiableAt ℝ H w) :
    canonicalPoisson F (G*H) w = G w * canonicalPoisson F H w + H w * canonicalPoisson F G w := by
  unfold canonicalPoisson
  rw [fderiv_mul hG hH]
  simp only [add_apply, smul_eq_mul, smul_apply]
  ring

theorem canonicalPoisson_sq_right {K : Type*} [NormedCommRing K] [NormedAlgebra ℝ K]
    {F G : LocalPhase → K} {w : LocalPhase} (hG : DifferentiableAt ℝ G w) :
    canonicalPoisson F (fun z => G z^2) w = 2*G w*canonicalPoisson F G w := by
  simp only [pow_two]
  change canonicalPoisson F (G*G) w = _
  rw [canonicalPoisson_mul_right hG hG]
  ring

theorem canonicalPoisson_sq_sq {K : Type*} [NormedCommRing K] [NormedAlgebra ℝ K]
    {F G : LocalPhase → K} {w : LocalPhase} (hF : DifferentiableAt ℝ F w)
    (hG : DifferentiableAt ℝ G w) :
    canonicalPoisson (fun z => F z^2) (fun z => G z^2) w =
      4*F w*G w*canonicalPoisson F G w := by
  calc
    _ = 2*G w * (- canonicalPoisson G (fun z => F z^2) w) := by
      rw [canonicalPoisson_sq_right hG, canonicalPoisson_swap (fun z => F z^2) G]
    _ = _ := by
      rw [canonicalPoisson_sq_right hF, canonicalPoisson_swap G F]
      ring

def linearMomentum (V : LocalPlane → LocalPlane) (w : LocalPhase) : ℝ :=
  (V w.1).1 * w.2.1 + (V w.1).2 * w.2.2

theorem differentiableAt_linearMomentum {V : LocalPlane → LocalPlane} {w : LocalPhase}
    (hV : DifferentiableAt ℝ V w.1) : DifferentiableAt ℝ (linearMomentum V) w := by
  unfold linearMomentum
  fun_prop

theorem linearMomentum_fderiv {V : LocalPlane → LocalPlane} {w : LocalPhase}
    (hV : DifferentiableAt ℝ V w.1) (d : LocalPhase) :
    fderiv ℝ (linearMomentum V) w d =
      (fderiv ℝ V w.1 d.1).1 * w.2.1 + (V w.1).1 * d.2.1 +
      ((fderiv ℝ V w.1 d.1).2 * w.2.2 + (V w.1).2 * d.2.2) := by
  let X := ContinuousLinearMap.fst ℝ LocalPlane LocalPlane
  let P := ContinuousLinearMap.snd ℝ LocalPlane LocalPlane
  let e := ContinuousLinearMap.fst ℝ ℝ ℝ
  let f := ContinuousLinearMap.snd ℝ ℝ ℝ
  have hX := hV.hasFDerivAt.comp w X.hasFDerivAt
  have hX₁ := e.hasFDerivAt.comp w hX
  have hX₂ := f.hasFDerivAt.comp w hX
  have hP₁ := e.hasFDerivAt.comp w P.hasFDerivAt
  have hP₂ := f.hasFDerivAt.comp w P.hasFDerivAt
  have h := (hX₁.mul hP₁).add (hX₂.mul hP₂)
  change HasFDerivAt (linearMomentum V) _ w at h
  rw [h.fderiv]
  simp only [add_apply, smul_apply, smul_eq_mul, ContinuousLinearMap.comp_apply]
  change (V w.1).1 * d.2.1 + w.2.1 * (fderiv ℝ V w.1 d.1).1 +
    ((V w.1).2 * d.2.2 + w.2.2 * (fderiv ℝ V w.1 d.1).2) = _
  ring

private theorem coordinate_map (L : LocalPlane →L[ℝ] LocalPlane) (v : LocalPlane) :
    L v = v.1 • L (1,0) + v.2 • L (0,1) := by
  rw [← map_smul, ← map_smul, ← map_add]
  congr 1
  ext <;> simp

/-- Bracketing two momentum-linear Hamiltonians gives the momentum-linear
Hamiltonian of the actual vector-field Lie bracket. -/
theorem canonicalPoisson_linearMomentum {V W : LocalPlane → LocalPlane} {x p : LocalPlane}
    (hV : DifferentiableAt ℝ V x) (hW : DifferentiableAt ℝ W x) :
    canonicalPoisson (linearMomentum V) (linearMomentum W) (x,p) =
      linearMomentum (VectorField.lieBracket ℝ V W) (x,p) := by
  unfold canonicalPoisson
  simp only [linearMomentum_fderiv (w := (x,p)) hV, linearMomentum_fderiv (w := (x,p)) hW,
    map_zero,
    Prod.fst_zero, Prod.snd_zero, zero_mul, mul_zero, zero_add, add_zero, mul_one]
  unfold linearMomentum
  simp only [VectorField.lieBracket, Prod.fst_sub, Prod.snd_sub]
  rw [coordinate_map (fderiv ℝ W x) (V x),coordinate_map (fderiv ℝ V x) (W x)]
  have hfst (r : ℝ) (v : LocalPlane) : (r • v).1 = r * v.1 := rfl
  have hsnd (r : ℝ) (v : LocalPlane) : (r • v).2 = r * v.2 := rfl
  simp only [Prod.fst_add, Prod.snd_add, hfst, hsnd]
  ring

theorem canonicalPoisson_momentum_basis_commute {V W : LocalPlane → LocalPlane} {x : LocalPlane}
    (hV : DifferentiableAt ℝ V x) (hW : DifferentiableAt ℝ W x)
    (h₁ : canonicalPoisson (linearMomentum V) (linearMomentum W) (x,(1,0)) = 0)
    (h₂ : canonicalPoisson (linearMomentum V) (linearMomentum W) (x,(0,1)) = 0) :
    VectorField.lieBracket ℝ V W x = 0 := by
  rw [canonicalPoisson_linearMomentum hV hW] at h₁ h₂
  ext
  · simpa [linearMomentum] using h₁
  · simpa [linearMomentum] using h₂

end PeriodicAcoustic.Remark068
