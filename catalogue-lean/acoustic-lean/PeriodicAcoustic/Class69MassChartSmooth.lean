import PeriodicAcoustic.Class69MassChartJacobian
import PeriodicAcoustic.Class42WoundRateIntegral

/-! Joint smoothness for the exact triangular primitives. -/

noncomputable section

open MeasureTheory
open scoped ContDiff

namespace PeriodicAcoustic.Class69

open Class42

theorem verticalMass_contDiff {ρ : ℝ → ℝ → ℝ → ℝ}
    (hρ : ContDiff ℝ ∞ (fun p : (ℝ × ℝ) × ℝ => ρ p.1.1 p.1.2 p.2)) :
    ContDiff ℝ ∞ (fun p : ℝ × ℝ => verticalMass ρ p.1 p.2) :=
  contDiff_infty.mpr fun n =>
    contDiff_parameterIntervalIntegral n _ (contDiff_infty.mp hρ n) 0 1

theorem axialMass_contDiff {ρ : ℝ → ℝ → ℝ → ℝ}
    (hρ : ContDiff ℝ ∞ (fun p : (ℝ × ℝ) × ℝ => ρ p.1.1 p.1.2 p.2)) :
    ContDiff ℝ ∞ (axialMass ρ) :=
  contDiff_infty.mpr fun n =>
    contDiff_parameterIntervalIntegral n _ (contDiff_infty.mp (verticalMass_contDiff hρ) n) 0 1

theorem triangularMassChart_coordinateMap_contDiff {ρ : ℝ → ℝ → ℝ → ℝ}
    (C : TriangularMassChart ρ)
    (hρ : ContDiff ℝ ∞ (fun p : (ℝ × ℝ) × ℝ => ρ p.1.1 p.1.2 p.2))
    (hpos : ∀ t x y, 0 < ρ t x y) :
    ContDiff ℝ ∞ C.coordinateMap := by
  have hm := verticalMass_contDiff hρ
  have hM := axialMass_contDiff hρ
  have hSlice (t x : ℝ) : Continuous (ρ t x) :=
    hρ.continuous.comp ((continuous_const : Continuous (fun _ : ℝ => (t,x))).prodMk continuous_id)
  have hmpos (t x : ℝ) := verticalMass_pos ρ hSlice hpos t x
  have hMpos (t : ℝ) := axialMass_pos ρ hSlice
    (fun t => hm.continuous.comp (continuous_const.prodMk continuous_id)) hpos t
  have hIh := contDiff_parameterIntervalIntegral_to _ hm
  have hIv := contDiff_parameterIntervalIntegral_to _ hρ
  have hHorizontal : ContDiff ℝ ∞ (fun p : ℝ × ℝ =>
      (∫ s in (0:ℝ)..p.2, verticalMass ρ p.1 s) / axialMass ρ p.1) :=
    hIh.div (hM.comp contDiff_fst) (fun p => (hMpos p.1).ne')
  have hVertical : ContDiff ℝ ∞ (fun p : (ℝ × ℝ) × ℝ =>
      (∫ s in (0:ℝ)..p.2, ρ p.1.1 p.1.2 s) / verticalMass ρ p.1.1 p.1.2) :=
    hIv.div (hm.comp contDiff_fst) (fun p => (hmpos p.1.1 p.1.2).ne')
  rw [contDiff_pi]
  intro j
  fin_cases j
  · exact C.axial.forward_smooth.comp (contDiff_apply ℝ ℝ 0)
  · have he : (fun p : Fin 3 → ℝ => C.coordinateMap p 1) = fun p =>
        (∫ s in (0:ℝ)..p 1, verticalMass ρ (p 0) s) / axialMass ρ (p 0) :=
      funext fun p => congrArg (fun q : ℝ × ℝ × ℝ => q.2.1) (C.equiv_apply (p 0) (p 1) (p 2))
    change ContDiff ℝ ∞ (fun p : Fin 3 → ℝ => C.coordinateMap p 1)
    rw [he]
    exact hHorizontal.comp ((contDiff_apply ℝ ℝ 0).prodMk (contDiff_apply ℝ ℝ 1))
  · have he : (fun p : Fin 3 → ℝ => C.coordinateMap p 2) = fun p =>
        (∫ s in (0:ℝ)..p 2, ρ (p 0) (p 1) s) / verticalMass ρ (p 0) (p 1) :=
      funext fun p => congrArg (fun q : ℝ × ℝ × ℝ => q.2.2) (C.equiv_apply (p 0) (p 1) (p 2))
    change ContDiff ℝ ∞ (fun p : Fin 3 → ℝ => C.coordinateMap p 2)
    rw [he]
    exact hVertical.comp (((contDiff_apply ℝ ℝ 0).prodMk (contDiff_apply ℝ ℝ 1)).prodMk
      (contDiff_apply ℝ ℝ 2))

/-- The source chart can be made from a jointly smooth positive density. -/
def triangularMassChartOfSmooth (ρ : ℝ → ℝ → ℝ → ℝ)
    (hρ : ContDiff ℝ ∞ (fun p : (ℝ × ℝ) × ℝ => ρ p.1.1 p.1.2 p.2))
    (hpos : ∀ t x y, 0 < ρ t x y)
    (ht : ∀ x y, Function.Periodic (fun t => ρ t x y) 1)
    (hx : ∀ t y, Function.Periodic (fun x => ρ t x y) 1)
    (hy : ∀ t x, Function.Periodic (ρ t x) 1)
    (hnormal : (∫ t in (0:ℝ)..1, axialMass ρ t) = 1) :
    TriangularMassChart ρ :=
  triangularMassChart ρ
    (fun t x => hρ.comp ((contDiff_const : ContDiff ℝ ∞ (fun _ : ℝ => (t,x))).prodMk contDiff_id))
    (fun t => (verticalMass_contDiff hρ).comp
      ((contDiff_const : ContDiff ℝ ∞ (fun _ : ℝ => t)).prodMk contDiff_id))
    (axialMass_contDiff hρ) hpos ht hx hy hnormal

end PeriodicAcoustic.Class69

