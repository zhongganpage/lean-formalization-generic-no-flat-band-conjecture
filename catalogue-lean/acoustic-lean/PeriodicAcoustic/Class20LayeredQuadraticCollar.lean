import PeriodicAcoustic.Class20PeriodicSymbolCollar
import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.Analytic.Linear
import Mathlib.Analysis.Complex.Schwarz

/-! The literal quadratic symbol of a two-dimensional transverse
matrix, its complex collar and its uniform axial derivative bound. -/

noncomputable section

open Set Metric

namespace PeriodicAcoustic.Class20

abbrev LayeredMomentum := Fin 2 → ℂ

/-- The literal transverse symbol used in the axial Riccati equation. -/
def layeredQuadratic (G : ℂ → Fin 2 → Fin 2 → ℂ) (x : ℂ × LayeredMomentum) : ℂ :=
  ∑ i, ∑ j, x.2 i * G x.1 i j * x.2 j

def layeredAxialStrip (ε : ℝ) : Set ℂ := {s | |s.im| < ε}

private theorem isOpen_layeredAxialStrip (ε : ℝ) : IsOpen (layeredAxialStrip ε) :=
  isOpen_lt Complex.continuous_im.abs continuous_const

private theorem mem_layeredAxialStrip_shift {ε : ℝ} (x : ℂ × LayeredMomentum)
    (hx : x.1 ∈ layeredAxialStrip ε) (s : ℝ) :
    (x+(s : ℂ) • axialUnit).1 ∈ layeredAxialStrip ε := by
  change |x.1.im| < ε at hx
  change |(x.1+(s : ℂ)*1).im| < ε
  simpa only [mul_one,Complex.add_im,Complex.ofReal_im,add_zero] using hx

theorem analyticOnNhd_layeredQuadratic {G : ℂ → Fin 2 → Fin 2 → ℂ} {ε : ℝ}
    (hG : ∀ i j, AnalyticOnNhd ℂ (fun s => G s i j) (layeredAxialStrip ε)) :
    AnalyticOnNhd ℂ (layeredQuadratic G)
      (Prod.fst ⁻¹' layeredAxialStrip ε : Set (ℂ × LayeredMomentum)) := by
  intro x hx
  have hTime : AnalyticAt ℂ (fun p : ℂ × LayeredMomentum => p.1) x := analyticAt_fst
  have hSpace (i : Fin 2) : AnalyticAt ℂ (fun p : ℂ × LayeredMomentum => p.2 i) x := by
    have hp := (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 2 => ℂ) i).analyticAt x.2
    exact hp.comp analyticAt_snd
  let F (i j : Fin 2) (p : ℂ × LayeredMomentum) := p.2 i*G p.1 i j*p.2 j
  have hF (i j : Fin 2) : AnalyticAt ℂ (F i j) x := by
    have hEntry : AnalyticAt ℂ (fun p : ℂ × LayeredMomentum => G p.1 i j) x :=
      (hG i j x.1 hx).comp hTime
    exact ((hSpace i).mul hEntry).mul (hSpace j)
  have hSum (i : Fin 2) : AnalyticAt ℂ (∑ j, F i j) x :=
    Finset.analyticAt_sum Finset.univ (fun j _ => hF i j)
  have hAll : AnalyticAt ℂ (∑ i, ∑ j, F i j) x :=
    Finset.analyticAt_sum Finset.univ (fun i _ => hSum i)
  have he : (∑ i, ∑ j, F i j) = layeredQuadratic G := by
    funext p
    simp only [F,Finset.sum_apply,layeredQuadratic]
  rw [← he]
  exact hAll

theorem periodic_layeredQuadratic {G : ℂ → Fin 2 → Fin 2 → ℂ}
    (hG : Function.Periodic G 1) :
    Function.Periodic (layeredQuadratic G) axialUnit := by
  intro x
  change (∑ i, ∑ j, (x.2+0) i*G (x.1+1) i j*(x.2+0) j) =
    ∑ i, ∑ j, x.2 i*G x.1 i j*x.2 j
  rw [add_zero,hG x.1]

/-- The analytic periodic matrix symbol admits uniform positive real
part, sup norm and axial-derivative bounds on a single complex collar. -/
theorem exists_layeredQuadraticCollar {K : Set LayeredMomentum} (hK : IsCompact K)
    {G : ℂ → Fin 2 → Fin 2 → ℂ} {ε a : ℝ} (hε : 0 < ε) (ha : 0 < a)
    (hG : ∀ i j, AnalyticOnNhd ℂ (fun s => G s i j) (layeredAxialStrip ε))
    (hGP : Function.Periodic G 1)
    (hPositive : ∀ t ∈ Icc (0 : ℝ) 1, ∀ z ∈ K, a ≤ (layeredQuadratic G ((t : ℂ), z)).re) :
    ∃ δ B M : ℝ, 0 < δ ∧ 0 ≤ B ∧ 0 < M ∧
      AnalyticOnNhd ℂ (layeredQuadratic G) (periodicSymbolNeighborhood δ K) ∧
      ∀ x ∈ periodicSymbolNeighborhood δ K,
        a/2 ≤ (layeredQuadratic G x).re ∧ ‖layeredQuadratic G x‖ ≤ B ∧
          ‖fderiv ℂ (layeredQuadratic G) x axialUnit‖ ≤ M := by
  let S : Set (ℂ × LayeredMomentum) := Prod.fst ⁻¹' layeredAxialStrip ε
  let q := layeredQuadratic G
  have hS : IsOpen S := continuous_fst.isOpen_preimage _ (isOpen_layeredAxialStrip ε)
  have hShift (x : ℂ × LayeredMomentum) (hx : x ∈ S) (s : ℝ) :
      x+(s : ℂ) • axialUnit ∈ S := mem_layeredAxialStrip_shift x hx s
  have hQ : AnalyticOnNhd ℂ q S := analyticOnNhd_layeredQuadratic hG
  have hCore (t : ℝ) (_ : t ∈ Icc (0 : ℝ) 1) (z : LayeredMomentum) (_ : z ∈ K) :
      ((t : ℂ), z) ∈ S := by
    change |(t : ℂ).im| < ε
    simpa only [Complex.ofReal_im,abs_zero] using hε
  obtain ⟨ρ,B,hρ,hB,hρS,hNorm⟩ := exists_periodicSymbolNeighborhood hK hS hShift
    hQ.differentiableOn.continuousOn (periodic_layeredQuadratic hGP) ha hCore hPositive
  let δ := ρ/2
  have hδ : 0 < δ := by dsimp [δ]; positivity
  have hSmall (x : ℂ × LayeredMomentum) (hx : x ∈ periodicSymbolNeighborhood δ K) :
      ball x δ ⊆ periodicSymbolNeighborhood ρ K := by
    obtain ⟨z,hz,hxz⟩ := mem_thickening_iff.mp hx
    intro y hy
    refine mem_thickening_iff.mpr ⟨z,hz,?_⟩
    have hh := dist_triangle y x z
    have hyx := mem_ball.mp hy
    dsimp [δ] at hxz hyx
    linarith
  have hUnit : ‖(axialUnit : ℂ × LayeredMomentum)‖ = 1 := by
    simp [axialUnit,Prod.norm_def]
  refine ⟨δ,B,(2*B)/δ+1,hδ,hB,by positivity,
    hQ.mono (fun x hx => hρS (hSmall x hx (mem_ball_self hδ))), fun x hx => ?_⟩
  have hxρ := hSmall x hx (mem_ball_self hδ)
  refine ⟨(hNorm x hxρ).1,(hNorm x hxρ).2,?_⟩
  have hDifferentiable : DifferentiableOn ℂ q (ball x δ) :=
    hQ.differentiableOn.mono ((hSmall x hx).trans hρS)
  have hMap : MapsTo q (ball x δ) (closedBall (q x) (2*B)) := by
    intro y hy
    rw [mem_closedBall,dist_eq_norm]
    have hyB : ‖q y‖ ≤ B := (hNorm y (hSmall x hx hy)).2
    have hxB : ‖q x‖ ≤ B := (hNorm x hxρ).2
    exact (norm_sub_le _ _).trans ((add_le_add hyB hxB).trans_eq (by ring))
  have hCauchy := Complex.norm_fderiv_le_div_of_mapsTo_ball hDifferentiable hMap hδ
  calc
    ‖fderiv ℂ q x axialUnit‖ ≤ ‖fderiv ℂ q x‖ * ‖(axialUnit : ℂ × LayeredMomentum)‖ :=
      (fderiv ℂ q x).le_opNorm _
    _ = ‖fderiv ℂ q x‖ := by rw [hUnit,mul_one]
    _ ≤ (2*B)/δ := hCauchy
    _ ≤ (2*B)/δ+1 := by linarith

end PeriodicAcoustic.Class20
