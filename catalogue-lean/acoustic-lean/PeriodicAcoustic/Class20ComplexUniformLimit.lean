import Mathlib.Analysis.Complex.Schwarz
import Mathlib.Analysis.Calculus.UniformLimitsDeriv

/-! Uniform limits preserve joint complex differentiability on open
sets in a complex normed space. -/

open Filter Metric Set
open scoped Topology

namespace PeriodicAcoustic.Class20

/-- A local Schwarz estimate makes the derivatives uniformly Cauchy
on smaller balls, in the full Fréchet operator norm. -/
theorem differentiableOn_of_tendstoUniformlyOn_complex
    {H : Type*} [NormedAddCommGroup H] [NormedSpace ℂ H]
    {U : Set H} (hU : IsOpen U) {F : ℕ → H → ℂ} {f : H → ℂ}
    (hF : ∀ n, DifferentiableOn ℂ (F n) U)
    (hL : TendstoUniformlyOn F f atTop U) :
    DifferentiableOn ℂ f U := by
  intro x hx
  obtain ⟨R,hR,hRU⟩ := Metric.isOpen_iff.mp hU x hx
  let r := R/2
  have hr : 0 < r := half_pos hR
  have hsub {y : H} (hy : y ∈ ball x r) : ball y r ⊆ U := by
    intro z hz
    apply hRU
    rw [mem_ball] at hy hz ⊢
    have hTri := dist_triangle z y x
    dsimp [r] at hy hz
    linarith
  have hSmall : ball x r ⊆ U := hsub (mem_ball_self hr)
  have hDist : UniformCauchySeqOn F atTop U := hL.uniformCauchySeqOn
  let G (n : ℕ) (y : H) := fderiv ℂ (F n) y
  have hGC : UniformCauchySeqOn G atTop (ball x r) := by
    rw [Metric.uniformCauchySeqOn_iff]
    intro ε hε
    let δ := ε*r/4
    have hδ : 0 < δ := by dsimp [δ]; positivity
    obtain ⟨N,hN⟩ := (Metric.uniformCauchySeqOn_iff.mp hDist) δ hδ
    refine ⟨N,fun m hm n hn y hy => ?_⟩
    let g (z : H) := F m z - F n z
    have hg : DifferentiableOn ℂ g (ball y r) :=
      ((hF m).sub (hF n)).mono (hsub hy)
    have hMap : MapsTo g (ball y r) (closedBall (g y) (2*δ)) := by
      intro z hz
      have hZ : dist (g z) 0 < δ := by
        simpa only [g,dist_eq_norm,sub_zero] using hN m hm n hn z (hsub hy hz)
      have hY : dist 0 (g y) < δ := by
        simpa only [g,dist_eq_norm,zero_sub,norm_neg] using hN m hm n hn y (hSmall hy)
      rw [mem_closedBall]
      have hTri := dist_triangle (g z) 0 (g y)
      linarith
    have hB := Complex.norm_fderiv_le_div_of_mapsTo_ball hg hMap hr
    have hDeriv : fderiv ℂ g y = G m y - G n y :=
      (((hF m y (hSmall hy)).differentiableAt (hU.mem_nhds (hSmall hy))).hasFDerivAt.sub
        ((hF n y (hSmall hy)).differentiableAt (hU.mem_nhds (hSmall hy))).hasFDerivAt).fderiv
    rw [dist_eq_norm,← hDeriv]
    have hE : 2*δ/r = ε/2 := by dsimp [δ]; field_simp [hr.ne']; norm_num
    exact hB.trans_lt (by rw [hE]; exact half_lt_self hε)
  have hExists (y : H) : ∃ D : H →L[ℂ] ℂ, y ∈ ball x r →
      Tendsto (fun n => G n y) atTop (𝓝 D) := by
    by_cases hy : y ∈ ball x r
    · obtain ⟨D,hD⟩ := cauchySeq_tendsto_of_complete (hGC.cauchySeq hy)
      exact ⟨D,fun _ => hD⟩
    · exact ⟨0,fun hy' => (hy hy').elim⟩
  choose D hD using hExists
  have hGU := hGC.tendstoUniformlyOn_of_tendsto hD
  have hDeriv (n : ℕ) (y : H) (hy : y ∈ ball x r) :
      HasFDerivAt (F n) (G n y) y :=
    ((hF n y (hSmall hy)).differentiableAt (hU.mem_nhds (hSmall hy))).hasFDerivAt
  exact (hasFDerivAt_of_tendstoUniformlyOn isOpen_ball hGU hDeriv
    (fun y hy => hL.tendsto_at (hSmall hy)) (mem_ball_self hr)).differentiableAt.differentiableWithinAt

end PeriodicAcoustic.Class20