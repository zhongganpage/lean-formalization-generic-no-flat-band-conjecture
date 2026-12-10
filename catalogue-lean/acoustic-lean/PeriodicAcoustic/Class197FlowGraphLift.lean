import PeriodicAcoustic.FourierChartPullback

/-! Lift a strongly continuous family of chart pullbacks through the H¹ graph. -/

noncomputable section

open Set Filter
open scoped Interval Topology

namespace PeriodicAcoustic.Class197

/-- The character chain rule gives a strongly continuous form-domain lift.
The common bound on the value and each Jacobian multiplier yields a uniform
operator norm on the return interval. -/
theorem exists_flow_graphLift (k : Phase) (T L : ℝ) (hL : 0 ≤ L)
    (P : ℝ → CellL2 →L[ℂ] CellL2)
    (D : ℝ → Fin 3 → Fin 3 → CellL2 →L[ℂ] CellL2)
    (hChain : ∀ a, ChainOnCharacters k k (P a) (D a))
    (hP : ∀ u, Continuous (fun a => P a u))
    (hD : ∀ p i u, Continuous (fun a => D a p i u))
    (hPNorm : ∀ a ∈ Ι (0:ℝ) T, ‖P a‖ ≤ L)
    (hDNorm : ∀ a ∈ Ι (0:ℝ) T, ∀ p i, ‖D a p i‖ ≤ L) :
    ∃ G : ℝ → formGraph k →L[ℂ] formGraph k,
      (∀ a u, formGraphValue k (G a u) = P a (formGraphValue k u)) ∧
      (∀ a u p, formGraphGrad k p (G a u) = ∑ i, D a p i (formGraphGrad k i u)) ∧
      (∀ u, Continuous (fun a => G a u)) ∧
      ∀ a ∈ Ι (0:ℝ) T, ‖G a‖ ≤ 6*L := by
  choose G hv hg using fun a => (hChain a).exists_graphMap
  refine ⟨G,hv,hg,?_,?_⟩
  · intro u
    apply continuous_iff_continuousAt.mpr
    intro a
    apply tendsto_subtype_rng.mpr
    let e := PiLp.continuousLinearEquiv 2 ℂ (fun _ : Option (Fin 3) => CellL2)
    have h : Tendsto (fun b => e (G b u : FormAmbient)) (𝓝 a) (𝓝 (e (G a u : FormAmbient))) := by
      apply tendsto_pi_nhds.mpr
      intro j
      cases j with
      | none =>
        change Tendsto (fun b => formGraphValue k (G b u)) (𝓝 a) (𝓝 (formGraphValue k (G a u)))
        simp_rw [hv]
        exact (hP (formGraphValue k u)).continuousAt
      | some j =>
        change Tendsto (fun b => formGraphGrad k j (G b u)) (𝓝 a) (𝓝 (formGraphGrad k j (G a u)))
        simp_rw [hg]
        exact (continuous_finsetSum _ (fun i _ => hD j i (formGraphGrad k i u))).continuousAt
    simpa only [Function.comp_def,e.symm_apply_apply] using (e.symm.continuous.tendsto _).comp h
  · intro a ha
    apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
    intro u
    have hC (j : Option (Fin 3)) : ‖(G a u : FormAmbient) j‖ ≤ (3*L)*‖u‖ := by
      cases j with
      | none =>
        change ‖formGraphValue k (G a u)‖ ≤ _
        rw [hv]
        have hu : ‖formGraphValue k u‖ ≤ ‖u‖ := PiLp.norm_apply_le u.1 none
        exact ((P a).le_opNorm _).trans (mul_le_mul (by linarith [hPNorm a ha]) hu (norm_nonneg _) (by positivity))
      | some p =>
        change ‖formGraphGrad k p (G a u)‖ ≤ _
        rw [hg]
        calc
          _ ≤ ∑ i : Fin 3, L*‖u‖ := (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => by
            have hu : ‖formGraphGrad k i u‖ ≤ ‖u‖ := PiLp.norm_apply_le u.1 (some i)
            exact ((D a p i).le_opNorm _).trans (mul_le_mul (hDNorm a ha p i) hu (norm_nonneg _) hL))
          _ = _ := by simp [nsmul_eq_mul]; ring
    apply le_of_sq_le_sq _ (by positivity)
    change ‖(G a u : FormAmbient)‖^2 ≤ (6*L*‖u‖)^2
    rw [PiLp.norm_sq_eq_of_L2]
    calc
      _ ≤ ∑ _ : Option (Fin 3), ((3*L)*‖u‖)^2 := Finset.sum_le_sum (fun j _ =>
        pow_le_pow_left₀ (norm_nonneg _) (hC j) _)
      _ = _ := by simp [nsmul_eq_mul]; ring

end PeriodicAcoustic.Class197
