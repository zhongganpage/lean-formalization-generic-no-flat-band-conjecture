import PeriodicAcoustic.Class43TransverseRayleighAttainment

/-! Compactness of normalized minimizing sequences for an elliptic form. -/

noncomputable section

open Filter Set
open scoped InnerProductSpace Topology

namespace PeriodicAcoustic

theorem compact_ground_state_subsequence
    {H K : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
    (P : H →L[ℂ] H) (V : H →L[ℂ] K)
    (hVc : IsCompactOperator V) {d : ℝ} (hd : 0 < d) (hP : ComplexCoercive P d)
    {e : ℝ} (hLow : ∀ z : H, e * ‖V z‖^2 ≤ (inner ℂ z (P z)).re)
    (w : ℕ → H) (hw : ∀ n, ‖V (w n)‖ = 1)
    (hwE : Tendsto (fun n => (inner ℂ (w n) (P (w n))).re) atTop (𝓝 e)) :
    ∃ (φ : ℕ → ℕ) (u : H), StrictMono φ ∧ Tendsto (w ∘ φ) atTop (𝓝 u) ∧
      ‖V u‖ = 1 ∧ (inner ℂ u (P u)).re = e := by
  let Q (x : H) := (inner ℂ x (P x)).re
  change Tendsto (Q ∘ w) atTop (𝓝 e) at hwE
  obtain ⟨C,hC⟩ := hwE.bddAbove_range
  have hCW (n : ℕ) : Q (w n) ≤ C := hC ⟨n,rfl⟩
  have hC0 : 0 ≤ C := (mul_nonneg hd.le (sq_nonneg _)).trans ((hP (w 0)).trans (hCW 0))
  have hBall (n : ℕ) : w n ∈ Metric.closedBall (0 : H) (Real.sqrt (C/d)) := by
    rw [Metric.mem_closedBall,dist_zero_right]
    apply (Real.le_sqrt (norm_nonneg _) (div_nonneg hC0 hd.le)).mpr
    apply (le_div_iff₀ hd).mpr
    rw [mul_comm]
    exact (hP (w n)).trans (hCW n)
  obtain ⟨f,_,φ,hφ,hVlim⟩ := (hVc.isCompact_closure_image_closedBall (Real.sqrt (C/d))).tendsto_subseq
    (fun n => subset_closure ⟨w n,hBall n,rfl⟩)
  let x := w ∘ φ
  have hx (n : ℕ) : ‖V (x n)‖ = 1 := hw (φ n)
  have hQlim : Tendsto (fun n => Q (x n)) atTop (𝓝 e) := hwE.comp hφ.tendsto_atTop
  have hVlim' : Tendsto (fun n => V (x n)) atTop (𝓝 f) := hVlim
  have hf : ‖f‖ = 1 := tendsto_nhds_unique hVlim'.norm (by simpa only [hx] using
    (tendsto_const_nhds : Tendsto (fun _ : ℕ => (1 : ℝ)) atTop (𝓝 1)))
  have hf2 : ‖f+f‖ = 2 := by rw [← two_smul ℝ f,norm_smul,hf,mul_one]; norm_num
  have hPar (u v : H) : Q (u+v) + Q (u-v) = 2*Q u + 2*Q v := by
    simp only [Q,map_add,map_sub,inner_add_left,inner_add_right,
      inner_sub_left,inner_sub_right,Complex.add_re,Complex.sub_re]
    ring
  let b (p : ℕ × ℕ) := (2*Q (x p.1) + 2*Q (x p.2) -
    e * ‖V (x p.1)+V (x p.2)‖^2) / d
  have hfst : Tendsto (Prod.fst : ℕ × ℕ → ℕ) atTop atTop :=
    tendsto_atTop_atTop.mpr fun n => ⟨(n,n),fun _ h => h.1⟩
  have hsnd : Tendsto (Prod.snd : ℕ × ℕ → ℕ) atTop atTop :=
    tendsto_atTop_atTop.mpr fun n => ⟨(n,n),fun _ h => h.2⟩
  have hb : Tendsto b atTop (𝓝 0) := by
    have h1 := (hVlim'.comp hfst).add (hVlim'.comp hsnd)
    have h2 := ((hQlim.comp hfst).const_mul 2).add ((hQlim.comp hsnd).const_mul 2)
    have hz : (2*e+2*e-e*‖f+f‖^2)/d = 0 := by rw [hf2]; ring
    simpa only [b,Function.comp_apply,hz] using ((h2.sub ((h1.norm.pow 2).const_mul e)).div_const d)
  have hbound (p : ℕ × ℕ) : ‖x p.1-x p.2‖^2 ≤ b p := by
    apply (le_div_iff₀ hd).mpr
    have h := hLow (x p.1+x p.2)
    rw [map_add] at h
    have hc := hP (x p.1-x p.2)
    change d*‖x p.1-x p.2‖^2 ≤ Q (x p.1-x p.2) at hc
    linarith only [h,hc,hPar (x p.1) (x p.2)]
  have hdist := squeeze_zero (fun p => sq_nonneg _) hbound hb
  have hxc : CauchySeq x := by
    rw [cauchySeq_iff_tendsto_dist_atTop_0]
    simpa only [Real.sqrt_sq (norm_nonneg _),Real.sqrt_zero,dist_eq_norm] using hdist.sqrt
  obtain ⟨u,hu⟩ := cauchySeq_tendsto_of_complete hxc
  have hVun : ‖V u‖ = 1 := tendsto_nhds_unique ((V.continuous.tendsto u).comp hu).norm (by
    simpa only [Function.comp_apply,hx] using
      (tendsto_const_nhds : Tendsto (fun _ : ℕ => (1 : ℝ)) atTop (𝓝 1)))
  have hQc : Continuous Q := by unfold Q; fun_prop
  have hQun : Q u = e := tendsto_nhds_unique ((hQc.tendsto u).comp hu) hQlim
  exact ⟨φ,u,hφ,hu,hVun,hQun⟩


end PeriodicAcoustic
