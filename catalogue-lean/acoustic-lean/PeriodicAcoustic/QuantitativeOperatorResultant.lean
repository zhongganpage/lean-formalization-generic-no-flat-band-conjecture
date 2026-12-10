import PeriodicAcoustic.HolomorphicCollisionResultant
import PeriodicAcoustic.ResultantNearRoots

/-! The local spectral clusters of two compact operators give a quantitative
resultant detector even when the two eigenvalues are only close. -/

noncomputable section

open Set Filter Module MeasureTheory Polynomial
open scoped Topology

namespace PeriodicAcoustic

private theorem analyticAt_complexMatrixDet {V ι : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]
    [Fintype ι] [DecidableEq ι] (M : V → Matrix ι ι ℂ) {z : V}
    (hM : ∀ i j, AnalyticAt ℂ (fun x => M x i j) z) :
    AnalyticAt ℂ (fun x => (M x).det) z := by
  simp only [Matrix.det_apply']
  apply Finset.analyticAt_fun_sum
  intro σ _
  exact analyticAt_const.mul (Finset.analyticAt_fun_prod _ (fun i _ => hM (σ i) i))

private theorem analyticAt_complexCharpolyCoeff {V : Type*} [NormedAddCommGroup V]
    [NormedSpace ℂ V] {n : ℕ} (M : V → Matrix (Fin n) (Fin n) ℂ) {z : V}
    (hM : ∀ i j, AnalyticAt ℂ (fun x => M x i j) z) (l : ℕ) :
    AnalyticAt ℂ (fun x => (M x).charpoly.coeff l) z := by
  classical
  by_cases h : l ≤ n
  · have hf (x : V) := (M x).charpoly_coeff_eq_sum_minors (n-l) (by simp)
    simp only [Fintype.card_fin,Nat.sub_sub_self h] at hf
    simp_rw [hf]
    apply analyticAt_const.mul
    apply Finset.analyticAt_fun_sum
    intro s _
    exact analyticAt_complexMatrixDet (fun x => (M x).submatrix (Subtype.val : s → Fin n) Subtype.val)
      (fun i j => hM i j)
  · have hf (x : V) : (M x).charpoly.coeff l = 0 := coeff_eq_zero_of_natDegree_lt
      (by simpa [(M x).charpoly_natDegree_eq_dim] using Nat.lt_of_not_ge h)
    simp_rw [hf]
    exact analyticAt_const

private theorem analyticAt_complexMatrixResultant {V : Type*} [NormedAddCommGroup V]
    [NormedSpace ℂ V] {m n : ℕ} (M : V → Matrix (Fin m) (Fin m) ℂ)
    (N : V → Matrix (Fin n) (Fin n) ℂ) {z : V}
    (hM : ∀ i j, AnalyticAt ℂ (fun x => M x i j) z)
    (hN : ∀ i j, AnalyticAt ℂ (fun x => N x i j) z) :
    AnalyticAt ℂ (fun x => (M x).charpoly.resultant (N x).charpoly m n) z := by
  apply analyticAt_complexMatrixDet
  intro i j
  induction j using Fin.addCases with
  | left j =>
    simp only [sylvester,Matrix.of_apply,Fin.addCases_left]
    split <;> first | exact analyticAt_complexCharpolyCoeff N hN _ | exact analyticAt_const
  | right j =>
    simp only [sylvester,Matrix.of_apply,Fin.addCases_right]
    split <;> first | exact analyticAt_complexCharpolyCoeff M hM _ | exact analyticAt_const

/-- Near a nonzero spectral label, the paired cluster resultant is bounded
by a constant times the distance between independently chosen eigenvalues.
Its zero set still detects genuine shared eigenvalues near that label. -/
theorem exists_quantitative_holomorphic_operator_resultant
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (T U : H →L[ℂ] H) {μ : ℂ} (hμ : μ ≠ 0)
    (hkT : IsCompactOperator T) (hkU : IsCompactOperator U)
    (hsT : IsSelfAdjoint T) (hsU : IsSelfAdjoint U) :
    ∃ (D : ((H →L[ℂ] H) × (H →L[ℂ] H)) → ℂ) (C : ℝ), 0 < C ∧ AnalyticAt ℂ D (T,U) ∧
      (∀ᶠ p : ((H →L[ℂ] H) × (H →L[ℂ] H)) × (ℂ × ℂ) in 𝓝 ((T,U),(μ,μ)),
        End.HasEigenvalue p.1.1.toLinearMap p.2.1 → End.HasEigenvalue p.1.2.toLinearMap p.2.2 →
          ‖D p.1‖ ≤ C * ‖p.2.1-p.2.2‖) ∧
      ∀ W ∈ 𝓝 μ, ∀ᶠ q in 𝓝 (T,U), D q = 0 →
        ∃ ν ∈ W, ν ≠ 0 ∧ End.HasEigenvalue q.1.toLinearMap ν ∧
          End.HasEigenvalue q.2.toLinearMap ν := by
  let O := H →L[ℂ] H
  let J := (T,U)
  obtain ⟨m,M,hM0,hMa,hM⟩ := exists_parametric_matrix_cluster
    (Prod.fst : O × O → O) J μ hμ ((ContinuousLinearMap.fst ℂ O O).analyticAt J) hkT hsT
  obtain ⟨n,N,hN0,hNa,hN⟩ := exists_parametric_matrix_cluster
    (Prod.snd : O × O → O) J μ hμ ((ContinuousLinearMap.snd ℂ O O).analyticAt J) hkU hsU
  let D (q : O × O) := (M q).charpoly.resultant (N q).charpoly m n
  let R := ‖μ‖+1
  let C := (2*R)^(m*n-1)
  have hR : 0 < R := add_pos_of_nonneg_of_pos (norm_nonneg _) zero_lt_one
  have hC : 0 < C := pow_pos (mul_pos two_pos hR) _
  have hD (q : O × O) : D q = (M q).charpoly.resultant (N q).charpoly := by
    simp only [D,Matrix.charpoly_natDegree_eq_dim,Fintype.card_fin]
  have hr (q : O × O) : D q = 0 ↔ ∃ ν : ℂ, (M q).charpoly.IsRoot ν ∧ (N q).charpoly.IsRoot ν := by
    rw [hD]
    exact resultant_eq_zero_iff_common_root (M q).charpoly_monic.ne_zero
  obtain ⟨S,hS,V,hV,hSV⟩ := mem_nhds_prod_iff.mp (hM.and hN)
  have hball : Metric.ball μ 1 ∈ 𝓝 μ := Metric.ball_mem_nhds μ zero_lt_one
  have hMR := eventually_charpoly_roots_at_scalar M hM0 (fun i j => (hMa i j).continuousAt) hball
  have hNR := eventually_charpoly_roots_at_scalar N hN0 (fun i j => (hNa i j).continuousAt) hball
  have hnorm (v : ℂ) (hv : v ∈ Metric.ball μ 1) : ‖v‖ ≤ R := by
    have hdist : ‖v-μ‖ < 1 := by simpa only [Metric.mem_ball,dist_eq_norm] using hv
    have htri := norm_sub_le v μ
    have htri' := norm_add_le (v-μ) μ
    rw [sub_add_cancel] at htri'
    dsimp [R]
    linarith only [htri',hdist]
  refine ⟨D,C,hC,analyticAt_complexMatrixResultant M N hMa hNa,?_,?_⟩
  · have hs : ∀ᶠ p : (O × O) × (ℂ × ℂ) in 𝓝 (J,(μ,μ)), p.1 ∈ S :=
      continuousAt_fst.tendsto.eventually hS
    have hv₀ : ∀ᶠ p : (O × O) × (ℂ × ℂ) in 𝓝 (J,(μ,μ)), p.2.1 ∈ V :=
      (continuousAt_fst.comp continuousAt_snd).tendsto.eventually hV
    have hv₁ : ∀ᶠ p : (O × O) × (ℂ × ℂ) in 𝓝 (J,(μ,μ)), p.2.2 ∈ V :=
      (continuousAt_snd.comp continuousAt_snd).tendsto.eventually hV
    filter_upwards [hs,hv₀,hv₁,continuousAt_fst.tendsto.eventually hMR,
      continuousAt_fst.tendsto.eventually hNR] with p hp hp₀ hp₁ hprM hprN
    intro he₀ he₁
    have heM := (hSV (show (p.1,p.2.1) ∈ S ×ˢ V from ⟨hp,hp₀⟩)).1.mp he₀
    have heN := (hSV (show (p.1,p.2.2) ∈ S ×ˢ V from ⟨hp,hp₁⟩)).2.mp he₁
    rw [hD]
    have h := norm_resultant_le_of_near_roots (M p.1).charpoly_monic (N p.1).charpoly_monic
      (IsAlgClosed.splits _) (IsAlgClosed.splits _) hR.le
      (fun z hz => hnorm z (hprM z ((mem_roots (M p.1).charpoly_monic.ne_zero).mp hz)))
      (fun z hz => hnorm z (hprN z ((mem_roots (N p.1).charpoly_monic.ne_zero).mp hz)))
      ((mem_roots (M p.1).charpoly_monic.ne_zero).mpr heM)
      ((mem_roots (N p.1).charpoly_monic.ne_zero).mpr heN)
    simpa only [C,Matrix.charpoly_natDegree_eq_dim,Fintype.card_fin,mul_comm] using h
  · intro W hW
    have hν : {ν : ℂ | ν ≠ 0} ∈ 𝓝 μ := (isOpen_ne_fun continuous_id continuous_const).mem_nhds hμ
    have hroots := eventually_charpoly_roots_at_scalar M hM0 (fun i j => (hMa i j).continuousAt)
      (inter_mem (inter_mem hW hν) hV)
    filter_upwards [show ∀ᶠ q in 𝓝 J, q ∈ S from hS,hroots] with q hq hnear hzero
    obtain ⟨ν,hν₀,hν₁⟩ := (hr q).mp hzero
    obtain ⟨⟨hνW,hνne⟩,hνV⟩ := hnear ν hν₀
    have he := hSV (show (q,ν) ∈ S ×ˢ V from ⟨hq,hνV⟩)
    exact ⟨ν,hνW,hνne,he.1.mpr hν₀,he.2.mpr hν₁⟩

end PeriodicAcoustic
