import PeriodicAcoustic.ParametricSpectralCluster
import PeriodicAcoustic.PhysicalCollisionPersistence

/-! Holomorphic local collision detectors for continuously varying operator curves. -/

noncomputable section

open Set Filter Module Polynomial
open scoped Topology

namespace PeriodicAcoustic

private theorem complex_analyticAt_det {V ι : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]
    [Fintype ι] [DecidableEq ι] (M : V → Matrix ι ι ℂ) {z : V}
    (hM : ∀ i j, AnalyticAt ℂ (fun x => M x i j) z) :
    AnalyticAt ℂ (fun x => (M x).det) z := by
  simp only [Matrix.det_apply']
  apply Finset.analyticAt_fun_sum
  intro σ _
  exact analyticAt_const.mul (Finset.analyticAt_fun_prod _ (fun i _ => hM (σ i) i))

private theorem complex_analyticAt_charpoly_coeff {V : Type*} [NormedAddCommGroup V]
    [NormedSpace ℂ V] {n : ℕ} (M : V → Matrix (Fin n) (Fin n) ℂ) {z : V}
    (hM : ∀ i j, AnalyticAt ℂ (fun x => M x i j) z) (l : ℕ) :
    AnalyticAt ℂ (fun x => (M x).charpoly.coeff l) z := by
  classical
  by_cases h : l ≤ n
  · have hf (x : V) := (M x).charpoly_coeff_eq_sum_minors (n-l) (by simp)
    simp only [Fintype.card_fin, Nat.sub_sub_self h] at hf
    simp_rw [hf]
    apply analyticAt_const.mul
    apply Finset.analyticAt_fun_sum
    intro s _
    exact complex_analyticAt_det (fun x => (M x).submatrix
      (Subtype.val : s → Fin n) Subtype.val) (fun i j => hM i j)
  · have hf (x : V) : (M x).charpoly.coeff l = 0 := coeff_eq_zero_of_natDegree_lt
      (by simpa [(M x).charpoly_natDegree_eq_dim] using Nat.lt_of_not_ge h)
    simp_rw [hf]
    exact analyticAt_const

private theorem complex_analyticAt_resultant {V : Type*} [NormedAddCommGroup V]
    [NormedSpace ℂ V] {m n : ℕ} (M : V → Matrix (Fin m) (Fin m) ℂ)
    (N : V → Matrix (Fin n) (Fin n) ℂ) {z : V}
    (hM : ∀ i j, AnalyticAt ℂ (fun x => M x i j) z)
    (hN : ∀ i j, AnalyticAt ℂ (fun x => N x i j) z) :
    AnalyticAt ℂ (fun x => (M x).charpoly.resultant (N x).charpoly m n) z := by
  apply complex_analyticAt_det
  intro i j
  induction j using Fin.addCases with
  | left j =>
    simp only [sylvester, Matrix.of_apply, Fin.addCases_left]
    split <;> first | exact complex_analyticAt_charpoly_coeff N hN _ | exact analyticAt_const
  | right j =>
    simp only [sylvester, Matrix.of_apply, Fin.addCases_right]
    split <;> first | exact complex_analyticAt_charpoly_coeff M hM _ | exact analyticAt_const

/-- Around two compact self-adjoint operators and a nonzero spectral value,
a single analytic function of the operators detects all nearby shared
eigenvalues. Its zeros conversely give shared eigenvalues arbitrarily close
to the reference value. -/
theorem exists_holomorphic_operator_collision_resultant
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (T U : H →L[ℂ] H) {μ : ℂ} (hμ : μ ≠ 0)
    (hkT : IsCompactOperator T) (hkU : IsCompactOperator U)
    (hsT : IsSelfAdjoint T) (hsU : IsSelfAdjoint U) :
    ∃ D : ((H →L[ℂ] H) × (H →L[ℂ] H)) → ℂ, AnalyticAt ℂ D (T,U) ∧
      (∀ᶠ p : ((H →L[ℂ] H) × (H →L[ℂ] H)) × ℂ in 𝓝 ((T,U),μ),
        End.HasEigenvalue p.1.1.toLinearMap p.2 → End.HasEigenvalue p.1.2.toLinearMap p.2 →
          D p.1 = 0) ∧
      ∀ W ∈ 𝓝 μ, ∀ᶠ q in 𝓝 (T,U), D q = 0 →
        ∃ ν ∈ W, ν ≠ 0 ∧ End.HasEigenvalue q.1.toLinearMap ν ∧
          End.HasEigenvalue q.2.toLinearMap ν := by
  let O := H →L[ℂ] H
  let J := (T,U)
  obtain ⟨m, M, hM0, hMa, hM⟩ := exists_parametric_matrix_cluster
    (Prod.fst : O × O → O) J μ hμ ((ContinuousLinearMap.fst ℂ O O).analyticAt J) hkT hsT
  obtain ⟨n, N, _, hNa, hN⟩ := exists_parametric_matrix_cluster
    (Prod.snd : O × O → O) J μ hμ ((ContinuousLinearMap.snd ℂ O O).analyticAt J) hkU hsU
  let D (q : O × O) := (M q).charpoly.resultant (N q).charpoly m n
  have hr (q : O × O) : D q = 0 ↔ ∃ ν : ℂ, (M q).charpoly.IsRoot ν ∧ (N q).charpoly.IsRoot ν := by
    simpa only [D, Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin] using
      (resultant_eq_zero_iff_common_root (q := (N q).charpoly) (M q).charpoly_monic.ne_zero)
  refine ⟨D, complex_analyticAt_resultant M N hMa hNa, ?_, ?_⟩
  · filter_upwards [hM.and hN] with p hp h₀ h₁
    exact (hr p.1).mpr ⟨p.2, hp.1.mp h₀, hp.2.mp h₁⟩
  · intro W hW
    obtain ⟨S, hS, V, hV, hSV⟩ := mem_nhds_prod_iff.mp (hM.and hN)
    have hν : {ν : ℂ | ν ≠ 0} ∈ 𝓝 μ := isOpen_ne_fun continuous_id continuous_const |>.mem_nhds hμ
    have hroots := eventually_charpoly_roots_at_scalar M hM0
      (fun i j => (hMa i j).continuousAt) (inter_mem (inter_mem hW hν) hV)
    filter_upwards [show ∀ᶠ q in 𝓝 J, q ∈ S from hS, hroots] with q hq hnear hzero
    obtain ⟨ν, hν₀, hν₁⟩ := (hr q).mp hzero
    obtain ⟨⟨hνW, hνne⟩, hνV⟩ := hnear ν hν₀
    have he := hSV (show (q,ν) ∈ S ×ˢ V from ⟨hq, hνV⟩)
    exact ⟨ν, hνW, hνne, he.1.mpr hν₀, he.2.mpr hν₁⟩

private theorem tendstoLocallyUniformlyOn_of_jointContinuousAt {X : Type*} [TopologicalSpace X]
    {D : X → ℂ → ℂ} {x : X} {V : Set ℂ} (hV : IsOpen V)
    (hD : ∀ z ∈ V, ContinuousAt (Function.uncurry D) (x,z)) :
    TendstoLocallyUniformlyOn D (D x) (𝓝 x) V := by
  rw [hV.tendstoLocallyUniformlyOn_iff_forall_tendsto]
  intro z hz
  rw [← nhds_prod_eq]
  let J (p : X × ℂ) := (x,p.2)
  have hJ : ContinuousAt J (x,z) := continuousAt_const.prodMk continuousAt_snd
  have h₀ : ContinuousAt (Function.uncurry D ∘ J) (x,z) := by
    have hd : ContinuousAt (Function.uncurry D) (J (x,z)) := hD z hz
    exact hd.comp hJ
  exact (h₀.tendsto.prodMk_nhds (hD z hz).tendsto).mono_right (nhds_le_uniformity _)

/-- For jointly continuous operator curves with holomorphic adjustment,
the finite resultant varies locally uniformly with the data. -/
theorem exists_holomorphic_collision_resultant_of_curves
    {X H : Type*} [TopologicalSpace X] [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (T U : X → ℂ → H →L[ℂ] H) (x : X) (s μ : ℂ) (hμ : μ ≠ 0)
    {V : Set ℂ} (hV : IsOpen V) (hs : s ∈ V)
    (hcT : ∀ z ∈ V, ContinuousAt (Function.uncurry T) (x,z))
    (hcU : ∀ z ∈ V, ContinuousAt (Function.uncurry U) (x,z))
    (haT : ∀ᶠ y in 𝓝 x, DifferentiableOn ℂ (T y) V)
    (haU : ∀ᶠ y in 𝓝 x, DifferentiableOn ℂ (U y) V)
    (hkT : IsCompactOperator (T x s)) (hkU : IsCompactOperator (U x s))
    (hsT : IsSelfAdjoint (T x s)) (hsU : IsSelfAdjoint (U x s)) :
    ∃ (W : Set ℂ) (D : X → ℂ → ℂ), IsOpen W ∧ s ∈ W ∧
      (∀ᶠ y in 𝓝 x, DifferentiableOn ℂ (D y) W) ∧
      TendstoLocallyUniformlyOn D (D x) (𝓝 x) W ∧
      (∀ᶠ p : (X × ℂ) × ℂ in 𝓝 ((x,s),μ),
        End.HasEigenvalue (T p.1.1 p.1.2).toLinearMap p.2 →
        End.HasEigenvalue (U p.1.1 p.1.2).toLinearMap p.2 → D p.1.1 p.1.2 = 0) ∧
      ∀ A ∈ 𝓝 μ, ∀ᶠ p : X × ℂ in 𝓝 (x,s), D p.1 p.2 = 0 →
        ∃ ν ∈ A, ν ≠ 0 ∧ End.HasEigenvalue (T p.1 p.2).toLinearMap ν ∧
          End.HasEigenvalue (U p.1 p.2).toLinearMap ν := by
  obtain ⟨d, hd, hfor, hrev⟩ :=
    exists_holomorphic_operator_collision_resultant (T x s) (U x s) hμ hkT hkU hsT hsU
  let B (p : X × ℂ) := (T p.1 p.2, U p.1 p.2)
  let D (y : X) (z : ℂ) := d (B (y,z))
  have hBc (z : ℂ) (hz : z ∈ V) : ContinuousAt B (x,z) := (hcT z hz).prodMk (hcU z hz)
  obtain ⟨P, hP, Q, hQ, hPQ⟩ := mem_nhds_prod_iff.mp
    ((hBc s hs).tendsto.eventually hd.eventually_analyticAt)
  obtain ⟨W, hW, hWo, hsW⟩ := mem_nhds_iff.mp (inter_mem hQ (hV.mem_nhds hs))
  refine ⟨W, D, hWo, hsW, ?_, ?_, ?_, ?_⟩
  · filter_upwards [show ∀ᶠ y in 𝓝 x, y ∈ P from hP, haT, haU] with y hy hyT hyU
    intro z hz
    have hzV : z ∈ V := (hW hz).2
    have hd' : DifferentiableAt ℂ d (T y z, U y z) :=
      (hPQ (show (y,z) ∈ P ×ˢ Q from ⟨hy,(hW hz).1⟩)).differentiableAt
    exact (hd'.comp z
      ((hyT.differentiableAt (hV.mem_nhds hzV)).prodMk
        (hyU.differentiableAt (hV.mem_nhds hzV)))).differentiableWithinAt
  · apply tendstoLocallyUniformlyOn_of_jointContinuousAt hWo
    intro z hz
    exact (hPQ ⟨mem_of_mem_nhds hP, (hW hz).1⟩).continuousAt.comp (hBc z (hW hz).2)
  · have hB' : ContinuousAt (B ∘ (Prod.fst : (X × ℂ) × ℂ → X × ℂ)) ((x,s),μ) := by
      have hB₀ : ContinuousAt B ((Prod.fst : (X × ℂ) × ℂ → X × ℂ) ((x,s),μ)) := hBc s hs
      exact hB₀.comp continuousAt_fst
    have hc : ContinuousAt (fun p : (X × ℂ) × ℂ => (B p.1,p.2)) ((x,s),μ) :=
      hB'.prodMk continuousAt_snd
    exact hc.tendsto.eventually hfor
  · exact fun A hA => (hBc s hs).tendsto.eventually (hrev A hA)

end PeriodicAcoustic
