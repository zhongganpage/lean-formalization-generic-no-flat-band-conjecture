import PeriodicAcoustic.AnalyticCollisionCounting
import PeriodicAcoustic.ParametricSpectralCluster
import PeriodicAcoustic.PhysicalCollisionPersistence

/-! One analytic scalar function detects every nearby crossing of two
compact spectral families, with a parameter for the surrounding data. -/

noncomputable section

open Set Filter Module
open scoped Topology

namespace PeriodicAcoustic

/-- At a pair of compact self-adjoint centres, the resultant detects
common nonzero eigenvalues locally in the data and adjustment. For real
nearby adjustments, every zero of the resultant gives a shared nonzero
eigenvalue; the latter assertion concerns the bounded operators themselves. -/
theorem exists_parametric_collision_resultant
    {Z H : Type*} [NormedAddCommGroup Z] [NormedSpace ℂ Z] [CompleteSpace Z]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (T U : Z × ℂ → H →L[ℂ] H) (z : Z) (s : ℝ) (μ : ℂ) (hμ : μ ≠ 0)
    (hT : AnalyticAt ℂ T (z,(s : ℂ))) (hU : AnalyticAt ℂ U (z,(s : ℂ)))
    (hkT : IsCompactOperator (T (z,(s : ℂ)))) (hkU : IsCompactOperator (U (z,(s : ℂ))))
    (hsT : IsSelfAdjoint (T (z,(s : ℂ)))) (hsU : IsSelfAdjoint (U (z,(s : ℂ)))) :
    ∃ D : Z × ℝ → ℂ, AnalyticAt ℝ D (z,s) ∧
      (∀ᶠ p : (Z × ℝ) × ℂ in 𝓝 ((z,s),μ),
        End.HasEigenvalue (T (p.1.1,(p.1.2 : ℂ))).toLinearMap p.2 →
        End.HasEigenvalue (U (p.1.1,(p.1.2 : ℂ))).toLinearMap p.2 → D p.1 = 0) ∧
      ∀ᶠ p : Z × ℝ in 𝓝 (z,s), D p = 0 →
        ∃ ν ≠ 0, End.HasEigenvalue (T (p.1,(p.2 : ℂ))).toLinearMap ν ∧
          End.HasEigenvalue (U (p.1,(p.2 : ℂ))).toLinearMap ν := by
  let J (p : Z × ℝ) : Z × ℂ := (p.1,(p.2 : ℂ))
  have hJ : AnalyticAt ℝ J (z,s) := ((ContinuousLinearMap.fst ℝ Z ℝ).analyticAt _).prod
    ((Complex.ofRealCLM.analyticAt s).comp (f := fun p : Z × ℝ => p.2)
      ((ContinuousLinearMap.snd ℝ Z ℝ).analyticAt (z,s)))
  obtain ⟨m,M,hM0,hMa,hMiff⟩ := exists_parametric_matrix_cluster T _ μ hμ hT hkT hsT
  obtain ⟨n,N,_,hNa,hNiff⟩ := exists_parametric_matrix_cluster U _ μ hμ hU hkU hsU
  let M' := M ∘ J
  let N' := N ∘ J
  let D (p : Z × ℝ) := (M' p).charpoly.resultant (N' p).charpoly m n
  have hM'a (i j : Fin m) : AnalyticAt ℝ (fun p => M' p i j) (z,s) := by
    have h : AnalyticAt ℝ (fun q : Z × ℂ => M q i j) (J (z,s)) := (hMa i j).restrictScalars (𝕜 := ℝ)
    exact h.comp (f := J) hJ
  have hN'a (i j : Fin n) : AnalyticAt ℝ (fun p => N' p i j) (z,s) := by
    have h : AnalyticAt ℝ (fun q : Z × ℂ => N q i j) (J (z,s)) := (hNa i j).restrictScalars (𝕜 := ℝ)
    exact h.comp (f := J) hJ
  have hr (p : Z × ℝ) : D p = 0 ↔ ∃ ν : ℂ, (M' p).charpoly.IsRoot ν ∧ (N' p).charpoly.IsRoot ν := by
    simpa only [D,Matrix.charpoly_natDegree_eq_dim,Fintype.card_fin] using
      (resultant_eq_zero_iff_common_root (q := (N' p).charpoly) ((M' p).charpoly_monic.ne_zero))
  let L (p : (Z × ℝ) × ℂ) : (Z × ℂ) × ℂ := (J p.1,p.2)
  have hJc : Continuous J := continuous_fst.prodMk (Complex.continuous_ofReal.comp continuous_snd)
  have hL : ContinuousAt L ((z,s),μ) := ((hJc.comp continuous_fst).prodMk continuous_snd).continuousAt
  have hspec := hL.tendsto.eventually (hMiff.and hNiff)
  refine ⟨D,analyticAt_parametric_resultant M' N' hM'a hN'a,?_,?_⟩
  · filter_upwards [hspec] with p hp
    intro h₀ h₁
    exact (hr p.1).mpr ⟨p.2,hp.1.mp h₀,hp.2.mp h₁⟩
  · obtain ⟨W,hW,V,hV,hWV⟩ := mem_nhds_prod_iff.mp hspec
    have V' : V ∩ {ν : ℂ | ν ≠ 0} ∈ 𝓝 μ :=
      inter_mem hV ((isOpen_ne_fun continuous_id continuous_const).mem_nhds hμ)
    have hroots := eventually_charpoly_roots_at_scalar M' (show M' (z,s) = μ • 1 from hM0)
      (fun i j => (hM'a i j).continuousAt) V'
    filter_upwards [hW,hroots] with p hpW hp
    intro hzero
    obtain ⟨ν,hν₀,hν₁⟩ := (hr p).mp hzero
    have hν := hp ν hν₀
    have heigs := hWV (show (p,ν) ∈ W ×ˢ V from ⟨hpW,hν.1⟩)
    exact ⟨ν,hν.2,heigs.1.mpr hν₀,heigs.2.mpr hν₁⟩

end PeriodicAcoustic
