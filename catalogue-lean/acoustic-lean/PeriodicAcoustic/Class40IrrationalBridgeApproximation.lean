import PeriodicAcoustic.Class40IrrationalShellClearing
import PeriodicAcoustic.Class37PotentialApproximation
import PeriodicAcoustic.UniformApproximationCertificate

/-! A finite set of physical bridges can be approximated by finitely
many joint Fourier shifts while the exterior reference keeps the
actual conductivity. -/

noncomputable section

open Filter MeasureTheory Set UnitAddTorus
open scoped BigOperators Classical ENNReal

namespace PeriodicAcoustic.Class40

open Class37 Class38 Class43

attribute [local instance] circleHaarMeasureSpace

/-- Uniform error in a conductive profile gives an explicit bound on
the finite ordered bridge difference. -/
theorem finiteAxialBridge_sub_opNorm_le_uniform_error
    (α β : Cell → ℝ) (hα : Continuous α) (hβ : Continuous β)
    (z : ℂ) (D : Finset (ℤ × ℤ)) {δ : ℝ} (hδ : 0 ≤ δ) (herr : ∀ x, |α x-β x| ≤ δ) :
    ‖finiteAxialBridge α hα z D-finiteAxialBridge β hβ z D‖ ≤
      (∑ e ∈ D, ‖axialHopMomentum z e.2 e.1‖)*δ := by
  let A := axialProfileMultiplier α hα
  let B := axialProfileMultiplier β hβ
  let P := axialL2Projection
  let W (e : ℤ × ℤ) := (P e.2).comp ((A-B).comp (P e.1))
  have hAB : ‖A-B‖ ≤ δ := fieldEntryCLM_sub_norm_le_of_uniform_error
    (fun x _ _ => α x) (fun x _ _ => β x)
    (continuous_boundedField (fun _ _ => hα)) (continuous_boundedField (fun _ _ => hβ)) hδ
    (fun _ _ => Eventually.of_forall herr) 0 0
  have hW (e : ℤ × ℤ) : ‖W e‖ ≤ δ := by
    calc
      _ ≤ ‖P e.2‖*(‖A-B‖*‖P e.1‖) := ((P e.2).opNorm_comp_le _).trans
        (mul_le_mul_of_nonneg_left ((A-B).opNorm_comp_le _) (norm_nonneg _))
      _ ≤ 1*(δ*1) := mul_le_mul (axialL2Projection_opNorm_le _)
        (mul_le_mul hAB (axialL2Projection_opNorm_le _) (norm_nonneg _) hδ)
        (mul_nonneg (norm_nonneg _) (norm_nonneg _)) zero_le_one
      _ = δ := by rw [one_mul,mul_one]
  have hEq : finiteAxialBridge α hα z D-finiteAxialBridge β hβ z D =
      ∑ e ∈ D, axialHopMomentum z e.2 e.1 • W e := by
    ext1 f
    simp only [finiteAxialBridge,finiteAxialHop,sub_apply,sum_apply,smul_apply,W,A,B,P,
      ContinuousLinearMap.comp_apply,map_sub,smul_sub,Finset.sum_sub_distrib]
  rw [hEq,Finset.sum_mul]
  exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun e _ => by
    rw [norm_smul]
    exact mul_le_mul_of_nonneg_left (hW e) (norm_nonneg _))

/-- For any continuous actual profile, the finite trace bridge has
arbitrarily small shell compression at some good phase at every high
energy, even though the actual profile can have infinite Fourier support. -/
theorem eventually_exists_phase_irrational_finiteAxialBridge_compression_norm_lt
    (C : Matrix (Fin 2) (Fin 2) ℝ) (hCsym : ∀ i j, C i j = C j i)
    {a L ε : ℝ} (ha : 0 < a)
    (hell : ∀ x : TransversePhase, a*(x 0^2+x 1^2) ≤ transverseQuadratic C x)
    (hL : 0 ≤ L) (hε : 0 < ε) (c : TransversePhase) (hc : ∃ k : Fin 2, Irrational (c k))
    (α : Cell → ℝ) (hα : Continuous α) (z : ℂ) (rows : Finset ℤ)
    (D : Finset (ℤ × ℤ)) (hD : ∀ e ∈ D, e.1 ≠ e.2) :
    ∀ᶠ E : ℝ in atTop, ∀ B : Set TransversePhase,
      volume B ≤ ENNReal.ofReal ((2*Real.pi)^2/2) →
      ∃ b ∈ transversePhaseBox (2*Real.pi), b ∉ B ∧
        let χ := constantFiniteHopShellProjection C E L b c rows
        ‖χ.comp ((finiteAxialBridge α hα z D).comp χ)‖ < ε := by
  let S := ∑ e ∈ D, ‖axialHopMomentum z e.2 e.1‖
  have hS : 0 ≤ S := Finset.sum_nonneg (fun _ _ => norm_nonneg _)
  let δ := ε/(S+1)
  have hS₁ : 0 < S+1 := by positivity
  have hδ : 0 < δ := div_pos hε hS₁
  have hbudget : S*δ < ε := by
    dsimp only [δ]
    rw [← mul_div_assoc]
    exact (div_lt_iff₀ hS₁).mpr (by nlinarith only [hε])
  obtain ⟨β,J,hβ,herr,_,hJ⟩ := exists_real_trigonometric_approximation α hα hδ
  let F : ℤ → Finset TransverseIndex := fun _ => J.image finiteHopTransverseIndex
  have hF (e : ℤ × ℤ) (he : e ∈ D) (q : TransverseIndex) (hq : q ∉ F (e.2-e.1)) :
      mFourierCoeff (fun y => axialSliceFourierCoeff β y (e.2-e.1)) q = 0 := by
    rw [mFourierCoeff_axialSliceFourierCoeff β hβ]
    have hn : (Fin.cases (e.2-e.1) q : Index) ≠ 0 :=
      fun h => (sub_ne_zero.mpr (hD e he).symm) (congrFun h (0 : Fin 3))
    have hnJ : (Fin.cases (e.2-e.1) q : Index) ∉ J := by
      intro hj
      exact hq (Finset.mem_image.mpr ⟨_,hj,rfl⟩)
    exact hJ _ hn hnJ
  have h := eventually_exists_phase_irrational_finiteAxialBridge_compression_zero C hCsym ha hell hL c hc
    β hβ z rows D hD F hF
  filter_upwards [h] with E hE
  intro B hB
  obtain ⟨b,hb,hB',hzero⟩ := hE B hB
  refine ⟨b,hb,hB',?_⟩
  let χ := constantFiniteHopShellProjection C E L b c rows
  let T := finiteAxialBridge α hα z D
  let U := finiteAxialBridge β hβ z D
  have hχ : ‖χ‖ ≤ 1 := constantFiniteHopShellProjection_norm_le C E L b c rows
  have hdif : ‖T-U‖ ≤ S*δ :=
    finiteAxialBridge_sub_opNorm_le_uniform_error α β hα hβ z D hδ.le (fun x => (herr x).le)
  have heq : χ.comp ((T-U).comp χ) = χ.comp (T.comp χ)-χ.comp (U.comp χ) := by
    ext1 f
    simp only [ContinuousLinearMap.comp_apply,sub_apply,map_sub]
  have hz : χ.comp (U.comp χ) = 0 := hzero
  rw [hz,sub_zero] at heq
  change ‖χ.comp (T.comp χ)‖ < ε
  rw [← heq]
  calc
    _ ≤ ‖χ‖*(‖T-U‖*‖χ‖) := (χ.opNorm_comp_le _).trans
      (mul_le_mul_of_nonneg_left ((T-U).opNorm_comp_le _) (norm_nonneg _))
    _ ≤ 1*(S*δ*1) := mul_le_mul hχ
      (mul_le_mul hdif hχ (norm_nonneg _) (mul_nonneg hS hδ.le))
      (mul_nonneg (norm_nonneg _) (norm_nonneg _)) zero_le_one
    _ = S*δ := by rw [one_mul,mul_one]
    _ < ε := hbudget

end PeriodicAcoustic.Class40
