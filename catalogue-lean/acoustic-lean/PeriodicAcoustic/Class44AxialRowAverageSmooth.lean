import PeriodicAcoustic.Class44AxialRowAverage
import PeriodicAcoustic.Class44RowFourierSmooth
import Mathlib.Analysis.Calculus.ContDiff.FiniteDimension

/-! The axial integral of a smooth profile is smooth on the two slow
parameters, even with only a continuous fixed axial weight. -/

noncomputable section

open Filter MeasureTheory Metric Set UnitAddTorus
open scoped ContDiff Topology

namespace PeriodicAcoustic.Class44

attribute [local instance] circleHaarMeasureSpace
local notation "μc" => (AddCircle.haarAddCircle : Measure UnitAddCircle)

variable {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]

private def firstFDeriv (f : P × ℝ → ℂ) (z : P × ℝ) : P →L[ℝ] ℂ :=
  fderiv ℝ (fun x : P => f (x,z.2)) z.1

private theorem firstFDeriv_contDiff {n : ℕ} {f : P × ℝ → ℂ} (hf : ContDiff ℝ (n+1) f) :
    ContDiff ℝ n (firstFDeriv f) := by
  let g (p : P × ℝ) (x : P) := f (x,p.2)
  have hg : ContDiff ℝ (n+1) g.uncurry :=
    hf.comp (contDiff_snd.prodMk (contDiff_snd.comp contDiff_fst))
  exact hg.fderiv contDiff_fst le_rfl

variable [FiniteDimensional ℝ P]

private theorem hasFDerivAt_weightedAxialInterval (w : ℝ → ℂ) (hw : Continuous w)
    (f : P × ℝ → ℂ) (hf : ContDiff ℝ 1 f) (x₀ : P) :
    HasFDerivAt (fun x : P => ∫ t in (0:ℝ)..1, w t*f (x,t))
      (∫ t in (0:ℝ)..1, w t • firstFDeriv f (x₀,t)) x₀ := by
  let G (x : P) (t : ℝ) := w t*f (x,t)
  let D (x : P) (t : ℝ) := w t • firstFDeriv f (x,t)
  have hdc : Continuous (firstFDeriv f) :=
    (firstFDeriv_contDiff (n := 0) (by simpa using hf)).continuous
  have hD : Continuous D.uncurry := (hw.comp continuous_snd).smul hdc
  have hG : Continuous G.uncurry := (hw.comp continuous_snd).mul hf.continuous
  have hG' (x : P) : Continuous (G x) := hG.comp (continuous_const.prodMk continuous_id)
  have hD' : Continuous (D x₀) := hD.comp (continuous_const.prodMk continuous_id)
  let S := closedBall x₀ 1 ×ˢ Icc (0:ℝ) 1
  have hS : IsCompact S := (isCompact_closedBall x₀ 1).prod isCompact_Icc
  obtain ⟨M,hM⟩ := (hS.image hD.norm).bddAbove
  have hBound : ∀ᵐ t ∂(volume : Measure ℝ).restrict (uIoc 0 1),
      ∀ x ∈ ball x₀ 1, ‖D x t‖ ≤ M := by
    filter_upwards [ae_restrict_mem (μ := (volume : Measure ℝ)) measurableSet_uIoc] with t ht
    intro x hx
    have htz : t ∈ Icc (0:ℝ) 1 := Ioc_subset_Icc_self (by simpa only [uIoc_of_le zero_le_one] using ht)
    have hxt : (x,t) ∈ S := ⟨ball_subset_closedBall hx,htz⟩
    have hmxt : ‖D.uncurry (x,t)‖ ∈ (fun p : P × ℝ => ‖D.uncurry p‖) '' S :=
      ⟨(x,t), hxt, rfl⟩
    exact hM hmxt
  have hDifferentiable (t : ℝ) (x : P) : HasFDerivAt (fun y => G y t) (D x t) x := by
    have hf' : ContDiff ℝ 1 (fun y : P => f (y,t)) := hf.comp (contDiff_id.prodMk contDiff_const)
    exact ((hf'.differentiable one_ne_zero x).hasFDerivAt).const_mul (w t)
  exact hasFDerivAt_integral_of_dominated_of_fderiv_le'' (μ := volume) (F := G) (F' := D)
    (ball_mem_nhds x₀ (by norm_num)) (Eventually.of_forall fun x => (hG' x).aestronglyMeasurable)
    ((hG' x₀).intervalIntegrable _ _) hD'.aestronglyMeasurable hBound
    (intervalIntegrable_const (c := M)) (Eventually.of_forall fun t x _ => hDifferentiable t x)

/-- Integrating over the unit axial interval preserves every finite
degree of smoothness in the transverse parameter. -/
theorem contDiff_weightedAxialInterval (w : ℝ → ℂ) (hw : Continuous w)
    {n : ℕ} {f : P × ℝ → ℂ} (hf : ContDiff ℝ n f) :
    ContDiff ℝ n (fun x : P => ∫ t in (0:ℝ)..1, w t*f (x,t)) := by
  induction n generalizing f with
  | zero =>
    rw [Nat.cast_zero,contDiff_zero]
    exact intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      ((hw.comp continuous_snd).mul hf.continuous) 0 1
  | succ n ih =>
    rw [Nat.cast_succ,contDiff_succ_iff_fderiv_apply]
    have h₁ : ContDiff ℝ 1 f := hf.of_le (by exact_mod_cast (Nat.succ_pos n))
    refine ⟨fun x => (hasFDerivAt_weightedAxialInterval w hw f h₁ x).differentiableAt, by simp,?_⟩
    intro v
    have he : (fun x : P => fderiv ℝ (fun z : P => ∫ t in (0:ℝ)..1, w t*f (z,t)) x v) =
        fun x : P => ∫ t in (0:ℝ)..1, w t*firstFDeriv f (x,t) v := by
      funext x
      have hD : Continuous (fun t : ℝ => w t • firstFDeriv f (x,t)) := hw.smul
        ((firstFDeriv_contDiff (n := n) (by simpa only [Nat.cast_succ] using hf)).continuous.comp
          (continuous_const.prodMk continuous_id))
      rw [(hasFDerivAt_weightedAxialInterval w hw f h₁ x).fderiv,
        ContinuousLinearMap.intervalIntegral_apply (hD.intervalIntegrable _ _) v]
      rfl
    rw [he]
    exact ih ((firstFDeriv_contDiff (n := n) (by simpa only [Nat.cast_succ] using hf)).clm_apply contDiff_const)

/-- A fixed axial weighted slice of a smooth field gives a smooth
periodic transverse row symbol in the physical cell. -/
theorem rowTransverseSymbol_axialWeightedRow_smooth (w : C(UnitAddCircle, ℂ))
    (f : C(Cell, ℂ)) (hf : SmoothPeriodicScalar f) : SmoothPeriodicScalar (rowTransverseSymbol (axialWeightedRow w f)) := by
  apply rowTransverseSymbol_smooth
  let F (z : (ℝ × ℝ) × ℝ) := f ![(z.2 : UnitAddCircle),(z.1.1 : UnitAddCircle),(z.1.2 : UnitAddCircle)]
  let k (z : (ℝ × ℝ) × ℝ) : Phase := ![z.2,z.1.1,z.1.2]
  have hk : ContDiff ℝ ∞ k := by
    apply contDiff_pi.mpr
    intro i
    fin_cases i
    · exact contDiff_snd
    · exact contDiff_fst.comp contDiff_fst
    · exact contDiff_snd.comp contDiff_fst
  have hF : ContDiff ℝ ∞ F := by
    convert hf.comp hk using 1
    funext z
    change f ![_,_,_] = f (torusProjection (k z))
    congr 1
    funext i
    fin_cases i <;> rfl
  have hEq (z : ℝ × ℝ) : axialWeightedRow w f ((z.1 : UnitAddCircle),(z.2 : UnitAddCircle)) =
      ∫ t in (0:ℝ)..1, w (t : UnitAddCircle)*F (z,t) := by
    change (∫ t : UnitAddCircle, w t*f ![t,(z.1 : UnitAddCircle),(z.2 : UnitAddCircle)] ∂μc) = _
    rw [AddCircle.integral_haarAddCircle]
    simp only [inv_one,one_smul]
    rw [← AddCircle.intervalIntegral_preimage (1:ℝ) 0,zero_add]
  simp_rw [hEq]
  exact contDiff_infty.mpr fun n => contDiff_weightedAxialInterval _
    (w.continuous.comp (AddCircle.continuous_mk' 1)) (hF.of_le (by simp))

end PeriodicAcoustic.Class44
