import PeriodicAcoustic.BlochClosedForm
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! Smooth square-integrable functions with square-integrable classical
momenta belong to the closure of the physical compactly supported graph. -/

noncomputable section
open Filter MeasureTheory Set
open scoped Topology ContDiff ENNReal

namespace PeriodicAcoustic

private theorem whole_norm_sq (f : Phase → ℂ) (hf : MemLp f 2 volume) :
    ‖hf.toLp f‖^2 = ∫ x, ‖f x‖^2 := by
  let v := hf.toLp f
  calc
    _ = RCLike.re (inner ℂ v v) := norm_sq_eq_re_inner (𝕜 := ℂ) _
    _ = ∫ x, RCLike.re (inner ℂ (v x) (v x)) := (integral_re (L2.integrable_inner v v)).symm
    _ = _ := by
      apply integral_congr_ae
      filter_upwards [hf.coeFn_toLp] with x hx
      change v x = f x at hx
      simp [hx,← Complex.ofReal_pow]

private theorem dominated_toLp (F : ℕ → Phase → ℂ) (f : Phase → ℂ) (hF : ∀ n, MemLp (F n) 2 volume)
    (hf : MemLp f 2 volume) (B : Phase → ℝ) (hB : Integrable B)
    (hb : ∀ n x, ‖F n x - f x‖^2 ≤ B x) (hl : ∀ x, Tendsto (fun n => F n x) atTop (𝓝 (f x))) :
    Tendsto (fun n => (hF n).toLp _) atTop (𝓝 (hf.toLp _)) := by
  have hi : Tendsto (fun n => ∫ x, ‖F n x-f x‖^2) atTop (𝓝 0) := by
    have hbound (n : ℕ) : ∀ᵐ x : Phase ∂volume, ‖‖F n x-f x‖^2‖ ≤ B x := by
      apply Eventually.of_forall
      intro x
      rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]
      exact hb n x
    have hlim (x : Phase) : Tendsto (fun n => ‖F n x-f x‖^2) atTop (𝓝 0) := by
      simpa using (((hl x).sub (tendsto_const_nhds (x := f x))).norm.pow 2)
    have hh := tendsto_integral_of_dominated_convergence (F := fun n x => ‖F n x-f x‖^2)
      (f := fun _ => (0:ℝ)) B
      (fun n => ((hF n).1.sub hf.1).norm.pow 2) hB hbound (Eventually.of_forall hlim)
    simpa only [integral_zero] using hh
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have he (n : ℕ) : ‖(hF n).toLp _-hf.toLp _‖^2 = ∫ x, ‖F n x-f x‖^2 := by
    rw [← MemLp.toLp_sub]
    exact whole_norm_sq _ _
  have h := Real.continuous_sqrt.continuousAt.tendsto.comp hi
  simpa only [Function.comp_def, ← he, Real.sqrt_sq (norm_nonneg _), Real.sqrt_zero] using h

private def dilation (t : ℝ) : Phase →L[ℝ] Phase := t • ContinuousLinearMap.id ℝ Phase

private theorem scaled_product_rule (χ u : Phase → ℂ) (hχ : ContDiff ℝ ∞ χ) (hu : ContDiff ℝ ∞ u)
    (t : ℝ) (j : Fin 3) (x : Phase) :
    wholeSpaceMomentumValue j (fun y => χ (dilation t y)*u y) x =
      χ (dilation t x)*wholeSpaceMomentumValue j u x +
        (t:ℂ)*wholeSpaceMomentumValue j χ (dilation t x)*u x := by
  have hsc := (dilation t).differentiableAt (x := x)
  have hχ' := hχ.differentiable (by simp) (dilation t x)
  unfold wholeSpaceMomentumValue
  change -Complex.I * (fderiv ℝ ((χ ∘ dilation t) * u) x) (coordinateUnit j) = _
  rw [fderiv_mul (hχ'.comp x hsc) (hu.differentiable (by simp) x),
    fderiv_comp x hχ' hsc, (dilation t).fderiv]
  simp [dilation,Complex.real_smul,smul_eq_mul]
  ring

private def eps (n : ℕ) : ℝ := ((n:ℝ)+1)⁻¹

private theorem eps_bound (n : ℕ) : 0 < eps n ∧ eps n ≤ 1 := by
  unfold eps
  exact ⟨by positivity, (inv_le_one₀ (by positivity)).mpr (by linarith [Nat.cast_nonneg (α := ℝ) n])⟩

private theorem eps_lim : Tendsto eps atTop (𝓝 0) := by
  unfold eps
  simpa [one_div] using (tendsto_one_div_add_atTop_nhds_zero_nat : Tendsto
    (fun n : ℕ => (1:ℝ)/((n:ℝ)+1)) atTop (𝓝 0))

set_option maxHeartbeats 600000 in
private theorem smooth_cutoff_exists : ∃ χ : Phase → ℂ, ContDiff ℝ ∞ χ ∧ HasCompactSupport χ ∧
    χ 0 = 1 ∧ ∀ x, ‖χ x‖ ≤ 1 := by
  obtain ⟨b,_,hb,hs,hbound,h0⟩ := exists_contDiff_tsupport_subset (n := ⊤)
    (x := (0:Phase)) (s := Set.univ) Filter.univ_mem
  let χ : Phase → ℂ := Complex.ofReal ∘ b
  have hsmooth : ContDiff ℝ ∞ χ := Complex.ofRealCLM.contDiff.comp hs
  have hc : HasCompactSupport χ := hb.comp_left (g := Complex.ofReal) Complex.ofReal_zero
  refine ⟨χ,hsmooth,hc,?_,?_⟩
  · simp [χ,h0]
  · intro x
    have hx := hbound (mem_range_self x)
    change 0 ≤ b x ∧ b x ≤ 1 at hx
    simpa [χ,abs_of_nonneg hx.1] using hx.2

/-- Classical smooth whole-space graph data are in the closed physical
form domain as soon as the function and its three momenta belong to L². -/
theorem smooth_graph_mem_wholeSpaceClosedForm (u : Phase → ℂ) (hu : ContDiff ℝ ∞ u)
    (hv : MemLp u 2 volume) (hg : ∀ j, MemLp (wholeSpaceMomentumValue j u) 2 volume) :
    (fun i : BlochFormIndex => i.elim (hv.toLp u) (fun j => (hg j).toLp _)) ∈ wholeSpaceClosedForm := by
  obtain ⟨χ,hχ,hχc,hχ0,hχb⟩ := smooth_cutoff_exists
  let f (n : ℕ) := fun x : Phase => χ (dilation (eps n) x)*u x
  have hf (n : ℕ) : ContDiff ℝ ∞ (f n) := (hχ.comp (dilation (eps n)).contDiff).mul hu
  have hs (n : ℕ) : HasCompactSupport (f n) := by
    have hh : HasCompactSupport (fun x : Phase => χ (dilation (eps n) x)) :=
      hχc.comp_homeomorph (Homeomorph.smulOfNeZero (eps n) (eps_bound n).1.ne')
    exact hh.mul_right
  let F (n : ℕ) := wholeSpaceCoreGraphData (f n) (hf n) (hs n)
  apply mem_closure_iff_seq_limit.mpr
  refine ⟨F,fun n => ⟨f n,hf n,hs n,rfl⟩,tendsto_pi_nhds.mpr ?_⟩
  have hsh (x : Phase) : Tendsto (fun n => dilation (eps n) x) atTop (𝓝 0) := by
    simpa [dilation] using eps_lim.smul (tendsto_const_nhds (x := x))
  have hlim (x : Phase) : Tendsto (fun n => χ (dilation (eps n) x)) atTop (𝓝 1) := by
    rw [← hχ0]
    exact hχ.continuous.continuousAt.tendsto.comp (hsh x)
  have hvI := hv.integrable_norm_pow (by decide : 2 ≠ 0)
  rintro (_ | j)
  · apply dominated_toLp (F := f) (f := u) (hF := fun n => (hf n).continuous.memLp_of_hasCompactSupport (hs n))
      (hf := hv) (B := fun x => 4*‖u x‖^2) (hB := hvI.const_mul 4)
    · intro n x
      have hh : ‖f n x‖ ≤ ‖u x‖ := by
        simpa [f,norm_mul] using mul_le_mul_of_nonneg_right (hχb (dilation (eps n) x)) (norm_nonneg (u x))
      have hz := (norm_sub_le (f n x) (u x)).trans (add_le_add hh (le_refl ‖u x‖))
      nlinarith only [pow_le_pow_left₀ (norm_nonneg _) hz 2]
    · intro x
      simpa [f] using (hlim x).mul (tendsto_const_nhds (x := u x))
  · let D := wholeSpaceMomentumValue j
    have hcD := wholeSpaceMomentumValue_continuous hχ j
    obtain ⟨C,hC⟩ := (wholeSpaceMomentumValue_hasCompactSupport hχc j).exists_bound_of_continuous hcD
    have hc0 : 0 ≤ C := (norm_nonneg _).trans (hC 0)
    have hG : Integrable (fun x => ‖D u x‖^2) := (hg j).integrable_norm_pow (by decide : 2 ≠ 0)
    let B := fun x => 8*‖D u x‖^2+(2*C^2)*‖u x‖^2
    have hB : Integrable B := (hG.const_mul 8).add (hvI.const_mul _)
    apply dominated_toLp (F := fun n => D (f n)) (f := D u)
      (hF := fun n => wholeSpaceMomentumValue_memLp (hf n) (hs n) j) (hf := hg j) (B := B) (hB := hB)
    · intro n x
      have he := scaled_product_rule χ u hχ hu (eps n) j x
      change D (f n) x = χ (dilation (eps n) x)*D u x + (eps n:ℂ)*D χ (dilation (eps n) x)*u x at he
      have hfirst : ‖χ (dilation (eps n) x)*D u x‖ ≤ ‖D u x‖ := by
        simpa [norm_mul] using mul_le_mul_of_nonneg_right (hχb _) (norm_nonneg (D u x))
      have hsecond : ‖(eps n:ℂ)*D χ (dilation (eps n) x)*u x‖ ≤ C*‖u x‖ := by
        rw [norm_mul,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (eps_bound n).1]
        apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
        exact (mul_le_mul_of_nonneg_right (eps_bound n).2 (norm_nonneg _)).trans (by simpa [D] using hC _)
      have hz₀ := (norm_add_le (χ (dilation (eps n) x)*D u x)
        ((eps n:ℂ)*D χ (dilation (eps n) x)*u x)).trans (add_le_add hfirst hsecond)
      rw [← he] at hz₀
      have hz := (norm_sub_le (D (f n) x) (D u x)).trans (add_le_add hz₀ (le_refl ‖D u x‖))
      dsimp only [B]
      nlinarith only [pow_le_pow_left₀ (norm_nonneg _) hz 2, sq_nonneg (2*‖D u x‖-C*‖u x‖)]
    · intro x
      have hD := hcD.continuousAt.tendsto.comp (hsh x)
      have hε := Complex.continuous_ofReal.continuousAt.tendsto.comp eps_lim
      have ht := ((hlim x).mul (tendsto_const_nhds (x := D u x))).add
        ((hε.mul hD).mul (tendsto_const_nhds (x := u x)))
      simpa [D,f,scaled_product_rule χ u hχ hu,Function.comp_def] using ht

end PeriodicAcoustic
