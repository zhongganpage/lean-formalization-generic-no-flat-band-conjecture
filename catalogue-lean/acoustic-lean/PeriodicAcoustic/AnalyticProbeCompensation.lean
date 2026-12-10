import PeriodicAcoustic.AnalyticTiltProbes
import PeriodicAcoustic.SignedProbeStability
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Order.Filter.Finite

/-! Operator-norm stability of the fixed two-level sign test along moved real probes. -/

noncomputable section

open Filter Asymptotics
open scoped Topology BigOperators

namespace PeriodicAcoustic.Remark098

abbrev ProbeIndex := Bool × Bool × Bool

def axialProjectionLinear : SignSamples →ₗ[ℂ] ℂ where
  toFun := axialProjection
  map_add' f g := by
    simp only [axialProjection,Pi.add_apply]
    ring
  map_smul' c f := by
    simp only [axialProjection,Pi.smul_apply,smul_eq_mul,RingHom.id_apply]
    ring

def transverseProjectionLinear : SignSamples →ₗ[ℂ] ℂ where
  toFun := transverseProjection
  map_add' f g := by
    simp only [transverseProjection,Pi.add_apply]
    ring
  map_smul' c f := by
    simp only [transverseProjection,Pi.smul_apply,smul_eq_mul,RingHom.id_apply]
    ring

def tiltSize (t : Tilt) : ℝ := |t.1| + |t.2|

/-- A purely imaginary longitude derivative and a nonzero real axial
momentum give the diagonal real Jacobian used to move the probes. -/
theorem frozen_realCharacteristic_jacobian (E : ℝ → ℂ) (η b ω : ℝ)
    (hη : (2*η : ℝ) ≠ 0) (hω : ω ≠ 0)
    (hE : HasDerivAt E (Complex.I*(ω : ℂ)) b) :
    HasFDerivAt (fun p : Tilt => (p.1^2 + (E p.2).re, (E p.2).im))
      (diagonalJacobian (2*η) ω hη hω).toContinuousLinearMap (η,b) := by
  have hη' : HasDerivAt (fun x : ℝ => x^2) (2*η) η := by
    simpa using (hasDerivAt_pow 2 η)
  have hfst : HasFDerivAt (@Prod.fst ℝ ℝ) (ContinuousLinearMap.fst ℝ ℝ ℝ) (η,b) := hasFDerivAt_fst
  have hsnd : HasFDerivAt (@Prod.snd ℝ ℝ) (ContinuousLinearMap.snd ℝ ℝ ℝ) (η,b) := hasFDerivAt_snd
  let A := (ContinuousLinearMap.toSpanSingleton ℝ (2*η)).comp (ContinuousLinearMap.fst ℝ ℝ ℝ)
  let B := (ContinuousLinearMap.toSpanSingleton ℝ (Complex.I*(ω : ℂ))).comp
    (ContinuousLinearMap.snd ℝ ℝ ℝ)
  have hA₀ := hη'.hasFDerivAt.comp (η,b) hfst
  have hB₀ := hE.hasFDerivAt.comp (η,b) hsnd
  have hA : HasFDerivAt (fun p : Tilt => p.1^2) A (η,b) := hA₀
  have hB : HasFDerivAt (fun p : Tilt => E p.2) B (η,b) := hB₀
  have hRe := Complex.reCLM.hasFDerivAt.comp (η,b) hB
  have hIm := Complex.imCLM.hasFDerivAt.comp (η,b) hB
  have heq : (A+Complex.reCLM.comp B).prod (Complex.imCLM.comp B) =
      (diagonalJacobian (2*η) ω hη hω).toContinuousLinearMap := by
    apply ContinuousLinearMap.ext
    intro p
    apply Prod.ext <;> simp [A,B,diagonalJacobian,Complex.mul_re,Complex.mul_im,mul_comm]
  rw [← heq]
  exact (hA.add hRe).prodMk hIm

private theorem tiltSize_nonneg (t : Tilt) : 0 ≤ tiltSize t :=
  add_nonneg (abs_nonneg _) (abs_nonneg _)

private theorem norm_le_tiltSize (t : Tilt) : ‖t‖ ≤ tiltSize t := by
  rw [Prod.norm_def,Real.norm_eq_abs,Real.norm_eq_abs,tiltSize]
  exact max_le (le_add_of_nonneg_right (abs_nonneg _)) (le_add_of_nonneg_left (abs_nonneg _))

private theorem finite_analytic_variation {ι E : Type*} [Fintype ι]
    [NormedAddCommGroup E] [NormedSpace ℝ E] (f : ι → Tilt → E)
    (hf : ∀ i, AnalyticAt ℝ (f i) 0) :
    ∃ C > 0, ∀ᶠ t in 𝓝 (0 : Tilt), ∀ i, ‖f i t - f i 0‖ ≤ C * tiltSize t := by
  classical
  have h (i : ι) : ∃ C > 0, ∀ᶠ t in 𝓝 (0 : Tilt), ‖f i t - f i 0‖ ≤ C * ‖t‖ := by
    obtain ⟨C,hC,hbound⟩ := (hf i).differentiableAt.isBigO_sub.exists_pos
    refine ⟨C,hC,?_⟩
    filter_upwards [hbound.bound] with t ht
    simpa only [sub_zero] using ht
  choose C hC hb using h
  let D := 1 + ∑ i, C i
  have hD : 0 < D := by
    dsimp [D]
    linarith [Finset.sum_nonneg (fun i (_ : i ∈ Finset.univ) => (hC i).le)]
  refine ⟨D,hD,?_⟩
  filter_upwards [Filter.eventually_all.mpr hb] with t ht i
  have hcD : C i ≤ D := by
    have hsum : C i ≤ ∑ j, C j :=
      Finset.single_le_sum (f := C) (fun j _ => (hC j).le) (Finset.mem_univ i)
    unfold D
    linarith
  apply (ht i).trans
  exact mul_le_mul hcD (norm_le_tiltSize t) (norm_nonneg _) hD.le

private theorem weighted_projection_change (π : SignSamples →ₗ[ℂ] ℂ)
    (hπ : ∀ f : SignSamples, ∀ ε : ℝ, (∀ i j, ‖f i j‖ ≤ ε) → ‖π f‖ ≤ ε)
    (w₀ w₁ : ℂ) (f₀ f₁ g₀ g₁ : SignSamples) {C : ℝ}
    (h₀ : ∀ i j, ‖f₀ i j-g₀ i j‖ ≤ C)
    (h₁ : ∀ i j, ‖f₁ i j-g₁ i j‖ ≤ C) :
    ‖(w₀*π f₀-w₁*π f₁)-(w₀*π g₀-w₁*π g₁)‖ ≤ (‖w₀‖+‖w₁‖)*C := by
  rw [show (w₀*π f₀-w₁*π f₁)-(w₀*π g₀-w₁*π g₁) =
    w₀*π (f₀-g₀)-w₁*π (f₁-g₁) by simp only [map_sub]; ring]
  refine (norm_sub_le _ _).trans ?_
  rw [norm_mul,norm_mul,add_mul]
  exact add_le_add (mul_le_mul_of_nonneg_left (hπ (f₀-g₀) C h₀) (norm_nonneg _))
    (mul_le_mul_of_nonneg_left (hπ (f₁-g₁) C h₁) (norm_nonneg _))

/-- The tilt constant is uniform over bounded static coefficient arrays, as
the optical probes depend analytically on tilt in the norm of the averaging operators. -/
theorem analytic_operator_probe_compensation {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (π : SignSamples →ₗ[ℂ] ℂ)
    (hπ : ∀ f : SignSamples, ∀ ε : ℝ, (∀ i j, ‖f i j‖ ≤ ε) → ‖π f‖ ≤ ε)
    (w₀ w₁ : ℂ) (hw : 0 < ‖w₀‖+‖w₁‖)
    (K : ProbeIndex → Tilt → E →L[ℝ] ℂ) (T : ProbeIndex → Tilt → ℂ)
    (hK : ∀ i, AnalyticAt ℝ (K i) 0) (hT : ∀ i, AnalyticAt ℝ (T i) 0)
    (hzero : ∀ B, w₀*π (fun i j => K (false,i,j) 0 B) =
      w₁*π (fun i j => K (true,i,j) 0 B))
    (hcontrast : w₀*π (fun i j => T (false,i,j) 0) ≠
      w₁*π (fun i j => T (true,i,j) 0)) :
    ∃ c > 0, ∃ C > 0, ∀ᶠ t in 𝓝 (0 : Tilt), ∀ (B : E) (ε : ℝ),
      (∀ i, ‖T i t-K i t B‖ ≤ ε) → c - C*(1+‖B‖)*tiltSize t ≤ ε := by
  obtain ⟨CK,hCK,hKbound⟩ := finite_analytic_variation K hK
  obtain ⟨CT,hCT,hTbound⟩ := finite_analytic_variation T hT
  let W := ‖w₀‖+‖w₁‖
  let D := max CK CT
  have hD : 0 < D := hCK.trans_le (le_max_left _ _)
  let c := ‖w₀*π (fun i j => T (false,i,j) 0)-w₁*π (fun i j => T (true,i,j) 0)‖/W
  have hc : 0 < c := div_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hcontrast)) hw
  refine ⟨c,hc,D,hD,?_⟩
  filter_upwards [hKbound,hTbound] with t hk ht B ε herr
  let s (level : Bool) (t' : Tilt) : SignSamples := fun i j => K (level,i,j) t' B
  let g (level : Bool) (t' : Tilt) : SignSamples := fun i j => T (level,i,j) t'
  have hk' (level i j : Bool) : ‖s level t i j-s level 0 i j‖ ≤ D*‖B‖*tiltSize t := by
    change ‖(K (level,i,j) t - K (level,i,j) 0) B‖ ≤ _
    calc
      _ ≤ ‖K (level,i,j) t-K (level,i,j) 0‖*‖B‖ := ContinuousLinearMap.le_opNorm _ _
      _ ≤ (CK*tiltSize t)*‖B‖ := mul_le_mul_of_nonneg_right (hk (level,i,j)) (norm_nonneg _)
      _ ≤ (D*tiltSize t)*‖B‖ := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (le_max_left _ _) (tiltSize_nonneg t)) (norm_nonneg _)
      _ = _ := by ring
  have ht' (level i j : Bool) : ‖g level t i j-g level 0 i j‖ ≤ D*tiltSize t :=
    (ht (level,i,j)).trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (tiltSize_nonneg t))
  have hs := weighted_projection_change π hπ w₀ w₁ _ _ _ _ (hk' false) (hk' true)
  have hg := weighted_projection_change π hπ w₀ w₁ _ _ _ _ (ht' false) (ht' true)
  have hs' : ‖(w₀*π (s false t)-w₁*π (s true t)) -
                 (w₀*π (s false 0)-w₁*π (s true 0))‖ ≤ (W*D)*‖B‖*tiltSize t :=
    hs.trans (le_of_eq (by dsimp [W]; ring))
  have hg' : ‖(w₀*π (g false t)-w₁*π (g true t)) -
                 (w₀*π (g false 0)-w₁*π (g true 0))‖ ≤ (W*D)*tiltSize t :=
    hg.trans (le_of_eq (by dsimp [W]; ring))
  have h := finite_probe_compensation π hπ w₀ w₁ hw
    (s false 0) (s true 0) (g false 0) (g true 0) (s false t) (s true t) (g false t) (g true t)
    (hzero B) hs' hg' (fun i j => herr (false,i,j)) (fun i j => herr (true,i,j))
  have hcD : W*D/W = D := by
    change (‖w₀‖+‖w₁‖)*D/(‖w₀‖+‖w₁‖) = D
    rw [mul_comm, mul_div_cancel_right₀ _ hw.ne']
  change c - (W*D/W)*(1+‖B‖)*tiltSize t ≤ ε at h
  rwa [hcD] at h

/-- The eight sample points stay on the real characteristic by the
two-component implicit function theorem at the zero-tilt probes. -/
theorem analytic_real_shell_probe_compensation {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (π : SignSamples →ₗ[ℂ] ℂ)
    (hπ : ∀ f : SignSamples, ∀ ε : ℝ, (∀ i j, ‖f i j‖ ≤ ε) → ‖π f‖ ≤ ε)
    (w₀ w₁ : ℂ) (hw : 0 < ‖w₀‖+‖w₁‖)
    (F : ProbeIndex → Tilt × Tilt → Tilt) (p₀ : ProbeIndex → Tilt)
    (d e : ProbeIndex → ℝ) (hd : ∀ i, d i ≠ 0) (he : ∀ i, e i ≠ 0)
    (h0 : ∀ i, F i (0,p₀ i) = 0) (hF : ∀ i, AnalyticAt ℝ (F i) (0,p₀ i))
    (hD : ∀ i, HasFDerivAt (fun p => F i (0,p))
      (diagonalJacobian (d i) (e i) (hd i) (he i)).toContinuousLinearMap (p₀ i))
    (K : ProbeIndex → Tilt × Tilt → E →L[ℝ] ℂ) (T : ProbeIndex → Tilt × Tilt → ℂ)
    (hK : ∀ i, AnalyticAt ℝ (K i) (0,p₀ i)) (hT : ∀ i, AnalyticAt ℝ (T i) (0,p₀ i))
    (hzero : ∀ B, w₀*π (fun i j => K (false,i,j) (0,p₀ (false,i,j)) B) =
      w₁*π (fun i j => K (true,i,j) (0,p₀ (true,i,j)) B))
    (hcontrast : w₀*π (fun i j => T (false,i,j) (0,p₀ (false,i,j))) ≠
      w₁*π (fun i j => T (true,i,j) (0,p₀ (true,i,j)))) :
    ∃ p : ProbeIndex → Tilt → Tilt, ∃ c > 0, ∃ C > 0,
      (∀ i, p i 0 = p₀ i ∧ AnalyticAt ℝ (p i) 0) ∧
      ∀ᶠ t in 𝓝 (0 : Tilt), (∀ i, F i (t,p i t) = 0) ∧ ∀ (B : E) (ε : ℝ),
        (∀ i, ‖T i (t,p i t)-K i (t,p i t) B‖ ≤ ε) →
           c - C*(1+‖B‖)*tiltSize t ≤ ε := by
  have hm (i : ProbeIndex) := analytic_tilt_probe (F i) (p₀ i) (hd i) (he i) (h0 i) (hF i) (hD i)
  choose p C hC hp ha hgraph using hm
  have hz : ∀ i, ((0 : Tilt),p i 0) = (0,p₀ i) := fun i => by rw [hp i]
  have hK' (i : ProbeIndex) : AnalyticAt ℝ (fun t => K i (t,p i t)) 0 := by
    have h := hK i
    rw [← hz i] at h
    exact h.comp (f := fun t => (t,p i t)) (analyticAt_id.prod (ha i))
  have hT' (i : ProbeIndex) : AnalyticAt ℝ (fun t => T i (t,p i t)) 0 := by
    have h := hT i
    rw [← hz i] at h
    exact h.comp (f := fun t => (t,p i t)) (analyticAt_id.prod (ha i))
  obtain ⟨c,hc,D,hDp,hbound⟩ := analytic_operator_probe_compensation π hπ w₀ w₁ hw
    (fun i t => K i (t,p i t)) (fun i t => T i (t,p i t)) hK' hT'
    (by simpa only [hp] using hzero) (by simpa only [hp] using hcontrast)
  have hg (i : ProbeIndex) : ∀ᶠ t in 𝓝 (0 : Tilt), F i (t,p i t) = 0 :=
    (hgraph i).mono fun _ ht => ht.1
  refine ⟨p,c,hc,D,hDp,fun i => ⟨hp i,ha i⟩,?_⟩
  filter_upwards [Filter.eventually_all.mpr hg,hbound] with t ht hb
  exact ⟨ht,hb⟩


end PeriodicAcoustic.Remark098
