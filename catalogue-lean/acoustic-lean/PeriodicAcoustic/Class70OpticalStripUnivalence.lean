import PeriodicAcoustic.Class70OpticalStripPrimitive
import PeriodicAcoustic.AxialOpticalChart
import Mathlib.Analysis.Complex.RealDeriv

/-! A normalized optical primitive agrees with the real coordinate and
retains its marked period throughout the complex strip. The positive
real part of its Jacobian makes it injective there. -/

noncomputable section

open Set

namespace PeriodicAcoustic.Class70

theorem opticalForward_agrees_real {a : ℝ} (ha : 0 < a) {J : ℝ → ℝ}
    (C : AxialOpticalChart J) {A F : ℂ → ℂ}
    (hA : ∀ x : ℝ, A x = (J x : ℂ))
    (hF₀ : F 0 = 0) (hF : ∀ z ∈ opticalStrip a, HasDerivAt F (A z) z) :
    ∀ x : ℝ, F x = (C.map x : ℂ) := by
  have hf (x : ℝ) : HasDerivAt (fun y : ℝ => F y) (J x : ℂ) x := by
    simpa only [hA] using (hF _ (ofReal_mem_opticalStrip ha x)).comp_ofReal
  have hg (x : ℝ) : HasDerivAt (fun y : ℝ => (C.map y : ℂ)) (J x : ℂ) x :=
    (C.deriv x).ofReal_comp
  have he := isOpen_univ.eqOn_of_deriv_eq
    (isPreconnected_univ : IsPreconnected (univ : Set ℝ))
    (fun x _ => (hf x).differentiableAt.differentiableWithinAt)
    (fun x _ => (hg x).differentiableAt.differentiableWithinAt)
    (fun x _ => (hf x).deriv.trans (hg x).deriv.symm)
    (mem_univ (0 : ℝ)) (by simp only [Complex.ofReal_zero,hF₀,C.map_zero])
  exact fun x => he (mem_univ x)

theorem opticalForward_add_int {a : ℝ} (ha : 0 < a) {A F : ℂ → ℂ}
    (hA : ∀ z ∈ opticalStrip a, ∀ n : ℤ, A (z+(n : ℂ)) = A z)
    (hF : ∀ z ∈ opticalStrip a, HasDerivAt F (A z) z)
    (hF₀ : F 0 = 0) (hFI : ∀ n : ℤ, F (n : ℂ) = (n : ℂ))
    {z : ℂ} (hz : z ∈ opticalStrip a) (n : ℤ) : F (z+(n : ℂ)) = F z+(n : ℂ) := by
  let G (w : ℂ) := F (w+(n : ℂ))-(n : ℂ)
  have hG (w : ℂ) (hw : w ∈ opticalStrip a) : HasDerivAt G (A w) w := by
    have h := ((hF _ (add_int_mem_opticalStrip hw n)).comp w
      ((hasDerivAt_id w).add_const (n : ℂ))).sub_const (n : ℂ)
    simpa only [G,Function.comp_def,id_eq,mul_one,hA w hw n] using! h
  have hzero : (0 : ℂ) ∈ opticalStrip a := by
    simpa only [Complex.ofReal_zero] using ofReal_mem_opticalStrip ha 0
  have hzeroeq : G 0 = F 0 := by simp only [G,zero_add,hFI,sub_self,hF₀]
  have hEq := (isOpen_opticalStrip a).eqOn_of_deriv_eq
    (convex_opticalStrip a).isPreconnected
    (fun w hw => (hG w hw).differentiableAt.differentiableWithinAt)
    (fun w hw => (hF w hw).differentiableAt.differentiableWithinAt)
    (fun w hw => (hG w hw).deriv.trans (hF w hw).deriv.symm)
    hzero hzeroeq
  exact sub_eq_iff_eq_add.mp (hEq hz)

theorem opticalForward_injOn {a : ℝ} {A F : ℂ → ℂ}
    (hF : ∀ z ∈ opticalStrip a, HasDerivAt F (A z) z)
    (hA : ∀ z ∈ opticalStrip a, 0 < (A z).re) : InjOn F (opticalStrip a) := by
  intro z hz w hw he
  by_contra hn
  have hd : w-z ≠ 0 := sub_ne_zero.mpr (Ne.symm hn)
  let γ (t : ℝ) := z+t • (w-z)
  let q (t : ℝ) := (F (γ t)/(w-z)).re
  have hγ (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : γ t ∈ opticalStrip a := by
    have h := (convex_opticalStrip a).lineMap_mem hz hw ht
    simpa only [γ,AffineMap.lineMap_apply_module',add_comm] using h
  have hγ' (t : ℝ) : HasDerivAt γ (w-z) t := by
    simpa only [γ,id_eq,one_smul] using
      ((hasDerivAt_id t).smul_const (w-z)).const_add z
  have hq (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : HasDerivAt q (A (γ t)).re t := by
    have h := (hF _ (hγ t ht)).complexToReal_fderiv.comp_hasDerivAt t (hγ' t)
    have h₁ : HasDerivAt (fun s => F (γ s)) (A (γ t)*(w-z)) t := by
      simpa only [Function.comp_def,smul_apply,one_apply_eq_self,smul_eq_mul] using! h
    have h₂ : HasDerivAt (fun s => F (γ s)/(w-z)) (A (γ t)) t := by
      simpa only [mul_div_cancel_right₀ _ hd] using h₁.div_const (w-z)
    exact Complex.reCLM.hasFDerivAt.comp_hasDerivAt t h₂
  have hm := strictMonoOn_of_deriv_pos (convex_Icc (0 : ℝ) 1)
    (fun t ht => (hq t ht).continuousAt.continuousWithinAt)
    (fun t ht => by rw [(hq t (interior_subset ht)).deriv]; exact hA _ (hγ t (interior_subset ht)))
  have ht := hm (left_mem_Icc.mpr zero_le_one) (right_mem_Icc.mpr zero_le_one) zero_lt_one
  have hγ₁ : γ 1 = w := by
    change z+(1 : ℝ) • (w-z) = w
    rw [one_smul,add_comm z,sub_add_cancel]
  simp only [q,hγ₁,γ,zero_smul,add_zero,he,lt_self_iff_false] at ht

end PeriodicAcoustic.Class70

