import PeriodicAcoustic.AxialBranchLimit
import PeriodicAcoustic.Class214MeanInvariants

/-! Nonlinear phase comparison for the normalized Class 214 pencils. -/

noncomputable section

open Set Filter
open scoped Topology InnerProductSpace

namespace PeriodicAcoustic.Class214

/-- The physical axial sign test works for any perturbation of the weak
graph pairing. The mixed estimate need only hold on the actual tested vector. -/
theorem nonlinear_axial_gap_le_scale_speed (k : Phase) (j : Fin 3)
    {r μ δ C speed : ℝ} (hr : 0 ≤ r)
    (H : formGraph k →L[ℂ] formGraph k) (u : formGraph k)
    (hu : ‖formGraphValue k u‖ = 1)
    (hgap : ∀ n : Index, δ ≤ |momentum k n j^2-μ|)
    (heq : ∀ v : formGraph k,
      inner ℂ (formGraphGrad k j v) (formGraphGrad k j u) +
        (r : ℂ) * inner ℂ v (H u) =
          (μ : ℂ) * inner ℂ (formGraphValue k v) (formGraphValue k u))
    (hmix : -(inner ℂ (fourierSignGraph k (fun n => decide (momentum k n j^2 < μ)) u)
      (H u)).re ≤ C*speed) :
    δ ≤ r*C*speed := by
  let v := fourierSignGraph k (fun n => decide (momentum k n j^2 < μ)) u
  have ht := axial_gap_sign_test k j μ δ hgap u
  change δ * ‖formGraphValue k u‖^2 ≤ (inner ℂ (formGraphGrad k j v) (formGraphGrad k j u)).re -
    μ*(inner ℂ (formGraphValue k v) (formGraphValue k u)).re at ht
  rw [hu,one_pow,mul_one] at ht
  have he := congrArg Complex.re (heq v)
  simp only [Complex.add_re,Complex.re_ofReal_mul] at he
  have h : δ ≤ r * (-(inner ℂ v (H u)).re) := by linarith only [ht,he]
  exact h.trans (by simpa only [mul_assoc] using mul_le_mul_of_nonneg_left hmix hr)

/-- A nonnegative normalized graph branch whose logarithmic speed controls
the distance to the axial Fourier squares has a limit in those squares. -/
theorem nonlinear_axial_branch_limit (k : Phase) (j : Fin 3)
    (energy speed : ℝ → ℝ) {C : ℝ} (hC : 0 < C)
    (henergy : ∀ r ∈ Ioo (0 : ℝ) 1, 0 ≤ energy r)
    (hSpeed : ∀ r ∈ Ioo (0 : ℝ) 1, 0 ≤ speed r)
    (hd : ∀ r ∈ Ioo (0 : ℝ) 1, HasDerivAt energy (speed r) r)
    (hGap : ∀ r ∈ Ioo (0 : ℝ) 1, ∀ δ > 0,
      (∀ n : Index, δ ≤ |momentum k n j^2 - energy r|) → δ ≤ r*C*(speed r)) :
    ∃ L ∈ axialSquareValues (k j), Tendsto energy (𝓝[>] 0) (𝓝 L) := by
  obtain ⟨L,hL,_⟩ := exists_finite_right_limit_of_nonneg_derivative zero_lt_one hd henergy hSpeed
  refine ⟨L,limit_mem_of_local_slope_gap zero_lt_one hd hL ?_,hL⟩
  intro e he
  obtain ⟨d,hd',hG⟩ := axialSquareValues_gap he
  refine ⟨(d/2)/C,by positivity,d/2,by positivity,?_⟩
  intro r hr hnear
  have hnear' : |energy r-e| ≤ d/2 := abs_le.mpr ⟨by linarith [hnear.1],by linarith [hnear.2]⟩
  have hg (n : Index) : d/2 ≤ |momentum k n j^2-energy r| := by
    have hh := abs_sub_le (momentum k n j^2) (energy r) e
    have hz := hG _ (axialSquareValues_mem k j n)
    linarith only [hh,hz,hnear']
  apply (div_le_iff₀ hC).mpr
  simpa only [mul_right_comm r] using hGap r hr (d/2) (half_pos hd') hg

/-- The bounded and uniformly coercive inverse-trace branch has the stated
large-stiffness limit once its differentiated weak equation is available.
The derivative bound uses the nonnegative extra term from the varying form. -/
theorem inverseTrace_rescaled_branch_limit (k : Phase) (j : Fin 3)
    (H : ℝ → formGraph k →L[ℂ] formGraph k)
    (energy speed : ℝ → ℝ) (u : ℝ → formGraph k) {c M : ℝ}
    (hc : 0 < c) (hM : 0 < M)
    (hH : ∀ r ∈ Ioo (0 : ℝ) 1, ComplexCoercive (H r) c)
    (hNorm : ∀ r ∈ Ioo (0 : ℝ) 1, ‖H r‖ ≤ M)
    (hSpeed : ∀ r ∈ Ioo (0 : ℝ) 1, (inner ℂ (u r) (H r (u r))).re ≤ speed r)
    (hu : ∀ r ∈ Ioo (0 : ℝ) 1, ‖formGraphValue k (u r)‖ = 1)
    (heq : ∀ r ∈ Ioo (0 : ℝ) 1, ∀ v : formGraph k,
      inner ℂ (formGraphGrad k j v) (formGraphGrad k j (u r)) +
        (r : ℂ) * inner ℂ v (H r (u r)) =
          (energy r : ℂ) * inner ℂ (formGraphValue k v) (formGraphValue k (u r)))
    (hd : ∀ r ∈ Ioo (0 : ℝ) 1, HasDerivAt energy (speed r) r) :
    ∃ L ∈ axialSquareValues (k j), Tendsto energy (𝓝[>] 0) (𝓝 L) := by
  have hDiag (r : ℝ) (hr : r ∈ Ioo (0 : ℝ) 1) :
      0 ≤ (inner ℂ (u r) (H r (u r))).re :=
    (mul_nonneg hc.le (sq_nonneg _)).trans (hH r hr (u r))
  refine nonlinear_axial_branch_limit k j energy speed (div_pos hM hc) ?_
    (fun r hr => (hDiag r hr).trans (hSpeed r hr)) hd ?_
  · intro r hr
    have he := congrArg Complex.re (heq r hr (u r))
    have hval : (inner ℂ (formGraphValue k (u r)) (formGraphValue k (u r))).re = 1 := by
      change RCLike.re (inner ℂ (formGraphValue k (u r)) (formGraphValue k (u r))) = 1
      rw [← norm_sq_eq_re_inner,hu r hr,one_pow]
    simp only [Complex.add_re,Complex.re_ofReal_mul,hval,mul_one] at he
    exact he ▸ add_nonneg (inner_self_nonneg (𝕜 := ℂ)) (mul_nonneg hr.1.le (hDiag r hr))
  · intro r hr δ _ hgap
    have h := axial_gap_le_rescaled_energy k j hr.1.le hc (H r) (hH r hr) hgap
      (u r) (hu r hr) (heq r hr)
    refine h.trans ?_
    exact mul_le_mul
      (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right (hNorm r hr) hc.le) hr.1.le)
      (hSpeed r hr) (hDiag r hr) (mul_nonneg hr.1.le (div_nonneg hM.le hc.le))

/-- The determinant compensator has enough logarithmic derivative to
absorb the passive part of the physical sign test even as the passive
coercivity degenerates at infinite original scale. -/
theorem determinant_rescaled_branch_limit (k : Phase) (j : Fin 3)
    (Ha Hp : formGraph k →L[ℂ] formGraph k) {q : ℕ} {γ : ℝ} (hγ : 0 < γ)
    (energy : ℝ → ℝ) (u : ℝ → formGraph k) {C : ℝ}
    (hA : ∀ w, 0 ≤ (inner ℂ w (Ha w)).re)
    (hP : ∀ w, 0 ≤ (inner ℂ w (Hp w)).re)
    (hA_sign : ∀ w s, -(inner ℂ (fourierSignGraph k s w) (Ha w)).re ≤ C*(inner ℂ w (Ha w)).re)
    (hP_sign : ∀ w s, -(inner ℂ (fourierSignGraph k s w) (Hp w)).re ≤ (inner ℂ w (Hp w)).re)
    (hu : ∀ r ∈ Ioo (0 : ℝ) 1, ‖formGraphValue k (u r)‖ = 1)
    (heq : ∀ r ∈ Ioo (0 : ℝ) 1, ∀ v : formGraph k,
      inner ℂ (formGraphGrad k j v) (formGraphGrad k j (u r)) +
        (r : ℂ) * inner ℂ v (Ha (u r)) +
        (normalizedPassiveScale q γ r : ℂ) * inner ℂ v (Hp (u r)) =
          (energy r : ℂ) * inner ℂ (formGraphValue k v) (formGraphValue k (u r)))
    (hd : ∀ r ∈ Ioo (0 : ℝ) 1, HasDerivAt energy
      ((inner ℂ (u r) (Ha (u r))).re +
        deriv (normalizedPassiveScale q γ) r * (inner ℂ (u r) (Hp (u r))).re) r) :
    ∃ L ∈ axialSquareValues (k j), Tendsto energy (𝓝[>] 0) (𝓝 L) := by
  let a := normalizedPassiveScale q γ
  let speed := fun r => (inner ℂ (u r) (Ha (u r))).re +
    deriv a r * (inner ℂ (u r) (Hp (u r))).re
  let C' := max 1 C
  have hC' : 0 < C' := zero_lt_one.trans_le (le_max_left _ _)
  have h_a (r : ℝ) (hr : 0 < r) : 0 ≤ a r := by
    unfold a normalizedPassiveScale
    exact mul_nonneg hr.le (Real.rpow_nonneg (div_nonneg hr.le (add_pos hr hγ).le) _)
  have h_da (r : ℝ) (hr : 0 < r) : 0 ≤ deriv a r := by
    apply (nonneg_of_mul_nonneg_right _ hr)
    exact (h_a r hr).trans (normalizedPassiveScale_le_mul_deriv hγ hr)
  refine nonlinear_axial_branch_limit k j energy speed hC' ?_ ?_ hd ?_
  · intro r hr
    have he := congrArg Complex.re (heq r hr (u r))
    have hval : (inner ℂ (formGraphValue k (u r)) (formGraphValue k (u r))).re = 1 := by
      change RCLike.re (inner ℂ (formGraphValue k (u r)) (formGraphValue k (u r))) = 1
      rw [← norm_sq_eq_re_inner,hu r hr,one_pow]
    simp only [Complex.add_re,Complex.re_ofReal_mul,hval,mul_one] at he
    exact he ▸ add_nonneg (add_nonneg (inner_self_nonneg (𝕜 := ℂ))
      (mul_nonneg hr.1.le (hA _))) (mul_nonneg (h_a r hr.1) (hP _))
  · intro r hr
    exact add_nonneg (hA _) (mul_nonneg (h_da r hr.1) (hP _))
  · intro r hr δ _ hgap
    let s := fun n => decide (momentum k n j^2 < energy r)
    let v := fourierSignGraph k s (u r)
    have ht := axial_gap_sign_test k j (energy r) δ hgap (u r)
    change δ * ‖formGraphValue k (u r)‖^2 ≤ (inner ℂ (formGraphGrad k j v) _).re -
      energy r * (inner ℂ (formGraphValue k v) _).re at ht
    rw [hu r hr,one_pow,mul_one] at ht
    have he := congrArg Complex.re (heq r hr v)
    simp only [Complex.add_re,Complex.re_ofReal_mul] at he
    calc
      δ ≤ r * (-(inner ℂ v (Ha (u r))).re) + a r * (-(inner ℂ v (Hp (u r))).re) := by
        linarith only [ht,he]
      _ ≤ r * (C' *(inner ℂ (u r) (Ha (u r))).re) + a r * (inner ℂ (u r) (Hp (u r))).re :=
        add_le_add (mul_le_mul_of_nonneg_left
          ((hA_sign (u r) s).trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (hA _))) hr.1.le)
          (mul_le_mul_of_nonneg_left (hP_sign (u r) s) (h_a r hr.1))
      _ ≤ r * (C' *(inner ℂ (u r) (Ha (u r))).re) +
          (r*(C'*deriv a r)) * (inner ℂ (u r) (Hp (u r))).re := by
        refine add_le_add le_rfl (mul_le_mul_of_nonneg_right ?_ (hP _))
        exact (normalizedPassiveScale_le_mul_deriv hγ hr.1).trans
          (mul_le_mul_of_nonneg_left
            (by simpa using mul_le_mul_of_nonneg_right (le_max_left 1 C) (h_da r hr.1)) hr.1.le)
      _ = r*C'*speed r := by dsimp [speed]; ring

end PeriodicAcoustic.Class214
