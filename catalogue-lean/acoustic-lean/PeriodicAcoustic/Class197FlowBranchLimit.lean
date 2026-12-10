import PeriodicAcoustic.Class197FlowBranchBound
import PeriodicAcoustic.AxialSlopeLimit

/-! A finite limiting slope lands in the forced squares of the flow return. -/

noncomputable section

open Set Filter
open scoped Interval Topology InnerProductSpace

namespace PeriodicAcoustic.Class197

theorem flowSquareValues_gap {T θ x : ℝ} (hT : T ≠ 0)
    (hx : x ∉ Set.range (fun j : ℤ => flowFrequency T θ j ^ 2)) :
    ∃ δ > 0, ∀ j : ℤ, δ ≤ |flowFrequency T θ j ^ 2-x| := by
  have hT2 : 0 < T^2 := sq_pos_of_ne_zero hT
  have hMul (j : ℤ) : flowFrequency T θ j ^ 2*T^2 = (2*Real.pi*(j : ℝ)+θ)^2 := by
    rw [←mul_pow,flowFrequency_mul_period hT]
  have hx' : x*T^2 ∉ axialSquareValues θ := by
    rintro ⟨j,hj⟩
    exact hx ⟨j,mul_right_cancel₀ (pow_ne_zero 2 hT) ((hMul j).trans hj)⟩
  obtain ⟨d,hd,hG⟩ := axialSquareValues_gap hx'
  refine ⟨d/T^2,div_pos hd hT2,fun j => ?_⟩
  have hj := hG ((2*Real.pi*(j : ℝ)+θ)^2) ⟨j,rfl⟩
  rw [←hMul j,←sub_mul,abs_mul,abs_of_pos hT2] at hj
  exact (div_le_iff₀ hT2).2 hj

variable {B H : Type*} [NormedAddCommGroup B] [NormedSpace ℂ B] [CompleteSpace B]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {T θ : ℝ} (U : BlochReturnFlow H T θ)

/-- The exact weighted-flow sign estimate constrains a rescaled branch
to a single closed square-frequency set in the large-stiffness limit. -/
theorem rescaled_flow_branch_limit (hT : 0 < T)
    (ι D : B →L[ℂ] H) (hD : ∀ u, HasDerivAt (fun a => U.action a (ι u)) (D u) 0)
    (V : ℝ → B →L[ℂ] B) (hIntertwine : ∀ a u, ι (V a u) = U.action a (ι u))
    (hCont : ∀ u, Continuous (fun a => V a u)) {M C c : ℝ}
    (hM : 0 ≤ M) (hV : ∀ a ∈ Ι (0:ℝ) T, ‖V a‖ ≤ M)
    (hC : 0 ≤ C) (hc : 0 < c)
    (F : B → B → ℂ) (hBound : ∀ u v, ‖F u v‖ ≤ C*‖u‖*‖v‖)
    (hCoerce : ∀ u, c*‖u‖^2 ≤ (F u u).re)
    (energy : ℝ → ℝ) (u : ℝ → B)
    (hnorm : ∀ r ∈ Ioo (0:ℝ) 1, ‖ι (u r)‖ = 1)
    (heq : ∀ r ∈ Ioo (0:ℝ) 1, ∀ v : B,
      inner ℂ (D v) (D (u r))+(r : ℂ)*F v (u r) = (energy r : ℂ)*inner ℂ (ι v) (ι (u r)))
    (hd : ∀ r ∈ Ioo (0:ℝ) 1, HasDerivAt energy (F (u r) (u r)).re r) :
    ∃ L ∈ Set.range (fun j : ℤ => flowFrequency T θ j ^ 2), Tendsto energy (𝓝[>] 0) (𝓝 L) := by
  have hF (r : ℝ) : 0 ≤ (F (u r) (u r)).re :=
    (mul_nonneg hc.le (sq_nonneg _)).trans (hCoerce (u r))
  have hEn (r : ℝ) (hr : r ∈ Ioo (0:ℝ) 1) : 0 ≤ energy r := by
    have h := congrArg Complex.re (heq r hr (u r))
    have hn : (inner ℂ (ι (u r)) (ι (u r))).re = 1 := by
      change RCLike.re (inner ℂ (ι (u r)) (ι (u r))) = 1
      rw [←norm_sq_eq_re_inner,hnorm r hr,one_pow]
    simp only [Complex.add_re,Complex.re_ofReal_mul,hn,mul_one] at h
    exact h ▸ add_nonneg (inner_self_nonneg (𝕜 := ℂ)) (mul_nonneg hr.1.le (hF r))
  obtain ⟨L,hL,_⟩ := exists_finite_right_limit_of_nonneg_derivative zero_lt_one hd hEn (fun r _ => hF r)
  refine ⟨L,limit_mem_of_local_slope_gap zero_lt_one hd hL ?_,hL⟩
  intro e he
  obtain ⟨d,hd',hGap⟩ := flowSquareValues_gap hT.ne' he
  let A := max 0 (e+d/2)
  obtain ⟨N,hN⟩ := flowFrequency_sq_finite_window hT θ A (le_max_left _ _)
  let I := Finset.Icc (-(N:ℤ)) N
  let Ctot := (C+1)*(1+2*(I.card : ℝ)*M)/c
  have hCt : 0 < Ctot := by unfold Ctot; positivity
  refine ⟨(d/2)/Ctot,by positivity,d/2,by positivity,?_⟩
  intro r hr hnear
  have hnear' : |energy r-e| ≤ d/2 := abs_le.mpr ⟨by linarith [hnear.1], by linarith [hnear.2]⟩
  let S := I.filter (fun j => flowFrequency T θ j ^ 2 < energy r)
  have hS (j : ℤ) : j ∈ S ↔ flowFrequency T θ j ^ 2 < energy r := by
    simp only [S,Finset.mem_filter]
    refine ⟨And.right,fun hj => ⟨?_,hj⟩⟩
    apply hN j
    exact hj.le.trans (hnear.2.le.trans (le_max_right _ _))
  have hg (j : ℤ) : d/2 ≤ |flowFrequency T θ j ^ 2-energy r| := by
    have hh := abs_sub_le (flowFrequency T θ j ^ 2) (energy r) e
    linarith only [hGap j,hnear',hh]
  have hTest := flow_rescaled_energy_sign_bound U hT ι D hD V hIntertwine hCont hM hV hC hc
    hr.1.le F hBound hCoerce S hS hg (u r) (hnorm r hr) (heq r hr)
  have hCard : (S.card : ℝ) ≤ (I.card : ℝ) := by
    exact_mod_cast Finset.card_le_card (Finset.filter_subset _ _)
  have hNonneg : 0 ≤ (F (u r) (u r)).re/c := div_nonneg (hF r) hc.le
  have hr0 : 0 ≤ r := hr.1.le
  have hC1 : C ≤ C+1 := by linarith
  have hrC : 0 ≤ r*(C+1) := by positivity
  apply (div_le_iff₀ hCt).2
  calc
    d/2 ≤ r*C*(1+2*(S.card : ℝ)*M)*((F (u r) (u r)).re/c) := hTest
    _ ≤ r*(C+1)*(1+2*(I.card : ℝ)*M)*((F (u r) (u r)).re/c) := by gcongr
    _ = r*(F (u r) (u r)).re*Ctot := by unfold Ctot; ring

theorem flow_periodic_antiperiodic_limits_distinct {T : ℝ} (hT : T ≠ 0) {f g : ℝ → ℝ} {L₀ L₁ : ℝ}
    (h₀ : L₀ ∈ Set.range (fun j : ℤ => flowFrequency T 0 j ^ 2))
    (h₁ : L₁ ∈ Set.range (fun j : ℤ => flowFrequency T Real.pi j ^ 2))
    (hf : Tendsto f (𝓝[>] 0) (𝓝 L₀)) (hg : Tendsto g (𝓝[>] 0) (𝓝 L₁)) :
    ¬ f =ᶠ[𝓝[>] 0] g := by
  intro h
  obtain ⟨i,rfl⟩ := h₀
  obtain ⟨j,rfl⟩ := h₁
  exact periodic_antiperiodic_frequency_sq_ne hT i j (tendsto_nhds_unique (hf.congr' h) hg)

end PeriodicAcoustic.Class197
