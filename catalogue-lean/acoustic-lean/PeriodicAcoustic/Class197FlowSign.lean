import PeriodicAcoustic.Class197FlowModes

/-! The uniform form-domain bound for the finite negative-frequency sum. -/

noncomputable section

open MeasureTheory Set
open scoped Interval

namespace PeriodicAcoustic.Class197

variable {B H : Type*} [NormedAddCommGroup B] [NormedSpace ℂ B] [CompleteSpace B]
  [NormedAddCommGroup H] [NormedSpace ℂ H] [CompleteSpace H] {T θ : ℝ}

def liftedFlowOrbit (V : ℝ → B →L[ℂ] B) (j : ℤ) (u : B) (a : ℝ) : B :=
  flowPhase (-(flowFrequency T θ j)*a) • V a u

def liftedFlowProjection (V : ℝ → B →L[ℂ] B) (j : ℤ) (u : B) : B :=
  (T⁻¹ : ℝ) • ∫ a in (0:ℝ)..T, liftedFlowOrbit (T := T) (θ := θ) V j u a

theorem embed_liftedFlowProjection (U : BlochReturnFlow H T θ)
    (ι : B →L[ℂ] H) (V : ℝ → B →L[ℂ] B)
    (hV : ∀ a u, ι (V a u) = U.action a (ι u))
    (hCont : ∀ u, Continuous (fun a => V a u)) (j : ℤ) (u : B) :
    ι (liftedFlowProjection (T := T) (θ := θ) V j u) = flowProjection U j (ι u) := by
  have hC : Continuous (liftedFlowOrbit (T := T) (θ := θ) V j u) := by
    unfold liftedFlowOrbit flowPhase
    exact (by fun_prop : Continuous (fun a : ℝ =>
      Complex.exp (((-(flowFrequency T θ j)*a : ℝ) : ℂ)*Complex.I))).smul (hCont u)
  unfold liftedFlowProjection flowProjection
  change ι (((T⁻¹ : ℝ) : ℂ) • ∫ a in (0:ℝ)..T, liftedFlowOrbit (T := T) (θ := θ) V j u a) =
    ((T⁻¹ : ℝ) : ℂ) • ∫ a in (0:ℝ)..T, flowOrbit U j (ι u) a
  rw [map_smul,← ι.intervalIntegral_comp_comm (hC.intervalIntegrable _ _)]
  congr 1
  apply intervalIntegral.integral_congr
  intro a _
  simp only [liftedFlowOrbit,flowOrbit,map_smul,hV]

omit [CompleteSpace B] in
theorem norm_liftedFlowProjection_le {M : ℝ} (hT : 0 < T)
    (V : ℝ → B →L[ℂ] B) (hV : ∀ a ∈ Ι (0:ℝ) T, ‖V a‖ ≤ M) (j : ℤ) (u : B) :
    ‖liftedFlowProjection (T := T) (θ := θ) V j u‖ ≤ M*‖u‖ := by
  have h (a : ℝ) (ha : a ∈ Ι (0:ℝ) T) :
      ‖liftedFlowOrbit (T := T) (θ := θ) V j u a‖ ≤ M*‖u‖ := by
    simp only [liftedFlowOrbit,norm_smul,norm_flowPhase,one_mul]
    exact ((V a).le_opNorm u).trans (mul_le_mul_of_nonneg_right (hV a ha) (norm_nonneg _))
  have hh := intervalIntegral.norm_integral_le_of_norm_le_const h
  rw [sub_zero,abs_of_pos hT] at hh
  rw [liftedFlowProjection,norm_smul,Real.norm_eq_abs,abs_of_nonneg (inv_nonneg.mpr hT.le)]
  calc
    _ ≤ T⁻¹*(M*‖u‖*T) := mul_le_mul_of_nonneg_left hh (inv_nonneg.mpr hT.le)
    _ = M*‖u‖ := by field_simp [hT.ne']

def liftedFiniteFlowSign (V : ℝ → B →L[ℂ] B) (S : Finset ℤ) (u : B) : B :=
  u-(2:ℝ) • ∑ j ∈ S, liftedFlowProjection (T := T) (θ := θ) V j u

theorem embed_liftedFiniteFlowSign (U : BlochReturnFlow H T θ) (ι : B →L[ℂ] H)
    (V : ℝ → B →L[ℂ] B) (hV : ∀ a u, ι (V a u) = U.action a (ι u))
    (hCont : ∀ u, Continuous (fun a => V a u)) (S : Finset ℤ) (u : B) :
    ι (liftedFiniteFlowSign (T := T) (θ := θ) V S u) =
      ι u-(2:ℝ) • ∑ j ∈ S, flowProjection U j (ι u) := by
  change ι (u-((2:ℝ):ℂ) • ∑ j ∈ S, liftedFlowProjection (T := T) (θ := θ) V j u) =
    ι u-((2:ℝ):ℂ) • ∑ j ∈ S, flowProjection U j (ι u)
  simp only [map_sub,map_smul,map_sum,
    embed_liftedFlowProjection U ι V hV hCont]

omit [CompleteSpace B] in
/-- One common pullback bound gives a sign bound controlled only by the
number of negative modes in the comparison window. -/
theorem norm_liftedFiniteFlowSign_le {M : ℝ} (hT : 0 < T)
    (V : ℝ → B →L[ℂ] B) (hV : ∀ a ∈ Ι (0:ℝ) T, ‖V a‖ ≤ M)
    (S : Finset ℤ) (u : B) :
    ‖liftedFiniteFlowSign (T := T) (θ := θ) V S u‖ ≤ (1+2*(S.card : ℝ)*M)*‖u‖ := by
  have hsum : ‖∑ j ∈ S, liftedFlowProjection (T := T) (θ := θ) V j u‖ ≤
      (S.card : ℝ)*(M*‖u‖) := by
    calc
      _ ≤ ∑ j ∈ S, M*‖u‖ := (norm_sum_le _ _).trans
        (Finset.sum_le_sum (fun j _ => norm_liftedFlowProjection_le (θ := θ) hT V hV j u))
      _ = _ := by rw [Finset.sum_const,nsmul_eq_mul]
  apply (norm_sub_le _ _).trans
  rw [norm_smul,Real.norm_eq_abs,abs_of_pos (by norm_num : (0:ℝ)<2)]
  calc
    _ ≤ ‖u‖+2*((S.card : ℝ)*(M*‖u‖)) := by gcongr
    _ = _ := by ring

/-- An explicit uniformly bounded family of indices contains all squared
frequencies in a fixed upper energy window. -/
theorem flowFrequency_sq_finite_window (hT : 0 < T) (θ M : ℝ) (hM : 0 ≤ M) :
    ∃ N : ℕ, ∀ j : ℤ, flowFrequency T θ j ^ 2 ≤ M → j ∈ Finset.Icc (-(N:ℤ)) N := by
  obtain ⟨N,hN⟩ := exists_nat_ge ((T*Real.sqrt M+|θ|)/(2*Real.pi))
  refine ⟨N,fun j hj => ?_⟩
  have hω : |flowFrequency T θ j| ≤ Real.sqrt M := by
    apply le_of_sq_le_sq _ (Real.sqrt_nonneg M)
    simpa only [sq_abs,Real.sq_sqrt hM] using hj
  have hShift : |2*Real.pi*(j : ℝ)+θ| ≤ T*Real.sqrt M := by
    calc
      _ = |flowFrequency T θ j*T| := by rw [flowFrequency_mul_period hT.ne']
      _ = |flowFrequency T θ j| * T := by rw [abs_mul,abs_of_pos hT]
      _ ≤ _ := by simpa only [mul_comm] using mul_le_mul_of_nonneg_right hω hT.le
  have hJ : 2*Real.pi*|(j : ℝ)| ≤ T*Real.sqrt M+|θ| := by
    have hh := abs_sub_le (2*Real.pi*(j : ℝ)+θ) 0 θ
    rw [add_sub_cancel_right,sub_zero,zero_sub,abs_neg,abs_mul,abs_of_pos (by positivity : 0<2*Real.pi)] at hh
    exact hh.trans (add_le_add hShift le_rfl)
  have hBound : |(j : ℝ)| ≤ (N : ℝ) := by
    refine ((le_div_iff₀ (by positivity : 0<2*Real.pi)).2 ?_).trans hN
    simpa only [mul_comm] using hJ
  have hInt : |j| ≤ (N : ℤ) := by exact_mod_cast hBound
  exact Finset.mem_Icc.mpr (abs_le.mp hInt)

end PeriodicAcoustic.Class197
