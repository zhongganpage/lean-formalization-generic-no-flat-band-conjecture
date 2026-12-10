import PeriodicAcoustic.Class18FrozenVariation

/-! The inhomogeneous frozen scalar channel admits an explicit
uniform bound through the integrated forcing and the boundary defect. -/

noncomputable section

open Filter Matrix MeasureTheory Set
open scoped Matrix

namespace PeriodicAcoustic.Class18

open Class69

private theorem frozenFluxAdjugate_norm_le
    (F : ℝ → Matrix (Fin 2) (Fin 2) ℝ) (t : ℝ)
    (B : ℝ) (hB : ∀ i j, |F t i j| ≤ B) (r s : ℝ → ℂ) (i : Fin 2) :
    ‖frozenFluxAdjugate F r s t i‖ ≤ B*(‖r t‖+‖s t‖) := by
  have hEntry (j k : Fin 2) : ‖(F t j k:ℂ)‖ ≤ B := by
    simpa only [Complex.norm_real,Real.norm_eq_abs] using hB j k
  fin_cases i
  · change ‖(F t 1 1:ℂ)*r t-(F t 0 1:ℂ)*s t‖ ≤ _
    refine (norm_sub_le _ _).trans ?_
    rw [norm_mul,norm_mul,mul_add]
    exact add_le_add (mul_le_mul_of_nonneg_right (hEntry 1 1) (norm_nonneg _))
      (mul_le_mul_of_nonneg_right (hEntry 0 1) (norm_nonneg _))
  · change ‖(F t 0 0:ℂ)*s t-(F t 1 0:ℂ)*r t‖ ≤ _
    refine (norm_sub_le _ _).trans ?_
    rw [norm_mul,norm_mul,add_comm,mul_add]
    exact add_le_add (mul_le_mul_of_nonneg_right (hEntry 1 0) (norm_nonneg _))
      (mul_le_mul_of_nonneg_right (hEntry 0 0) (norm_nonneg _))

private theorem frozenFlux_matrix_component_le
    (F : Matrix (Fin 2) (Fin 2) ℝ)
    (B C : ℝ) (hB : 0 ≤ B) (hEntry : ∀ i j, |F i j| ≤ B)
    (z : Fin 2 → ℂ) (hz : ∀ j, ‖z j‖ ≤ C) (i : Fin 2) :
    ‖(F.map Complex.ofReal *ᵥ z) i‖ ≤ 2*B*C := by
  rw [Matrix.mulVec,dotProduct,Fin.sum_univ_two]
  simp only [Matrix.map_apply]
  have hb (j : Fin 2) : ‖(F i j:ℂ)*z j‖ ≤ B*C := by
    rw [norm_mul,Complex.norm_real,Real.norm_eq_abs]
    exact mul_le_mul (hEntry i j) (hz j) (norm_nonneg _) hB
  exact (norm_add_le _ _).trans ((add_le_add (hb 0) (hb 1)).trans_eq (by ring))

theorem frozenFlux_forced_Bloch_state_bound
    (a W : ℝ → ℝ) (F : ℝ → Matrix (Fin 2) (Fin 2) ℝ)
    (hInitial : F 0 = 1)
    (hValue : ∀ t j, HasDerivAt (fun s => F s 0 j) (a t*F t 1 j) t)
    (hFlux : ∀ t j, HasDerivAt (fun s => F s 1 j) (W t*F t 0 j) t)
    (u p r s : ℝ → ℂ) (hr : Continuous r) (hs : Continuous s)
    (hu : ∀ t, HasDerivAt u ((a t:ℂ)*p t+r t) t)
    (hp : ∀ t, HasDerivAt p ((W t:ℂ)*u t+s t) t)
    (hU : u 1 = frozenSourceMultiplier*u 0) (hP : p 1 = frozenSourceMultiplier*p 0)
    (B : ℝ) (hB : 0 ≤ B) (hCoeff : ∀ t ∈ Icc (0:ℝ) 1, |a t| ≤ B ∧ |W t| ≤ B) :
    let L := Real.exp B
    let K := 2*L*(4*L^2*((L+Real.exp (-1))/frozenBoundaryGap)+L)
    ∀ t ∈ Icc (0:ℝ) 1, ∀ i : Fin 2,
      ‖(![u t,p t]:Fin 2 → ℂ) i‖ ≤ K*(∫ v in (0:ℝ)..1, ‖r v‖+‖s v‖) := by
  intro L K
  let N := ∫ v in (0:ℝ)..1, ‖r v‖+‖s v‖
  have hN : 0 ≤ N := by
    apply intervalIntegral.integral_nonneg zero_le_one
    intro t _
    positivity
  have hL : 0 ≤ L := (Real.exp_pos _).le
  let w (t : ℝ) : Fin 2 → ℂ := ![u t,p t]
  let J (t : ℝ) (i : Fin 2) := ∫ v in (0:ℝ)..t, frozenFluxAdjugate F r s v i
  have hDet (t : ℝ) : (F t).det = 1 := realScalarFundamental_det_eq_one a W F hInitial hValue hFlux t
  have hEntry (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) (i j : Fin 2) : |F t i j| ≤ L :=
    realScalarFundamental_entry_bound a W F hInitial hValue hFlux B hB hCoeff j i t ht
  have hJ (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) (i : Fin 2) : ‖J t i‖ ≤ L*N := by
    let n (v : ℝ) := ‖r v‖+‖s v‖
    have hn : Continuous n := hr.norm.add hs.norm
    have hJc := frozenFluxAdjugate_continuous a W F hValue hFlux r s hr hs i
    calc
      _ ≤ ∫ v in (0:ℝ)..t, ‖frozenFluxAdjugate F r s v i‖ :=
        intervalIntegral.norm_integral_le_integral_norm ht.1
      _ ≤ ∫ v in (0:ℝ)..t, L*n v :=
        intervalIntegral.integral_mono_on ht.1 (hJc.norm.intervalIntegrable _ _)
          ((continuous_const.mul hn).intervalIntegrable _ _)
          (fun v hv => frozenFluxAdjugate_norm_le F v L
            (hEntry v ⟨hv.1,hv.2.trans ht.2⟩) r s i)
      _ ≤ ∫ v in (0:ℝ)..1, L*n v := by
        rw [intervalIntegral.integral_of_le ht.1,intervalIntegral.integral_of_le zero_le_one]
        apply setIntegral_mono_set ((continuous_const.mul hn).intervalIntegrable (0:ℝ) 1).1
        · exact Eventually.of_forall (fun x => mul_nonneg hL (add_nonneg (norm_nonneg _) (norm_nonneg _)))
        · exact Eventually.of_forall (fun x hx => ⟨hx.1,hx.2.trans ht.2⟩)
      _ = _ := by rw [intervalIntegral.integral_const_mul]
  have hZero (i : Fin 2) : frozenFluxAdjugate F u p 0 i = w 0 i := by
    fin_cases i
    · change (F 0 1 1:ℂ)*u 0-(F 0 0 1:ℂ)*p 0 = u 0
      rw [hInitial]
      norm_num [Matrix.one_apply]
    · change (F 0 0 0:ℂ)*p 0-(F 0 1 0:ℂ)*u 0 = p 0
      rw [hInitial]
      norm_num [Matrix.one_apply]
  have hV (t : ℝ) : w t = (F t).map Complex.ofReal *ᵥ (w 0+J t) := by
    have hEq : (fun i => frozenFluxAdjugate F u p t i) = w 0+J t := by
      funext i
      change frozenFluxAdjugate F u p t i = w 0 i+J t i
      rw [show J t i = frozenFluxAdjugate F u p t i-frozenFluxAdjugate F u p 0 i from
          frozenFluxAdjugate_integral_eq_sub a W F hValue hFlux u p r s hr hs hu hp t i,hZero]
      abel
    exact (frozenFluxAdjugate_reconstruct F t (hDet t) u p).symm.trans (by rw [hEq])
  have hBloch : w 1 = frozenSourceMultiplier • w 0 := by
    funext i
    fin_cases i
    · exact hU
    · exact hP
  let R : Fin 2 → ℂ := -((F 1).map Complex.ofReal *ᵥ J 1)
  have hR : frozenBoundaryMatrix (F 1) *ᵥ w 0 = R := by
    rw [frozenBoundaryMatrix,Matrix.sub_mulVec,Matrix.smul_mulVec,Matrix.one_mulVec,← hBloch,hV 1,
      Matrix.mulVec_add]
    simp only [R]
    abel
  have hRb (i : Fin 2) : ‖R i‖ ≤ 2*L*(L*N) := by
    change ‖-((F 1).map Complex.ofReal *ᵥ J 1) i‖ ≤ _
    rw [norm_neg]
    exact frozenFlux_matrix_component_le (F 1) L (L*N) hL
      (hEntry 1 (right_mem_Icc.mpr zero_le_one)) (J 1) (hJ 1 (right_mem_Icc.mpr zero_le_one)) i
  let Q := (L+Real.exp (-1))/frozenBoundaryGap
  have hQ : 0 ≤ Q := div_nonneg (add_nonneg hL (Real.exp_pos _).le) frozenBoundaryGap_pos.le
  have hWb (i : Fin 2) : ‖w 0 i‖ ≤ (4*L^2*Q)*N := by
    have h := frozenBoundaryMatrix_solution_bound (F 1) (hDet 1) L
      (hEntry 1 (right_mem_Icc.mpr zero_le_one)) (w 0) R hR i
    calc
      _ ≤ Q*(‖R 0‖+‖R 1‖) := h
      _ ≤ Q*(2*L*(L*N)+2*L*(L*N)) := mul_le_mul_of_nonneg_left (add_le_add (hRb 0) (hRb 1)) hQ
      _ = _ := by ring
  intro t ht i
  change ‖w t i‖ ≤ K*N
  rw [hV t]
  have hz (j : Fin 2) : ‖(w 0+J t) j‖ ≤ (4*L^2*Q+L)*N := by
    calc
      _ ≤ ‖w 0 j‖+‖J t j‖ := norm_add_le _ _
      _ ≤ (4*L^2*Q)*N+L*N := add_le_add (hWb j) (hJ t ht j)
      _ = _ := by ring
  exact (frozenFlux_matrix_component_le (F t) L _ hL (hEntry t ht) _ hz i).trans_eq (by
    dsimp only [K,Q]
    ring)

end PeriodicAcoustic.Class18
