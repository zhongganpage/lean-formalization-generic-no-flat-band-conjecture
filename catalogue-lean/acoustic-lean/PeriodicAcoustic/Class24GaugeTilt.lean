import PeriodicAcoustic.Class21GaugeHop
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-! The exact tilt derivative of a stretched Riccati gauge hop costs
the same exponential angular width and one polynomial shift moment. -/

noncomputable section

open Set
open scoped BigOperators

namespace PeriodicAcoustic.Class24

open Class21

private theorem scaledTransverseHop_eq_sum (h : ℝ) (d : Fin 2 → ℝ) (g : Fin 2 → ℤ) :
    scaledTransverseHop h d g =
      ∑ j, (scaledTransverseHop h d g j) • Pi.single j (1 : ℂ) := by
  funext k
  simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,Pi.single_apply,mul_ite,mul_one,mul_zero,
    Finset.sum_ite_eq,Finset.mem_univ,ite_true]

private theorem norm_fderiv_scaledTransverseHop_le
    (h : ℝ) (hh : 0 ≤ h) (d K : Fin 2 → ℝ) (hd : ∀ j, 0 ≤ d j) (g : Fin 2 → ℤ)
    (D : (Fin 2 → ℂ) →L[ℂ] ℂ) (hD : ∀ j, 2*Real.pi*‖D (Pi.single j (1 : ℂ))‖ ≤ K j) :
    ‖D (-scaledTransverseHop h d g)‖ ≤ h*∑ j, d j*K j*|(g j : ℝ)| := by
  rw [scaledTransverseHop_eq_sum,map_neg,norm_neg,map_sum,Finset.mul_sum]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => ?_)
  rw [map_smul,norm_smul]
  simp only [scaledTransverseHop,Complex.norm_real,Real.norm_eq_abs,abs_mul,
    abs_of_nonneg (by positivity : 0 ≤ (2 : ℝ)),abs_of_nonneg Real.pi_pos.le,
    abs_of_nonneg hh,abs_of_nonneg (hd j)]
  calc
    _ = (h*d j*|(g j : ℝ)|)*(2*Real.pi*‖D (Pi.single j (1 : ℂ))‖) := by ring
    _ ≤ (h*d j*|(g j : ℝ)|)*K j :=
      mul_le_mul_of_nonneg_left (hD j) (mul_nonneg (mul_nonneg hh (hd j)) (abs_nonneg _))
    _ = _ := by ring

theorem norm_stretchedGaugeHopDifference_le
    (F : (Fin 2 → ℂ) → ℂ) (D : ℝ → (Fin 2 → ℂ) →L[ℂ] ℂ)
    (ξ : Fin 2 → ℂ) (h : ℝ) (hh : 0 ≤ h) (d K : Fin 2 → ℝ) (hd : ∀ j, 0 ≤ d j)
    (g : Fin 2 → ℤ)
    (hDiff : ∀ t ∈ Icc (0 : ℝ) 1, HasFDerivAt F (D t) (transverseHopPath ξ h d g t))
    (hCap : ∀ t ∈ Icc (0 : ℝ) 1, ∀ j, 2*Real.pi*‖D t (Pi.single j (1 : ℂ))‖ ≤ K j) :
    ‖F ξ-F (ξ-scaledTransverseHop h d g)‖ ≤ h*∑ j, d j*K j*|(g j : ℝ)| := by
  let v := scaledTransverseHop h d g
  let z := transverseHopPath ξ h d g
  let f (t : ℝ) := F (z t)
  have hz (t : ℝ) : HasDerivAt z (-v) t := by
    change HasDerivAt ((fun _ : ℝ => ξ)-fun x => id x • scaledTransverseHop h d g)
      (-scaledTransverseHop h d g) t
    simpa only [one_smul,zero_sub] using
      (hasDerivAt_const t ξ).sub ((hasDerivAt_id t).smul_const (scaledTransverseHop h d g))
  have hf (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : HasDerivAt f (D t (-v)) t :=
    ((hDiff t ht).restrictScalars ℝ).comp_hasDerivAt t (hz t)
  have hBound (t : ℝ) (ht : t ∈ Ico (0 : ℝ) 1) :
      ‖D t (-v)‖ ≤ h*∑ j, d j*K j*|(g j : ℝ)| :=
    norm_fderiv_scaledTransverseHop_le h hh d K hd g (D t) (hCap t (Ico_subset_Icc_self ht))
  have h := norm_image_sub_le_of_norm_deriv_le_segment_01'
    (fun t ht => (hf t ht).hasDerivWithinAt) hBound
  rw [norm_sub_rev] at h
  simpa only [f,z,transverseHopPath,zero_smul,one_smul,sub_zero] using h

/-- The derivative of the hop gauge in a scalar tilt direction, assuming
the two momentum derivative bounds supplied by the joint Riccati solution. -/
theorem norm_deriv_stretchedGaugeHop_le
    (F : ℝ → (Fin 2 → ℂ) → ℂ) (T : (Fin 2 → ℂ) → ℂ)
    (D DT : ℝ → (Fin 2 → ℂ) →L[ℂ] ℂ) (ℓ₀ : ℝ) (ξ : Fin 2 → ℂ)
    (h d₀ : ℝ) (hh : 0 < h) (hd₀ : 0 < d₀) (d K L : Fin 2 → ℝ)
    (hd : ∀ j, 0 ≤ d j) (g : Fin 2 → ℤ)
    (hTilt₁ : HasDerivAt (fun t => F t ξ) (T ξ) ℓ₀)
    (hTilt₂ : HasDerivAt (fun t => F t (ξ-scaledTransverseHop h d g))
      (T (ξ-scaledTransverseHop h d g)) ℓ₀)
    (hDiff : ∀ t ∈ Icc (0 : ℝ) 1, HasFDerivAt (F ℓ₀) (D t) (transverseHopPath ξ h d g t))
    (hCap : ∀ t ∈ Icc (0 : ℝ) 1, ∀ j, 2*Real.pi*|(D t (Pi.single j (1 : ℂ))).re| ≤ K j)
    (hTDiff : ∀ t ∈ Icc (0 : ℝ) 1, HasFDerivAt T (DT t) (transverseHopPath ξ h d g t))
    (hTCap : ∀ t ∈ Icc (0 : ℝ) 1, ∀ j, 2*Real.pi*‖DT t (Pi.single j (1 : ℂ))‖ ≤ L j) :
    ‖deriv (fun t => Complex.exp ((F t ξ-F t (ξ-scaledTransverseHop h d g))/((h*d₀ : ℝ) : ℂ))) ℓ₀‖ ≤
      Real.exp (gaugeAngularCost d₀ d K g)*gaugeAngularCost d₀ d L g := by
  let W (t : ℝ) := Complex.exp ((F t ξ-F t (ξ-scaledTransverseHop h d g))/((h*d₀ : ℝ) : ℂ))
  have hDeriv : HasDerivAt W
      (W ℓ₀*((T ξ-T (ξ-scaledTransverseHop h d g))/((h*d₀ : ℝ) : ℂ))) ℓ₀ :=
    ((hTilt₁.sub hTilt₂).div_const (((h*d₀ : ℝ) : ℂ))).cexp
  have hW : ‖W ℓ₀‖ ≤ Real.exp (gaugeAngularCost d₀ d K g) :=
    norm_gaugeHop_le (F ℓ₀) D ξ h d₀ hh hd₀ d K hd g hDiff hCap
  have hT : ‖(T ξ-T (ξ-scaledTransverseHop h d g))/((h*d₀ : ℝ) : ℂ)‖ ≤ gaugeAngularCost d₀ d L g := by
    rw [norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (mul_pos hh hd₀)]
    apply (div_le_iff₀ (mul_pos hh hd₀)).mpr
    refine (norm_stretchedGaugeHopDifference_le T DT ξ h hh.le d L hd g hTDiff hTCap).trans_eq ?_
    unfold gaugeAngularCost
    rw [Finset.sum_mul,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    field_simp [hd₀.ne']
  change ‖deriv W ℓ₀‖ ≤ _
  rw [hDeriv.deriv,norm_mul]
  exact mul_le_mul hW hT (norm_nonneg _) (Real.exp_nonneg _)

end PeriodicAcoustic.Class24
