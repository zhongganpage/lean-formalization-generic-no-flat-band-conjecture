import PeriodicAcoustic.Class66PhysicalOffShell

/-! Uniformity of the central shell bound over a coefficient family. -/

noncomputable section

open UnitAddTorus
open scoped BigOperators

namespace PeriodicAcoustic.Class66

open Class43 Class60

attribute [local instance] circleHaarMeasureSpace

def centralResidualUniformCap (N : ℕ) (a θ₀ M₀ M₁ W₀ : ℝ) : ℝ :=
  let q := Class56.physicalScale
  let r := 2*Real.pi*a
  let B := fun t : ℝ => M₀*(2*Real.pi*N+|t|)^2+M₁*(2*Real.pi*N+|t|)
  (B r+q*θ₀^2*M₀+W₀+(2*Real.pi)*(B (r+1)+B r+M₀))/q

theorem centralResidualUniformCap_nonneg (N : ℕ) (a θ₀ M₀ M₁ W₀ : ℝ)
    (hM₀ : 0 ≤ M₀) (hM₁ : 0 ≤ M₁) (hW₀ : 0 ≤ W₀) :
    0 ≤ centralResidualUniformCap N a θ₀ M₀ M₁ W₀ := by
  unfold centralResidualUniformCap Class56.physicalScale
  positivity

theorem normalized_matchedCentralResidual_opNorm_le
    (N : ℕ) (α : Cell → ℝ) (hα : Continuous α)
    (hs : SmoothPeriodicScalar (fun x => (α x : ℂ)))
    (a θ₀ θ : ℝ) (W : CellL2 →L[ℂ] CellL2) (M₀ M₁ W₀ : ℝ)
    (hM₀ : ‖axialProfileMultiplier α hα‖ ≤ M₀)
    (hM₁ : ‖smoothL2Mul (scalarMomentum 0 (fun x => (α x : ℂ))) (smooth_scalarMomentum hs 0)‖ ≤ M₁)
    (hW : ‖W‖ ≤ W₀) (hθ : 0 ≤ θ) :
    ‖((Class56.physicalScale : ℂ)⁻¹ • matchedCentralResidual N α hα hs a θ₀ θ W)‖ ≤
      centralResidualUniformCap N a θ₀ M₀ M₁ W₀*(1+θ) := by
  let q := Class56.physicalScale
  have hq : 0 < q := by unfold q Class56.physicalScale; positivity
  let r := 2*Real.pi*a
  let M := axialProfileMultiplier α hα
  let D := smoothL2Mul (scalarMomentum 0 (fun x => (α x : ℂ))) (smooth_scalarMomentum hs 0)
  let B := fun t : ℝ => M₀*(2*Real.pi*N+|t|)^2+M₁*(2*Real.pi*N+|t|)
  have hB (t : ℝ) : ‖M‖*(2*Real.pi*N+|t|)^2+‖D‖*(2*Real.pi*N+|t|) ≤ B t :=
    add_le_add (mul_le_mul_of_nonneg_right hM₀ (sq_nonneg _))
      (mul_le_mul_of_nonneg_right hM₁ (by positivity))
  let B₀ := B r+q*θ₀^2*M₀+W₀
  let B₁ := (2*Real.pi)*(B (r+1)+B r+M₀)
  have hM₀' := (norm_nonneg _).trans hM₀
  have hM₁' := (norm_nonneg _).trans hM₁
  have hW' := (norm_nonneg _).trans hW
  have hB₀ : 0 ≤ B₀ := by dsimp only [B₀,B]; positivity
  have hB₁ : 0 ≤ B₁ := by dsimp only [B₁,B]; positivity
  have h := matchedCentralResidual_opNorm_le N α hα hs a θ₀ θ W
  change ‖matchedCentralResidual N α hα hs a θ₀ θ W‖ ≤
    (‖M‖*(2*Real.pi*N+|r|)^2+‖D‖*(2*Real.pi*N+|r|)) + q*θ₀^2*‖M‖ +
      (2*Real.pi*|θ|)*
      ((‖M‖*(2*Real.pi*N+|r+1|)^2+‖D‖*(2*Real.pi*N+|r+1|)) +
       (‖M‖*(2*Real.pi*N+|r|)^2+‖D‖*(2*Real.pi*N+|r|)) + ‖M‖) + ‖W‖ at h
  rw [abs_of_nonneg hθ] at h
  have hmain : ‖matchedCentralResidual N α hα hs a θ₀ θ W‖ ≤ B₀+B₁*θ := by
    refine h.trans ((add_le_add (add_le_add
      (add_le_add (hB r) (mul_le_mul_of_nonneg_left hM₀ (mul_nonneg hq.le (sq_nonneg _))))
      (mul_le_mul_of_nonneg_left (add_le_add (add_le_add (hB (r+1)) (hB r)) hM₀)
        (by positivity))) hW).trans_eq ?_)
    dsimp only [B₀,B₁]
    ring
  have hAff : B₀+B₁*θ ≤ (B₀+B₁)*(1+θ) := by
    nlinarith only [hB₁,mul_nonneg hB₀ hθ]
  rw [norm_smul,norm_inv,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hq]
  refine (mul_le_mul_of_nonneg_left (hmain.trans hAff) (inv_nonneg.mpr hq.le)).trans_eq ?_
  change q⁻¹*((B₀+B₁)*(1+θ)) = ((B₀+B₁)/q)*(1+θ)
  rw [div_eq_mul_inv]
  ring

/-- One explicit constant for all energies, phases and profiles in the
same multiplier and derivative bounds. -/
theorem matchedStationaryGraphPencil_uniform_central_offShell_mass_le
    (N : ℕ) (α : Cell → ℝ) (hα : Continuous α)
    (hs : SmoothPeriodicScalar (fun x => (α x : ℂ)))
    (C : Fin 2 → Fin 2 → ℝ) (hC : ∀ i j, C i j = C j i)
    (a θ₀ θ : ℝ) (W : CellL2 →L[ℂ] CellL2) (M₀ M₁ W₀ : ℝ)
    (hM₀ : ‖axialProfileMultiplier α hα‖ ≤ M₀)
    (hM₁ : ‖smoothL2Mul (scalarMomentum 0 (fun x => (α x : ℂ))) (smooth_scalarMomentum hs 0)‖ ≤ M₁)
    (hW : ‖W‖ ≤ W₀) (hθ : 0 ≤ θ)
    (β : Fin 2 → ℝ) (e L : ℝ) (hL : 0 < L)
    (hA : BoundedField (stationaryField α (fun _ => C) 0))
    (h0 : BoundedField (stationaryField 0 (fun _ => C) 0))
    (u : formGraph 0)
    (hu : matchedStationaryGraphPencil α hα (fun _ => C) (fun j => 2*Real.pi*β j) 0 hA
      (Class56.physicalScale*e) a θ₀ θ W u = 0) :
    (∑' n : Index, if |n 0| ≤ (N : ℤ) ∧
        L*(1+θ) < |stationaryTransverseEnergy C β (Fin.tail n)-e|
      then ‖mFourierCoeff (formGraphValue 0 u) n‖^2 else 0) ≤
        (centralResidualUniformCap N a θ₀ M₀ M₁ W₀/L)^2*‖formGraphValue 0 u‖^2 := by
  let f := formGraphValue 0 u
  let R : CellL2 →L[ℂ] CellL2 :=
    (Class56.physicalScale : ℂ)⁻¹ • matchedCentralResidual N α hα hs a θ₀ θ W
  let g := R f
  let K := centralResidualUniformCap N a θ₀ M₀ M₁ W₀
  have hg : ‖g‖ ≤ K*(1+θ)*‖f‖ := (R.le_opNorm f).trans (mul_le_mul_of_nonneg_right
    (normalized_matchedCentralResidual_opNorm_le N α hα hs a θ₀ θ W M₀ M₁ W₀ hM₀ hM₁ hW hθ)
    (norm_nonneg f))
  exact central_offShell_mass_le_of_residual (fun n : Index => |n 0| ≤ (N : ℤ))
    (fun n => stationaryTransverseEnergy C β (Fin.tail n)-e) f g L (1+θ) K hL (by positivity)
    (matchedStationaryGraphPencil_kernel_center_row N α hα hs C hC β a θ₀ θ e W hA h0 u hu) hg

end PeriodicAcoustic.Class66
