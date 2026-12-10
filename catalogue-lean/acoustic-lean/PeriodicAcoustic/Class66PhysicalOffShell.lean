import PeriodicAcoustic.Class66CentralResidual
import PeriodicAcoustic.Class66ConstantTransverseRow
import PeriodicAcoustic.Class66OffShellMass

/-! The actual weak kernel has little central mass outside the free
transverse shell of width L(1+θ). -/

noncomputable section

open UnitAddTorus
open scoped InnerProductSpace BigOperators

namespace PeriodicAcoustic.Class66

open Class37 Class43 Class60

attribute [local instance] circleHaarMeasureSpace

/-- The normalized detuning and one bounded value-space residual
describe every tested row, including all transverse Fourier labels. -/
theorem matchedStationaryGraphPencil_kernel_center_row
    (N : ℕ) (α : Cell → ℝ) (hα : Continuous α)
    (hs : SmoothPeriodicScalar (fun x => (α x : ℂ)))
    (C : Fin 2 → Fin 2 → ℝ) (hC : ∀ i j, C i j = C j i)
    (β : Fin 2 → ℝ) (a θ₀ θ e : ℝ) (W : CellL2 →L[ℂ] CellL2)
    (hA : BoundedField (stationaryField α (fun _ => C) 0))
    (h0 : BoundedField (stationaryField 0 (fun _ => C) 0))
    (u : formGraph 0)
    (hu : matchedStationaryGraphPencil α hα (fun _ => C) (fun j => 2*Real.pi*β j) 0 hA
      (Class56.physicalScale*e) a θ₀ θ W u = 0) (n : Index) (hn : |n 0| ≤ (N : ℤ)) :
    let f := formGraphValue 0 u
    let g := (Class56.physicalScale : ℂ)⁻¹ • matchedCentralResidual N α hα hs a θ₀ θ W f
    ((stationaryTransverseEnergy C β (Fin.tail n)-e : ℝ) : ℂ)*mFourierCoeff f n +
      mFourierCoeff g n = 0 := by
  intro f g
  have hv : AxialBandSupported N (fourierGraphMode n) := by
    intro m hm
    rw [fourierGraphMode_value, ← mFourierBasis_repr]
    have hmn : n ≠ m := by
      intro he
      subst m
      exact (not_lt_of_ge hn) hm
    rw [HilbertBasis.repr_self,lp.single_apply]
    exact Pi.single_eq_of_ne hmn.symm _
  have h := matchedStationaryGraphPencil_center_pairing N α hα hs (fun _ => C)
    (fun _ => hC) (fun j => 2*Real.pi*β j) 0 hA h0 (Class56.physicalScale*e) a θ₀ θ W
    (fourierGraphMode n) u hv
  rw [hu,inner_zero_right,constantTransverseReference_fourierRow C hC β e h0,
    fourierGraphMode_value,← HilbertBasis.repr_apply_apply,mFourierBasis_repr] at h
  let q := Class56.physicalScale
  have hq : 0 < q := by
    unfold q Class56.physicalScale
    positivity
  have hc : (q : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hq.ne'
  have hg : mFourierCoeff g n = (q : ℂ)⁻¹ *
      mFourierCoeff (matchedCentralResidual N α hα hs a θ₀ θ W f) n := by
    change mFourierCoeff ((q : ℂ)⁻¹ • matchedCentralResidual N α hα hs a θ₀ θ W f) n = _
    simp only [← coefficientCLM_apply, map_smul, smul_eq_mul]
  rw [hg]
  apply (mul_eq_zero.mp ?_).resolve_left hc
  rw [mul_add,← mul_assoc (q : ℂ) _ _,← mul_assoc (q : ℂ) (q : ℂ)⁻¹ _,mul_inv_cancel₀ hc,one_mul]
  exact h.symm

/-- With the reference real height and central band fixed, one constant
works for every nonnegative height, transverse phase, and energy. -/
theorem exists_matchedStationaryGraphPencil_central_offShell_mass_le
    (N : ℕ) (α : Cell → ℝ) (hα : Continuous α)
    (hs : SmoothPeriodicScalar (fun x => (α x : ℂ)))
    (C : Fin 2 → Fin 2 → ℝ) (hC : ∀ i j, C i j = C j i)
    (a θ₀ : ℝ) (W : CellL2 →L[ℂ] CellL2)
    (hA : BoundedField (stationaryField α (fun _ => C) 0))
    (h0 : BoundedField (stationaryField 0 (fun _ => C) 0)) :
    ∃ K ≥ 0, ∀ (θ : ℝ), 0 ≤ θ → ∀ (β : Fin 2 → ℝ) (e L : ℝ), 0 < L →
      ∀ u : formGraph 0,
        matchedStationaryGraphPencil α hα (fun _ => C) (fun j => 2*Real.pi*β j) 0 hA
          (Class56.physicalScale*e) a θ₀ θ W u = 0 →
      (∑' n : Index, if |n 0| ≤ (N : ℤ) ∧
          L*(1+θ) < |stationaryTransverseEnergy C β (Fin.tail n)-e|
        then ‖mFourierCoeff (formGraphValue 0 u) n‖^2 else 0) ≤
        (K/L)^2*‖formGraphValue 0 u‖^2 := by
  let q := Class56.physicalScale
  have hq : 0 < q := by unfold q Class56.physicalScale; positivity
  let r := 2*Real.pi*a
  let M := axialProfileMultiplier α hα
  let D := smoothL2Mul (scalarMomentum 0 (fun x => (α x : ℂ))) (smooth_scalarMomentum hs 0)
  let B := fun t : ℝ => ‖M‖*(2*Real.pi*N+|t|)^2+‖D‖*(2*Real.pi*N+|t|)
  let B₀ := B r + q*θ₀^2*‖M‖ + ‖W‖
  let B₁ := (2*Real.pi)*(B (r+1) + B r + ‖M‖)
  have hB (t : ℝ) : 0 ≤ B t := by dsimp only [B]; positivity
  have hB₀ : 0 ≤ B₀ := add_nonneg (add_nonneg (hB r) (by positivity)) (norm_nonneg _)
  have hB₁ : 0 ≤ B₁ := mul_nonneg (by positivity)
    (add_nonneg (add_nonneg (hB (r+1)) (hB r)) (norm_nonneg _))
  let K := (B₀+B₁)/q
  refine ⟨K,div_nonneg (add_nonneg hB₀ hB₁) hq.le, ?_⟩
  intro θ hθ β e L hL u hu
  let f := formGraphValue 0 u
  let R := matchedCentralResidual N α hα hs a θ₀ θ W
  let g := (q : ℂ)⁻¹ • R f
  have hR : ‖R‖ ≤ (B₀+B₁)*(1+θ) := by
    have h := matchedCentralResidual_opNorm_le N α hα hs a θ₀ θ W
    change ‖R‖ ≤ B r + q*θ₀^2*‖M‖ +
      (2*Real.pi*|θ|)*(B (r+1)+B r+‖M‖) + ‖W‖ at h
    rw [abs_of_nonneg hθ] at h
    have hBase : ‖R‖ ≤ B₀+B₁*θ := h.trans_eq (by dsimp only [B₀,B₁]; ring)
    nlinarith only [hBase,hB₁,mul_nonneg hB₀ hθ]
  have hg : ‖g‖ ≤ K*(1+θ)*‖f‖ := by
    change ‖(q : ℂ)⁻¹ • R f‖ ≤ _
    rw [norm_smul,norm_inv,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hq]
    calc
      _ ≤ q⁻¹*(‖R‖*‖f‖) :=
        mul_le_mul_of_nonneg_left (R.le_opNorm f) (inv_nonneg.mpr hq.le)
      _ ≤ q⁻¹*(((B₀+B₁)*(1+θ))*‖f‖) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hR (norm_nonneg f)) (inv_nonneg.mpr hq.le)
      _ = _ := by dsimp only [K]; rw [div_eq_mul_inv]; ring
  exact central_offShell_mass_le_of_residual (fun n : Index => |n 0| ≤ (N : ℤ))
    (fun n => stationaryTransverseEnergy C β (Fin.tail n)-e) f g L (1+θ) K hL (by positivity)
    (matchedStationaryGraphPencil_kernel_center_row N α hα hs C hC β a θ₀ θ e W hA h0 u hu) hg

end PeriodicAcoustic.Class66
