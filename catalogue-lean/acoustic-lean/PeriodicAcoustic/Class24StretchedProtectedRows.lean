import PeriodicAcoustic.Class24ProtectedRows
import PeriodicAcoustic.Class24StretchedShiftDirection
import PeriodicAcoustic.ScalarLimits

/-! The actual stretched momentum lattice sends rows separated from
the core to an exponentially small protected Fourier block. -/

noncomputable section

open UnitAddTorus Set

namespace PeriodicAcoustic.Class24

open Class20

def stretchedLatticeMomentum (h : ℝ) (d : Phase) (β : Fin 2 → ℝ) (r : Phase) (n : Index) : Phase :=
  stretchedTiltedMomentum h d β (r+latticeShift (2*Real.pi) n)

theorem exists_stretchedLatticeMomentum_shift_bound (β : Fin 2 → ℝ) :
    ∃ C > 0, ∀ (h : ℝ) (d : Phase), 0 ≤ h → (∀ i, 0 ≤ d i) → (∀ i, d i ≤ 1) →
      ∀ (r : Phase) (n g : Index),
        ‖stretchedLatticeMomentum h d β r n-stretchedLatticeMomentum h d β r (n-g)‖ ≤ C*h*‖g‖ := by
  let L : Phase →L[ℝ] Phase := (stretchedTiltedMomentum 1 (fun _ => 1) β).toContinuousLinearMap
  let C := 1+(2*Real.pi)*‖L‖
  have hC : 0 < C := by dsimp only [C]; positivity
  refine ⟨C,hC,fun h d hh hd hd₁ r n g => ?_⟩
  let x := latticeShift (2*Real.pi) g
  let v (i : Fin 3) := d i*x i
  have hv : ‖v‖ ≤ ‖x‖ := by
    apply (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr
    intro i
    change ‖d i*x i‖ ≤ _
    rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg (hd i)]
    simpa only [one_mul,Real.norm_eq_abs] using
      mul_le_mul (hd₁ i) (norm_le_pi_norm x i) (by positivity) zero_le_one
  have hx : ‖x‖ = (2*Real.pi)*‖g‖ := by
    change ‖(2*Real.pi : ℝ) • (fun i => (g i : ℝ))‖ = _
    rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (by positivity),fourierIndex_real_norm]
  have he : stretchedTiltedMomentum 1 d β x = L v := by
    change stretchedTiltedMomentum 1 d β x = stretchedTiltedMomentum 1 (fun _ => 1) β v
    rw [stretchedTiltedMomentum_apply,stretchedTiltedMomentum_apply]
    funext i
    fin_cases i <;> simp [v]
  have hSub : r+latticeShift (2*Real.pi) n-(r+latticeShift (2*Real.pi) (n-g)) = x := by
    funext i
    simp only [x,latticeShift,Pi.add_apply,Pi.sub_apply,Int.cast_sub]
    ring
  unfold stretchedLatticeMomentum
  rw [← map_sub,hSub,stretchedTiltedMomentum_eq_smul_unit_scale,he,norm_smul,
    Real.norm_eq_abs,abs_of_nonneg hh]
  calc
    _ ≤ h*(‖L‖*‖v‖) := mul_le_mul_of_nonneg_left (L.le_opNorm v) hh
    _ ≤ h*(‖L‖*‖x‖) := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hv (norm_nonneg _)) hh
    _ = ((2*Real.pi)*‖L‖)*h*‖g‖ := by rw [hx]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (by dsimp only [C]; linarith only []) hh) (norm_nonneg _)

theorem exists_stretched_protectedRows_bound (β : Fin 2 → ℝ) :
    ∃ C > 0, ∀ (h : ℝ) (d r : Phase), 0 < h → (∀ i, 0 ≤ d i) → (∀ i, d i ≤ 1) →
      ∀ (rows cols : Set Index) (A : Index → Index → ℂ) (M : Index → ℝ),
      (∀ g, 0 ≤ M g) → (∀ n g, ‖A n g‖ ≤ M g) →
      ∀ (w a : ℝ), 0 ≤ w →
      (∀ n g, n ∈ rows → n-g ∈ cols →
        a ≤ ‖stretchedLatticeMomentum h d β r n-stretchedLatticeMomentum h d β r (n-g)‖) →
      Summable (fun g => Real.exp (w*‖g‖)*M g) →
      ∃ Q : FourierCoefficients Index →L[ℂ] FourierCoefficients Index,
        (∀ u n, Q u n = ∑' g, protectedFourierCoefficient rows cols A n g*u (n-g)) ∧
        ‖Q‖ ≤ Real.exp (-(w*a)/(C*h))*(∑' g, Real.exp (w*‖g‖)*M g) := by
  obtain ⟨C,hC,hShift⟩ := exists_stretchedLatticeMomentum_shift_bound β
  refine ⟨C,hC,fun h d r hh hd hd₁ rows cols A M hM hA w a hw hApart hSum => ?_⟩
  exact exists_protectedFourierArray_of_momentum_separation rows cols A M hM hA
    w a C h hw hC hh (stretchedLatticeMomentum h d β r)
    (hShift h d hh.le hd hd₁ r) hApart hSum

end PeriodicAcoustic.Class24
