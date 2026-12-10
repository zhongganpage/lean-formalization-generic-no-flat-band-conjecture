import PeriodicAcoustic.Class45CompensatedWindingSlice
import PeriodicAcoustic.Class45TwoFastHopTolerance
import PeriodicAcoustic.Class41WindingSlice

/-! Split each literal winding shift into its compensated character
and its vertical envelope, with common envelope bounds on a finite list. -/

noncomputable section

open MeasureTheory Set UnitAddTorus
open scoped Classical BigOperators ContDiff

namespace PeriodicAcoustic.Class45

open Class37 Class38 Class41 Class43

attribute [local instance] circleHaarMeasureSpace

/-- The vertical label left after taking the compensating character out. -/
def remainingVerticalLabel (M : ℕ) (n : TransverseFastIndex) : ℤ :=
  n (Sum.inr 2)+(M:ℤ)*n (Sum.inl 1)

theorem mFourier_verticalCharacter (j : ℤ) (x : Cell) :
    mFourier (![0,0,j] : Index) x = verticalWindingHarmonic j x := by
  simp [verticalWindingHarmonic,mFourier,Fin.prod_univ_three]

/-- The literal row character is a bounded-residual compensated hop
times a smooth multiplier at the remaining vertical frequency. -/
theorem characterL2Mul_compensatedTransverseIndex_factor (N M : ℕ) (k : ℤ)
    (n : TransverseFastIndex) :
    characterL2Mul (compensatedTransverseIndex N M k n) =
      (smoothL2Mul (verticalWindingHarmonic (remainingVerticalLabel M n))
        (verticalWindingHarmonic_smooth (remainingVerticalLabel M n))).comp
        (characterL2Mul ![0,compensatedCharacterIndex N M k n 1,k*n (Sum.inl 0)]) := by
  let j := remainingVerticalLabel M n
  let r := compensatedCharacterIndex N M k n 1
  let s := k*n (Sum.inl 0)
  let a : Index := ![0,r,s]
  have hIdx : compensatedTransverseIndex N M k n = a+![0,0,j] := by
    funext i
    fin_cases i
    · rfl
    · change r = r+0
      simp
    · change compensatedCharacterIndex N M k n 2 = s+j
      rw [compensatedCharacterIndex_last]
      dsimp only [s,j,remainingVerticalLabel]
      ring
  ext u : 1
  apply Lp.ext
  let w := characterL2Mul a u
  filter_upwards [characterL2Mul_ae (compensatedTransverseIndex N M k n) u,
    characterL2Mul_ae a u,
    continuousScalarL2Mul_ae ⟨verticalWindingHarmonic j,(verticalWindingHarmonic_smooth j).continuous⟩ w]
    with x h₁ h₂ h₃
  change characterL2Mul (compensatedTransverseIndex N M k n) u x =
    smoothL2Mul (verticalWindingHarmonic j) (verticalWindingHarmonic_smooth j) w x
  change w x = _ at h₂
  change smoothL2Mul (verticalWindingHarmonic j) (verticalWindingHarmonic_smooth j) w x =
    verticalWindingHarmonic j x*w x at h₃
  rw [h₁,h₃,h₂,hIdx,mFourier_add,mFourier_verticalCharacter]
  ring

/-- The envelope used in the horizontal commutator. -/
def compensatedVerticalRatio (B : UnitAddCircle → ℝ) (j : ℤ) (x : Cell) : ℂ :=
  verticalWindingHarmonic j x / (B (x 2) : ℂ)

theorem compensatedVerticalRatio_smooth (B : UnitAddCircle → ℝ)
    (hBs : ContDiff ℝ ∞ (fun z : ℝ => B (z : UnitAddCircle))) (hB : ∀ z, 0 < B z) (j : ℤ) :
    SmoothPeriodicScalar (compensatedVerticalRatio B j) := by
  change ContDiff ℝ ∞ (fun y : Phase =>
    verticalWindingHarmonic j (torusProjection y) / (B (y 2 : UnitAddCircle) : ℂ))
  have he : ContDiff ℝ ∞ (fun y : Phase => verticalWindingHarmonic j (torusProjection y)) :=
    verticalWindingHarmonic_smooth j
  have hB' : ContDiff ℝ ∞ (fun y : Phase => B (y 2 : UnitAddCircle)) :=
    hBs.comp (contDiff_apply ℝ ℝ (2 : Fin 3))
  have hinv : ContDiff ℝ ∞ (fun y : Phase => (B (y 2 : UnitAddCircle))⁻¹) := by
    have hh := (contDiff_const : ContDiff ℝ ∞ (fun _ : Phase => (1:ℝ))).div hB'
      (fun y : Phase => (hB (y 2 : UnitAddCircle)).ne')
    change ContDiff ℝ ∞ (fun y : Phase => 1 / B (y 2 : UnitAddCircle)) at hh
    simpa only [one_div] using hh
  simp only [div_eq_mul_inv,← Complex.ofReal_inv]
  exact he.mul (Complex.ofRealCLM.contDiff.comp hinv)

theorem compensatedVerticalRatio_modulated (B : UnitAddCircle → ℝ) (j h : ℤ) (x : Cell) :
    compensatedVerticalRatio B (j+h) x =
      compensatedVerticalRatio B j x*mFourier ![0,0,h] x := by
  rw [mFourier_verticalCharacter]
  simp only [compensatedVerticalRatio,verticalWindingHarmonic,fourier_add]
  ring

private theorem compactNormCap {X V : Type*} [TopologicalSpace X] [CompactSpace X]
    [NormedAddCommGroup V] (f : X → V) (hf : Continuous f) :
    ∃ M ≥ (0:ℝ), ∀ x, ‖f x‖ ≤ M := by
  obtain ⟨M,hM⟩ := isCompact_univ.bddAbove_image hf.norm.continuousOn
  refine ⟨max M 0,le_max_right _ _,fun x => ?_⟩
  exact (hM (mem_image_of_mem _ (mem_univ x))).trans (le_max_left _ _)

theorem exists_compensatedCharacterEnvelope_uniform_caps (B : UnitAddCircle → ℝ)
    (hBs : ContDiff ℝ ∞ (fun z : ℝ => B (z : UnitAddCircle))) (hB : ∀ z, 0 < B z)
    (c : ℝ) (R : Finset TransverseFastIndex) :
    ∃ H ≥ 0, ∃ Q ≥ 0, ∀ n ∈ R, ∀ (N M : ℕ) (k : ℤ), |(k:ℝ)+c*N| ≤ 1/2 →
      let h := compensatedVerticalRatio B (remainingVerticalLabel M n)
      (∀ x, ‖h x‖ ≤ H) ∧ ∀ x, ‖scalarMomentum 2 h x‖ +
        |c*(2*Real.pi*(compensatedCharacterIndex N M k n 1:ℝ))+2*Real.pi*(k*n (Sum.inl 0) : ℤ)| * H ≤
          Q*((M:ℝ)+1) := by
  let v (n : TransverseFastIndex) := compensatedVerticalRatio B (n (Sum.inr 2))
  let hV (n : TransverseFastIndex) := compensatedVerticalRatio_smooth B hBs hB (n (Sum.inr 2))
  let A (x : Cell) := ∑ n ∈ R, ‖v n x‖
  let C (x : Cell) := ∑ n ∈ R, ‖scalarMomentum 2 (v n) x‖
  obtain ⟨H,hH₀,hH⟩ := compactNormCap A (continuous_finsetSum _ fun n _ => (hV n).continuous.norm)
  obtain ⟨D,hD₀,hD⟩ := compactNormCap C
    (continuous_finsetSum _ fun n _ => (smooth_scalarMomentum (hV n) 2).continuous.norm)
  let V := ∑ n ∈ R, |(n (Sum.inl 1):ℝ)|
  let X := ∑ n ∈ R, |(n (Sum.inr 1):ℝ)|
  let U := ∑ n ∈ R, |(n (Sum.inl 0):ℝ)|
  have hV₀ : 0 ≤ V := Finset.sum_nonneg fun _ _ => abs_nonneg _
  have hX₀ : 0 ≤ X := Finset.sum_nonneg fun _ _ => abs_nonneg _
  have hU₀ : 0 ≤ U := Finset.sum_nonneg fun _ _ => abs_nonneg _
  let Q := D+2*Real.pi*V*H+2*Real.pi*(|c| * X+U/2)*H
  refine ⟨H,hH₀,Q,by dsimp only [Q]; positivity,?_⟩
  intro n hn N M k hk
  have hHv (x : Cell) : ‖v n x‖ ≤ H :=
    (Finset.single_le_sum (f := fun n => ‖v n x‖) (fun _ _ => norm_nonneg _) hn).trans
      ((Real.le_norm_self _).trans (hH x))
  have hDv (x : Cell) : ‖scalarMomentum 2 (v n) x‖ ≤ D :=
    (Finset.single_le_sum (f := fun n => ‖scalarMomentum 2 (v n) x‖) (fun _ _ => norm_nonneg _) hn).trans
      ((Real.le_norm_self _).trans (hD x))
  obtain ⟨hHM,hDM⟩ := compensatedLastEnvelope_derivativeCap (v n) (hV n) c N M hk
    (n (Sum.inr 1)) (n (Sum.inl 0)) (n (Sum.inl 1)) hHv hDv
  have hEq : compensatedVerticalRatio B (remainingVerticalLabel M n) =
      fun x => v n x*mFourier ![0,0,(M:ℤ)*n (Sum.inl 1)] x :=
    funext (compensatedVerticalRatio_modulated B _ _)
  have hδ : c*(2*Real.pi*(compensatedCharacterIndex N M k n 1:ℝ))+
      2*Real.pi*(k*n (Sum.inl 0):ℤ) = compensatedPhaseShift c N k (n (Sum.inr 1)) (n (Sum.inl 0)) := by
    rw [compensatedCharacterIndex_first]
    rfl
  dsimp only
  rw [hEq,hδ]
  refine ⟨hHM,fun x => (hDM x).trans ?_⟩
  have hv : |(n (Sum.inl 1):ℝ)| ≤ V :=
    Finset.single_le_sum (f := fun n => |(n (Sum.inl 1):ℝ)|) (fun _ _ => abs_nonneg _) hn
  have hx : |(n (Sum.inr 1):ℝ)| ≤ X :=
    Finset.single_le_sum (f := fun n => |(n (Sum.inr 1):ℝ)|) (fun _ _ => abs_nonneg _) hn
  have hu : |(n (Sum.inl 0):ℝ)| ≤ U :=
    Finset.single_le_sum (f := fun n => |(n (Sum.inl 0):ℝ)|) (fun _ _ => abs_nonneg _) hn
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  dsimp only [Q]
  apply add_le_add
  · exact add_le_add le_rfl (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hv (by positivity : 0 ≤ 2*Real.pi)) hH₀)
  · exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (add_le_add (mul_le_mul_of_nonneg_left hx (abs_nonneg _))
        (div_le_div_of_nonneg_right hu (by norm_num))) (by positivity)) hH₀

end PeriodicAcoustic.Class45
