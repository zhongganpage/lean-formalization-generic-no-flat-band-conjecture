import PeriodicAcoustic.Class45AllEnergyNoFlat
import PeriodicAcoustic.Class45LiteralProfiles

/-! All-energy omission for the literal two-rate Fourier tensor from
Class 45, with arbitrary fixed real tilt and any nearest winding rule. -/

noncomputable section

open Filter Function Set UnitAddTorus
open scoped ContDiff

namespace PeriodicAcoustic.Class45

open Class31 Class39 Class41

/-- For any fixed real tilt and any nearest integer rule, the literal
Class 45 example has no flat band, at every energy throughout a full
small-linear range of the second rate. The tilt may be irrational. -/
theorem exists_literalExample_noFlatOn_univ (c : ℝ) (winding : ℕ → ℤ)
    (hwinding : ∀ N, |(winding N:ℝ)+c*N| ≤ 1/2) :
    ∃ ρ > 0, ∃ N₀ : ℕ, ∀ N M : ℕ, N₀ ≤ N → (M:ℝ) ≤ ρ*N →
      NoFlatOn (exampleField c N M (winding N)) univ := by
  have hFloor : ∀ᶠ j in twoFastScaleFilter, ∀ x,
      (19/10:ℝ) ≤ tiltedCompensatedAxialProfile literalExampleReferenceAxial literalExampleReferenceLayer
        literalExampleFastProfile j.1 j.2 (winding j.1) 0 x :=
    Eventually.of_forall fun j x => by rw [literalExampleAxial_eq]; exact exampleAxialProfile_floor _ _ _ _
  obtain ⟨ε,hε,hOmit⟩ := exists_tiltedCompensated_allEnergy_omission literalExampleReferenceAxial
    literalExampleReferenceAxial_smooth literalExampleReferenceAxial_pos literalExampleReferenceLayer
    literalExampleReferenceLayer_smooth literalExampleReferenceLayer_pos literalExampleFastProfile
    literalExampleFastProfile_smooth literalExampleFastProfile_fastMean layeredExampleConductivityX (fun _ => 1)
    layeredExampleConductivityX_smooth contDiff_const layeredExampleConductivityX_pos (fun _ => zero_lt_one)
    c winding hwinding (by norm_num) hFloor
  obtain ⟨ρ,hρ,N₀,hRange⟩ := (eventually_twoFastScaleFilter_iff _).mp hOmit
  refine ⟨ρ,hρ,N₀,?_⟩
  intro N M hN hM
  have hs : SmoothPeriodicScalar (fun x : Cell => ((0:ℝ) : ℂ)) := contDiff_const
  have hb : AxialDerivativesBounded 4 ε (0 : Cell → ℝ) := by
    intro j _ x
    have hFix : IsFixedPt (realCoordinateDeriv 0) (0 : Cell → ℝ) := by
      funext y
      simp [realCoordinateDeriv]
    rw [hFix.iterate j,Pi.zero_apply,abs_zero]
    exact hε.le
  rw [← literalExampleField_eq]
  exact hRange N M hN hM 0 hs hb

/-- Choosing the second rate as an integer quotient of the first gives
an eventually flat-band-free finite Fourier family with both rates tending
to infinity and one ellipticity floor for every member. -/
theorem exists_literalExample_divergingRates (c : ℝ) (winding : ℕ → ℤ)
    (hwinding : ∀ N, |(winding N:ℝ)+c*N| ≤ 1/2) :
    ∃ b : ℕ, 0 < b ∧ Tendsto (fun N : ℕ => N/b) atTop atTop ∧
      ∀ᶠ N : ℕ in atTop,
        NoFlatOn (exampleField c N (N/b) (winding N)) univ ∧
        (∀ i j, FiniteRealFourier (fun x => exampleField c N (N/b) (winding N) x i j)) ∧
        RealElliptic (exampleField c N (N/b) (winding N)) (1/(2*(1+c^2))) := by
  obtain ⟨ρ,hρ,N₀,hRange⟩ := exists_literalExample_noFlatOn_univ c winding hwinding
  obtain ⟨b₀,hb₀⟩ := exists_nat_ge (1/ρ)
  let b := max 1 b₀
  have hb : 0 < b := zero_lt_one.trans_le (le_max_left _ _)
  have hb₁ : 1/ρ ≤ (b:ℝ) := hb₀.trans (by exact_mod_cast le_max_right 1 b₀)
  have hρb : 1 ≤ ρ*(b:ℝ) := by
    simpa only [mul_comm (b:ℝ) ρ] using (div_le_iff₀ hρ).mp hb₁
  refine ⟨b,hb,?_,?_⟩
  · exact tendsto_atTop.2 fun m => (eventually_ge_atTop (m*b)).mono
      fun N hN => (Nat.le_div_iff_mul_le hb).2 hN
  · filter_upwards [eventually_ge_atTop N₀] with N hN
    have hMul : ((N/b:ℕ):ℝ)*(b:ℝ) ≤ (N:ℝ) := by exact_mod_cast Nat.div_mul_le_self N b
    have hCone : ((N/b:ℕ):ℝ) ≤ ρ*N := by
      calc
        _ = ((N/b:ℕ):ℝ)*1 := by rw [mul_one]
        _ ≤ ((N/b:ℕ):ℝ)*(ρ*(b:ℝ)) := mul_le_mul_of_nonneg_left hρb (Nat.cast_nonneg _)
        _ = ρ*(((N/b:ℕ):ℝ)*(b:ℝ)) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left hMul hρ.le
    exact ⟨hRange N (N/b) hN hCone,exampleField_finiteRealFourier _ _ _ _,exampleField_elliptic _ _ _ _⟩

end PeriodicAcoustic.Class45
