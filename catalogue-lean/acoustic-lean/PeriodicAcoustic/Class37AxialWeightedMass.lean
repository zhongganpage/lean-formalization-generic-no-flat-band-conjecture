import PeriodicAcoustic.Class37AxialBandDensity
import PeriodicAcoustic.Class37OuterAxialWeights

/-! The absolute axial-momentum quadratic form, its finite-label
expansion, and convergence under axial band truncation. -/

noncomputable section

open Filter Set UnitAddTorus
open scoped BigOperators Topology

namespace PeriodicAcoustic.Class37

attribute [local instance] circleHaarMeasureSpace

/-- The quadratic form of the absolute axial momentum on the physical
form graph. -/
def axialMomentumMass (u : formGraph 0) : ℝ :=
  ∑' n : Index, |axialLabelMomentum (n 0)| * ‖mFourierCoeff (formGraphValue 0 u) n‖^2

theorem summable_axialMomentumMass (u : formGraph 0) :
    Summable (fun n : Index => |axialLabelMomentum (n 0)| * ‖mFourierCoeff (formGraphValue 0 u) n‖^2) := by
  let f := formGraphValue 0 u
  let d := formGraphGrad 0 0 u
  have hS := (hasSum_sq_mFourierCoeff d).summable.add (hasSum_sq_mFourierCoeff f).summable
  apply Summable.of_nonneg_of_le (fun _ => mul_nonneg (abs_nonneg _) (sq_nonneg _)) _ hS
  intro n
  have hgrad := (mem_formGraph 0 _).mp u.property 0 n
  change mFourierCoeff d n = (momentum 0 n 0 : ℂ)*mFourierCoeff f n at hgrad
  have hgrad' : mFourierCoeff d n = (axialLabelMomentum (n 0) : ℂ)*mFourierCoeff f n := by
    simpa only [momentum,Pi.zero_apply,add_zero,axialLabelMomentum] using hgrad
  change |axialLabelMomentum (n 0)| * ‖mFourierCoeff f n‖^2 ≤
    ‖mFourierCoeff d n‖^2 + ‖mFourierCoeff f n‖^2
  rw [hgrad',norm_mul,Complex.norm_real,Real.norm_eq_abs,mul_pow,sq_abs,← add_one_mul]
  have hweight : |axialLabelMomentum (n 0)| ≤ (axialLabelMomentum (n 0))^2+1 := by
    nlinarith only [sq_nonneg (|axialLabelMomentum (n 0)|-1),
      sq_nonneg (axialLabelMomentum (n 0)),sq_abs (axialLabelMomentum (n 0))]
  exact mul_le_mul_of_nonneg_right hweight (sq_nonneg _)

/-- Grouping the weighted physical mass by the axial label preserves its
exact value. -/
theorem hasSum_axialLabelWeightedMass (u : formGraph 0) :
    HasSum (fun r : ℤ => |axialLabelMomentum r| * ‖axialL2Projection r (formGraphValue 0 u)‖^2)
      (axialMomentumMass u) := by
  apply ((summable_axialMomentumMass u).hasSum.tsum_fiberwise (fun n => n 0)).congr_fun
  intro r
  rw [tsum_subtype ((fun n : Index => n 0) ⁻¹' {r})
      (fun n : Index => |axialLabelMomentum (n 0)| * ‖mFourierCoeff (formGraphValue 0 u) n‖^2),
    ← mass_eq_norm, mass, ← tsum_mul_left]
  apply tsum_congr
  intro n
  by_cases hn : n 0 = r <;> simp [Set.indicator,axialL2Projection_coeff,hn]

/-- A graph vector supported on finitely many axial labels has a literal
finite weighted label sum, even if its transverse Fourier support is infinite. -/
theorem axialMomentumMass_eq_finiteLabelSum_of_support (u : formGraph 0) (J : Finset ℤ)
    (hu : AxialL2SupportedOn (J : Set ℤ) (formGraphValue 0 u)) :
    axialMomentumMass u = ∑ r ∈ J, |axialLabelMomentum r| * ‖axialL2Projection r (formGraphValue 0 u)‖^2 := by
  rw [← (hasSum_axialLabelWeightedMass u).tsum_eq]
  apply tsum_eq_sum
  intro r hr
  have hz : axialL2Projection r (formGraphValue 0 u) = 0 := by
    apply mFourierBasis.repr.injective
    rw [map_zero]
    apply lp.ext
    funext n
    rw [mFourierBasis_repr,axialL2Projection_coeff]
    by_cases hn : n 0 = r
    · rw [ite_eq_left hn,hu n (by simpa only [hn,Finset.mem_coe] using hr)]
      simp
    · simp [hn]
  simp [hz]

theorem tendsto_axialMomentumMass_bandProjection (u : formGraph 0) :
    Tendsto (fun K : ℕ => axialMomentumMass (axialBandGraphProjection K u)) atTop (𝓝 (axialMomentumMass u)) := by
  let F (n : Index) := |axialLabelMomentum (n 0)| * ‖mFourierCoeff (formGraphValue 0 u) n‖^2
  let cut (K : ℕ) (n : Index) := if |n 0| ≤ (K : ℤ) then F n else 0
  have hf (n : Index) : 0 ≤ F n := mul_nonneg (abs_nonneg _) (sq_nonneg _)
  have hpoint (n : Index) : Tendsto (fun K => cut K n) atTop (𝓝 (F n)) := by
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_ge_atTop (n 0).natAbs] with K hK
    have he : |n 0| ≤ (K : ℤ) := by rw [← Int.natCast_natAbs]; exact_mod_cast hK
    simp only [cut,ite_eq_left he]
  have hbound : ∀ᶠ K in atTop, ∀ n : Index, ‖cut K n‖ ≤ F n := by
    apply Eventually.of_forall
    intro K n
    dsimp only [cut]
    split_ifs
    · rw [Real.norm_of_nonneg (hf n)]
    · simpa only [norm_zero] using hf n
  have ht := tendsto_tsum_of_dominated_convergence (summable_axialMomentumMass u) hpoint hbound
  have hcut (K : ℕ) : (∑' n, cut K n) = axialMomentumMass (axialBandGraphProjection K u) := by
    unfold axialMomentumMass
    apply tsum_congr
    intro n
    rw [axialBandGraphProjection_value_coeff]
    by_cases hn : |n 0| ≤ (K : ℤ) <;> simp [cut,F,hn]
  simpa only [hcut,F,axialMomentumMass] using ht

/-- On an outer axial band the weighted mass dominates the ordinary L²
mass by the least physical magnitude of an exterior momentum. -/
theorem outer_axialMomentumMass_lower {N : ℕ} {u : formGraph 0}
    (hu : AxialL2SupportedOn (Icc (-(N : ℤ)) (N : ℤ))ᶜ (formGraphValue 0 u)) :
    (2*Real.pi*((N : ℝ)+1))*‖formGraphValue 0 u‖^2 ≤ axialMomentumMass u := by
  let f := formGraphValue 0 u
  let C := 2*Real.pi*((N : ℝ)+1)
  have h : C * ‖f‖^2 ≤ axialMomentumMass u := by
    rw [← mass_eq_norm,mass,← tsum_mul_left,axialMomentumMass]
    apply ((hasSum_sq_mFourierCoeff f).summable.mul_left C).tsum_le_tsum _ (summable_axialMomentumMass u)
    intro n
    by_cases hn : |n 0| ≤ (N : ℤ)
    · have hz := hu n (by simpa only [mem_compl_iff,not_not,mem_Icc] using abs_le.mp hn)
      simp [f,hz]
    · have hInt : (N : ℤ)+1 ≤ |n 0| := by omega
      have hReal : (N : ℝ)+1 ≤ |(n 0 : ℝ)| := by exact_mod_cast hInt
      have hC : C ≤ |axialLabelMomentum (n 0)| := by
        rw [axialLabelMomentum,abs_mul,abs_of_pos (by positivity : 0 < 2*Real.pi)]
        exact mul_le_mul_of_nonneg_left hReal (by positivity)
      exact mul_le_mul_of_nonneg_right hC (sq_nonneg _)
  exact h

end PeriodicAcoustic.Class37
