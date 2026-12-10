import PeriodicAcoustic.Class37LayeredFreeMatching
import PeriodicAcoustic.Class37LayeredUnfolding
import PeriodicAcoustic.Class37LayeredPhaseBridge

/-! The layered thin-band measure bound for the actual coefficient
equation of a one-dimensional diagonal kinetic term plus a bounded
affine potential. A physical change of variables can use this module
through the specific channel-existence premise. -/

noncomputable section

open Filter MeasureTheory Set
open scoped BigOperators InnerProductSpace Topology ENNReal

namespace PeriodicAcoustic.Class37

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- The unperturbed energy of label m at phase η. The period p will
be 2π for the physical Bloch normalization. -/
def layeredFreeKinetic (p ν η : ℝ) (m : ℤ) : ℝ := ν^2*(η+p*(m : ℝ))^2

/-- The coefficient eigen-equation after the gauge and optical change
of variables, with channel momentum q and second phase η. -/
def LayeredCoefficientPresent (b : HilbertBasis ℤ ℂ H) (p ν : ℝ)
    (V U : H →L[ℂ] H) (η q E : ℝ) : Prop :=
  ∃ u : H, u ≠ 0 ∧ ∀ m : ℤ,
    ((layeredFreeKinetic p ν η m-E : ℝ) : ℂ)*b.repr u m +
      b.repr ((V+((q^2 : ℝ) : ℂ) • U) u) m = 0

/-- The common bound for every real energy and every finite section. -/
def layeredBandMeasureBound (a c ν L g : ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal (2*Real.sqrt (2*g/a)) * ENNReal.ofReal (2*Real.sqrt (6*(L+g)/ν^2)) +
    ENNReal.ofReal (4*Real.sqrt c/a) * ENNReal.ofReal (2*Real.pi*g/ν)

/-- The actual sorted branch of the retained finite matrix. It is
parameterized by (second phase, squared channel momentum). -/
def layeredAffineCompressionBranch (b : HilbertBasis ℤ ℂ H) (S : Finset ℤ) (p ν : ℝ)
    (V U : H →L[ℂ] H) (hV : V.toLinearMap.IsSymmetric) (hU : U.toLinearMap.IsSymmetric)
    (i : Fin (Module.finrank ℂ (EuclideanSpace ℂ S))) (z : ℝ × ℝ) : ℝ :=
  compressionEigenvalue b S (layeredFreeKinetic p ν z.1) _
    (symmetric_real_affine_perturbation V U hV hU z.2) i

theorem continuous_layeredAffineCompressionBranch (b : HilbertBasis ℤ ℂ H) (S : Finset ℤ)
    (p ν : ℝ) (V U : H →L[ℂ] H) (hV : V.toLinearMap.IsSymmetric) (hU : U.toLinearMap.IsSymmetric)
    (i : Fin (Module.finrank ℂ (EuclideanSpace ℂ S))) :
    Continuous (layeredAffineCompressionBranch b S p ν V U hV hU i) := by
  apply continuous_compressionEigenvalue
  · intro j
    unfold layeredFreeKinetic
    fun_prop
  · fun_prop

/-- Uniform measure bound for the retained finite sections of the actual
affine coefficient model, with no supplied finite-branch assumptions. -/
theorem volume_layeredAffineCompressionBranch_le
    (b : HilbertBasis ℤ ℂ H) (S : Finset ℤ) {p ν : ℝ} (hp : 0 < p) (hν : 0 < ν)
    (V U : H →L[ℂ] H) (hV : V.toLinearMap.IsSymmetric) (hU : U.toLinearMap.IsSymmetric)
    {a c : ℝ} (ha : 0 < a) (hc : 0 < c)
    (haForm : ∀ u, a*‖u‖^2 ≤ (inner ℂ u (U u)).re)
    (hcForm : ∀ u, (inner ℂ u (U u)).re ≤ c*‖u‖^2)
    (E : ℝ) {g : ℝ} (hg : 0 < g) :
    ((volume.restrict (Ioc 0 p)).prod volume)
      {z | ∃ i, |layeredAffineCompressionBranch b S p ν V U hV hU i (z.1,z.2^2)-E| < g} ≤
      layeredBandMeasureBound a c ν ‖V‖ g := by
  let J : Fin (Module.finrank ℂ (EuclideanSpace ℂ S)) ↪ ℤ :=
    (compressionLabels S).toEmbedding.trans ⟨Subtype.val,Subtype.val_injective⟩
  apply volume_layered_finite_branches_le J hp ha hc hν (norm_nonneg V) hg
  · exact fun i => (continuous_layeredAffineCompressionBranch b S p ν V U hV hU i).measurable
  · intro i η s t _ hst
    exact (compressionEigenvalue_affine_slopes b S (layeredFreeKinetic p ν η)
      V U hV hU haForm hcForm hst i).1
  · intro i η t ht
    simpa only [layeredAffineCompressionBranch,sub_zero] using (compressionEigenvalue_affine_slopes b S (layeredFreeKinetic p ν η)
      V U hV hU haForm hcForm ht i).2
  · intro η _
    obtain ⟨σ,hσ⟩ := exists_compressionEigenvalue_bounded_free_matching b S (layeredFreeKinetic p ν η) V hV
    refine ⟨σ,fun i => ?_⟩
    have hW : (V+(0 : ℂ) • U) = V := by simp
    unfold layeredAffineCompressionBranch layeredFreeKinetic
    change |compressionEigenvalue b S (layeredFreeKinetic p ν η) (V+(0 : ℂ) • U)
      (symmetric_real_affine_perturbation V U hV hU 0) i -
      layeredFreeKinetic p ν η (compressionLabels S (σ i))| ≤ ‖V‖
    have hval (Z : H →L[ℂ] H) (hZ : Z.toLinearMap.IsSymmetric) (hZV : Z = V) :
        compressionEigenvalue b S (layeredFreeKinetic p ν η) Z hZ i =
          compressionEigenvalue b S (layeredFreeKinetic p ν η) V hV i := by
      subst Z
      rfl
    rw [hval _ _ hW]
    exact hσ i

/-- The symmetric Fourier cutoffs exhaust every fixed finite set of labels. -/
theorem tendsto_centeredFourierCutoff_atTop :
    Tendsto (fun n : ℕ => Finset.Icc (-(n : ℤ)) n) atTop atTop := by
  classical
  refine tendsto_atTop.mpr fun S => ?_
  filter_upwards [eventually_ge_atTop (S.sup Int.natAbs)] with n hn
  intro m hm
  have hnm : m.natAbs ≤ n := (Finset.le_sup (f := Int.natAbs) hm).trans hn
  exact Finset.mem_Icc.mpr (by omega)

/-- Actual strict energy-window incidence implies eventual energy-window
incidence of the finite affine sections. -/
theorem eventually_layeredAffineCompressionBranch_of_present
    (b : HilbertBasis ℤ ℂ H) (Sseq : ℕ → Finset ℤ) (hS : Tendsto Sseq atTop atTop)
    (p ν : ℝ) (V U : H →L[ℂ] H) (hV : V.toLinearMap.IsSymmetric) (hU : U.toLinearMap.IsSymmetric)
    (η q E : ℝ) {F g : ℝ} (hFE : |F-E| < g)
    (hF : LayeredCoefficientPresent b p ν V U η q F) :
    ∀ᶠ n in atTop, ∃ i, |layeredAffineCompressionBranch b (Sseq n)
      p ν V U hV hU i (η,q^2)-E| < g := by
  obtain ⟨u,hu,hcoeff⟩ := hF
  have hr : 0 < g-|F-E| := sub_pos.mpr hFE
  let W := V+((q^2 : ℝ) : ℂ) • U
  have hW : W.toLinearMap.IsSymmetric :=
    symmetric_real_affine_perturbation V U hV hU (q^2)
  filter_upwards [eventually_finiteCompression_eigenvalue_of_coefficients b
    (layeredFreeKinetic p ν η) W hW Sseq hS u hu F hcoeff hr] with n hn
  obtain ⟨i,hi⟩ := hn
  refine ⟨i,?_⟩
  let val := layeredAffineCompressionBranch b (Sseq n) p ν V U hV hU i (η,q^2)
  change |val-F| < g-|F-E| at hi
  change |val-E| < g
  calc
    |val-E| ≤ |val-F|+|F-E| := by
      rw [show val-E = (val-F)+(F-E) by ring]
      exact abs_add_le _ _
    _ < g := by linarith

/-- The quantitative no-concentration estimate on the physical phase
square follows when its true weak incidence supplies a gauge/optical
channel in the coefficient model. -/
theorem volume_layered_phases_le_of_coefficient_model
    (b : HilbertBasis ℤ ℂ H) {p ν : ℝ} (hp : 0 < p) (hν : 0 < ν)
    (V U : H →L[ℂ] H) (hV : V.toLinearMap.IsSymmetric) (hU : U.toLinearMap.IsSymmetric)
    {a c : ℝ} (ha : 0 < a) (hc : 0 < c)
    (haForm : ∀ u, a*‖u‖^2 ≤ (inner ℂ u (U u)).re)
    (hcForm : ∀ u, (inner ℂ u (U u)).re ≤ c*‖u‖^2)
    (s : ℝ → ℝ) (hs : Measurable s) (E : ℝ) {g : ℝ} (hg : 0 < g) (K : Set (Fin 2 → ℝ))
    (hK : ∀ x ∈ K, x 0 ∈ Ioc 0 p ∧ x 1 ∈ Ioc 0 p ∧ ∃ j l : ℤ,
      let q := x 0+p*(j : ℝ)
      let η := x 1+p*(l : ℝ)+s q
      η ∈ Ioc 0 p ∧ ∃ F : ℝ, |F-E| < g ∧ LayeredCoefficientPresent b p ν V U η q F) :
    volume K ≤ layeredBandMeasureBound a c ν ‖V‖ g := by
  let S (n : ℕ) := Finset.Icc (-(n : ℤ)) n
  let B (n : ℕ) : Set (ℝ × ℝ) :=
    {z | ∃ i, |layeredAffineCompressionBranch b (S n) p ν V U hV hU i (z.1,z.2^2)-E| < g}
  have hB (n : ℕ) : MeasurableSet (B n) := by
    rw [show B n = ⋃ i, {z | |layeredAffineCompressionBranch b (S n)
      p ν V U hV hU i (z.1,z.2^2)-E| < g} by ext; simp [B]]
    apply MeasurableSet.iUnion
    intro i
    exact (isOpen_lt ((((continuous_layeredAffineCompressionBranch b (S n) p ν V U hV hU i).comp
      (by fun_prop : Continuous fun z : ℝ × ℝ => (z.1,z.2^2))).sub continuous_const).abs)
      continuous_const).measurableSet
  apply volume_layered_phases_le_of_eventual_finite_incidence hp s hs K B hB _
  · exact fun n => volume_layeredAffineCompressionBranch_le b (S n) hp hν V U hV hU
      ha hc haForm hcForm E hg
  · intro x hx
    obtain ⟨h₀,h₁,j,l,hη,F,hFE,hF⟩ := hK x hx
    exact ⟨h₀,h₁,j,l,hη,eventually_layeredAffineCompressionBranch_of_present b S
      tendsto_centeredFourierCutoff_atTop p ν V U hV hU _ _ E hFE hF⟩

end PeriodicAcoustic.Class37

