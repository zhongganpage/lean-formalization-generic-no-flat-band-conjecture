import PeriodicAcoustic.Class42ZeroSlopeUniformHighEnergy
import PeriodicAcoustic.Class40RationalHighEnergy

/-! One high-energy cutoff at a fixed rational slope over an entire
axially bounded family, using the exact finite marked cover. -/

noncomputable section

open Filter UnitAddTorus
open scoped BigOperators ContDiff Topology

namespace PeriodicAcoustic.Class42

open Class37 Class39 Class40 Class43

attribute [local instance] circleHaarMeasureSpace

/-- The rational cover preserves the common axial bounds and maps the same
fixed transverse potential across the entire family. -/
theorem eventually_uniform_highEnergy_omission_of_rational_slope
    {ι : Type*} (q : ℕ) (hq : 0 < q) (b : Fin 2 → ℤ)
    (C : Matrix (Fin 2) (Fin 2) ℝ) (hCsym : ∀ i j, C i j = C j i)
    {c₀ : ℝ} (hc₀ : 0 < c₀)
    (hC : ∀ x : TransversePhase, c₀*(x 0^2+x 1^2) ≤ transverseQuadratic C x)
    (α : ι → Cell → ℝ) (hα : ∀ i, SmoothPeriodicScalar (fun x => (α i x : ℂ)))
    {a B : ℝ} (ha : 0 < a) (haB : a ≤ B)
    (hFloor : ∀ i x, a ≤ α i x) (hBudget : ∀ i, AxialDerivativesBounded 4 B (α i))
    (V : Cell → ℝ) (hVc : Continuous V) (hV : BoundedPotential V) (hVt : TransverseFunction V) :
    ∀ᶠ E : ℝ in atTop, ∀ i,
      ∃ k : Phase, ¬ PresentWithPotential (stationaryField (α i) (fun _ => C) (rationalSlope q b))
        (potentialOperator V hV) k E := by
  let F := rationalSlopeCoverCell q b
  let R : ℝ := (q : ℝ)⁻¹^2
  let C' : Matrix (Fin 2) (Fin 2) ℝ := fun i j => R*C i j
  let W := V ∘ F
  let hW := continuous_boundedPotential (hVc.comp (rationalSlopeCoverCell_continuous q b))
  have hqreal : 0 < (q : ℝ) := by exact_mod_cast hq
  have hR : 0 < R := sq_pos_of_pos (inv_pos.mpr hqreal)
  have hsym : ∀ i j, C' i j = C' j i := fun i j => congrArg (R*·) (hCsym i j)
  have hC' (x : TransversePhase) : R*c₀*(x 0^2+x 1^2) ≤ transverseQuadratic C' x := by
    have he : transverseQuadratic C' x = R*transverseQuadratic C x := by
      simp only [C',transverseQuadratic,Finset.mul_sum,mul_assoc]
    rw [he,mul_assoc]
    exact mul_le_mul_of_nonneg_left (hC x) hR.le
  have hHigh := eventually_uniform_highEnergy_omission_of_zero_slope C' hsym
    (mul_pos hR hc₀) hC' (fun i => α i ∘ F) (fun i => rationalSlopeCoverCell_smooth_profile q hq b (hα i))
    ha haB (fun i x => hFloor i (F x)) (fun i => axialDerivativesBounded_rationalSlopeCoverCell (hBudget i) q b)
    W hW (transverseFunction_rationalSlopeCoverCell hVt q b)
  filter_upwards [hHigh] with E hE
  intro i
  obtain ⟨k,hk⟩ := hE i
  by_contra! hflat
  have hCpos (x : TransversePhase) (hx : x ≠ 0) : 0 < transverseQuadratic C x :=
    constantTransverse_pointwisePositive C hc₀ hC 0 x hx
  have hcover := (flatWithPotential_iff_rationalSlopeCover q hq b (α i)
    (Complex.continuous_re.comp (hα i).continuous) (fun x => ha.trans_le (hFloor i x))
    C hCpos V hVc hV E).mp hflat
  exact hk (hcover k)

end PeriodicAcoustic.Class42
