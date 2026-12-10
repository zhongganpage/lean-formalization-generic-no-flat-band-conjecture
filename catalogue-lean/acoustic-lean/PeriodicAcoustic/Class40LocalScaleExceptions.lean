import PeriodicAcoustic.Class40ScaleExceptions
import PeriodicAcoustic.Class37SmoothNoFlat
import PeriodicAcoustic.Class39OpticalFamily

/-! Local high-energy control suffices for the two exceptional-parameter
claims of Class 40. -/

noncomputable section

open Set Filter UnitAddTorus
open scoped BigOperators ContDiff Topology

namespace PeriodicAcoustic.Class40

open Class35 Class37 Class39 Class43
attribute [local instance] circleHaarMeasureSpace

/-- Class 37 supplies the separating scale and compactness makes any
locally uniform high-energy cutoff sufficient for exceptional scales. -/
theorem transverseScale_flatParameters_finite_of_locally_uniform_highEnergy
    (α : Cell → ℝ) (hs : SmoothPeriodicScalar (fun x => (α x : ℂ))) (hαpos : ∀ x, 0 < α x)
    (G : TransverseCell → Fin 2 → Fin 2 → ℝ)
    (hG : ∀ i j, Continuous fun y => G y i j) (hGsym : ∀ y i j, G y i j = G y j i)
    (hGpos : ∀ y (v : TransversePhase), v ≠ 0 → 0 < ∑ i, ∑ j, G y i j*(v i*v j))
    (hsmall : UniformTransverseThinBand G)
    (c : TransversePhase) {ψ : Cell → ℝ} (hp : TransverseFunction ψ)
    (hψ : ContDiff ℝ ∞ (ψ ∘ torusProjection))
    (hhigh : ∀ R > 0, ∃ M : ℝ, ∀ᶠ R' in 𝓝 R, 0 < R' →
      NoFlatOn (closedSlopeField α (scaleTransverseTensor G R') c ψ) (Ioi M)) :
    ∀ l u : ℝ, 0 < l → l ≤ u →
      {R ∈ Icc l u | ∃ E, Flat (closedSlopeField α (scaleTransverseTensor G R) c ψ) E}.Finite := by
  obtain ⟨R₀,hR₀,hA⟩ := closedSlopeField_allEnergy_noFlat_of_smooth_of_thinBand
    α hs hαpos G hG hGsym hGpos hsmall
  let Rref := R₀+1
  have hRef : 0 < Rref := by dsimp [Rref]; positivity
  have hAnchor : NoFlatOn (closedSlopeField α (scaleTransverseTensor G Rref) c ψ) univ :=
    (noFlatOn_iff_not_flat _ _).mpr (fun E _ => hA Rref (lt_add_one R₀) c ψ hp hψ E)
  intro l u hl hlu
  apply transverseScale_flatParameters_finite_of_highEnergy α
    (Complex.continuous_re.comp hs.continuous) hαpos G hG hGsym hGpos c hp hψ hRef hAnchor hl hlu
  apply exists_uniform_highEnergy_cutoff_of_isCompact _ _ isCompact_Icc
  intro R hR
  obtain ⟨M,hM⟩ := hhigh R (hl.trans_le hR.1)
  exact ⟨M, by filter_upwards [hM] with t ht htI using ht (hl.trans_le htI.1)⟩

private theorem realCoordinateDeriv_iterate_const_mul (r : ℝ) (u : Cell → ℝ) (n : ℕ) :
    (realCoordinateDeriv 0)^[n] (fun x => r*u x) =
      fun x => r*(realCoordinateDeriv 0)^[n] u x := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply',ih,Function.iterate_succ_apply']
    funext x
    exact deriv_const_mul_field r

/-- The norm of every axial derivative of a scalar multiple scales by
the absolute value of the scalar, even if the order is zero. -/
theorem axialDerivativesBounded_const_mul {N : ℕ} {B : ℝ} {u : Cell → ℝ}
    (h : AxialDerivativesBounded N B u) (r : ℝ) :
    AxialDerivativesBounded N (|r| * B) (fun x => r*u x) := by
  intro n hn x
  rw [realCoordinateDeriv_iterate_const_mul,abs_mul]
  exact mul_le_mul_of_nonneg_left (h n hn x) (abs_nonneg _)

/-- Along a compact axial affine path, a locally stable high-energy tail
produces one cutoff. This uses the explicit four-derivative estimate for
the path difference. -/
theorem axialInterpolation_uniform_highEnergy_of_local
    (α : Cell → ℝ) (hs : SmoothPeriodicScalar (fun x => (α x : ℂ))) (a : ℝ)
    (G : TransverseCell → Fin 2 → Fin 2 → ℝ) (c : TransversePhase) (ψ : Cell → ℝ)
    (hlocal : ∀ η ∈ Icc (0 : ℝ) 1, ∃ ε > 0, ∃ M : ℝ, ∀ r : Cell → ℝ,
      SmoothPeriodicScalar (fun x => (r x : ℂ)) → AxialDerivativesBounded 4 ε r →
      NoFlatOn (closedSlopeField ((fun x => a+η*(α x-a))+r) G c ψ) (Ioi M)) :
    ∃ M : ℝ, ∀ η ∈ Icc (0 : ℝ) 1,
      NoFlatOn (closedSlopeField (fun x => a+η*(α x-a)) G c ψ) (Ioi M) := by
  let β : Cell → ℝ := fun x => α x-a
  have hβ : SmoothPeriodicScalar (fun x => (β x : ℂ)) := by
    simp only [β,Complex.ofReal_sub]
    exact hs.sub contDiff_const
  obtain ⟨B,hB,hBd⟩ := exists_axialDerivativesBounded_of_smooth hβ 4
  apply exists_uniform_highEnergy_cutoff_of_isCompact _ _ isCompact_Icc
  intro η hη
  obtain ⟨ε,hε,M,hM⟩ := hlocal η hη
  have hRad : 0 < ε/(B+1) := div_pos hε (by positivity)
  refine ⟨M,?_⟩
  filter_upwards [Metric.ball_mem_nhds η hRad] with t ht _
  have ht' : |t-η| < ε/(B+1) := by simpa only [Metric.mem_ball, Real.dist_eq] using ht
  have hbound : |t-η| * B ≤ ε := calc
    _ ≤ |t-η| * (B+1) := mul_le_mul_of_nonneg_left (le_add_of_nonneg_right zero_le_one) (abs_nonneg _)
    _ ≤ ε := ((lt_div_iff₀ (by positivity : 0 < B+1)).mp ht').le
  let r : Cell → ℝ := fun x => (t-η)*β x
  have hr : SmoothPeriodicScalar (fun x => (r x : ℂ)) := by
    simp only [r,Complex.ofReal_mul]
    exact contDiff_const.mul hβ
  have hpert : AxialDerivativesBounded 4 ε r := fun n hn x =>
    ((axialDerivativesBounded_const_mul hBd (t-η)) n hn x).trans hbound
  have he : ((fun x => a+η*(α x-a))+r) = fun x => a+t*(α x-a) := by
    funext x
    simp only [r,β,Pi.add_apply]
    ring
  have h := hM r hr hpert
  rwa [he] at h

/-- Finiteness of axial interpolation exceptions using the local
four-derivative version of the high-energy control. -/
theorem axialInterpolation_flatParameters_finite_of_locally_uniform_highEnergy
    (α : Cell → ℝ) (hs : SmoothPeriodicScalar (fun x => (α x : ℂ))) {a : ℝ} (ha : 0 < a)
    (hαpos : ∀ x, a < α x)
    (G : TransverseCell → Fin 2 → Fin 2 → ℝ)
    (hG : ∀ i j, Continuous fun y => G y i j) (hGsym : ∀ y i j, G y i j = G y j i)
    (hGpos : ∀ y (v : TransversePhase), v ≠ 0 → 0 < ∑ i, ∑ j, G y i j*(v i*v j))
    (c : TransversePhase) {ψ : Cell → ℝ} (hp : TransverseFunction ψ)
    (hψ : ContDiff ℝ ∞ (ψ ∘ torusProjection))
    (homit : ∀ E : ℝ, ∃ b, ¬ TransversePresent G b E)
    (hlocal : ∀ η ∈ Icc (0 : ℝ) 1, ∃ ε > 0, ∃ M : ℝ, ∀ r : Cell → ℝ,
      SmoothPeriodicScalar (fun x => (r x : ℂ)) → AxialDerivativesBounded 4 ε r →
      NoFlatOn (closedSlopeField ((fun x => a+η*(α x-a))+r) G c ψ) (Ioi M)) :
    {η ∈ Icc (0 : ℝ) 1 | ∃ E, Flat (closedSlopeField (fun x => a+η*(α x-a)) G c ψ) E}.Finite :=
  axialInterpolation_flatParameters_finite_of_highEnergy α (Complex.continuous_re.comp hs.continuous)
    ha hαpos G hG hGsym hGpos c hp hψ homit (axialInterpolation_uniform_highEnergy_of_local α hs a G c ψ hlocal)

end PeriodicAcoustic.Class40

