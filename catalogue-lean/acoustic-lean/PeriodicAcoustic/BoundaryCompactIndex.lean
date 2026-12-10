import PeriodicAcoustic.ReflectionBoundaryModel
import Mathlib.Analysis.Normed.Operator.Compact.Basic

/-! A compact lower-order term in the diagonal boundary estimate
gives the finite nonpositive index needed by the pencil argument. -/

noncomputable section

open Set MeasureTheory
open scoped InnerProductSpace ComplexConjugate

namespace PeriodicAcoustic

variable {H W : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [NormedAddCommGroup W] [InnerProductSpace ℂ W]

/-- A finite projection detects every nonzero vector on which a form
fails positivity, under a coercive estimate modulo a compact embedding. -/
theorem positive_off_finite_projection_of_compact (A : H →ₗ[ℂ] H)
    (J : H →L[ℂ] W) (hJ : IsCompactOperator J) {c : ℝ} (hc : 0 < c)
    (hbound : ∀ u, c * ‖u‖^2 ≤ (inner ℂ u (A u)).re + ‖J u‖^2) :
    ∃ (K : Submodule ℂ W) (_ : Module.Finite ℂ K),
      ∀ u ≠ 0, J u ∈ Kᗮ → 0 < (inner ℂ u (A u)).re := by
  let ε := Real.sqrt c
  have heps : 0 < ε := Real.sqrt_pos.mpr hc
  have hepsq : ε^2 = c := Real.sq_sqrt hc.le
  obtain ⟨B,hB,hJB⟩ := hJ.image_closedBall_subset_compact 1
  obtain ⟨s,hs,hsCover⟩ := Metric.totallyBounded_iff.mp hB.totallyBounded ε heps
  let K := Submodule.span ℂ s
  refine ⟨K,Module.Finite.span_of_finite _ hs,fun u hnu hu => ?_⟩
  have huPos : 0 < ‖u‖ := norm_pos_iff.mpr hnu
  let t : ℂ := (‖u‖ : ℂ)⁻¹
  let v := t • u
  have ht : ‖t‖ = ‖u‖⁻¹ := by simp [t]
  have hv : ‖v‖ = 1 := by
    dsimp only [v]
    rw [norm_smul,ht,inv_mul_cancel₀ huPos.ne']
  have hvO : J v ∈ Kᗮ := by
    dsimp only [v]
    rw [map_smul]
    exact Kᗮ.smul_mem t hu
  have hvJ : J v ∈ B := hJB ⟨v, by simp [Metric.mem_closedBall,dist_zero_right,hv], rfl⟩
  obtain ⟨y, hy, hd⟩ := Set.mem_iUnion₂.mp (hsCover hvJ)
  have hyK : y ∈ K := Submodule.subset_span hy
  have hyJ : inner ℂ (J v) y = 0 := (K.mem_orthogonal' _).mp hvO y hyK
  have hdist : ‖J v - y‖ < ε := by simpa [Metric.mem_ball,dist_eq_norm] using hd
  have hJsmall : ‖J v‖^2 < c := by
    have he := norm_sub_sq (𝕜 := ℂ) (J v) y
    have hn₁ := sq_nonneg ‖y‖
    have hn₂ := (sq_lt_sq₀ (norm_nonneg (J v - y)) heps.le).mpr hdist
    rw [hepsq] at hn₂
    rw [hyJ,map_zero] at he
    linarith
  have hup := hbound v
  rw [hv,one_pow,mul_one] at hup
  have hvpos : 0 < (inner ℂ v (A v)).re := by linarith
  have he : (inner ℂ v (A v)).re = ‖t‖^2 * (inner ℂ u (A u)).re := by
    dsimp only [v]
    rw [map_smul,inner_smul_left,inner_smul_right,← mul_assoc,
      Complex.conj_mul',← Complex.ofReal_pow,Complex.re_ofReal_mul]
  rw [he] at hvpos
  exact pos_of_mul_pos_right hvpos (sq_nonneg _)

variable {S : Type*} [AddCommGroup S] [Module ℂ S]

/-- The physical reflection reduction with a coercive estimate modulo
a compact trace embedding as its diagonal boundary hypothesis. -/
theorem not_flat_of_reflection_boundary_model_of_compact (A : Field) (hA : BoundedField A)
    (a : ℝ) (ha : 0 < a) (hEll : RealElliptic A a) (E : ℝ) (j : Fin 3)
    (D : ReflectedBoundaryTraces (S := S) (H := H)) [D.obstruction.HasOrthogonalProjection]
    (P : D.obstructionᗮ →ₗ[ℂ] S)
    (hl : ∀ v, D.leftValue (P v) = (v : H)) (hr : ∀ v, D.rightValue (P v) = 0)
    (hGreen : D.GreenIdentity)
    (hCauchy : ∀ u, D.rightValue u = 0 → D.rightFlux u = 0 → u = 0)
    (J : D.obstructionᗮ →L[ℂ] W) (hJ : IsCompactOperator J) {c : ℝ} (hc : 0 < c)
    (hbound : ∀ v, c * ‖v‖^2 ≤ (inner ℂ v (D.compressedTrace D.leftFlux P v)).re + ‖J v‖^2)
    (hRealize : ∀ k : ℂ, ComplexPresent A hA E (Pi.single j k) →
      ∃ u : S, u ≠ 0 ∧ D.rightValue u = Complex.exp (Complex.I*k) • D.leftValue u ∧
        D.matchingFlux (Complex.exp (Complex.I*k)) u = 0) :
    ¬ Flat A E := by
  obtain ⟨K,hK,hpos⟩ := positive_off_finite_projection_of_compact
    (D.compressedTrace D.leftFlux P) J hJ hc hbound
  let Q : D.obstructionᗮ →ₗ[ℂ] K := K.orthogonalProjectionOnto.toLinearMap.comp J.toLinearMap
  apply not_flat_of_reflection_boundary_model A hA a ha hEll E j D P hl hr hGreen hCauchy Q _ hRealize
  intro v hnv hz
  apply hpos v hnv
  exact Submodule.orthogonalProjectionOnto_eq_zero_iff.mp hz

end PeriodicAcoustic
