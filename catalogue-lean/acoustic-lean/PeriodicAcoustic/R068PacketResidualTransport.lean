import PeriodicAcoustic.R068PacketChartMeasure

/-! Exact transport of a local differential residual by the positive
half-density. The coordinate expression and germ locality are independent
data of a differential operator. -/

noncomputable section

open Filter MeasureTheory Set
open scoped Topology NNReal ENNReal

namespace PeriodicAcoustic.Remark068

def halfDensityCoordinateOperator (ρ : LocalPlane → ℝ≥0)
    (L : (LocalPlane → ℂ) → LocalPlane → ℂ) (u : LocalPlane → ℂ) (x : LocalPlane) : ℂ :=
  Real.sqrt (ρ x : ℝ) • L (inverseHalfDensity ρ u) x

private theorem eventually_zero_of_closed_support {X : Type*} [TopologicalSpace X]
    {K : Set X} (hK : IsClosed K) (u : X → ℂ) (hSupp : Function.support u ⊆ K)
    {x : X} (hx : x ∉ K) :
    u =ᶠ[𝓝 x] fun _ => 0 := by
  exact Filter.Eventually.mono (hK.isOpen_compl.mem_nhds hx) fun y hy =>
    Function.notMem_support.mp (fun h => hy (hSupp h))

private theorem inverseHalfDensity_support_subset (ρ : LocalPlane → ℝ≥0)
    (u : LocalPlane → ℂ) :
    Function.support (inverseHalfDensity ρ u) ⊆ Function.support u := by
  intro x hx
  by_contra he
  exact hx (by simp [inverseHalfDensity,Function.notMem_support.mp he])

theorem halfDensityCoordinateResidual_support_subset
    (L : (LocalPlane → ℂ) → LocalPlane → ℂ)
    (hLocal : ∀ (g : LocalPlane → ℂ) (x : LocalPlane),
      (g =ᶠ[𝓝 x] fun _ => 0) → L g x = 0)
    (ρ : LocalPlane → ℝ≥0) (u : LocalPlane → ℂ) {K : Set LocalPlane}
    (hK : IsClosed K) (hSupp : Function.support u ⊆ K) (lam : ℂ) :
    Function.support (fun x => halfDensityCoordinateOperator ρ L u x - lam*u x) ⊆ K := by
  intro x hx
  by_contra h
  have hU := eventually_zero_of_closed_support hK u hSupp h
  have hV := eventually_zero_of_closed_support hK (inverseHalfDensity ρ u)
    ((inverseHalfDensity_support_subset ρ u).trans hSupp) h
  exact hx (by simp [halfDensityCoordinateOperator,hLocal _ _ hV,hU.self_of_nhds])

/-- A coordinate residual formed after half-density conjugation is the
literal physical residual of the zero-extended packet. -/
theorem chart_halfDensity_residual_eq
    {M : Type*} [TopologicalSpace M] [T2Space M] (e : OpenPartialHomeomorph M LocalPlane)
    (D : (M → ℂ) → M → ℂ) (L : (LocalPlane → ℂ) → LocalPlane → ℂ)
    (hCoordinate : ∀ (f : M → ℂ) (g : LocalPlane → ℂ),
      EqOn f (fun x => g (e x)) e.source → ∀ x ∈ e.source, D f x = L g (e x))
    (hGlobal : ∀ (f : M → ℂ) (x : M), (f =ᶠ[𝓝 x] fun _ => 0) → D f x = 0)
    (ρ : LocalPlane → ℝ≥0) (hρ : ∀ y ∈ e.target, 0 < (ρ y : ℝ))
    (u : LocalPlane → ℂ) {K : Set LocalPlane} (hK : IsCompact K)
    (hTarget : K ⊆ e.target) (hSupport : Function.support u ⊆ K) (lam : ℂ) :
    (fun x => D (extendChartPacket e (inverseHalfDensity ρ u)) x -
      lam*extendChartPacket e (inverseHalfDensity ρ u) x) =
      extendChartPacket e (inverseHalfDensity ρ
        (fun y => halfDensityCoordinateOperator ρ L u y - lam*u y)) := by
  let g := inverseHalfDensity ρ u
  let f := extendChartPacket e g
  let R (y : LocalPlane) := halfDensityCoordinateOperator ρ L u y - lam*u y
  have hEq : EqOn f (fun x => g (e x)) e.source := by
    intro x hx
    simp [f,extendChartPacket,hx]
  funext x
  by_cases hx : x ∈ e.source
  · change D f x - lam*f x = extendChartPacket e (inverseHalfDensity ρ R) x
    rw [hCoordinate f g hEq x hx,hEq hx]
    simp only [extendChartPacket,Set.indicator_of_mem hx,R,g,halfDensityCoordinateOperator,
      inverseHalfDensity,smul_sub,Complex.real_smul]
    have hN : ((Real.sqrt (ρ (e x) : ℝ) : ℝ) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (hρ _ (e.map_source hx))).ne'
    push_cast
    field_simp [hN]
  · have hSup : tsupport f ⊆ e.source := extendChartPacket_tsupport_subset e g hK hTarget
      ((inverseHalfDensity_support_subset ρ u).trans hSupport)
    have hf : f =ᶠ[𝓝 x] fun _ => 0 :=
      eventually_zero_of_closed_support (isClosed_tsupport f) f subset_closure (fun h => hx (hSup h))
    change D f x - lam*f x = extendChartPacket e (inverseHalfDensity ρ R) x
    simp [hGlobal f x hf,hf.self_of_nhds,extendChartPacket,hx]

/-- The physical (L^2) residual and the planar coordinate residual have
exactly the same squared norm. -/
theorem chart_halfDensity_differential_residual_norm_sq
    {M : Type*} [TopologicalSpace M] [T2Space M] [MeasurableSpace M] [BorelSpace M]
    (e : OpenPartialHomeomorph M LocalPlane)
    (μ : Measure M) (ν : Measure LocalPlane) (ρ : LocalPlane → ℝ≥0)
    (hρMeas : Measurable ρ) (hρ : ∀ y ∈ e.target, 0 < (ρ y : ℝ))
    (hDensity :
      Measure.map e.toHomeomorphSourceTarget.toMeasurableEquiv (Measure.comap Subtype.val μ) =
        (Measure.comap Subtype.val ν : Measure e.target).withDensity
          (fun x : e.target => (ρ x : ℝ≥0∞)))
    (D : (M → ℂ) → M → ℂ) (L : (LocalPlane → ℂ) → LocalPlane → ℂ)
    (hCoordinate : ∀ (f : M → ℂ) (g : LocalPlane → ℂ),
      EqOn f (fun x => g (e x)) e.source → ∀ x ∈ e.source, D f x = L g (e x))
    (hGlobal : ∀ (f : M → ℂ) (x : M), (f =ᶠ[𝓝 x] fun _ => 0) → D f x = 0)
    (hLocal : ∀ (g : LocalPlane → ℂ) (x : LocalPlane),
      (g =ᶠ[𝓝 x] fun _ => 0) → L g x = 0)
    (u : LocalPlane → ℂ) {K : Set LocalPlane} (hK : IsCompact K)
    (hTarget : K ⊆ e.target) (hSupport : Function.support u ⊆ K) (lam : ℂ) :
    let f := extendChartPacket e (inverseHalfDensity ρ u)
    (∫ x, ‖D f x-lam*f x‖^2 ∂μ) =
      ∫ y, ‖halfDensityCoordinateOperator ρ L u y - lam*u y‖^2 ∂ν := by
  intro f
  change (∫ x, ‖(fun z => D f z-lam*f z) x‖^2 ∂μ) = _
  have hEq := chart_halfDensity_residual_eq e D L hCoordinate hGlobal ρ hρ
    u hK hTarget hSupport lam
  rw [show (fun z => D f z-lam*f z) = _ from hEq]
  apply integral_sq_norm_chart_halfDensity e μ ν ρ hρMeas hρ hDensity
  exact (halfDensityCoordinateResidual_support_subset L hLocal ρ u hK.isClosed hSupport lam).trans hTarget

end PeriodicAcoustic.Remark068
