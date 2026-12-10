import PeriodicAcoustic.ScalarLimits

/-! A bounded pushforward density gives the physical L² pullback; an inverse
chart and inverse phase factors make it continuously invertible. -/

noncomputable section

open MeasureTheory Set Filter
open scoped ENNReal Topology

namespace PeriodicAcoustic

attribute [local instance] circleHaarMeasureSpace

/-- Domination of transported volume, as follows from a bounded inverse Jacobian. -/
structure BoundedChartMap (F : Cell → Cell) : Prop where
  measurable : Measurable F
  dominated : ∃ c : ℝ≥0∞, c ≠ ⊤ ∧ Measure.map F (volume : Measure Cell) ≤ c • volume

theorem BoundedChartMap.of_pushforward_density {F : Cell → Cell} (hm : Measurable F)
    (ρ : Cell → ℝ≥0∞) (hs : Measure.map F (volume : Measure Cell) = volume.withDensity ρ)
    (c : ℝ≥0∞) (hc : c ≠ ⊤) (hρ : ∀ᵐ x ∂(volume : Measure Cell), ρ x ≤ c) :
    BoundedChartMap F :=
  ⟨hm, c, hc, hs.le.trans ((withDensity_mono hρ).trans_eq (withDensity_const c))⟩

theorem BoundedChartMap.quasiMeasurePreserving {F : Cell → Cell} (h : BoundedChartMap F) :
    Measure.QuasiMeasurePreserving F (volume : Measure Cell) volume :=
  ⟨h.measurable, Measure.absolutelyContinuous_of_le_smul h.dominated.choose_spec.2⟩

private theorem BoundedChartMap.exists_real_pullback {F : Cell → Cell} (h : BoundedChartMap F) :
    ∃ P : CellL2 →L[ℝ] CellL2, ∀ g : CellL2, ∀ᵐ x ∂(volume : Measure Cell), P g x = g (F x) := by
  obtain ⟨c, hc, hb⟩ := h.dominated
  let μ := (volume : Measure Cell)
  let ν := Measure.map F μ
  have hp : MeasurePreserving F μ ν := ⟨h.measurable,rfl⟩
  let I : CellL2 →L[ℝ] Lp ℂ 2 ν := Lp.LpToLpOfMeasureLeSMul hc hb
  let J : Lp ℂ 2 ν →ₗᵢ[ℝ] CellL2 := Lp.compMeasurePreservingₗᵢ ℝ F hp
  refine ⟨J.toContinuousLinearMap.comp I, fun g => ?_⟩
  have hI : ⇑(I g) =ᵐ[ν] ⇑g := Lp.coeFn_LpToLpOfMeasureLeSMul hc hb g
  have hJ : ⇑(J (I g)) =ᵐ[μ] (⇑(I g)) ∘ F := Lp.coeFn_compMeasurePreserving (I g) hp
  exact Filter.EventuallyEq.trans hJ (hp.quasiMeasurePreserving.ae_eq_comp hI)

theorem BoundedChartMap.exists_pullback {F : Cell → Cell} (h : BoundedChartMap F) :
    ∃ P : CellL2 →L[ℂ] CellL2, ∀ g : CellL2, ∀ᵐ x ∂(volume : Measure Cell), P g x = g (F x) := by
  obtain ⟨P, hP⟩ := h.exists_real_pullback
  let L : CellL2 →ₗ[ℂ] CellL2 := {
    toFun := P
    map_add' := P.map_add
    map_smul' := fun z g => by
      apply Lp.ext
      filter_upwards [hP (z • g), hP g,
        h.quasiMeasurePreserving.ae_eq_comp (Lp.coeFn_smul z g), Lp.coeFn_smul z (P g)]
        with x h1 h2 h3 h4
      change P (z • g) x = (z • P g : CellL2) x
      rw [h1, h4, Pi.smul_apply, h2]
      exact h3 }
  exact ⟨L.mkContinuous ‖P‖ (fun g => P.le_opNorm g),hP⟩

/-- The physical chart operator with any continuous complex phase factor. -/
theorem BoundedChartMap.exists_phasePullback {F : Cell → Cell} (h : BoundedChartMap F)
    (η : C(Cell,ℂ)) :
    ∃ P : CellL2 →L[ℂ] CellL2, ∀ g : CellL2, ∀ᵐ x ∂(volume : Measure Cell), P g x = η x * g (F x) := by
  obtain ⟨T,hT⟩ := h.exists_pullback
  refine ⟨(continuousScalarL2Mul η).comp T, fun g => ?_⟩
  filter_upwards [continuousScalarL2Mul_ae η (T g), hT g] with x h1 h2
  exact h1.trans (by rw [h2])

/-- Bounded densities in both directions and inverse phases give the L²
equivalence required by the Sobolev pullback. -/
theorem exists_phasePullbackEquiv {F G : Cell → Cell} (hF : BoundedChartMap F) (hG : BoundedChartMap G)
    (hGF : Function.LeftInverse G F) (hFG : Function.RightInverse G F)
    (η ζ : C(Cell,ℂ)) (hη : ∀ x, η x * ζ (F x) = 1) (hζ : ∀ y, ζ y * η (G y) = 1) :
    ∃ T : CellL2 ≃L[ℂ] CellL2,
      (∀ g : CellL2, ∀ᵐ x ∂(volume : Measure Cell), T g x = η x * g (F x)) ∧
      (∀ g : CellL2, ∀ᵐ y ∂(volume : Measure Cell), T.symm g y = ζ y * g (G y)) := by
  obtain ⟨P,hP⟩ := hF.exists_phasePullback η
  obtain ⟨Q,hQ⟩ := hG.exists_phasePullback ζ
  have left (g : CellL2) : Q (P g) = g := by
    apply Lp.ext
    have hg : ⇑(P g) =ᵐ[volume] fun x => η x * g (F x) := hP g
    filter_upwards [hQ (P g), hG.quasiMeasurePreserving.ae_eq_comp hg] with y hy h
    change P g (G y) = η (G y)*g (F (G y)) at h
    rw [hy,h, hFG, ← mul_assoc, hζ, one_mul]
  have right (g : CellL2) : P (Q g) = g := by
    apply Lp.ext
    have hg : ⇑(Q g) =ᵐ[volume] fun y => ζ y * g (G y) := hQ g
    filter_upwards [hP (Q g), hF.quasiMeasurePreserving.ae_eq_comp hg] with x hx h
    change Q g (F x) = ζ (F x)*g (G (F x)) at h
    rw [hx, h, hGF, ← mul_assoc, hη, one_mul]
  have hbij : Function.Bijective P := ⟨Function.LeftInverse.injective left, fun g => ⟨Q g,right g⟩⟩
  let T := ContinuousLinearEquiv.ofBijective P (LinearMap.ker_eq_bot.mpr hbij.1)
    (LinearMap.range_eq_top.mpr hbij.2)
  refine ⟨T, hP, fun g => ?_⟩
  have hI : T.symm g = Q g := T.injective ((T.apply_symm_apply g).trans (right g).symm)
  rw [hI]
  exact hQ g

end PeriodicAcoustic
