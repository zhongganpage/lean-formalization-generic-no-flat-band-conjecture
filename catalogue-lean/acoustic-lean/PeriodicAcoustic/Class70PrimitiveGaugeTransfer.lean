import PeriodicAcoustic.Class70PrimitivePeriod
import PeriodicAcoustic.Class66LiteralGaugeInput
import PeriodicAcoustic.Class66GraphOmission

/-! Transfer of an omission in the normalized primitive cell to the
literal fast physical tensor, with the exact energy-dependent gauge. -/

noncomputable section

open UnitAddTorus MeasureTheory Set
open scoped BigOperators ContDiff

namespace PeriodicAcoustic.Class70

open Class35 Class66

attribute [local instance] circleHaarMeasureSpace

def primitiveScaledProfile (N : ℕ) (α : Cell → ℝ) : Cell → ℝ :=
  fun x => (N : ℝ)^2*α x

theorem primitiveScaledProfile_smooth (N : ℕ) (α : Cell → ℝ)
    (hs : SmoothPeriodicScalar (fun x => (α x : ℂ))) :
    SmoothPeriodicScalar (fun x => (primitiveScaledProfile N α x : ℂ)) := by
  change ContDiff ℝ ∞ (fun x => ((primitiveScaledProfile N α (torusProjection x) : ℝ) : ℂ))
  simp only [primitiveScaledProfile,Complex.ofReal_mul]
  exact contDiff_const.mul hs

theorem primitiveNormalizedField_entry_smooth (N : ℕ) (hN : 0 < N) (α : Cell → ℝ)
    (hα : ∀ x, 0 < α x) (hs : SmoothPeriodicScalar (fun x => (α x : ℂ)))
    (G : UnitAddCircle → Fin 2 → Fin 2 → ℝ)
    (hG : ∀ i j, SmoothPeriodicScalar (fun x : Cell => (G (x 0) i j : ℂ))) (i j : Fin 3) :
    SmoothPeriodicScalar (fun x => (primitiveNormalizedField N α G x i j : ℂ)) := by
  refine Fin.cases ?_ (fun i => ?_) i <;> refine Fin.cases ?_ (fun j => ?_) j
  · have hN' : 0 < (N : ℝ) := by exact_mod_cast hN
    have hScaled (x : Cell) : 0 < primitiveScaledProfile N α x :=
      mul_pos (sq_pos_of_pos hN') (hα x)
    have he : (fun x => primitiveNormalizedField N α G x 0 0) =
        fun x => matchedAxialCoefficient (primitiveScaledProfile N α x) 1 := by
      funext x
      change 1-(1+(N : ℝ)^2*α x)⁻¹ = (N : ℝ)^2*α x/(1+1*((N : ℝ)^2*α x))
      simpa only [one_mul] using (primitive_matched_axial_eq N (α x) (hα x)).symm
    simp only [show ∀ x, primitiveNormalizedField N α G x 0 0 =
      matchedAxialCoefficient (primitiveScaledProfile N α x) 1 from congrFun he]
    exact matchedAxialCoefficient_smooth (primitiveScaledProfile N α) 1 hScaled zero_le_one
      (primitiveScaledProfile_smooth N α hs)
  · change SmoothPeriodicScalar (fun _ => (0 : ℂ))
    exact contDiff_const
  · change SmoothPeriodicScalar (fun _ => (0 : ℂ))
    exact contDiff_const
  · exact hG i j

theorem primitiveNormalizedField_symmetric (N : ℕ) (α : Cell → ℝ)
    (G : UnitAddCircle → Fin 2 → Fin 2 → ℝ) (hG : ∀ t i j, G t i j = G t j i)
    (x : Cell) (i j : Fin 3) :
    primitiveNormalizedField N α G x i j = primitiveNormalizedField N α G x j i := by
  refine Fin.cases ?_ (fun i => ?_) i <;> refine Fin.cases ?_ (fun j => ?_) j
  · rfl
  · rfl
  · rfl
  · exact hG (x 0) i j

def primitiveGaugeSymbol (N : ℕ) (α : Cell → ℝ)
    (G : UnitAddCircle → Fin 2 → Fin 2 → ℝ) (E : ℝ) (x : Cell) : ℂ :=
  let f := matchedHalfDensity (primitiveScaledProfile N α) 1
  let B := primitiveNormalizedField N α G
  (-(E : ℂ)/(f x : ℂ)^2 - (∑ i, scalarMomentum i (scalarPhysicalFlux B f i) x)/(f x : ℂ))

/-- One simultaneous phase-independent congruence and the exact
potential for each real energy. -/
theorem exists_primitiveMatchedGraph_congruence
    (N : ℕ) (hN : 0 < N) (α : Cell → ℝ)
    (hα : ∀ x, 0 < α x) (hs : SmoothPeriodicScalar (fun x => (α x : ℂ)))
    (G : UnitAddCircle → Fin 2 → Fin 2 → ℝ)
    (hGs : ∀ t i j, G t i j = G t j i)
    (hG : ∀ i j, SmoothPeriodicScalar (fun x : Cell => (G (x 0) i j : ℂ)))
    (hA : BoundedField (shortCellScaledField N (primitiveMatchedField N α G)))
    (hB : BoundedField (primitiveNormalizedField N α G)) (E : ℝ) :
    ∃ (W : CellL2 →L[ℂ] CellL2) (J : formGraph 0 →L[ℂ] formGraph 0), Function.Bijective J ∧
      (∀ k, J.adjoint.comp ((complexFormPencil (primitiveNormalizedField N α G) hB 0 k +
        fixedGraphPotential W).comp J) =
          complexFormPencil (shortCellScaledField N (primitiveMatchedField N α G)) hA E k) ∧
      ∀ v, ∀ᵐ x ∂(volume : Measure Cell), W v x = primitiveGaugeSymbol N α G E x*v x := by
  let B := primitiveNormalizedField N α G
  let f := matchedHalfDensity (primitiveScaledProfile N α) 1
  have hN' : 0 < (N : ℝ) := by exact_mod_cast hN
  have hScaled (x : Cell) : 0 < primitiveScaledProfile N α x :=
    mul_pos (sq_pos_of_pos hN') (hα x)
  have hf := matchedHalfDensity_smooth (primitiveScaledProfile N α) 1 hScaled zero_le_one
    (primitiveScaledProfile_smooth N α hs)
  have hfloor : ∀ᵐ x ∂(volume : Measure Cell), 1 ≤ f x :=
    Filter.Eventually.of_forall (one_le_matchedHalfDensity _ _ hScaled zero_le_one)
  have hScale (x : Cell) (i j : Fin 3) :
      shortCellScaledField N (primitiveMatchedField N α G) x i j = B x i j*f x^2 := by
    rw [matchedHalfDensity_sq _ _ hScaled zero_le_one,shortCellScaledField_primitiveMatched N α hα G]
    simp only [B,primitiveScaledProfile,one_mul]
  obtain ⟨W,J,_,hJ,hEq,hSymbol⟩ := variableScalar_complexGraph_congruence_with_symbol
    _ B hA hB (primitiveNormalizedField_symmetric N α G hGs) f hf zero_lt_one
    hfloor hScale (scalarPhysicalFlux B f)
    (scalarPhysicalFlux_smooth B f (primitiveNormalizedField_entry_smooth N hN α hα hs G hG) hf)
    (fun _ => Filter.EventuallyEq.rfl) 0 E
  have hZero (v : CellL2) : ∀ᵐ x ∂(volume : Measure Cell),
      (0 : CellL2 →L[ℂ] CellL2) v x = (0 : ℂ)*v x := by
    rw [zero_apply]
    filter_upwards [Lp.coeFn_zero ℂ 2 (volume : Measure Cell)] with x hx
    simpa only [Pi.zero_apply,zero_mul] using hx
  refine ⟨W,J,hJ,fun k => ?_,fun v => ?_⟩
  · simpa only [fixedGraphPotential,ContinuousLinearMap.zero_comp,ContinuousLinearMap.comp_zero,
      add_zero] using hEq k
  · filter_upwards [hSymbol (fun _ => 0) hZero v] with x hx
    simpa only [primitiveGaugeSymbol,zero_sub] using hx

/-- A comparison for the exact normalized scalar pencil suffices for
all the original Bloch characters. The comparison may use a different
complex phase at each energy. -/
theorem noFlatOn_primitiveMatchedFast_of_gauge_omissions
    (N : ℕ) (hN : 0 < N) (α : Cell → ℝ)
    (hα : ∀ x, 0 < α x) (hs : SmoothPeriodicScalar (fun x => (α x : ℂ)))
    (G : UnitAddCircle → Fin 2 → Fin 2 → ℝ)
    (hGs : ∀ t i j, G t i j = G t j i)
    (hG : ∀ i j, SmoothPeriodicScalar (fun x : Cell => (G (x 0) i j : ℂ)))
    (hCont : ∀ i j, Continuous (fun x => primitiveMatchedField N α G x i j))
    (hA : BoundedField (shortCellScaledField N (primitiveMatchedField N α G)))
    (hB : BoundedField (primitiveNormalizedField N α G)) (a : ℝ) (ha : 0 < a)
    (hEll : RealElliptic (shortCellScaledField N (primitiveMatchedField N α G)) a) (I : Set ℝ)
    (hOmit : ∀ E ∈ I, ∀ W : CellL2 →L[ℂ] CellL2,
      (∀ v, ∀ᵐ x ∂(volume : Measure Cell), W v x = primitiveGaugeSymbol N α G E x*v x) →
        ∃ k, Function.Injective (complexFormPencil (primitiveNormalizedField N α G) hB 0 k +
          fixedGraphPotential W)) :
    NoFlatOn (fun x => primitiveMatchedField N α G (axialCoverCell N x)) I := by
  apply noFlatOn_axialCover_of_primitive N hN _ hCont a ha hEll I
  intro E hE
  obtain ⟨W,J,hJ,hCong,hSymbol⟩ :=
    exists_primitiveMatchedGraph_congruence N hN α hα hs G hGs hG hA hB E
  obtain ⟨k,hk⟩ := hOmit E hE W hSymbol
  exact exists_real_omission_of_graph_congruence _ hA a ha hEll E k J _ hJ hk (hCong k)

end PeriodicAcoustic.Class70
