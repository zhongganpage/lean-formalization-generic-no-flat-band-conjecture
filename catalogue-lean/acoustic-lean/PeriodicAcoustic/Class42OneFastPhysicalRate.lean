import PeriodicAcoustic.Class41FastAxialBounds
import PeriodicAcoustic.Class42WoundRateResolvent
import PeriodicAcoustic.Class42WindingIndexTranslation

/-! A profile in one fast circle is the two-circle profile independent of
the second fast variable. This identifies the literal windings and rates. -/

noncomputable section

open Filter Function MeasureTheory Set UnitAddTorus
open scoped ContDiff InnerProductSpace Topology

namespace PeriodicAcoustic.Class42

open Class41 Class43

attribute [local instance] circleHaarMeasureSpace
local instance oneFastCircleProbability : IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (IsProbabilityMeasure AddCircle.haarAddCircle)

/-- Regard a one-fast-circle profile as independent of the second fast circle. -/
def oneFastProfile (β : UnitAddTorus (Fin 4) → ℝ) (z : TransverseFastCell) : ℝ :=
  β (fastCirclePoint (z ∘ Sum.inr) (z (Sum.inl 0)))

theorem oneFastProfile_smooth {β : UnitAddTorus (Fin 4) → ℝ}
    (hβ : ContDiff ℝ ∞ (β ∘ fastTorusProjection)) :
    ContDiff ℝ ∞ (oneFastProfile β ∘ transverseFastProjection) := by
  let P (z : (Fin 2 ⊕ Fin 3) → ℝ) : Fin 4 → ℝ := Fin.cases (z (Sum.inl 0)) (z ∘ Sum.inr)
  have hP : ContDiff ℝ ∞ P := by
    apply contDiff_pi.mpr
    exact Fin.cases (contDiff_apply ℝ ℝ _) (fun j => contDiff_apply ℝ ℝ (Sum.inr j))
  have he : oneFastProfile β ∘ transverseFastProjection = (β ∘ fastTorusProjection) ∘ P := by
    funext z
    apply congrArg β
    exact funext (Fin.cases rfl (fun _ => rfl))
  rw [he]
  exact hβ.comp hP

theorem oneFastProfile_mean {β : UnitAddTorus (Fin 4) → ℝ}
    (hβ : Continuous β)
    (hMean : ∀ x : Cell, (∫ u : UnitAddCircle, β (fastCirclePoint x u)) = 0) :
    ∀ x : Cell, (∫ u : TransverseCell, oneFastProfile β (transverseFastPoint x u)) = 0 := by
  intro x
  let e := MeasurableEquiv.piFinTwo (fun _ : Fin 2 => UnitAddCircle)
  have he : MeasurePreserving e.symm (volume : Measure (UnitAddCircle × UnitAddCircle))
      (volume : Measure TransverseCell) :=
    (volume_preserving_piFinTwo (fun _ : Fin 2 => UnitAddCircle)).symm e
  let f (u : UnitAddCircle) := β (fastCirclePoint x u)
  have hf : Continuous f := by
    apply hβ.comp
    apply continuous_pi
    exact Fin.cases continuous_id (fun _ => continuous_const)
  let g (p : UnitAddCircle × UnitAddCircle) := f p.1
  have hg : Integrable g ((volume : Measure UnitAddCircle).prod volume) :=
    (hf.comp continuous_fst).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hp := he.integral_comp e.symm.measurableEmbedding
    (fun u => oneFastProfile β (transverseFastPoint x u))
  change (∫ p : UnitAddCircle × UnitAddCircle, g p) =
    ∫ u : TransverseCell, oneFastProfile β (transverseFastPoint x u) at hp
  rw [← hp,Measure.volume_eq_prod,integral_prod g hg]
  simp only [g,integral_const,probReal_univ,one_smul]
  exact hMean x

/-- The literal one-fast winding adds only to the axial entry. -/
def oneFastWoundField (A₀ : Field) (β : UnitAddTorus (Fin 4) → ℝ) (N : ℕ) : Field :=
  fun x i j => A₀ x i j + if i = 0 ∧ j = 0 then β (fastCirclePoint x (N • x 1)) else 0

theorem oneFastWoundField_eq_woundAxialField
    (A₀ : Field) (β : UnitAddTorus (Fin 4) → ℝ) (N : ℕ) :
    oneFastWoundField A₀ β N = woundAxialField A₀ (oneFastProfile β) N :=
  rfl

theorem oneFastWoundField_continuous
    (A₀ : Field) (hA₀ : ∀ i j, Continuous fun x => A₀ x i j)
    (β : UnitAddTorus (Fin 4) → ℝ) (hβ : ContDiff ℝ ∞ (β ∘ fastTorusProjection))
    (N : ℕ) (i j : Fin 3) : Continuous (fun x => oneFastWoundField A₀ β N x i j) := by
  by_cases hij : i = 0 ∧ j = 0
  · simp only [oneFastWoundField,ite_eq_left hij]
    exact (hA₀ i j).add (Complex.continuous_re.comp (fastWinding_smooth hβ N).continuous)
  · simpa only [oneFastWoundField,ite_eq_right hij,add_zero] using hA₀ i j

/-- The phase-uniform inverse-degree rate holds whenever the individual
winding is elliptic. Earlier, nonelliptic degrees do not enter the estimate. -/
theorem exists_oneFast_fibreResolvent_rate_of_axialEntryLipschitz
    (A₀ : Field) (hA₀ : BoundedField A₀)
    (hs₀ : ∀ x i j, A₀ x i j = A₀ x j i)
    (β : UnitAddTorus (Fin 4) → ℝ) (hβ : ContDiff ℝ ∞ (β ∘ fastTorusProjection))
    (hMean : ∀ x : Cell, (∫ u : UnitAddCircle, β (fastCirclePoint x u)) = 0)
    (hA : ∀ N, BoundedField (oneFastWoundField A₀ β N))
    {a L : ℝ} (ha : 0 < a) (hL : 0 ≤ L) (hell₀ : RealElliptic A₀ a)
    (hLip₀ : AxialEntryLipschitz A₀ L) (hLip : ∀ N, AxialEntryLipschitz (oneFastWoundField A₀ β N) L) :
    ∃ C ≥ 0, ∀ (N : ℕ), 0 < N → ∀ (hell : RealElliptic (oneFastWoundField A₀ β N) a) (k : Phase),
      ‖fibreResolvent A₀ hA₀ a ha hell₀ k -
        fibreResolvent (oneFastWoundField A₀ β N) (hA N) a ha hell k‖ ≤ C/(N : ℝ) := by
  let d (N : ℕ) (x : Cell) := β (fastCirclePoint x (N • x 1))
  have hd (N : ℕ) : BoundedPotential (d N) :=
    continuous_boundedPotential (Complex.continuous_re.comp (fastWinding_smooth hβ N).continuous)
  have hMean' := oneFastProfile_mean (fastTorusProjection_quotient.continuous_iff.mpr hβ.continuous) hMean
  obtain ⟨M,hM,hPair⟩ := exists_woundPairing_rate_of_fastMean
    (oneFastProfile β) (oneFastProfile_smooth hβ) hMean' d hd (fun _ _ => rfl)
  let B := (1+L/min 1 a)/min 1 a
  have hReg₀ := axialResolventRegularity_of_axialEntryLipschitz hA₀ ha hell₀ hL hLip₀
  refine ⟨M*B^2,mul_nonneg hM (sq_nonneg B),fun N hN hell k => ?_⟩
  have hNR : 0 < (N : ℝ) := by exact_mod_cast hN
  apply fibreResolvent_axialReplacement_opNorm_le A₀ (oneFastWoundField A₀ β N) hA₀ (hA N) hs₀ ha ha hell₀
    hell (d N) (hd N) (fun _ _ _ => rfl) k (div_nonneg (mul_nonneg hM (sq_nonneg B)) hNR.le)
  intro f g u v hu hv
  obtain ⟨w,hw,hU,hUg⟩ := axialResolventRegularity_of_axialEntryLipschitz (hA N) ha
    hell hL (hLip N) k f u hu
  obtain ⟨z,hz,hV,hVg⟩ := hReg₀ k g v hv
  rw [← hw,← hz]
  exact (hPair N hN k z w (B*‖g‖) (B*‖f‖) hV hVg hU hUg).trans_eq (by ring)

end PeriodicAcoustic.Class42
