import PeriodicAcoustic.BlochDensityOfStatesMeasure

/-! Identification of the DOS measure with its full phase-averaged spectral
trace on every Borel energy set. -/

noncomputable section

open Filter Set MeasureTheory UnitAddTorus
open scoped ENNReal Topology

namespace PeriodicAcoustic

attribute [local instance] circleHaarMeasureSpace

/-- Extending continuous-test disintegration to every Borel set. Finiteness
controls complements, and Tonelli's theorem controls disjoint unions. -/
theorem borel_set_transfer_of_continuous_tests {X : Type*} [MeasurableSpace X] (η : Measure X)
    (μ : Measure ℝ) [IsFiniteMeasure μ] (ν : X → Measure ℝ) [∀ x, IsFiniteMeasure (ν x)]
    (hmass : Integrable (fun x => (ν x).real univ) η)
    (h : ∀ (f : ℝ → ℝ), Continuous f → AEStronglyMeasurable (fun x => ∫ y, f y ∂ν x) η ∧
      ∫ y, f y ∂μ = ∫ x, (∫ y, f y ∂ν x) ∂η) {S : Set ℝ} (hS : MeasurableSet S) :
    AEMeasurable (fun x => ν x S) η ∧ μ S = ∫⁻ x, ν x S ∂η := by
  have closed_transfer (F : Set ℝ) (hF : IsClosed F) :
      AEMeasurable (fun x => ν x F) η ∧ μ F = ∫⁻ x, ν x F ∂η := by
    let δ (n : ℕ) := (1/2 : ℝ)^n
    have hd (n : ℕ) : 0 < δ n := by dsimp [δ]; positivity
    have hz : Tendsto δ atTop (𝓝 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
    let f (n : ℕ) (y : ℝ) : ℝ := thickenedIndicator (hd n) F y
    have hf (n : ℕ) : Continuous (f n) :=
      NNReal.continuous_coe.comp (thickenedIndicator (hd n) F).continuous
    have hm : AEStronglyMeasurable (fun x => (ν x).real F) η :=
      aestronglyMeasurable_of_tendsto_ae atTop (fun n => (h (f n) (hf n)).1)
        (Eventually.of_forall fun x => tendsto_integral_thickenedIndicator_of_isClosed (ν x) hF hd hz)
    have hi : Integrable (fun x => (ν x).real F) η :=
      hmass.mono' hm <| Eventually.of_forall fun x => by
        rw [Real.norm_eq_abs, abs_of_nonneg measureReal_nonneg]
        exact measureReal_mono (subset_univ _)
    refine ⟨hm.aemeasurable.ennreal_ofReal.congr
      (Eventually.of_forall fun x => ofReal_measureReal (measure_ne_top _ _)), ?_⟩
    calc
      μ F = ENNReal.ofReal (μ.real F) := (ofReal_measureReal (measure_ne_top _ _)).symm
      _ = ENNReal.ofReal (∫ x, (ν x).real F ∂η) :=
        congrArg ENNReal.ofReal (closed_set_transfer_of_continuous_tests η μ ν hmass h hF)
      _ = _ := by
        rw [ofReal_integral_eq_lintegral_ofReal hi (Eventually.of_forall fun _ => measureReal_nonneg)]
        simp only [ofReal_measureReal (measure_ne_top _ _)]
  have huniv := closed_transfer univ isClosed_univ
  have hgen : (inferInstance : MeasurableSpace ℝ) = MeasurableSpace.generateFrom
      {s : Set ℝ | IsClosed s} := BorelSpace.measurable_eq.trans borel_eq_generateFrom_isClosed
  have hpi : IsPiSystem {s : Set ℝ | IsClosed s} := fun _ hF _ hG _ => hF.inter hG
  induction S, hS using MeasurableSpace.induction_on_inter hgen hpi with
  | empty => simp
  | basic s hs => exact closed_transfer s hs
  | compl s hsm ihs =>
    simp only [measure_compl hsm (measure_ne_top _ _)]
    refine ⟨huniv.1.sub ihs.1, ?_⟩
    have hfin : (∫⁻ x, ν x s ∂η) ≠ ∞ := ihs.2 ▸ measure_ne_top μ s
    have hle : (fun x => ν x s) ≤ᵐ[η] (fun x => ν x univ) :=
      Eventually.of_forall fun _ => measure_mono (subset_univ _)
    rw [lintegral_sub' ihs.1 hfin hle,
      ← huniv.2, ← ihs.2]
  | iUnion f hfd hfm ihf =>
    simp only [measure_iUnion hfd hfm]
    refine ⟨AEMeasurable.tsum fun i => (ihf i).1, ?_⟩
    rw [lintegral_tsum fun i => (ihf i).1]
    exact tsum_congr fun i => (ihf i).2

variable (A : Field) (hA : BoundedField A) (a : ℝ) (ha : 0 < a) (hell : RealElliptic A a)
  (hs : ∀ x i j, A x i j = A x j i)

/-- The physical scalar spectral measure at phase `q` for the `n`th cell
Fourier vector. -/
def fibreFourierEnergySpectralMeasure (n : Index) (q : Cell) : Measure ℝ :=
  (scalarSpectralMeasure (fibreResolvent A hA a ha hell (blochPhaseLift q))
    (fibreResolvent_isSelfAdjoint A hA hs a ha hell _) (mFourierBasis n)).map (fun r => r⁻¹ - 1)

theorem wholeResolventVectorMeasure_borel_transfer (v : WholeSpaceL2)
    {S : Set ℝ} (hS : MeasurableSet S) :
    AEMeasurable (fun q : Cell => fibreResolventVectorMeasure A hA a ha hell hs v q S) volume ∧
      wholeResolventVectorMeasure A hA a ha hell hs v S =
        ∫⁻ q : Cell, fibreResolventVectorMeasure A hA a ha hell hs v q S := by
  have : ∀ q, IsFiniteMeasure (fibreResolventVectorMeasure A hA a ha hell hs v q) := by
    intro q
    unfold fibreResolventVectorMeasure
    infer_instance
  have : IsFiniteMeasure (wholeResolventVectorMeasure A hA a ha hell hs v) := by
    unfold wholeResolventVectorMeasure
    infer_instance
  have hmass : Integrable (fun q : Cell =>
      (fibreResolventVectorMeasure A hA a ha hell hs v q).real univ) volume := by
    simp_rw [fibreResolventVectorMeasure, scalarSpectralMeasure_univ_real]
    exact (memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable (periodicWholeSpaceBlochEquiv v))).mp
      (Lp.memLp (periodicWholeSpaceBlochEquiv v))
  exact borel_set_transfer_of_continuous_tests volume _ _ hmass
    (wholeResolventVectorMeasure_continuous_transfer A hA a ha hell hs v) hS

theorem physicalEnergySpectralMeasure_cellFourierLaunch_borel (n : Index)
    {S : Set ℝ} (hS : MeasurableSet S) :
    AEMeasurable (fun q : Cell => fibreFourierEnergySpectralMeasure A hA a ha hell hs n q S) volume ∧
      physicalEnergySpectralMeasure A hA a ha hell hs (cellFourierLaunch n) S =
        ∫⁻ q : Cell, fibreFourierEnergySpectralMeasure A hA a ha hell hs n q S := by
  let f (r : ℝ) := r⁻¹ - 1
  have hf : Measurable f := measurable_inv.comp measurable_id |>.sub_const 1
  have h := wholeResolventVectorMeasure_borel_transfer A hA a ha hell hs (cellFourierLaunch n) (hf hS)
  have heq : (fun q : Cell => fibreResolventVectorMeasure A hA a ha hell hs (cellFourierLaunch n) q (f ⁻¹' S)) =ᵐ[volume]
      fun q : Cell => fibreFourierEnergySpectralMeasure A hA a ha hell hs n q S := by
    filter_upwards [cellFourierLaunch_bloch_ae n] with q hq
    change periodicWholeSpaceBlochEquiv (cellFourierLaunch n) q = mFourierBasis n at hq
    rw [fibreFourierEnergySpectralMeasure, Measure.map_apply hf hS, fibreResolventVectorMeasure, hq]
  refine ⟨h.1.congr heq, ?_⟩
  rw [physicalEnergySpectralMeasure, Measure.map_apply hf hS, h.2, lintegral_congr_ae heq]

/-- On any Borel energy set, the DOS measure is the phase average of the
full Fourier diagonal sum of fibre scalar spectral masses. -/
theorem blochDensityOfStatesMeasure_borel_transfer {S : Set ℝ} (hS : MeasurableSet S) :
    blochDensityOfStatesMeasure A hA a ha hell hs S =
      ∫⁻ q : Cell, ∑' n : Index, fibreFourierEnergySpectralMeasure A hA a ha hell hs n q S := by
  rw [blochDensityOfStatesMeasure, Measure.sum_apply _ hS,
    lintegral_tsum (fun n => (physicalEnergySpectralMeasure_cellFourierLaunch_borel
      A hA a ha hell hs n hS).1)]
  exact tsum_congr fun n => (physicalEnergySpectralMeasure_cellFourierLaunch_borel
    A hA a ha hell hs n hS).2

end PeriodicAcoustic
