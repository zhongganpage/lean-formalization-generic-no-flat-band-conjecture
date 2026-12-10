import PeriodicAcoustic.BlochResolventMoments
import PeriodicAcoustic.ResolventMomentTransfer
import PeriodicAcoustic.PhysicalResolventSpectrum
import PeriodicAcoustic.PhysicalNullEnergy

/-! Decomposition of Euclidean scalar spectral measures into compact fibre
measures, including null compact tests away from zero in resolvent coordinates. -/

noncomputable section
open MeasureTheory Set Filter
namespace PeriodicAcoustic
attribute [local instance] circleHaarMeasureSpace

variable (A : Field) (hA : BoundedField A) (a : ℝ) (ha : 0 < a) (hell : RealElliptic A a)
    (hs : ∀ x i j, A x i j = A x j i) (v : WholeSpaceL2)

private theorem fibre_mass_integrable :
    Integrable (fun q : Cell => (fibreResolventVectorMeasure A hA a ha hell hs v q).real univ) volume := by
  simp_rw [fibreResolventVectorMeasure, scalarSpectralMeasure_univ_real]
  exact (memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable (periodicWholeSpaceBlochEquiv v))).mp
    (Lp.memLp (periodicWholeSpaceBlochEquiv v))

private instance wholeVecFinite : IsFiniteMeasure (wholeResolventVectorMeasure A hA a ha hell hs v) := by
  unfold wholeResolventVectorMeasure
  infer_instance

private instance fibreVecFinite (q : Cell) : IsFiniteMeasure (fibreResolventVectorMeasure A hA a ha hell hs v q) := by
  unfold fibreResolventVectorMeasure
  infer_instance

theorem wholeResolventVectorMeasure_continuous_transfer (f : ℝ → ℝ) (hf : Continuous f) :
    AEStronglyMeasurable (fun q : Cell => ∫ t, f t ∂fibreResolventVectorMeasure A hA a ha hell hs v q) volume ∧
    ∫ t, f t ∂wholeResolventVectorMeasure A hA a ha hell hs v =
      ∫ q : Cell, (∫ t, f t ∂fibreResolventVectorMeasure A hA a ha hell hs v q) := by
  apply continuous_test_transfer_of_polynomial_moments volume _ _ 0 1
  · exact (scalarSpectralMeasure_ae_spectrum _ _ _).mono fun _ hx =>
      wholeSpaceResolvent_spectrum_subset_Icc A hA a ha hell hs hx
  · intro q
    exact (scalarSpectralMeasure_ae_spectrum _ _ _).mono fun _ hx =>
      fibreResolvent_spectrum_subset_Icc A hA a ha hell hs _ hx
  · exact fun g hg => integrable_scalarSpectralMeasure _ _ _ g hg
  · exact fun q g hg => integrable_scalarSpectralMeasure _ _ _ g hg
  · exact fibre_mass_integrable A hA a ha hell hs v
  · exact fun P => (integrable_fibre_polynomial_moment A hA a ha hell hs P v).aestronglyMeasurable
  · exact fun P => wholeSpace_scalarSpectralMeasure_integral_polynomial A hA a ha hell hs P v
  · exact hf

/-- The whole-space mass of every closed resolvent set is the integrated
fibre mass for the Bloch transform of the same vector. -/
theorem wholeResolventVectorMeasure_closed_transfer {K : Set ℝ} (hK : IsClosed K) :
    (wholeResolventVectorMeasure A hA a ha hell hs v).real K =
      ∫ q : Cell, (fibreResolventVectorMeasure A hA a ha hell hs v q).real K := by
  exact closed_set_transfer_of_continuous_tests volume _ _ (fibre_mass_integrable A hA a ha hell hs v)
    (wholeResolventVectorMeasure_continuous_transfer A hA a ha hell hs v) hK

/-- A compact null set of nonzero reference-resolvent parameters carries no
mass if its physical energies are nonflat. -/
theorem wholeResolventVectorMeasure_compact_null_off_flat {K : Set ℝ} (hK : IsCompact K)
    (hzero : 0 ∉ K) (hnull : volume K = 0) (hn : ∀ r ∈ K, ¬ Flat A (r⁻¹-1)) :
    wholeResolventVectorMeasure A hA a ha hell hs v K = 0 := by
  let f (r : ℝ) := r⁻¹-1
  have hi : DifferentiableOn ℝ f K := fun r hr =>
    (differentiableAt_id.inv (show r ≠ 0 from fun h => hzero (h ▸ hr))).sub_const 1 |>.differentiableWithinAt
  have hN := addHaar_image_eq_zero_of_differentiableOn_of_addHaar_eq_zero volume hi hnull
  apply closed_null_of_ae_fibre_null volume _ _ (fibre_mass_integrable A hA a ha hell hs v)
    (wholeResolventVectorMeasure_continuous_transfer A hA a ha hell hs v) hK.isClosed
  filter_upwards [ae_bloch_omits_null_nonflat_levels A hA ha hell (f '' K) hN] with q hq
  have h := scalarSpectralMeasure_ae_spectrum (fibreResolvent A hA a ha hell (blochPhaseLift q))
    (fibreResolvent_isSelfAdjoint A hA hs a ha hell _) (periodicWholeSpaceBlochEquiv v q)
  have hout : ∀ᵐ r ∂fibreResolventVectorMeasure A hA a ha hell hs v q, r ∉ K := by
    filter_upwards [h] with r hmem
    intro hr
    exact hq (f r) ⟨r,hr,rfl⟩ (hn r hr) ((mem_fibreResolvent_spectrum_iff_present A hA a ha hell _
      (show r ≠ 0 from fun e => hzero (e ▸ hr))).mp hmem)
  simpa only [not_not, ofPred_mem_eq] using ae_iff.mp hout

end PeriodicAcoustic
