import PeriodicAcoustic.BlochDensityOfStatesBorelTransfer
import Mathlib.Data.Fintype.BigOperators

/-! Finite-window Bloch counting, including multiplicities, and local
finiteness of the per-cell DOS measure. -/

noncomputable section

open Filter Set MeasureTheory UnitAddTorus
open scoped ENNReal InnerProductSpace

namespace PeriodicAcoustic

attribute [local instance] circleHaarMeasureSpace

local instance : IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (IsProbabilityMeasure AddCircle.haarAddCircle)

variable (A : Field) (hA : BoundedField A) (a : ℝ) (ha : 0 < a) (hell : RealElliptic A a)
  (hs : ∀ x i j, A x i j = A x j i)

theorem fibreFourierEnergySpectralMeasure_ae_present (n : Index) (q : Cell) :
    ∀ᵐ E ∂fibreFourierEnergySpectralMeasure A hA a ha hell hs n q, Present A (blochPhaseLift q) E := by
  let k := blochPhaseLift q
  let T := fibreResolvent A hA a ha hell k
  have hT := fibreResolvent_isSelfAdjoint A hA hs a ha hell k
  let μ := scalarSpectralMeasure T hT (mFourierBasis n)
  let f (r : ℝ) := r⁻¹ - 1
  have hf : Measurable f := measurable_inv.comp measurable_id |>.sub_const 1
  change ∀ᵐ E ∂μ.map f, E ∈ {E | Present A k E}
  apply (ae_map_iff hf.aemeasurable (countable_weak_energies A hA hs a ha hell k).measurableSet).mpr
  have hz : μ {0} = 0 := scalarSpectralMeasure_zero_of_injective T hT (mFourierBasis n)
    (fibreResolvent_injective A hA a ha hell k)
  have hzero : ∀ᵐ r ∂μ, r ≠ 0 := ae_iff.mpr <| by
    rw [show {r : ℝ | ¬ r ≠ 0} = {0} by ext r; simp]
    exact hz
  filter_upwards [hzero, scalarSpectralMeasure_ae_spectrum T hT (mFourierBasis n)] with r hr hspec
  exact (mem_fibreResolvent_spectrum_iff_present A hA a ha hell k hr).mp hspec

theorem fibreFourierEnergySpectralMeasure_singleton (n : Index) (q : Cell) (E : ℝ) :
    fibreFourierEnergySpectralMeasure A hA a ha hell hs n q {E} =
      ENNReal.ofReal (‖fibreEnergyProjection A hA a ha hell E (blochPhaseLift q) (mFourierBasis n)‖ ^ 2) := by
  let f (r : ℝ) := r⁻¹ - 1
  have hf : Measurable f := measurable_inv.comp measurable_id |>.sub_const 1
  have hpre : f ⁻¹' {E} = {(1+E)⁻¹} := by
    ext r
    change (r⁻¹-1 = E) ↔ r = (1+E)⁻¹
    constructor
    · intro h
      simpa only [sub_add_cancel, inv_inv, add_comm E 1] using
        congrArg (fun x : ℝ => (x + 1)⁻¹) h
    · rintro rfl
      rw [inv_inv]
      ring
  rw [fibreFourierEnergySpectralMeasure, Measure.map_apply hf (measurableSet_singleton E),
    hpre, scalarSpectralMeasure_singleton,
    fibreEnergyProjection_eq_shift A hA a ha hell E (blochPhaseLift q)]

/-- The finitely many weak energies in a bounded-above set at a given phase. -/
def fibreEnergyWindow (q : Cell) (S : Set ℝ) (B : ℝ) (hS : S ⊆ Iic B) : Finset ℝ :=
  ((finite_bounded_weak_energies A hA hs a ha hell (blochPhaseLift q) B).subset
    (t := {E | E ∈ S ∧ Present A (blochPhaseLift q) E}) (fun _ h => ⟨hS h.1,h.2⟩)).toFinset

theorem mem_fibreEnergyWindow (q : Cell) (S : Set ℝ) (B : ℝ) (hS : S ⊆ Iic B) (E : ℝ) :
    E ∈ fibreEnergyWindow A hA a ha hell hs q S B hS ↔ E ∈ S ∧ Present A (blochPhaseLift q) E :=
  Set.Finite.mem_toFinset _

/-- At a phase, the full spectral trace on a bounded-above energy set is the
finite sum of physical eigenvalue multiplicities. -/
theorem fibreSpectralTrace_boundedAbove_eq_multiplicity (q : Cell) (S : Set ℝ) (B : ℝ) (hS : S ⊆ Iic B) :
    (∑' n : Index, fibreFourierEnergySpectralMeasure A hA a ha hell hs n q S) =
      ∑ E : ↑(fibreEnergyWindow A hA a ha hell hs q S B hS),
        (Module.finrank ℂ (fibreEigenTest A hA a ha hell E (blochPhaseLift q)).ker : ℝ≥0∞) := by
  let F := fibreEnergyWindow A hA a ha hell hs q S B hS
  let μ (n : Index) := fibreFourierEnergySpectralMeasure A hA a ha hell hs n q
  have hset : (F : Set ℝ) = {E | Present A (blochPhaseLift q) E} ∩ S := by
    ext E
    rw [Finset.mem_coe, mem_fibreEnergyWindow, mem_inter_iff, mem_ofPred_eq, and_comm]
  have hm (n : Index) : μ n S = ∑ E : ↑F, μ n {(E : ℝ)} := by
    have hm : μ n ({E | Present A (blochPhaseLift q) E} ∩ S) = μ n S :=
      (μ n).measure_inter_eq_of_ae (fibreFourierEnergySpectralMeasure_ae_present A hA a ha hell hs n q)
    rw [← hset] at hm
    rw [← hm]
    rw [Finset.sum_coe_sort F (fun E => μ n {E})]
    exact (sum_measure_singleton (μ := μ n) (s := F)).symm
  calc
    _ = ∑' n : Index, ∑ E : ↑F, μ n {(E : ℝ)} := tsum_congr hm
    _ = ∑ E : ↑F, ∑' n : Index, μ n {(E : ℝ)} := by
      simpa only [tsum_fintype] using
        (ENNReal.tsum_comm (f := fun n : Index => fun E : ↑F => μ n {(E : ℝ)}))
    _ = _ := by
      apply Finset.sum_congr rfl
      intro E _
      simp only [μ, fibreFourierEnergySpectralMeasure_singleton]
      exact fibreEnergyProjectionTrace_eq_finrank A hA a ha hell E (blochPhaseLift q)

private theorem uniform_orthonormal_card_of_totallyBounded {Q : Set CellL2} (hQ : TotallyBounded Q) :
    ∃ N : ℕ, ∀ {ι : Type} [Fintype ι] (v : ι → CellL2),
      Orthonormal ℂ v → range v ⊆ Q → Fintype.card ι ≤ N := by
  classical
  obtain ⟨t,ht,hcover⟩ := Metric.totallyBounded_iff.mp hQ (1/2) (by norm_num)
  let _ := ht.fintype
  refine ⟨Fintype.card t, ?_⟩
  intro ι _ v hv hvQ
  have hnear (i : ι) : ∃ z : t, dist (v i) (z : CellL2) < 1/2 := by
    obtain ⟨z,hzt,hz⟩ := mem_iUnion₂.mp (hcover (hvQ (mem_range_self i)))
    exact ⟨⟨z,hzt⟩, Metric.mem_ball.mp hz⟩
  choose z hz using hnear
  apply Fintype.card_le_of_injective z
  intro i j hij
  by_contra hne
  have h := hz i
  rw [hij] at h
  have hdist : dist (v i) (v j) < 1 := (dist_triangle (v i) (z j : CellL2) (v j)).trans_lt (by
    rw [dist_comm (z j : CellL2) (v j)]
    linarith only [h,hz j])
  have hsq : (dist (v i) (v j))^2 = 2 := by
    rw [dist_eq_norm, norm_sub_sq (𝕜 := ℂ), hv.norm_eq_one, hv.norm_eq_one, hv.2 hne]
    norm_num
  have hlt := (sq_lt_sq₀ dist_nonneg zero_le_one).mpr hdist
  nlinarith

/-- All phases and all subsets of a fixed upper energy window share a
single multiplicity bound. The Fourier form-graph embedding supplies the
compact set containing their orthonormal eigenvectors. -/
theorem uniform_fibreSpectralTrace_boundedAbove (B : ℝ) :
    ∃ N : ℕ, ∀ q : Cell, ∀ S : Set ℝ, S ⊆ Iic B →
      (∑' n : Index, fibreFourierEnergySpectralMeasure A hA a ha hell hs n q S) ≤ N := by
  classical
  let G := fibreResolventGraph A hA a ha hell
  let V := formGraphValue 0
  let lo : Phase := fun _ => -Real.pi
  let hi : Phase := fun _ => Real.pi
  have hc : IsCompact (Icc lo hi) := isCompact_Icc
  have hg : Continuous G := continuous_fibreResolventGraph A hA a ha hell
  have hcont : Continuous (fun k : Phase => ‖G k‖) := Continuous.norm (f := G) hg
  obtain ⟨C,hC⟩ := (hc.image hcont).bddAbove
  have hG (q : Cell) : ‖G (blochPhaseLift q)‖ ≤ max C 0 :=
    (hC ⟨blochPhaseLift q, ⟨fun j => (abs_le.mp (blochPhaseLift_abs_le_pi q j)).1,
      fun j => (abs_le.mp (blochPhaseLift_abs_le_pi q j)).2⟩,rfl⟩).trans (le_max_left _ _)
  let M := max C 0 * (1 + max B 0)
  let Q := V '' Metric.closedBall 0 M
  have hQ : TotallyBounded Q :=
    (isCompactOperator_formGraphValue.isCompact_closure_image_closedBall M).totallyBounded.subset subset_closure
  obtain ⟨N,hN⟩ := uniform_orthonormal_card_of_totallyBounded hQ
  refine ⟨N, ?_⟩
  intro q S hS
  let k := blochPhaseLift q
  let F := fibreEnergyWindow A hA a ha hell hs q S B hS
  let K (E : F) := (fibreEigenTest A hA a ha hell E k).ker
  let d (E : F) := Module.finrank ℂ (K E)
  let ι := (E : F) × Fin (d E)
  let _ (E : F) : FiniteDimensional ℂ (K E) := finiteDimensional_fibreEigenTest_ker A hA a ha hell E k
  let c (E : F) := stdOrthonormalBasis ℂ (K E)
  let v (i : ι) : CellL2 := (c i.1 i.2).val
  have hE (e : F) : (e : ℝ) ∈ S ∧ Present A k e :=
    (mem_fibreEnergyWindow A hA a ha hell hs q S B hS e).mp e.2
  have he_nonneg (e : F) : 0 ≤ (e : ℝ) := present_nonneg ha.le hA hell (hE e).2
  have he_ne (e : F) : (1 + (e : ℝ) : ℂ) ≠ 0 := by
    have hp : (0 : ℝ) < 1 + (e : ℝ) := by linarith [he_nonneg e]
    exact_mod_cast hp.ne'
  let T := fibreResolvent A hA a ha hell k
  have hSA := ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp
    (fibreResolvent_isSelfAdjoint A hA hs a ha hell k)
  have heig (i : ι) : v i ∈ Module.End.eigenspace T.toLinearMap (1 + (i.1 : ℝ) : ℂ)⁻¹ := by
    rw [← fibreEigenTest_ker_eq_eigenspace A hA a ha hell _ k (he_ne i.1)]
    exact (c i.1 i.2).property
  have huv (i : ι) : ‖v i‖ = 1 := (c i.1).orthonormal.norm_eq_one i.2
  have hortho : Orthonormal ℂ v := by
    refine ⟨huv, ?_⟩
    rintro ⟨e,i⟩ ⟨f,j⟩ hij
    by_cases h : e = f
    · subst f
      exact (c e).orthonormal.2 (fun heq : i = j => hij (congrArg (Sigma.mk e) heq))
    · have hlabel : (1 + (e : ℝ) : ℂ)⁻¹ ≠ (1 + (f : ℝ) : ℂ)⁻¹ := by
        intro heq
        exact h (Subtype.ext (Complex.ofReal_injective (add_left_cancel (inv_injective heq))))
      exact hSA.orthogonalFamily_eigenspaces hlabel
        ⟨v ⟨e,i⟩, heig ⟨e,i⟩⟩ ⟨v ⟨f,j⟩, heig ⟨f,j⟩⟩
  have hvQ : range v ⊆ Q := by
    rintro _ ⟨i,rfl⟩
    let e := i.1
    let x := (1 + (e : ℝ) : ℂ) • v i
    refine ⟨G k x, Metric.mem_closedBall.mpr ?_, ?_⟩
    · rw [dist_zero_right]
      have hx : ‖x‖ ≤ 1 + max B 0 := by
        have hp : (0 : ℝ) ≤ 1 + (e : ℝ) := by linarith [he_nonneg e]
        change ‖(1 + (e : ℝ) : ℂ) • v i‖ ≤ _
        rw [norm_smul, huv, mul_one, ← Complex.ofReal_one, ← Complex.ofReal_add,
          Complex.norm_real, Real.norm_of_nonneg hp]
        exact add_le_add_right ((hS (hE e).1).trans (le_max_left B 0)) 1
      exact ((G k).le_opNorm x).trans (by dsimp [M]; gcongr; exact hG q)
    · change T x = v i
      rw [show x = (1 + (e : ℝ) : ℂ) • v i from rfl, map_smul]
      exact sub_eq_zero.mp (show fibreEigenTest A hA a ha hell e k (v i) = 0 from (c e i.2).property)
  have hcard := hN v hortho hvQ
  have hsum : ∑ E : F, d E ≤ N := by
    simpa only [ι, Fintype.card_sigma, Fintype.card_fin] using hcard
  rw [fibreSpectralTrace_boundedAbove_eq_multiplicity A hA a ha hell hs q S B hS]
  change (∑ E : F, (d E : ℝ≥0∞)) ≤ N
  exact_mod_cast hsum

/-- On a bounded-above Borel energy set the DOS is the normalized Haar
average of the count of its physical fibre eigenvalues with multiplicity. -/
theorem blochDensityOfStatesMeasure_boundedAbove_eq_counting {S : Set ℝ} (hS : MeasurableSet S)
    (B : ℝ) (hB : S ⊆ Iic B) :
    blochDensityOfStatesMeasure A hA a ha hell hs S =
      ∫⁻ q : Cell, ∑ E : ↑(fibreEnergyWindow A hA a ha hell hs q S B hB),
        (Module.finrank ℂ (fibreEigenTest A hA a ha hell E (blochPhaseLift q)).ker : ℝ≥0∞) := by
  rw [blochDensityOfStatesMeasure_borel_transfer A hA a ha hell hs hS]
  exact lintegral_congr (fun q => fibreSpectralTrace_boundedAbove_eq_multiplicity A hA a ha hell hs q S B hB)

/-- The DOS has finite mass on each Borel set bounded above. -/
theorem blochDensityOfStatesMeasure_boundedAbove_lt_top {S : Set ℝ} (hS : MeasurableSet S)
    (hB : BddAbove S) : blochDensityOfStatesMeasure A hA a ha hell hs S < ∞ := by
  obtain ⟨B,hB⟩ := hB
  obtain ⟨N,hN⟩ := uniform_fibreSpectralTrace_boundedAbove A hA a ha hell hs B
  rw [blochDensityOfStatesMeasure_borel_transfer A hA a ha hell hs hS]
  have hle := lintegral_mono (μ := (volume : Measure Cell)) (g := fun _ : Cell => (N : ℝ≥0∞))
    (fun q => hN q S hB)
  simp only [lintegral_const, measure_univ, mul_one] at hle
  exact hle.trans_lt (ENNReal.natCast_lt_top N)

instance blochDensityOfStatesMeasure_finiteOnCompacts :
    IsFiniteMeasureOnCompacts (blochDensityOfStatesMeasure A hA a ha hell hs) :=
  ⟨fun _ hK => blochDensityOfStatesMeasure_boundedAbove_lt_top A hA a ha hell hs
    hK.isClosed.measurableSet hK.bddAbove⟩

end PeriodicAcoustic
