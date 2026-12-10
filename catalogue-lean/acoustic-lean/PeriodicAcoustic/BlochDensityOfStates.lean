import PeriodicAcoustic.FlatEigenEquivalence
import PeriodicAcoustic.PhysicalEnergySpectralMeasure
import Mathlib.Analysis.InnerProductSpace.Spectrum

/-! The per-cell density-of-states atomic weight is the normalized phase
average of the fibre eigenspace projection trace. All Fourier basis
vectors are included in the trace. -/

noncomputable section

open Filter Set MeasureTheory UnitAddTorus
open scoped ENNReal InnerProductSpace

namespace PeriodicAcoustic

attribute [local instance] circleHaarMeasureSpace

local instance : IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (IsProbabilityMeasure AddCircle.haarAddCircle)

variable (A : Field) (hA : BoundedField A) (a : ℝ) (ha : 0 < a) (hell : RealElliptic A a)

/-- Orthogonal projection onto the physical fibre eigenspace at `E`. -/
def fibreEnergyProjection (E : ℝ) (k : Phase) : CellL2 →L[ℂ] CellL2 :=
  kernelProjection (fibreEigenTest A hA a ha hell E k)

theorem fibreEnergyProjection_aestronglyMeasurable (E : ℝ) (v : CellL2) :
    AEStronglyMeasurable (fun q : Cell => fibreEnergyProjection A hA a ha hell E (blochPhaseLift q) v)
      (volume : Measure Cell) :=
  kernelProjection_aestronglyMeasurable volume _
    ((continuous_fibreEigenTest A hA a ha hell E).comp_aestronglyMeasurable
      blochPhaseLift_measurable.aestronglyMeasurable) v

/-- Full diagonal trace of the fibre eigenspace projection in the Fourier
orthonormal basis. A diagonal entry is the squared norm of the projection
of the corresponding basis vector. -/
def fibreEnergyProjectionTrace (E : ℝ) (k : Phase) : ℝ≥0∞ :=
  ∑' n : Index, ENNReal.ofReal (‖fibreEnergyProjection A hA a ha hell E k (mFourierBasis n)‖^2)

theorem fibreEnergyProjectionTrace_aemeasurable (E : ℝ) :
    AEMeasurable (fun q : Cell => fibreEnergyProjectionTrace A hA a ha hell E (blochPhaseLift q))
      (volume : Measure Cell) :=
  AEMeasurable.tsum fun n => (((fibreEnergyProjection_aestronglyMeasurable A hA a ha hell E
    (mFourierBasis n)).norm.aemeasurable.pow_const 2).ennreal_ofReal)

theorem fibreEnergyProjectionTrace_eq_zero_iff (E : ℝ) (k : Phase) :
    fibreEnergyProjectionTrace A hA a ha hell E k = 0 ↔ ¬ Present A k E := by
  let T := fibreEigenTest A hA a ha hell E k
  constructor
  · intro h hE
    obtain ⟨v,hv,hTv⟩ := (present_iff_fibreEigenTest A hA a ha hell E k).mp hE
    have hP (n : Index) : kernelProjection T (mFourierBasis n) = 0 := by
      by_contra hn
      have hp : 0 < ENNReal.ofReal (‖kernelProjection T (mFourierBasis n)‖^2) :=
        ENNReal.ofReal_pos.mpr (sq_pos_of_pos (norm_pos_iff.mpr hn))
      exact (ne_of_gt hp) (ENNReal.tsum_eq_zero.mp h n)
    have hspan : Submodule.span ℂ (range (mFourierBasis : Index → CellL2)) ≤ (kernelProjection T).ker :=
      Submodule.span_le.mpr (by rintro _ ⟨n,rfl⟩; exact hP n)
    have hclosed := (Submodule.span ℂ (range (mFourierBasis : Index → CellL2))).topologicalClosure_minimal
      hspan (kernelProjection T).isClosed_ker
    rw [mFourierBasis.dense_span] at hclosed
    exact hv ((kernelProjection_of_mem T hTv).symm.trans (hclosed Submodule.mem_top))
  · intro h
    change (∑' n : Index, ENNReal.ofReal (‖kernelProjection T (mFourierBasis n)‖^2)) = 0
    apply ENNReal.tsum_eq_zero.mpr
    intro n
    have hz : kernelProjection T (mFourierBasis n) = 0 := by
      by_contra hn
      exact h ((present_iff_fibreEigenTest A hA a ha hell E k).mpr
        ⟨kernelProjection T (mFourierBasis n),hn,kernelProjection_mem T _⟩)
    rw [hz]
    simp

/-- Per-cell Bloch weight at a singleton energy, with normalized Haar
measure on the phase torus. -/
def blochDOSAtom (E : ℝ) : ℝ≥0∞ :=
  ∫⁻ q : Cell, fibreEnergyProjectionTrace A hA a ha hell E (blochPhaseLift q)

theorem blochDOSAtom_eq_sum_basis_integrals (E : ℝ) :
    blochDOSAtom A hA a ha hell E = ∑' n : Index,
      ∫⁻ q : Cell, ENNReal.ofReal (‖fibreEnergyProjection A hA a ha hell E (blochPhaseLift q) (mFourierBasis n)‖^2) := by
  unfold blochDOSAtom fibreEnergyProjectionTrace
  exact lintegral_tsum fun n => (((fibreEnergyProjection_aestronglyMeasurable A hA a ha hell E
    (mFourierBasis n)).norm.aemeasurable.pow_const 2).ennreal_ofReal)

/-- Flat energies are exactly the positive atoms of the per-cell Bloch
projection trace. Measurable omission a.e. is sufficient for the converse. -/
theorem blochDOSAtom_pos_iff_flat (E : ℝ) : 0 < blochDOSAtom A hA a ha hell E ↔ Flat A E := by
  rw [pos_iff_ne_zero]
  have he := lintegral_eq_zero_iff' (fibreEnergyProjectionTrace_aemeasurable A hA a ha hell E)
  constructor
  · intro h
    by_contra hbad
    apply h
    exact he.mpr ((ae_blochPhaseLift_omitted A hA a ha hell E (not_forall.mp hbad)).mono fun q hq =>
      (fibreEnergyProjectionTrace_eq_zero_iff A hA a ha hell E (blochPhaseLift q)).mpr hq)
  · intro h hz
    have hb : ∀ᶠ _ : Cell in ae volume, False := (he.mp hz).mono fun q hq =>
      (fibreEnergyProjectionTrace_eq_zero_iff A hA a ha hell E (blochPhaseLift q)).mp hq (h (blochPhaseLift q))
    exact Filter.eventually_const.mp hb

private theorem hilbertBasis_ofReal_tsum_sq_inner {H ι : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (b : HilbertBasis ι ℂ H) (x : H) :
    (∑' i, ENNReal.ofReal (‖inner ℂ (b i) x‖ ^ 2)) = ENNReal.ofReal (‖x‖ ^ 2) := by
  have hsum : Summable (fun i => ‖b.repr x i‖ ^ (2 : ℝ≥0∞).toReal) :=
    (memℓp_gen_iff (by norm_num : 0 < (2 : ℝ≥0∞).toReal)).mp (b.repr x).property
  have hnorm := lp.norm_rpow_eq_tsum (p := 2) (by norm_num) (b.repr x)
  rw [b.repr.norm_map] at hnorm
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ => sq_nonneg _) (by
    simpa only [ENNReal.toReal_ofNat, Real.rpow_two, b.repr_apply_apply] using hsum)]
  congr 1
  simpa only [ENNReal.toReal_ofNat, Real.rpow_two, b.repr_apply_apply] using hnorm.symm

/-- The full basis trace of a finite-dimensional kernel projection is its dimension. -/
theorem kernelProjection_trace_eq_finrank {H J ι : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [NormedAddCommGroup J] [InnerProductSpace ℂ J] [CompleteSpace J]
    (T : H →L[ℂ] J) [FiniteDimensional ℂ T.ker] (b : HilbertBasis ι ℂ H) :
    (∑' i, ENNReal.ofReal (‖kernelProjection T (b i)‖ ^ 2)) = Module.finrank ℂ T.ker := by
  let c := stdOrthonormalBasis ℂ T.ker
  let _ : CompleteSpace T.ker := T.isClosed_ker.completeSpace_coe
  let N := Module.finrank ℂ T.ker
  have hdiag (i : ι) : ‖kernelProjection T (b i)‖ ^ 2 =
      ∑ j : Fin N, ‖inner ℂ (b i) (c j : H)‖ ^ 2 := by
    let v := T.ker.orthogonalProjectionOnto (b i)
    change ‖v‖ ^ 2 = _
    rw [← c.sum_sq_norm_inner_left]
    simp only [v, T.ker.inner_orthogonalProjectionOnto_eq_of_mem_right]
    rfl
  calc
    _ = ∑' i, ∑ j : Fin N, ENNReal.ofReal (‖inner ℂ (b i) (c j : H)‖ ^ 2) := by
      simp only [hdiag, ENNReal.ofReal_sum_of_nonneg (fun _ _ => sq_nonneg _)]
    _ = ∑ j : Fin N, ∑' i, ENNReal.ofReal (‖inner ℂ (b i) (c j : H)‖ ^ 2) := by
      simpa only [tsum_fintype] using
        (ENNReal.tsum_comm (f := fun i (j : Fin N) =>
          ENNReal.ofReal (‖inner ℂ (b i) (c j : H)‖ ^ 2)))
    _ = N := by
      simp only [hilbertBasis_ofReal_tsum_sq_inner]
      change (∑ j : Fin N, ENNReal.ofReal (‖c j‖ ^ 2)) = _
      simp [c.orthonormal.1]

theorem fibreEigenTest_ker_eq_eigenspace (E : ℝ) (k : Phase) (hE : 1 + (E : ℂ) ≠ 0) :
    (fibreEigenTest A hA a ha hell E k).ker =
      Module.End.eigenspace (fibreResolvent A hA a ha hell k).toLinearMap (1 + (E : ℂ))⁻¹ := by
  ext x
  rw [LinearMap.mem_ker, Module.End.mem_eigenspace_iff]
  change ((1 + (E : ℂ)) • fibreResolvent A hA a ha hell k x - x = 0) ↔ _
  rw [sub_eq_zero]
  change (_ = x) ↔ fibreResolvent A hA a ha hell k x = _
  constructor
  · intro hx
    calc
      _ = (1 + (E : ℂ))⁻¹ • ((1 + (E : ℂ)) • fibreResolvent A hA a ha hell k x) := by
        rw [smul_smul, inv_mul_cancel₀ hE, one_smul]
      _ = _ := congrArg ((1 + (E : ℂ))⁻¹ • ·) hx
  · intro hx
    rw [hx, smul_smul, mul_inv_cancel₀ hE, one_smul]

theorem finiteDimensional_fibreEigenTest_ker (E : ℝ) (k : Phase) :
    FiniteDimensional ℂ (fibreEigenTest A hA a ha hell E k).ker := by
  by_cases hE : 1 + (E : ℂ) = 0
  · have hk : (fibreEigenTest A hA a ha hell E k).ker = ⊥ := by
      ext x
      simp [fibreEigenTest, hE]
    rw [hk]
    infer_instance
  · rw [fibreEigenTest_ker_eq_eigenspace A hA a ha hell E k hE]
    exact ContinuousLinearMap.finite_dimensional_eigenspace
      (isCompactOperator_fibreResolvent A hA a ha hell k) _ (inv_ne_zero hE)

/-- The counted submodule consists exactly of the physical fibre graph
eigenvectors, including zero. -/
theorem fibreEigenTest_ker_eq_graphEigenvectors (E : ℝ) (k : Phase) :
    ((fibreEigenTest A hA a ha hell E k).ker : Set CellL2) =
      {x | (x, (E : ℂ) • x) ∈ (realFibreOperator A hA a ha hell k).graph} :=
  Set.ext (fibreEigenTest_eq_zero_iff_graph A hA a ha hell E k)

/-- At each phase the trace is the finite physical eigenvalue multiplicity. -/
theorem fibreEnergyProjectionTrace_eq_finrank (E : ℝ) (k : Phase) :
    fibreEnergyProjectionTrace A hA a ha hell E k =
      Module.finrank ℂ (fibreEigenTest A hA a ha hell E k).ker := by
  let _ := finiteDimensional_fibreEigenTest_ker A hA a ha hell E k
  exact kernelProjection_trace_eq_finrank _ mFourierBasis

/-- Per-cell atomic weight as the normalized phase integral of eigenvalue
multiplicity. -/
theorem blochDOSAtom_eq_lintegral_multiplicity (E : ℝ) :
    blochDOSAtom A hA a ha hell E = ∫⁻ q : Cell,
      (Module.finrank ℂ (fibreEigenTest A hA a ha hell E (blochPhaseLift q)).ker : ℝ≥0∞) := by
  simp only [blochDOSAtom, fibreEnergyProjectionTrace_eq_finrank]

/-- A flat energy has mass at least one in the normalized per-cell counting,
and every nonflat singleton has mass zero. -/
theorem one_le_blochDOSAtom_iff_flat (E : ℝ) :
    1 ≤ blochDOSAtom A hA a ha hell E ↔ Flat A E := by
  refine ⟨fun h => (blochDOSAtom_pos_iff_flat A hA a ha hell E).mp
    (zero_lt_one.trans_le h), ?_⟩
  intro h
  rw [blochDOSAtom_eq_lintegral_multiplicity A hA a ha hell E]
  calc
    1 = ∫⁻ _ : Cell, (1 : ℝ≥0∞) := by simp
    _ ≤ _ := lintegral_mono fun q => by
      change (1 : ℝ≥0∞) ≤ _
      have hn : Module.finrank ℂ (fibreEigenTest A hA a ha hell E (blochPhaseLift q)).ker ≠ 0 := by
        intro hz
        exact (fibreEnergyProjectionTrace_eq_zero_iff A hA a ha hell E (blochPhaseLift q)).mp
          (by simp only [fibreEnergyProjectionTrace_eq_finrank, hz, Nat.cast_zero])
          (h (blochPhaseLift q))
      exact_mod_cast Nat.one_le_iff_ne_zero.mpr hn

end PeriodicAcoustic
