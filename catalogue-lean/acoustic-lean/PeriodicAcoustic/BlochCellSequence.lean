import PeriodicAcoustic.BlochCellL2
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
import Mathlib.Analysis.InnerProductSpace.l2Space

/-! A lattice family of cell functions, with exact ℓ² norm and reconstruction. -/

noncomputable section

open MeasureTheory
open scoped ENNReal

namespace PeriodicAcoustic

abbrev FundamentalCellL2 := Lp ℂ 2 blochCellMeasure
abbrev CellL2Sequence := lp (fun _ : Index => FundamentalCellL2) 2

private theorem l2_sq_integral {X : Type*} [MeasurableSpace X] {μ : Measure X} (f : Lp ℂ 2 μ) :
    ∫ x, ‖f x‖ ^ 2 ∂μ = ‖f‖ ^ 2 := by
  calc
    _ = ∫ x, RCLike.re (inner ℂ (f x) (f x)) ∂μ := by
      simp [inner_self_eq_norm_sq_to_K, ← Complex.ofReal_pow]
    _ = RCLike.re (∫ x, inner ℂ (f x) (f x) ∂μ) := integral_re (L2.integrable_inner f f)
    _ = ‖f‖ ^ 2 := by rw [← L2.inner_def]; exact (norm_sq_eq_re_inner (𝕜 := ℂ) f).symm

private theorem prod_sq_integrable (g : LatticeCellL2) :
    Integrable (fun z => ‖g z‖^2) LatticeCellMeasure :=
  (memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable g)).mp (Lp.memLp g)

private theorem slice_memLp (g : LatticeCellL2) (n : Index) :
    MemLp (fun x => g (n,x)) 2 blochCellMeasure :=
  (memLp_two_iff_integrable_sq_norm
    ((Lp.stronglyMeasurable g).comp_measurable (measurable_const.prodMk measurable_id)).aestronglyMeasurable).mpr
    (Measure.ae_count_iff.mp (prod_sq_integrable g).prod_right_ae n)

/-- Extract the n-th cell from a function on the lattice-cell product. -/
def latticeCellSlice (g : LatticeCellL2) (n : Index) : FundamentalCellL2 :=
  (slice_memLp g n).toLp (fun x => g (n,x))

theorem latticeCellSlice_ae (g : LatticeCellL2) (n : Index) :
    (latticeCellSlice g n : BlochCellPoint → ℂ) =ᵐ[blochCellMeasure] fun x => g (n,x) :=
  (slice_memLp g n).coeFn_toLp

theorem latticeCellSlice_norm_sq (g : LatticeCellL2) (n : Index) :
    ‖latticeCellSlice g n‖ ^ 2 = ∫ x, ‖g (n,x)‖ ^ 2 ∂blochCellMeasure := by
  rw [← l2_sq_integral]
  exact integral_congr_ae ((latticeCellSlice_ae g n).mono fun _ hx => congrArg (fun z : ℂ => ‖z‖ ^ 2) hx)

theorem latticeCellSlice_hasSum (g : LatticeCellL2) :
    HasSum (fun n => ‖latticeCellSlice g n‖ ^ 2) (‖g‖ ^ 2) := by
  have hi := (prod_sq_integrable g).integral_prod_left
  have hs : Summable (fun n => ‖latticeCellSlice g n‖ ^ 2) := by
    have h := integrable_count_iff.mp hi
    simpa [← latticeCellSlice_norm_sq, Real.norm_eq_abs, abs_sq] using h
  rw [← l2_sq_integral, integral_prod _ (prod_sq_integrable g), integral_countable hi]
  simpa [measureReal_def, ← latticeCellSlice_norm_sq] using hs.hasSum

private def sliced (g : LatticeCellL2) : CellL2Sequence :=
  ⟨latticeCellSlice g, memℓp_gen (by simpa using (latticeCellSlice_hasSum g).summable)⟩

private def sliceIsometry : LatticeCellL2 →ₗᵢ[ℂ] CellL2Sequence where
  toFun := sliced
  map_add' g h := by
    apply lp.ext
    funext n
    change latticeCellSlice (g+h) n = latticeCellSlice g n + latticeCellSlice h n
    apply Lp.ext
    have hr := Measure.ae_count_iff.mp (Measure.ae_ae_of_ae_prod (Lp.coeFn_add g h)) n
    filter_upwards [latticeCellSlice_ae (g+h) n, latticeCellSlice_ae g n, latticeCellSlice_ae h n,
      Lp.coeFn_add (latticeCellSlice g n) (latticeCellSlice h n), hr] with x h0 h1 h2 h3 h4
    rw [h0, h3, h4]
    simp only [Pi.add_apply, h1, h2]
  map_smul' c g := by
    apply lp.ext
    funext n
    change latticeCellSlice (c • g) n = c • latticeCellSlice g n
    apply Lp.ext
    have hr := Measure.ae_count_iff.mp (Measure.ae_ae_of_ae_prod (Lp.coeFn_smul c g)) n
    filter_upwards [latticeCellSlice_ae (c • g) n, latticeCellSlice_ae g n,
      Lp.coeFn_smul c (latticeCellSlice g n), hr] with x h0 h1 h2 h3
    rw [h0, h2, h3]
    simp only [Pi.smul_apply, h1]
  norm_map' g := by
    have hs : ‖sliced g‖^2 = ∑' n, ‖latticeCellSlice g n‖^2 := by
      simpa [sliced] using (lp.norm_rpow_eq_tsum (by norm_num : 0 < (2:ℝ≥0∞).toReal) (sliced g))
    rw [(latticeCellSlice_hasSum g).tsum_eq] at hs
    change ‖sliced g‖ = ‖g‖
    nlinarith [norm_nonneg (sliced g), norm_nonneg g]

private theorem assembled_memLp (u : CellL2Sequence) :
    MemLp (fun z : Index × BlochCellPoint => u z.1 z.2) 2 LatticeCellMeasure := by
  have hm : Measurable (fun z : Index × BlochCellPoint => u z.1 z.2) :=
    measurable_from_prod_countable_right fun n => (Lp.stronglyMeasurable (u n)).measurable
  apply (memLp_two_iff_integrable_sq_norm hm.aestronglyMeasurable).mpr
  apply (integrable_prod_iff (hm.norm.pow_const 2).aestronglyMeasurable).mpr
  refine ⟨Filter.Eventually.of_forall fun n => ?_,?_⟩
  · exact (memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable (u n))).mp (Lp.memLp _)
  · apply integrable_count_iff.mpr
    simpa [Real.norm_eq_abs, abs_sq, l2_sq_integral] using
      (lp.memℓp u).summable (by norm_num : 0 < (2:ℝ≥0∞).toReal)

/-- Hilbert-space Fubini for the counting lattice and the physical half-open cell. -/
def latticeCellSequenceEquiv : LatticeCellL2 ≃ₗᵢ[ℂ] CellL2Sequence :=
  LinearIsometryEquiv.ofSurjective sliceIsometry fun u => by
    let g : LatticeCellL2 := (assembled_memLp u).toLp (fun z => u z.1 z.2)
    refine ⟨g,lp.ext (funext fun n => ?_)⟩
    change latticeCellSlice g n = u n
    apply Lp.ext
    exact (latticeCellSlice_ae g n).trans
      (Measure.ae_count_iff.mp (Measure.ae_ae_of_ae_prod (assembled_memLp u).coeFn_toLp) n)

/-- The genuine translated cell sequence of a whole-space function. -/
def wholeSpaceCellSequenceEquiv : WholeSpaceL2 ≃ₗᵢ[ℂ] CellL2Sequence :=
  wholeSpaceCellL2Equiv.trans latticeCellSequenceEquiv

theorem wholeSpaceCellSequenceEquiv_ae (f : WholeSpaceL2) (n : Index) :
    (wholeSpaceCellSequenceEquiv f n : BlochCellPoint → ℂ) =ᵐ[blochCellMeasure]
      fun x => f (latticeEmbedding n + x.1) :=
  (latticeCellSlice_ae (wholeSpaceCellL2Equiv f) n).trans (wholeSpaceCellL2Equiv_ae_translate f n)

theorem wholeSpaceCellSequenceEquiv_symm_ae (u : CellL2Sequence) (n : Index) :
    (fun x : BlochCellPoint => wholeSpaceCellSequenceEquiv.symm u (latticeEmbedding n + x.1))
      =ᵐ[blochCellMeasure] (u n : BlochCellPoint → ℂ) := by
  simpa only [LinearIsometryEquiv.apply_symm_apply] using
    (wholeSpaceCellSequenceEquiv_ae (wholeSpaceCellSequenceEquiv.symm u) n).symm

theorem ae_translate_cell_of_ae {X : Type*} {g h : Phase → X} (he : g =ᵐ[volume] h) (n : Index) :
    (fun x : BlochCellPoint => g (latticeEmbedding n + x.1)) =ᵐ[blochCellMeasure]
      fun x => h (latticeEmbedding n + x.1) :=
  Measure.ae_count_iff.mp (Measure.ae_ae_of_ae_prod
    (blochCellEquiv_measurePreserving.quasiMeasurePreserving.ae_eq_comp he)) n

/-- T_m f(y) = f(m + y), as a linear isometry on physical L². -/
def wholeSpaceTranslate (m : Index) : WholeSpaceL2 →ₗᵢ[ℂ] WholeSpaceL2 :=
  Lp.compMeasurePreservingₗᵢ ℂ (fun y => latticeEmbedding m + y)
    (measurePreserving_add_left volume (latticeEmbedding m))

/-- In spatial cell coordinates T_m reads cell n+m at index n. -/
theorem wholeSpaceCellSequenceEquiv_translate (f : WholeSpaceL2) (m n : Index) :
    wholeSpaceCellSequenceEquiv (wholeSpaceTranslate m f) n = wholeSpaceCellSequenceEquiv f (m+n) := by
  have he : (wholeSpaceTranslate m f : Phase → ℂ) =ᵐ[volume] fun y => f (latticeEmbedding m + y) :=
    Lp.coeFn_compMeasurePreserving f (measurePreserving_add_left volume (latticeEmbedding m))
  apply Lp.ext
  refine (wholeSpaceCellSequenceEquiv_ae _ _).trans ((ae_translate_cell_of_ae he n).trans ?_)
  simpa only [map_add, add_assoc] using (wholeSpaceCellSequenceEquiv_ae f (m+n)).symm

end PeriodicAcoustic
