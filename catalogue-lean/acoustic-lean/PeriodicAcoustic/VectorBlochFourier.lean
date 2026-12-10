import PeriodicAcoustic.FourierDomain
import Mathlib.MeasureTheory.Function.SimpleFuncDenseLp

/-! The discrete Fourier unitary with arbitrary complex Hilbert space of
coefficients, including the Hilbert space of cell functions. -/

noncomputable section
open MeasureTheory UnitAddTorus Filter Set
open scoped ENNReal BigOperators ComplexConjugate Topology
namespace PeriodicAcoustic

attribute [local instance] circleHaarMeasureSpace
local instance : IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (IsProbabilityMeasure AddCircle.haarAddCircle)

variable (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℂ H]

abbrev BlochPhaseL2 := Lp H 2 (volume : Measure Cell)
abbrev BlochSequence := lp (fun _ : Index => H) 2

/-- A scalar L² profile taking values along a fixed vector. -/
def blochScalarLift (v : H) : CellL2 →L[ℂ] BlochPhaseL2 H :=
  (ContinuousLinearMap.toSpanSingleton ℂ v).compLpL 2 volume

theorem blochScalarLift_ae (v : H) (f : CellL2) :
    (blochScalarLift H v f : Cell → H) =ᵐ[volume] fun q => f q • v :=
  (ContinuousLinearMap.toSpanSingleton ℂ v).coeFn_compLp f

private theorem blochScalarLift_inner (v w : H) (f g : CellL2) :
    inner ℂ (blochScalarLift H v f) (blochScalarLift H w g) = inner ℂ f g * inner ℂ v w := by
  simp only [L2.inner_def]
  rw [← integral_mul_const]
  apply integral_congr_ae
  filter_upwards [blochScalarLift_ae H v f,blochScalarLift_ae H w g] with q hf hg
  rw [hf,hg,inner_smul_left,inner_smul_right,RCLike.inner_apply]
  ring

/-- The negative character associated to lattice translate n, multiplied
by a cell vector. -/
def blochWave (n : Index) : H →ₗᵢ[ℂ] BlochPhaseL2 H where
  toFun v := blochScalarLift H v (mFourierBasis (-n))
  map_add' v w := by
    apply Lp.ext
    filter_upwards [blochScalarLift_ae H (v+w) (mFourierBasis (-n)),blochScalarLift_ae H v (mFourierBasis (-n)),
      blochScalarLift_ae H w (mFourierBasis (-n)),Lp.coeFn_add (blochScalarLift H v (mFourierBasis (-n))) (blochScalarLift H w (mFourierBasis (-n)))]
      with q ha hb hc hd
    change _ = (blochScalarLift H v (mFourierBasis (-n)) + blochScalarLift H w (mFourierBasis (-n))) q
    rw [hd]
    simp only [Pi.add_apply,ha,hb,hc,smul_add]
  map_smul' z v := by
    apply Lp.ext
    filter_upwards [blochScalarLift_ae H (z • v) (mFourierBasis (-n)),blochScalarLift_ae H v (mFourierBasis (-n)),
      Lp.coeFn_smul z (blochScalarLift H v (mFourierBasis (-n)))] with q h1 h2 h3
    change _ = (z • blochScalarLift H v (mFourierBasis (-n))) q
    rw [h3]
    simp only [Pi.smul_apply,h1,h2,smul_comm (M := ℂ) (N := ℂ) z]
  norm_map' v := by
    have h := congrArg Complex.re (blochScalarLift_inner H v v (mFourierBasis (-n)) (mFourierBasis (-n)))
    simp only [orthonormal_iff_ite.mp mFourierBasis.orthonormal,ite_true,one_mul] at h
    change ‖blochScalarLift H v (mFourierBasis (-n))‖ = ‖v‖
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    rw [norm_sq_eq_re_inner (𝕜 := ℂ), norm_sq_eq_re_inner (𝕜 := ℂ)]
    exact h

theorem blochWave_ae (n : Index) (v : H) :
    (blochWave H n v : Cell → H) =ᵐ[volume] fun q => mFourier (-n) q • v := by
  filter_upwards [blochScalarLift_ae H v (mFourierBasis (-n)),coeFn_mFourierLp (d := Fin 3) 2 (-n)] with q h1 h2
  change blochScalarLift H v (mFourierBasis (-n)) q = _
  rw [h1,coe_mFourierBasis,h2]

theorem blochWave_orthogonal : OrthogonalFamily ℂ (fun _ : Index => H) (blochWave H) := by
  intro n m hnm v w
  change inner ℂ (blochScalarLift H v (mFourierBasis (-n))) (blochScalarLift H w (mFourierBasis (-m))) = _
  simp only [blochScalarLift_inner,orthonormal_iff_ite.mp mFourierBasis.orthonormal,
    neg_inj,hnm,ite_false,zero_mul]

private theorem vec_indicator (v : H) {s : Set Cell} (hs : MeasurableSet s) (hμ : volume s ≠ ∞) :
    indicatorConstLp 2 hs hμ v = blochScalarLift H v (indicatorConstLp 2 hs hμ (1 : ℂ)) := by
  apply Lp.ext
  filter_upwards [@indicatorConstLp_coeFn _ _ _ 2 volume _ s hs hμ v,
    @indicatorConstLp_coeFn _ _ _ 2 volume _ s hs hμ (1:ℂ),blochScalarLift_ae H v (indicatorConstLp 2 hs hμ (1:ℂ))]
    with q hv h1 h
  rw [hv,h,h1]
  by_cases hq : q ∈ s <;> simp [hq]

/-- Fourier waves with vector coefficients span a dense subspace. Scalar
Fourier approximation gives vector-valued indicators, and simple functions
are dense in Bochner L². -/
theorem blochWave_isHilbertSum [CompleteSpace H] : IsHilbertSum ℂ (fun _ : Index => H) (blochWave H) := by
  apply IsHilbertSum.mk (blochWave_orthogonal H)
  let K := (⨆ n : Index, LinearMap.range (blochWave H n).toLinearMap).topologicalClosure
  intro z _
  change z ∈ K
  have hK : IsClosed (K : Set (BlochPhaseL2 H)) := Submodule.isClosed_topologicalClosure _
  apply Lp.induction (by norm_num : (2:ℝ≥0∞) ≠ ∞) (fun f => f ∈ K) _ _ hK z
  · intro v s hs hμ
    rw [Lp.simpleFunc.coe_indicatorConst,vec_indicator H v hs hμ.ne]
    let g : CellL2 := indicatorConstLp 2 hs hμ.ne (1 : ℂ)
    have hsum := (blochScalarLift H v).hasSum (mFourierBasis.hasSum_repr g)
    apply hK.mem_of_tendsto hsum
    apply Eventually.of_forall
    intro S
    apply K.sum_mem
    intro n _
    rw [map_smul]
    have hb : blochWave H (-n) v ∈ K :=
      Submodule.le_topologicalClosure _ (Submodule.mem_iSup_of_mem (-n) (LinearMap.mem_range_self (blochWave H (-n)).toLinearMap v))
    apply K.smul_mem
    change blochScalarLift H v (mFourierBasis (- -n)) ∈ K at hb
    simpa only [neg_neg] using hb
  · intro _ _ _ _ _ hf hg
    exact K.add_mem hf hg

variable [CompleteSpace H]

/-- The vector-valued Bloch sum uses the negative Fourier character on
each lattice translate. Its inverse returns the cell-valued coefficients. -/
def vectorFourierEquiv : BlochSequence H ≃ₗᵢ[ℂ] BlochPhaseL2 H :=
  (blochWave_isHilbertSum H).linearIsometryEquiv.symm

theorem hasSum_vectorFourierEquiv (f : BlochSequence H) :
    HasSum (fun n => blochWave H n (f n)) (vectorFourierEquiv H f) :=
  (blochWave_isHilbertSum H).hasSum_linearIsometryEquiv_symm f

@[simp] theorem vectorFourierEquiv_single (n : Index) (v : H) :
    vectorFourierEquiv H (lp.single 2 n v) = blochWave H n v :=
  (blochWave_isHilbertSum H).linearIsometryEquiv_symm_apply_single v

/-- The inverse at n is the Bochner integral against the positive character
χₙ, i.e. the Fourier coefficient with ordinary scalar label −n. -/
theorem vectorFourierEquiv_inverse (F : BlochPhaseL2 H) (n : Index) :
    (vectorFourierEquiv H).symm F n = mFourierCoeff F (-n) := by
  have hi : Integrable (fun q : Cell => mFourier n q • F q) volume := by
    apply ((Lp.memLp F).integrable (by norm_num)).norm.mono'
      ((mFourier n).continuous.aestronglyMeasurable.smul (Lp.aestronglyMeasurable F))
    exact Eventually.of_forall fun q => by
      change ‖mFourier n q • F q‖ ≤ ‖F q‖
      rw [norm_smul]
      exact (mul_le_mul_of_nonneg_right (((mFourier n).norm_coe_le_norm q).trans_eq mFourier_norm) (norm_nonneg _)).trans_eq (one_mul _)
  apply ext_inner_left ℂ
  intro v
  rw [← lp.inner_single_left n v ((vectorFourierEquiv H).symm F),
    ← (vectorFourierEquiv H).inner_map_map, vectorFourierEquiv_single, LinearIsometryEquiv.apply_symm_apply,
    mFourierCoeff, neg_neg, ← integral_inner hi, L2.inner_def]
  apply integral_congr_ae
  filter_upwards [blochWave_ae H n v] with q hq
  rw [hq,inner_smul_left,inner_smul_right,mFourier_neg,starRingEnd_self_apply]

/-- A finite lattice support gives the literal finite character sum for
almost every phase. The equality holds in the Hilbert space of cell values. -/
theorem vectorFourierEquiv_finite_ae (f : BlochSequence H) (S : Finset Index)
    (hf : ∀ n ∉ S, f n = 0) :
    (vectorFourierEquiv H f : Cell → H) =ᵐ[volume]
      fun q => ∑ n ∈ S, mFourier (-n) q • f n := by
  have h : vectorFourierEquiv H f = ∑ n ∈ S, blochWave H n (f n) :=
    (hasSum_vectorFourierEquiv H f).unique (hasSum_sum_of_ne_finset_zero
      (fun n hn => by rw [hf n hn,map_zero]))
  rw [h]
  filter_upwards [Lp.coeFn_finsetSum S (fun n => blochWave H n (f n)), ae_all_iff.mpr (fun n => blochWave_ae H n (f n))]
    with q hq hn
  rw [hq]
  simp only [Finset.sum_apply,hn]

omit [CompleteSpace H] in
private theorem blochCharacter_memLp (m : Index) (F : BlochPhaseL2 H) :
    MemLp (fun q : Cell => mFourier m q • F q) 2 volume :=
  (Lp.memLp F).smul ((mFourier m).continuous.memLp_top_of_hasCompactSupport (HasCompactSupport.of_compactSpace _) volume)

/-- Phase multiplication by χₘ, corresponding to translation by m in the
lattice index. -/
def blochPhaseModulate (m : Index) (F : BlochPhaseL2 H) : BlochPhaseL2 H :=
  (blochCharacter_memLp H m F).toLp _

omit [CompleteSpace H] in
theorem blochPhaseModulate_ae (m : Index) (F : BlochPhaseL2 H) :
    (blochPhaseModulate H m F : Cell → H) =ᵐ[volume] fun q => mFourier m q • F q :=
  (blochCharacter_memLp H m F).coeFn_toLp

/-- The plus translation of the lattice sequence becomes multiplication
by the positive character in the phase variable. -/
theorem vectorFourierEquiv_translate (f g : BlochSequence H) (m : Index)
    (h : ∀ n, g n = f (m+n)) :
    vectorFourierEquiv H g = blochPhaseModulate H m (vectorFourierEquiv H f) := by
  apply (vectorFourierEquiv H).symm.injective
  rw [LinearIsometryEquiv.symm_apply_apply]
  ext n
  rw [h,vectorFourierEquiv_inverse,← (vectorFourierEquiv H).symm_apply_apply f]
  rw [vectorFourierEquiv_inverse]
  simp only [LinearIsometryEquiv.apply_symm_apply, mFourierCoeff,neg_neg]
  apply integral_congr_ae
  filter_upwards [blochPhaseModulate_ae H m (vectorFourierEquiv H f)] with q hq
  rw [hq,mFourier_add,smul_smul,mul_comm]

/-- Bounded cell operators act independently at every phase. In particular,
this transports bounded multipliers that agree on all lattice translates. -/
theorem vectorFourierEquiv_cellOperator {J : Type*} [NormedAddCommGroup J]
    [InnerProductSpace ℂ J] [CompleteSpace J] (B : H →L[ℂ] J)
    (f : BlochSequence H) (g : BlochSequence J) (h : ∀ n, g n = B (f n)) :
    vectorFourierEquiv J g = B.compLpL 2 volume (vectorFourierEquiv H f) := by
  have hn (n : Index) : B.compLpL 2 volume (blochWave H n (f n)) = blochWave J n (g n) := by
    apply Lp.ext
    filter_upwards [B.coeFn_compLpL (blochWave H n (f n)),blochWave_ae H n (f n),blochWave_ae J n (g n)]
      with q hb hf hg
    rw [hb,hf,hg,h,map_smul]
  have hs := (B.compLpL 2 volume).hasSum (hasSum_vectorFourierEquiv H f)
  exact (hasSum_vectorFourierEquiv J g).unique (hs.congr_fun (fun n => (hn n).symm))

/-- For L²-valued coefficients, the finite sum also has a scalar formula
on almost every spatial slice for almost every phase. -/
theorem vectorFourierEquiv_finite_slice {Y : Type*} [MeasurableSpace Y] (μ : Measure Y)
    (f : BlochSequence (Lp ℂ 2 μ)) (S : Finset Index) (hf : ∀ n ∉ S, f n = 0) :
    ∀ᵐ q : Cell ∂volume, ∀ᵐ y ∂μ,
      vectorFourierEquiv (Lp ℂ 2 μ) f q y = ∑ n ∈ S, mFourier (-n) q * f n y := by
  filter_upwards [vectorFourierEquiv_finite_ae _ f S hf] with q hq
  rw [hq]
  filter_upwards [Lp.coeFn_finsetSum S (fun n => mFourier (-n) q • f n),
    ae_all_iff.mpr (fun n => Lp.coeFn_smul (mFourier (-n) q) (f n))]
    with y hy ht
  simp only [hy, Finset.sum_apply,ht,Pi.smul_apply,smul_eq_mul]

end PeriodicAcoustic
