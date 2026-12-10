import PeriodicAcoustic.BlochCellSequence
import PeriodicAcoustic.ScaledEntries

/-! Unitary removal of the Bloch boundary phase. -/

noncomputable section
open MeasureTheory UnitAddTorus Filter Set
open scoped Topology
namespace PeriodicAcoustic

attribute [local instance] circleHaarMeasureSpace

/-- Physical angular phase corresponding to the half-open representative
of a dimensionless torus point in (−1/2,1/2]³. -/
def blochPhaseLift (q : Cell) : Phase :=
  physicalPhase ((measurableEquivPiIoc (fun _ : Fin 3 => -(1/2 : ℝ)) q).1)

theorem blochPhaseLift_measurable : Measurable blochPhaseLift := by
  have h := measurable_subtype_coe.comp (measurableEquivPiIoc (fun _ : Fin 3 => -(1/2 : ℝ))).measurable
  exact measurable_pi_lambda _ fun j => measurable_const.mul ((measurable_pi_apply j).comp h)

def blochGaugeValue (k y : Phase) : ℂ :=
  Complex.exp (Complex.I * ((-(∑ j, k j * y j) : ℝ) : ℂ))

theorem blochGaugeValue_continuous : Continuous (fun z : Phase × Phase => blochGaugeValue z.1 z.2) := by
  unfold blochGaugeValue
  fun_prop

@[simp] theorem blochGaugeValue_norm (k y : Phase) : ‖blochGaugeValue k y‖ = 1 := by
  simp [blochGaugeValue, Complex.norm_exp]

@[simp] theorem blochGaugeValue_neg_mul (k y : Phase) :
    blochGaugeValue (-k) y * blochGaugeValue k y = 1 := by
  simp only [blochGaugeValue, Pi.neg_apply, neg_mul, Finset.sum_neg_distrib, neg_neg,
    Complex.ofReal_neg, mul_neg, ← Complex.exp_add, add_neg_cancel, Complex.exp_zero]

private def unitMul (z : ℂ) (hz : ‖z‖ = 1) : ℂ →ₗᵢ[ℂ] ℂ where
  toFun x := z*x
  map_add' _ _ := mul_add _ _ _
  map_smul' _ _ := by simp [smul_eq_mul, mul_left_comm]
  norm_map' t := by change ‖z*t‖ = ‖t‖; rw [norm_mul, hz, one_mul]

section Multiplication
variable {X H : Type*} [MeasurableSpace X] {μ : Measure X}
  [NormedAddCommGroup H] [NormedSpace ℂ H]

private theorem field_memLp (U : X → H →ₗᵢ[ℂ] H) (f : Lp H 2 μ)
    (hm : AEStronglyMeasurable (fun x => U x (f x)) μ) :
    MemLp (fun x => U x (f x)) 2 μ :=
  (Lp.memLp f).congr_norm hm (Eventually.of_forall fun x => (U x).norm_map _ |>.symm)

private def applyField (U : X → H →ₗᵢ[ℂ] H)
    (hm : ∀ f : Lp H 2 μ, AEStronglyMeasurable (fun x => U x (f x)) μ)
    (f : Lp H 2 μ) : Lp H 2 μ := (field_memLp U f (hm f)).toLp _

private theorem applyField_ae (U : X → H →ₗᵢ[ℂ] H)
    (hm : ∀ f : Lp H 2 μ, AEStronglyMeasurable (fun x => U x (f x)) μ)
    (f : Lp H 2 μ) : (applyField U hm f : X → H) =ᵐ[μ] fun x => U x (f x) :=
  (field_memLp U f (hm f)).coeFn_toLp

private def unitaryField (U V : X → H →ₗᵢ[ℂ] H)
    (hU : ∀ f : Lp H 2 μ, AEStronglyMeasurable (fun x => U x (f x)) μ)
    (hV : ∀ f : Lp H 2 μ, AEStronglyMeasurable (fun x => V x (f x)) μ)
    (hl : ∀ x t, V x (U x t) = t) (hr : ∀ x t, U x (V x t) = t) : Lp H 2 μ ≃ₗᵢ[ℂ] Lp H 2 μ where
  toFun := applyField U hU
  invFun := applyField V hV
  left_inv f := by
    apply Lp.ext
    filter_upwards [applyField_ae V hV (applyField U hU f), applyField_ae U hU f] with x hx hy
    exact hx.trans ((congrArg (V x) hy).trans (hl x _))
  right_inv f := by
    apply Lp.ext
    filter_upwards [applyField_ae U hU (applyField V hV f), applyField_ae V hV f] with x hx hy
    exact hx.trans ((congrArg (U x) hy).trans (hr x _))
  map_add' f g := by
    apply Lp.ext
    filter_upwards [applyField_ae U hU (f+g), applyField_ae U hU f, applyField_ae U hU g,
      Lp.coeFn_add f g,Lp.coeFn_add (applyField U hU f) (applyField U hU g)] with x h0 h1 h2 h3 h4
    change applyField U hU (f+g) x = _
    rw [h0, h4]
    change U x ((f+g) x) = applyField U hU f x + applyField U hU g x
    rw [h3,h1,h2]
    exact (U x).map_add _ _
  map_smul' c f := by
    apply Lp.ext
    filter_upwards [applyField_ae U hU (c • f), applyField_ae U hU f, Lp.coeFn_smul c f,
      Lp.coeFn_smul c (applyField U hU f)] with x h0 h1 h2 h3
    change applyField U hU (c • f) x = (c • applyField U hU f) x
    rw [h0,h3]
    change U x ((c • f) x) = c • applyField U hU f x
    rw [h2,h1]
    exact (U x).map_smul _ _
  norm_map' f := by
    change ‖applyField U hU f‖ = ‖f‖
    have h : ∀ᵐ x ∂μ, ‖applyField U hU f x‖ = ‖f x‖ := (applyField_ae U hU f).mono
      fun x hx => (congrArg norm hx).trans ((U x).norm_map _)
    exact le_antisymm (Lp.norm_le_norm_of_ae_le (h.mono fun _ hx => hx.le))
      (Lp.norm_le_norm_of_ae_le (h.mono fun _ hx => hx.ge))

/-- Multiplication by a measurable phase profile of unit modulus on any L² space. -/
def unitModulusL2Equiv (g : X → ℂ) (hg : Measurable g) (hu : ∀ x, ‖g x‖ = 1) :
    Lp ℂ 2 μ ≃ₗᵢ[ℂ] Lp ℂ 2 μ :=
  unitaryField (fun x => unitMul (g x) (hu x)) (fun x => unitMul (g x)⁻¹ (by simp [hu])) 
    (fun f => hg.aestronglyMeasurable.mul (Lp.aestronglyMeasurable f))
    (fun f => hg.inv.aestronglyMeasurable.mul (Lp.aestronglyMeasurable f))
    (fun x t => by change (g x)⁻¹ * (g x * t) = t; rw [inv_mul_cancel_left₀ (norm_ne_zero_iff.mp (by rw [hu]; norm_num))])
    (fun x t => by change g x * ((g x)⁻¹ * t) = t; rw [mul_inv_cancel_left₀ (norm_ne_zero_iff.mp (by rw [hu]; norm_num))])

theorem unitModulusL2Equiv_ae (g : X → ℂ) (hg : Measurable g) (hu : ∀ x, ‖g x‖ = 1) (f : Lp ℂ 2 μ) :
    (unitModulusL2Equiv g hg hu f : X → ℂ) =ᵐ[μ] fun x => g x * f x :=
  applyField_ae (fun x => unitMul (g x) (hu x))
    (fun v => hg.aestronglyMeasurable.mul (Lp.aestronglyMeasurable v)) f

end Multiplication

def blochProductGaugeSymbol (z : Cell × BlochCellPoint) : ℂ :=
  blochGaugeValue (blochPhaseLift z.1) z.2.1

private theorem gauge_comp_measurable {X : Type*} [MeasurableSpace X] (f g : X → Phase)
    (hf : Measurable f) (hg : Measurable g) : Measurable (fun x => blochGaugeValue (f x) (g x)) :=
  blochGaugeValue_continuous.measurable.comp (hf.prodMk hg)

theorem blochProductGaugeSymbol_measurable : Measurable blochProductGaugeSymbol := by
  have h1 : Measurable (fun z : Cell × BlochCellPoint => blochPhaseLift z.1) :=
    blochPhaseLift_measurable.comp measurable_fst
  have h2 : Measurable (fun z : Cell × BlochCellPoint => (z.2.1 : Phase)) :=
    measurable_subtype_coe.comp measurable_snd
  exact gauge_comp_measurable _ _ h1 h2

abbrev BlochPhaseCellL2 := Lp ℂ 2 ((volume : Measure Cell).prod blochCellMeasure)

/-- Multiplication by exp(−ik(q)·y), on the product of the Brillouin torus
with the spatial half-open cell. -/
def blochProductGaugeEquiv : BlochPhaseCellL2 ≃ₗᵢ[ℂ] BlochPhaseCellL2 :=
  unitModulusL2Equiv blochProductGaugeSymbol blochProductGaugeSymbol_measurable
    (fun z => blochGaugeValue_norm (blochPhaseLift z.1) z.2.1)

theorem blochProductGaugeEquiv_ae (f : BlochPhaseCellL2) :
    (blochProductGaugeEquiv f : Cell × BlochCellPoint → ℂ) =ᵐ[(volume : Measure Cell).prod blochCellMeasure]
      fun z => blochGaugeValue (blochPhaseLift z.1) z.2.1 * f z :=
  unitModulusL2Equiv_ae _ _ _ _

/-- At fixed angular phase this is multiplication on the spatial cell alone. -/
def blochFibreGauge (k : Phase) : FundamentalCellL2 ≃ₗᵢ[ℂ] FundamentalCellL2 :=
  unitModulusL2Equiv (fun x : BlochCellPoint => blochGaugeValue k x.1)
    (gauge_comp_measurable (fun _ => k) Subtype.val measurable_const measurable_subtype_coe)
    (fun x => blochGaugeValue_norm k x.1)

theorem blochFibreGauge_ae (k : Phase) (u : FundamentalCellL2) :
    (blochFibreGauge k u : BlochCellPoint → ℂ) =ᵐ[blochCellMeasure] fun x => blochGaugeValue k x.1 * u x :=
  unitModulusL2Equiv_ae _ _ _ _

private abbrev GaugeBox := Fin 3 → Icc (0 : ℝ) 1

private def gaugeOnBox : C(Phase, C(GaugeBox, ℂ)) :=
  ContinuousMap.curry (⟨fun z => blochGaugeValue z.1 (fun i => (z.2 i).1),
    blochGaugeValue_continuous.comp (continuous_fst.prodMk
      (continuous_pi fun i => continuous_subtype_val.comp ((continuous_apply i).comp continuous_snd)))⟩ :
    C(Phase × GaugeBox, ℂ))

private def cellInGaugeBox (y : BlochCellPoint) : GaugeBox :=
  fun i => ⟨y.1 i, (y.2 i).1.le, (y.2 i).2⟩

private theorem gauge_difference_bound (k l : Phase) (u : FundamentalCellL2) :
    dist (blochFibreGauge k u) (blochFibreGauge l u) ≤ ‖gaugeOnBox k - gaugeOnBox l‖ * ‖u‖ := by
  rw [dist_eq_norm]
  apply Lp.norm_le_mul_norm_of_ae_le_mul
  filter_upwards [Lp.coeFn_sub (blochFibreGauge k u) (blochFibreGauge l u),
    blochFibreGauge_ae k u, blochFibreGauge_ae l u] with x hx hk hl
  rw [hx]
  change ‖blochFibreGauge k u x - blochFibreGauge l u x‖ ≤ _
  rw [hk, hl, ← sub_mul, norm_mul]
  exact mul_le_mul_of_nonneg_right ((gaugeOnBox k - gaugeOnBox l).norm_coe_le_norm (cellInGaugeBox x))
    (norm_nonneg _)

/-- The spatial gauge acts jointly continuously in a real lift of the phase
and in the cell function. The compact closed cube gives the uniform symbol bound. -/
theorem blochFibreGauge_continuous :
    Continuous (fun z : Phase × FundamentalCellL2 => blochFibreGauge z.1 z.2) := by
  apply continuous_iff_continuousAt.mpr
  intro z
  apply tendsto_iff_dist_tendsto_zero.mpr
  refine squeeze_zero (g := fun w : Phase × FundamentalCellL2 =>
    dist w.2 z.2 + ‖gaugeOnBox w.1 - gaugeOnBox z.1‖ * ‖z.2‖) (fun _ => dist_nonneg) ?_ ?_
  · intro w
    calc
      _ ≤ dist (blochFibreGauge w.1 w.2) (blochFibreGauge w.1 z.2) +
          dist (blochFibreGauge w.1 z.2) (blochFibreGauge z.1 z.2) := dist_triangle _ _ _
      _ ≤ dist w.2 z.2 + ‖gaugeOnBox w.1 - gaugeOnBox z.1‖ * ‖z.2‖ := by
        exact add_le_add ((blochFibreGauge w.1).dist_map w.2 z.2).le
          (gauge_difference_bound w.1 z.1 z.2)
  · have hc : Continuous (fun w : Phase × FundamentalCellL2 =>
        dist w.2 z.2 + ‖gaugeOnBox w.1 - gaugeOnBox z.1‖ * ‖z.2‖) := by fun_prop
    simpa [ContinuousAt] using hc.continuousAt (x := z)

private theorem fibreGauge_cancel (k : Phase) (u : FundamentalCellL2) :
    blochFibreGauge (-k) (blochFibreGauge k u) = u := by
  apply Lp.ext
  filter_upwards [blochFibreGauge_ae (-k) (blochFibreGauge k u),blochFibreGauge_ae k u] with x h h'
  simp only [h, h', ← mul_assoc, blochGaugeValue_neg_mul, one_mul]

abbrev BlochFieldL2 := Lp FundamentalCellL2 2 (volume : Measure Cell)

private theorem fibreGauge_measurable (k : Cell → Phase) (hk : Measurable k) (f : BlochFieldL2) :
    AEStronglyMeasurable (fun q => blochFibreGauge (k q) (f q)) volume := by
  have hm : AEStronglyMeasurable (fun q => (k q,f q)) volume :=
    hk.aestronglyMeasurable.prodMk (Lp.aestronglyMeasurable f)
  exact blochFibreGauge_continuous.comp_aestronglyMeasurable (f := fun q => (k q,f q)) hm

/-- The same gauge on the Hilbert-valued phase L² space, which composes
directly with vector-valued discrete Fourier transformation. -/
def blochFieldGaugeEquiv : BlochFieldL2 ≃ₗᵢ[ℂ] BlochFieldL2 :=
  unitaryField (fun q => (blochFibreGauge (blochPhaseLift q)).toLinearIsometry)
    (fun q => (blochFibreGauge (-blochPhaseLift q)).toLinearIsometry)
    (fibreGauge_measurable _ blochPhaseLift_measurable)
    (fibreGauge_measurable _ blochPhaseLift_measurable.neg)
    (fun q u => fibreGauge_cancel (blochPhaseLift q) u)
    (fun q u => by
      change blochFibreGauge (blochPhaseLift q) (blochFibreGauge (-blochPhaseLift q) u) = u
      simpa only [neg_neg] using fibreGauge_cancel (-blochPhaseLift q) u)

theorem blochFieldGaugeEquiv_ae (f : BlochFieldL2) :
    (blochFieldGaugeEquiv f : Cell → FundamentalCellL2) =ᵐ[volume]
      fun q => blochFibreGauge (blochPhaseLift q) (f q) :=
  applyField_ae (fun q => (blochFibreGauge (blochPhaseLift q)).toLinearIsometry)
    (fibreGauge_measurable _ blochPhaseLift_measurable) f

end PeriodicAcoustic
