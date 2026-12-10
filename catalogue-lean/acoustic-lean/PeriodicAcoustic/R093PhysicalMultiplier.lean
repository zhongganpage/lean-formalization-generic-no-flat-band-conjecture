import PeriodicAcoustic.R093ChirpedContour
import PeriodicAcoustic.R093FourierMultiplier
import Mathlib.MeasureTheory.Function.LpSpace.Basic

/-! Fourier matrix identification of the four-block bound on the
period-one physical longitude cell. -/

noncomputable section

open MeasureTheory Set Filter
open scoped Interval ENNReal

namespace PeriodicAcoustic.R093

variable {H : Type*} [NormedAddCommGroup H] [NormedSpace ℂ H] [CompleteSpace H]

abbrev longitudeMeasure : Measure ℝ := volume.restrict (Ioc 0 1)
abbrev LongitudeL2 (H : Type*) [NormedAddCommGroup H] := Lp H 2 longitudeMeasure

omit [CompleteSpace H] in
private theorem product_memLp (f : ℝ → H →L[ℂ] H)
    (hf : AEStronglyMeasurable f longitudeMeasure) {L : ℝ}
    (hL : ∀ᵐ x ∂longitudeMeasure, ‖f x‖ ≤ L) (u : LongitudeL2 H) :
    MemLp (fun x => f x (u x)) 2 longitudeMeasure := by
  have hc : Continuous (fun p : (H →L[ℂ] H) × H => p.1 p.2) :=
    continuous_fst.clm_apply continuous_snd
  apply (Lp.memLp u).of_le_mul (hc.comp_aestronglyMeasurable (hf.prodMk (Lp.aestronglyMeasurable u)))
  filter_upwards [hL] with x hx
  exact (ContinuousLinearMap.le_opNorm (f x) (u x)).trans (mul_le_mul_of_nonneg_right hx (norm_nonneg _))

private def productValue (f : ℝ → H →L[ℂ] H)
    (hf : AEStronglyMeasurable f longitudeMeasure) {L : ℝ}
    (hL : ∀ᵐ x ∂longitudeMeasure, ‖f x‖ ≤ L) (u : LongitudeL2 H) : LongitudeL2 H :=
  (product_memLp f hf hL u).toLp _

omit [CompleteSpace H] in
private theorem productValue_ae (f : ℝ → H →L[ℂ] H)
    (hf : AEStronglyMeasurable f longitudeMeasure) {L : ℝ}
    (hL : ∀ᵐ x ∂longitudeMeasure, ‖f x‖ ≤ L) (u : LongitudeL2 H) :
    (productValue f hf hL u : ℝ → H) =ᵐ[longitudeMeasure] fun x => f x (u x) :=
  (product_memLp f hf hL u).coeFn_toLp

omit [CompleteSpace H] in
private theorem norm_productValue_le (f : ℝ → H →L[ℂ] H)
    (hf : AEStronglyMeasurable f longitudeMeasure) {L : ℝ}
    (hL : ∀ᵐ x ∂longitudeMeasure, ‖f x‖ ≤ L) (u : LongitudeL2 H) :
    ‖productValue f hf hL u‖ ≤ L*‖u‖ := by
  apply Lp.norm_le_mul_norm_of_ae_le_mul
  filter_upwards [productValue_ae f hf hL u,hL] with x hx hb
  rw [hx]
  exact (ContinuousLinearMap.le_opNorm (f x) (u x)).trans (mul_le_mul_of_nonneg_right hb (norm_nonneg _))

/-- Pointwise multiplication by a bounded, measurable operator family. -/
def longitudeMultiplication (f : ℝ → H →L[ℂ] H)
    (hf : AEStronglyMeasurable f longitudeMeasure) {L : ℝ}
    (hL : ∀ᵐ x ∂longitudeMeasure, ‖f x‖ ≤ L) : LongitudeL2 H →L[ℂ] LongitudeL2 H := by
  let A : LongitudeL2 H →ₗ[ℂ] LongitudeL2 H := {
    toFun := productValue f hf hL
    map_add' := by
      intro u v
      apply Lp.ext
      filter_upwards [productValue_ae f hf hL (u+v),productValue_ae f hf hL u,
        productValue_ae f hf hL v,Lp.coeFn_add u v,
        Lp.coeFn_add (productValue f hf hL u) (productValue f hf hL v)] with t ha hu hv huv hs
      rw [ha,hs,Pi.add_apply,hu,hv,huv,Pi.add_apply,map_add]
    map_smul' := by
      intro c u
      apply Lp.ext
      filter_upwards [productValue_ae f hf hL (c • u),productValue_ae f hf hL u,Lp.coeFn_smul c u,
        Lp.coeFn_smul c (productValue f hf hL u)] with t ha hu hcu hs
      rw [RingHom.id_apply,ha,hs,Pi.smul_apply,hu,hcu,Pi.smul_apply,map_smul] }
  exact A.mkContinuous L (norm_productValue_le f hf hL)

omit [CompleteSpace H] in
theorem longitudeMultiplication_ae (f : ℝ → H →L[ℂ] H)
    (hf : AEStronglyMeasurable f longitudeMeasure) {L : ℝ}
    (hL : ∀ᵐ x ∂longitudeMeasure, ‖f x‖ ≤ L) (u : LongitudeL2 H) :
    (longitudeMultiplication f hf hL u : ℝ → H) =ᵐ[longitudeMeasure] fun x => f x (u x) :=
  productValue_ae f hf hL u

def longitudeWave (n : ℤ) (x : ℝ) : ℂ := Complex.exp ((n : ℂ)*(2*Real.pi*Complex.I)*(x : ℂ))

private theorem longitudeWave_mul (a b : ℤ) (x : ℝ) :
    longitudeWave a x*longitudeWave b x = longitudeWave (a+b) x := by
  unfold longitudeWave
  rw [← Complex.exp_add,Int.cast_add]
  congr 1
  ring

omit [CompleteSpace H] in
/-- In period-one Fourier coordinates the bounded physical shifted
multiplications have the two signed matrices, and hence the bound `4L`.
The two identities for `e` are the usual Fourier synthesis on single modes
and the Fourier coefficient formula for its inverse. -/
theorem exists_weightedStripMultiplication
    (e : LongitudeSequence H ≃ₗᵢ[ℂ] LongitudeL2 H)
    (hSynthesis : ∀ j (v : H), (e (lp.single 2 j v) : ℝ → H) =ᵐ[longitudeMeasure]
      fun x => longitudeWave j x • v)
    (hAnalysis : ∀ (u : LongitudeL2 H) i, e.symm u i =
      ∫ x in (0 : ℝ)..1, longitudeWave (-i) x • u x)
    (f : ℂ → H →L[ℂ] H) {w s L : ℝ} (hs : 0 ≤ s) (hsw : s < w) (hL : 0 ≤ L)
    (hf : AnalyticOnNhd ℂ f {z | |z.im| < w})
    (hPeriodic : ∀ z : ℂ, |z.im| < w → f (z+1) = f z)
    (hBound : ∀ z : ℂ, |z.im| ≤ s → ‖f z‖ ≤ L) :
    ∃ T : LongitudeSequence H →L[ℂ] LongitudeSequence H, ‖T‖ ≤ 4*L ∧
      ∀ i j (v : H), T (lp.single 2 j v) i =
        (Real.exp (2*Real.pi*s*(|(i : ℝ)|-|(j : ℝ)|)) : ℂ) •
          horizontalFourierCoefficient f 0 (i-j) v := by
  let fAt (t : ℝ) (x : ℝ) := f (vertical x t)
  have htC (t : ℝ) (ht : |t| ≤ s) : Continuous (fAt t) := by
    apply continuous_iff_continuousAt.mpr
    intro x
    have hvc : Continuous (fun x => vertical x t) := by unfold vertical; fun_prop
    have hAn : AnalyticAt ℂ f (vertical x t) := hf _ (by simpa using ht.trans_lt hsw)
    have hh : ContinuousAt f (vertical x t) := hAn.continuousAt
    have hx : ContinuousAt (fun y => vertical y t) x := hvc.continuousAt
    exact ContinuousAt.comp (f := fun y : ℝ => vertical y t) (g := f) hh hx
  have hFa (t : ℝ) (ht : |t| ≤ s) : AEStronglyMeasurable (fAt t) longitudeMeasure :=
    (htC t ht).aestronglyMeasurable
  have hFn (t : ℝ) (ht : |t| ≤ s) : ∀ᵐ x ∂longitudeMeasure, ‖fAt t x‖ ≤ L :=
    Eventually.of_forall (fun x => hBound (vertical x t) (by simpa using ht))
  let U (t : ℝ) (ht : |t| ≤ s) := e.symm.toContinuousLinearEquiv.toContinuousLinearMap.comp
    ((longitudeMultiplication (fAt t) (hFa t ht) (hFn t ht)).comp
      e.toContinuousLinearEquiv.toContinuousLinearMap)
  have hU_norm (t : ℝ) (ht : |t| ≤ s) : ‖U t ht‖ ≤ L := by
    apply ContinuousLinearMap.opNorm_le_bound _ hL
    intro u
    change ‖e.symm (longitudeMultiplication (fAt t) (hFa t ht) (hFn t ht) (e u))‖ ≤ L*‖u‖
    rw [e.symm.norm_map,← e.norm_map u]
    exact norm_productValue_le (fAt t) (hFa t ht) (hFn t ht) (e u)
  have hU_entry (t : ℝ) (ht : |t| ≤ s) (i j : ℤ) (v : H) :
      U t ht (lp.single 2 j v) i = horizontalFourierCoefficient f t (i-j) v := by
    let Y := longitudeMultiplication (fAt t) (hFa t ht) (hFn t ht) (e (lp.single 2 j v))
    change e.symm Y i = _
    rw [hAnalysis]
    have hCont : Continuous (fun x : ℝ => longitudeWave (j-i) x • fAt t x) := by
      have hW : Continuous (longitudeWave (j-i)) := by unfold longitudeWave; fun_prop
      exact hW.smul (htC t ht)
    have hFormula : horizontalFourierCoefficient f t (i-j) = ∫ x in (0 : ℝ)..1,
        longitudeWave (j-i) x • fAt t x := by
      apply intervalIntegral.integral_congr
      intro x _
      change Complex.exp (-((i-j : ℤ) : ℂ)*(2*Real.pi*Complex.I)*(x : ℂ)) • fAt t x =
        longitudeWave (j-i) x • fAt t x
      unfold longitudeWave
      rw [show -((i-j : ℤ) : ℂ) = ((j-i : ℤ) : ℂ) by push_cast; ring]
    rw [hFormula,ContinuousLinearMap.intervalIntegral_apply (hCont.intervalIntegrable _ _) v,
      intervalIntegral.integral_of_le zero_le_one,intervalIntegral.integral_of_le zero_le_one]
    apply integral_congr_ae
    filter_upwards [longitudeMultiplication_ae (fAt t) (hFa t ht) (hFn t ht) (e (lp.single 2 j v)),
      hSynthesis j v] with x hx hy
    change longitudeWave (-i) x • Y x = (longitudeWave (j-i) x • fAt t x) v
    rw [hx,hy,map_smul,smul_smul,longitudeWave_mul]
    simp [sub_eq_add_neg,add_comm]
  have hp : |(-s)| ≤ s := by simp [abs_of_nonneg hs]
  have hm : |s| ≤ s := by simp [abs_of_nonneg hs]
  refine exists_absoluteWeightedMultiplier (horizontalFourierCoefficient f 0)
    (U (-s) hp) (U s hm) (s := 2*Real.pi*s) (by positivity) (hU_norm (-s) hp) (hU_norm s hm) ?_ ?_
  · intro i j v
    rw [hU_entry (-s) hp i j v,
      horizontalFourierCoefficient_shift _ _ (hp.trans_lt hsw) hf.differentiableOn hPeriodic]
    have hExp : -(2*Real.pi*(-s))*((i-j : ℤ) : ℝ) = 2*Real.pi*s*((i : ℝ)-(j : ℝ)) := by
      push_cast
      ring
    simp only [smul_apply,hExp]
  · intro i j v
    rw [hU_entry s hm i j v,
      horizontalFourierCoefficient_shift _ _ (hm.trans_lt hsw) hf.differentiableOn hPeriodic]
    have hExp : -(2*Real.pi*s)*((i-j : ℤ) : ℝ) = -(2*Real.pi*s)*((i : ℝ)-(j : ℝ)) := by push_cast; rfl
    simp only [smul_apply,hExp]

end PeriodicAcoustic.R093
