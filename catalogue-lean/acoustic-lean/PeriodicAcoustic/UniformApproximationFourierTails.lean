import PeriodicAcoustic.UniformApproximationNamedExceptions
import PeriodicAcoustic.RationalTrigUpperBound

/-! Uniform rational approximations of periodic tensors given by absolutely
summable Fourier series. The finite supports can change with the accuracy. -/

noncomputable section

open Filter MeasureTheory UnitAddTorus
open scoped BigOperators Topology

namespace PeriodicAcoustic.UniformAffineChecker

open Inertia.R159

attribute [local instance] circleHaarMeasureSpace

/-- Real symmetric coefficients given by a constant part and an absolutely
summable series of paired Fourier modes. A half-lattice convention is
obtained by setting unused amplitudes to zero. -/
structure SummableTrigSeries where
  background : Fin 3 → Fin 3 → ℝ
  amplitude : Index → Fin 3 → Fin 3 → ℂ
  backgroundSymmetric : ∀ i j, background i j = background j i
  amplitudeSymmetric : ∀ g i j, amplitude g i j = amplitude g j i
  summable : ∀ i j, Summable (fun g => ‖amplitude g i j‖)

namespace SummableTrigSeries

/-- A paired Fourier contribution to a real entry. -/
def term (z : ℂ) (g : Index) (x : Cell) : ℝ := 2 * (z * mFourier g x).re

theorem abs_term_le (z : ℂ) (g : Index) (x : Cell) : |term z g x| ≤ 2 * ‖z‖ := by
  have hm : ‖mFourier g x‖ ≤ 1 := ((mFourier g).norm_coe_le_norm x).trans_eq mFourier_norm
  rw [term, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  calc
    _ ≤ ‖z * mFourier g x‖ := Complex.abs_re_le_norm _
    _ = ‖z‖ * ‖mFourier g x‖ := norm_mul _ _
    _ ≤ ‖z‖ * 1 := mul_le_mul_of_nonneg_left hm (norm_nonneg z)
    _ = ‖z‖ := mul_one _

theorem term_sub (z w : ℂ) (g : Index) (x : Cell) :
    term z g x - term w g x = term (z-w) g x := by
  simp only [term, sub_mul, Complex.sub_re]
  ring

/-- Pointwise reconstruction. Absolute summability makes the series
well-defined uniformly in the physical variable. -/
def field (F : SummableTrigSeries) : Field :=
  fun x i j => F.background i j + ∑' g, term (F.amplitude g i j) g x

theorem summable_term (F : SummableTrigSeries) (x : Cell) (i j : Fin 3) :
    Summable (fun g => term (F.amplitude g i j) g x) :=
  Summable.of_norm_bounded ((F.summable i j).mul_left 2)
    (fun g => by simpa only [Real.norm_eq_abs] using abs_term_le (F.amplitude g i j) g x)

theorem field_symmetric (F : SummableTrigSeries) (x : Cell) (i j : Fin 3) :
    F.field x i j = F.field x j i := by
  simp only [field, F.backgroundSymmetric i j, F.amplitudeSymmetric _ i j]

theorem field_continuous (F : SummableTrigSeries) (i j : Fin 3) :
    Continuous (fun x => F.field x i j) := by
  apply continuous_const.add
  refine continuous_tsum (u := fun g => 2 * ‖F.amplitude g i j‖) ?_ ((F.summable i j).mul_left 2) ?_
  · intro g
    exact continuous_const.mul (Complex.continuous_re.comp
      (continuous_const.mul (mFourier g).continuous))
  · intro g x
    simpa only [Real.norm_eq_abs] using abs_term_le (F.amplitude g i j) g x

/-- Certified tail norm after retaining the modes in `S`. The sum is over
the complement of precisely that finite set. -/
def tail (F : SummableTrigSeries) (S : Finset Index) (i j : Fin 3) : ℝ :=
  2 * ∑' g : ↑(S : Set Index)ᶜ, ‖F.amplitude g i j‖

/-- The exact coefficient budget for rounding a retained table, including
its constant term. -/
def rounding (F : SummableTrigSeries) (B : RationalTrigTensor) (i j : Fin 3) : ℝ :=
  |F.background i j - (B.background i j : ℝ)| + ∑ g ∈ B.frequencies,
    2 * ‖F.amplitude g i j - GaussianRat.toComplex (B.amplitude g i j)‖

theorem abs_tail_term_le (F : SummableTrigSeries) (S : Finset Index) (x : Cell) (i j : Fin 3) :
    |∑' g : ↑(S : Set Index)ᶜ, term (F.amplitude g i j) g x| ≤ F.tail S i j := by
  have hmaj := ((F.summable i j).mul_left (2 : ℝ)).subtype ((S : Set Index)ᶜ)
  have hnorm : Summable (fun g : ↑(S : Set Index)ᶜ => ‖term (F.amplitude g i j) g x‖) :=
    Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun g => by
      simpa only [Function.comp_apply, Real.norm_eq_abs] using abs_term_le (F.amplitude g i j) g x) hmaj
  rw [← Real.norm_eq_abs, tail, ← tsum_mul_left]
  refine (norm_tsum_le_tsum_norm hnorm).trans (Summable.tsum_le_tsum ?_ hnorm hmaj)
  intro g
  simpa only [Real.norm_eq_abs] using abs_term_le (F.amplitude g i j) g x

/-- A physical entry is approximated uniformly by any rational truncation.
Only a finite coefficient budget and the omitted ℓ¹ tail enter the error. -/
theorem abs_field_sub_rational_le (F : SummableTrigSeries) (B : RationalTrigTensor)
    (x : Cell) (i j : Fin 3) :
    |F.field x i j - B.toTrig.field x i j| ≤
      F.rounding B i j + F.tail B.frequencies i j := by
  have hsplit := (F.summable_term x i j).sum_add_tsum_compl (s := B.frequencies)
  have hdiff : F.field x i j - B.toTrig.field x i j =
      (F.background i j - (B.background i j : ℝ) + ∑ g ∈ B.frequencies,
        term (F.amplitude g i j - GaussianRat.toComplex (B.amplitude g i j)) g x) +
      ∑' g : ↑(B.frequencies : Set Index)ᶜ, term (F.amplitude g i j) g x := by
    change F.background i j + (∑' g, term (F.amplitude g i j) g x) -
      ((B.background i j : ℝ) + ∑ g ∈ B.frequencies, term (GaussianRat.toComplex (B.amplitude g i j)) g x) = _
    rw [← hsplit]
    simp only [← term_sub, Finset.sum_sub_distrib]
    ring
  rw [hdiff]
  apply (abs_add_le _ _).trans
  apply add_le_add _ (F.abs_tail_term_le B.frequencies x i j)
  apply (abs_add_le _ _).trans
  apply add_le_add le_rfl
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  exact Finset.sum_le_sum fun g _ => abs_term_le _ g x

end SummableTrigSeries

/-- An indexed truncation scheme with certified rational tail and rounding
budgets. Nothing requires the support at two accuracy levels to agree. -/
structure CertifiedFourierTruncations (F : SummableTrigSeries) (S : ℕ → Finset Index) where
  rational : ℕ → RationalTrigTensor
  support : ∀ n, (rational n).frequencies = S n
  roundError : ℕ → ℚ
  tailError : ℕ → ℚ
  roundError_nonneg : ∀ n, 0 ≤ roundError n
  tailError_nonneg : ∀ n, 0 ≤ tailError n
  roundError_tendsto : Tendsto (fun n => (roundError n : ℝ)) atTop (𝓝 0)
  tailError_tendsto : Tendsto (fun n => (tailError n : ℝ)) atTop (𝓝 0)
  roundError_spec : ∀ n i j, F.rounding (rational n) i j ≤ (roundError n : ℝ)
  tailError_spec : ∀ n i j, F.tail (S n) i j ≤ (tailError n : ℝ)

namespace CertifiedFourierTruncations

variable {F G : SummableTrigSeries} {S : ℕ → Finset Index}

/-- Sum the omitted-tail and retained-coefficient budgets. -/
def error (P : CertifiedFourierTruncations F S) (n : ℕ) : ℚ :=
  P.roundError n + P.tailError n

theorem error_nonneg (P : CertifiedFourierTruncations F S) (n : ℕ) : 0 ≤ P.error n :=
  add_nonneg (P.roundError_nonneg n) (P.tailError_nonneg n)

theorem error_tendsto (P : CertifiedFourierTruncations F S) :
    Tendsto (fun n => (P.error n : ℝ)) atTop (𝓝 0) := by
  simpa only [error, Rat.cast_add, zero_add] using P.roundError_tendsto.add P.tailError_tendsto

theorem error_pointwise (P : CertifiedFourierTruncations F S) (n : ℕ) (x : Cell) (i j : Fin 3) :
    |F.field x i j - (P.rational n).toTrig.field x i j| ≤ (P.error n : ℝ) := by
  rw [error, Rat.cast_add]
  refine (F.abs_field_sub_rational_le (P.rational n) x i j).trans (add_le_add (P.roundError_spec n i j) ?_)
  rw [P.support n]
  exact P.tailError_spec n i j

/-- Pair the two schemes on their common variable support. The slope
majorant is computed from its rational table at that accuracy. -/
def toCommonSupport (P : CertifiedFourierTruncations F S) (Q : CertifiedFourierTruncations G S) :
    CommonSupportAffineApproximants F.field G.field where
  intercept := P.rational
  direction := Q.rational
  commonSupport n := (Q.support n).trans (P.support n).symm
  errorA := P.error
  errorC := Q.error
  directionBound n := (Q.rational n).rationalEntryBound
  errorA_nonneg := P.error_nonneg
  errorC_nonneg := Q.error_nonneg
  directionBound_nonneg n := (Q.rational n).rationalEntryBound_nonneg
  errorA_tendsto := P.error_tendsto
  errorC_tendsto := Q.error_tendsto
  errorA_sound n i j := Filter.Eventually.of_forall fun x => P.error_pointwise n x i j
  errorC_sound n i j := Filter.Eventually.of_forall fun x => Q.error_pointwise n x i j
  directionBound_sound n i j := Filter.Eventually.of_forall fun x => (Q.rational n).rationalEntryBound_spec x i j

end CertifiedFourierTruncations

/-- An effectively named pair of certified Fourier truncations feeds the
affine exception theorem directly. The retained mode sets may increase
with precision. Their rational budgets account for the omitted tails. -/
theorem hasComputableSignedRationalName_of_fourierTails_flat
    {F G : SummableTrigSeries} {S : ℕ → Finset Index}
    (P : CertifiedFourierTruncations F S) (Q : CertifiedFourierTruncations G S)
    (ex : AffineExecutableName (P.toCommonSupport Q).toReferenceName)
    (hbase : ∃ a > 0, RealElliptic F.field a) (hanchor : NoFlatOn F.field Set.univ)
    {s E : ℝ} (hs : s ∈ incrementEllipticityDomain F.field G.field)
    (hflat : Flat (affineField F.field G.field s) E) :
    HasComputableSignedRationalName s := by
  refine hasComputableSignedRationalName_of_namedAffine_flat F.field G.field
    (P.toCommonSupport Q).toReferenceName ex F.field_continuous G.field_continuous ?_
    hbase hanchor hs hflat
  intro t x i j
  simp only [affineField, F.field_symmetric x i j, G.field_symmetric x i j]

end PeriodicAcoustic.UniformAffineChecker
