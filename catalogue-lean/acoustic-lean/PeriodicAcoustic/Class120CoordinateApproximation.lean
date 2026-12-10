import PeriodicAcoustic.FiniteFourierArrays
import PeriodicAcoustic.RationalTrigUpperBound
import PeriodicAcoustic.UniformApproximationCertificate

/-! Exact rational references and uniform coordinate error bounds for fixed
finite Fourier coefficient spaces. -/

noncomputable section

open Filter MeasureTheory Set UnitAddTorus
open scoped BigOperators Topology

namespace PeriodicAcoustic

attribute [local instance] circleHaarMeasureSpace

/-- A rational presentation of a finite-dimensional fixed-mean Fourier family.
Its coordinate directions are finite Gaussian-rational amplitude arrays. -/
structure RationalFourierArrayFamily (ι : Type*) where
  support : Finset Index
  excludesZero : 0 ∉ support
  background : Fin 3 → Fin 3 → ℚ
  backgroundSymmetric : ∀ i j, background i j = background j i
  amplitude : ι → Index → Fin 3 → Fin 3 → GaussianRat
  amplitudeSymmetric : ∀ l g, g ∈ support → ∀ i j, amplitude l g i j = amplitude l g j i

namespace RationalFourierArrayFamily

variable {ι : Type*}

/-- Interpret the rational presentation as the physical real coefficient
space used by the fixed-mean genericity theorem. -/
def toFourier (F : RationalFourierArrayFamily ι) : FourierArrayFamily ι where
  support := F.support
  excludesZero := F.excludesZero
  background i j := F.background i j
  backgroundSymmetric i j := congrArg (fun q : ℚ => (q : ℝ)) (F.backgroundSymmetric i j)
  amplitude l g i j := GaussianRat.toComplex (F.amplitude l g i j)
  amplitudeSymmetric l g hg i j := congrArg GaussianRat.toComplex (F.amplitudeSymmetric l g hg i j)

section
variable [Fintype ι]

/-- The exact rational tensor at a rational coordinate vector. -/
def tensorAt (F : RationalFourierArrayFamily ι) (q : ι → ℚ) : RationalTrigTensor where
  frequencies := F.support
  background := F.background
  background_symm := F.backgroundSymmetric
  amplitude g i j := ∑ l, QuadraticAlgebra.C (q l)*F.amplitude l g i j
  amplitude_symm g hg i j := Finset.sum_congr rfl fun l _ => by rw [F.amplitudeSymmetric l g hg i j]

theorem tensorAt_toTrig_field (F : RationalFourierArrayFamily ι) (q : ι → ℚ) :
    (F.tensorAt q).toTrig.field = (F.toFourier.tensor (fun l => (q l : ℝ))).field := by
  funext x i j
  simp only [tensorAt,RationalTrigTensor.toTrig,TrigTensor.field,FourierArrayFamily.tensor,toFourier,
    map_sum,map_mul,GaussianRat.toComplex_real,Complex.ofReal_ratCast]

end

/-- The exact rational tensor for a single coordinate direction. -/
def rationalBasisTensor (F : RationalFourierArrayFamily ι) (l : ι) : RationalTrigTensor where
  frequencies := F.support
  background := 0
  background_symm _ _ := rfl
  amplitude := F.amplitude l
  amplitude_symm := F.amplitudeSymmetric l

theorem rationalBasisTensor_toTrig_field (F : RationalFourierArrayFamily ι) (l : ι) :
    (F.rationalBasisTensor l).toTrig.field = (F.toFourier.basisTensor l).field := by
  funext x i j
  simp only [rationalBasisTensor,RationalTrigTensor.toTrig,FourierArrayFamily.basisTensor,toFourier,
    TrigTensor.field,Pi.zero_apply,Rat.cast_zero]

/-- A common rational bound on every physical entry of one direction. -/
def weight (F : RationalFourierArrayFamily ι) (l : ι) : ℚ :=
  (F.rationalBasisTensor l).rationalEntryBound

theorem weight_eq (F : RationalFourierArrayFamily ι) (l : ι) :
    F.weight l = ∑ i, ∑ j, ∑ g ∈ F.support,
      2*(|(F.amplitude l g i j).re|+|(F.amplitude l g i j).im|) := by
  change (∑ i, ∑ j, (|(0 : ℚ)| + ∑ g ∈ F.support,
    2*(|(F.amplitude l g i j).re|+|(F.amplitude l g i j).im|))) = _
  simp only [abs_zero,zero_add]

theorem weight_nonneg (F : RationalFourierArrayFamily ι) (l : ι) : 0 ≤ F.weight l :=
  (F.rationalBasisTensor l).rationalEntryBound_nonneg

theorem weight_bounds_entry (F : RationalFourierArrayFamily ι) (l : ι) (x : Cell) (i j : Fin 3) :
    |(F.toFourier.basisTensor l).field x i j| ≤ (F.weight l : ℝ) := by
  rw [← F.rationalBasisTensor_toTrig_field]
  exact (F.rationalBasisTensor l).rationalEntryBound_spec x i j

variable [Fintype ι]

/-- The physical entry error is bounded by the direction-weighted
coordinate error. This is pointwise, including every point of the torus. -/
theorem tensor_entry_error (F : RationalFourierArrayFamily ι)
    (v w : ι → ℝ) (x : Cell) (i j : Fin 3) :
    |(F.toFourier.tensor v).field x i j-(F.toFourier.tensor w).field x i j| ≤
      ∑ l, (F.weight l : ℝ)*|v l-w l| := by
  let B (l : ι) := (F.toFourier.basisTensor l).field x i j
  have he : (F.toFourier.tensor v).field x i j-(F.toFourier.tensor w).field x i j =
      ∑ l, (v l-w l)*B l := by
    rw [FourierArrayFamily.tensor_field,FourierArrayFamily.tensor_field]
    simp only [coefficientField,coefficientDirection]
    rw [add_sub_add_left_eq_sub,← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun l _ => by unfold B; ring
  rw [he]
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  apply Finset.sum_le_sum
  intro l _
  rw [abs_mul,mul_comm]
  exact mul_le_mul_of_nonneg_right (F.weight_bounds_entry l x i j) (abs_nonneg _)

/-- Maximum coordinate distance to the rational reference point, charged
at the rational physical bounds on the corresponding directions. -/
def boxError (F : RationalFourierArrayFamily ι) (l u q : ι → ℚ) : ℚ :=
  ∑ j, F.weight j*max |l j-q j| |u j-q j|

theorem boxError_nonneg (F : RationalFourierArrayFamily ι) (l u q : ι → ℚ) :
    0 ≤ F.boxError l u q :=
  Finset.sum_nonneg fun i _ => mul_nonneg (F.weight_nonneg i) ((abs_nonneg _).trans (le_max_left _ _))

theorem tensorAt_box_error_pointwise (F : RationalFourierArrayFamily ι) (l u q : ι → ℚ)
    {v : ι → ℝ} (hv : ∀ j, (l j : ℝ) ≤ v j ∧ v j ≤ (u j : ℝ)) (x : Cell) (i j : Fin 3) :
    |(F.toFourier.tensor v).field x i j-(F.tensorAt q).toTrig.field x i j| ≤
      (F.boxError l u q : ℝ) := by
  rw [F.tensorAt_toTrig_field]
  apply (F.tensor_entry_error v (fun l => (q l : ℝ)) x i j).trans
  simp only [boxError,Rat.cast_sum,Rat.cast_mul,Rat.cast_max,Rat.cast_abs,Rat.cast_sub]
  apply Finset.sum_le_sum
  intro k _
  apply mul_le_mul_of_nonneg_left _ (by exact_mod_cast F.weight_nonneg k)
  apply abs_le.mpr
  constructor
  · exact ((neg_le_neg (le_max_left _ _)).trans (neg_abs_le _)).trans
      (sub_le_sub_right (hv k).1 _)
  · exact (sub_le_sub_right (hv k).2 _).trans ((le_abs_self _).trans (le_max_right _ _))

/-- The uniform box error is the physical error used by the existing
certificate transfer lemmas. -/
theorem tensorAt_box_error (F : RationalFourierArrayFamily ι) (l u q : ι → ℚ)
    {v : ι → ℝ} (hv : ∀ j, (l j : ℝ) ≤ v j ∧ v j ≤ (u j : ℝ)) :
    EntrywiseUniformError (F.toFourier.tensor v).field (F.tensorAt q).toTrig.field
      (F.boxError l u q : ℝ) :=
  fun i j => Eventually.of_forall fun x => F.tensorAt_box_error_pointwise l u q hv x i j

/-- Rational midpoint boxes can be made arbitrarily small in the
weighted physical error, while staying inside any prescribed open
coordinate neighborhood. -/
theorem exists_small_box (F : RationalFourierArrayFamily ι) {D : Set (ι → ℝ)}
    (hD : IsOpen D) {v : ι → ℝ} (hv : v ∈ D) {δ : ℝ} (hδ : 0 < δ) :
    ∃ l u q : ι → ℚ,
      (∀ j, (l j : ℝ) < v j ∧ v j < (u j : ℝ)) ∧
      (∀ j, l j ≤ q j ∧ q j ≤ u j) ∧
      Icc (fun j => (l j : ℝ)) (fun j => (u j : ℝ)) ⊆ D ∧
      (F.boxError l u q : ℝ) < δ := by
  obtain ⟨r,hr,hball⟩ := Metric.isOpen_iff.mp hD v hv
  let M := ∑ j, (F.weight j : ℝ)
  have hM : 0 ≤ M := Finset.sum_nonneg fun j _ => by exact_mod_cast F.weight_nonneg j
  let t := min (r/2) (δ/(4*(M+1)))
  have ht : 0 < t := lt_min (by positivity) (by positivity)
  have htr : t < r := (min_le_left _ _).trans_lt (by linarith only [hr])
  have htb : t ≤ δ/(4*(M+1)) := min_le_right _ _
  have hδM : 2*t*M < δ := by
    have he := (le_div_iff₀ (show 0 < 4*(M+1) by positivity)).mp htb
    linarith only [he,ht,hδ]
  have hl (j : ι) : ∃ l : ℚ, v j-t < (l : ℝ) ∧ (l : ℝ) < v j :=
    exists_rat_btwn (sub_lt_self _ ht)
  have hu (j : ι) : ∃ u : ℚ, v j < (u : ℝ) ∧ (u : ℝ) < v j+t :=
    exists_rat_btwn (lt_add_of_pos_right _ ht)
  choose l hl₁ hl₂ using hl
  choose u hu₁ hu₂ using hu
  let q : ι → ℚ := fun j => (l j+u j)/2
  have hq (j : ι) : l j ≤ q j ∧ q j ≤ u j := by
    have hlu : l j < u j := Rat.cast_lt.mp ((hl₂ j).trans (hu₁ j))
    dsimp [q]
    constructor <;> linarith only [hlu]
  refine ⟨l,u,q,fun j => ⟨hl₂ j,hu₁ j⟩,hq,?_,?_⟩
  · intro w hw
    apply hball
    rw [Metric.mem_ball,dist_eq_norm]
    apply lt_of_le_of_lt ?_ htr
    apply (pi_norm_le_iff_of_nonneg ht.le).mpr
    intro j
    change ‖w j-v j‖ ≤ t
    rw [Real.norm_eq_abs]
    have hwl : (l j : ℝ) ≤ w j := hw.1 j
    have hwu : w j ≤ (u j : ℝ) := hw.2 j
    exact abs_le.mpr ⟨by linarith only [hl₁ j,hwl],by linarith only [hu₂ j,hwu]⟩
  · apply lt_of_le_of_lt ?_ hδM
    simp only [boxError,Rat.cast_sum,Rat.cast_mul,Rat.cast_max,Rat.cast_abs,Rat.cast_sub]
    rw [mul_comm (2*t) M]
    simp only [M,Finset.sum_mul]
    apply Finset.sum_le_sum
    intro j _
    have hq₁ : (l j : ℝ) ≤ (q j : ℝ) := by exact_mod_cast (hq j).1
    have hq₂ : (q j : ℝ) ≤ (u j : ℝ) := by exact_mod_cast (hq j).2
    apply mul_le_mul_of_nonneg_left _ (by exact_mod_cast F.weight_nonneg j)
    rw [abs_of_nonpos (sub_nonpos.mpr hq₁),abs_of_nonneg (sub_nonneg.mpr hq₂)]
    exact max_le (by linarith only [hl₁ j,hu₂ j,hq₂]) (by linarith only [hl₁ j,hu₂ j,hq₁])

end RationalFourierArrayFamily
end PeriodicAcoustic
