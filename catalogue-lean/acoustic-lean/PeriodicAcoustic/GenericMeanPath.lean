import PeriodicAcoustic.GenericAnchor

/-! A path from a finite Fourier tensor to its exact spatial mean, preserving the
allowed Fourier displacements and the ellipticity constant. -/

noncomputable section

open Set MeasureTheory UnitAddTorus

namespace PeriodicAcoustic

attribute [local instance] circleHaarMeasureSpace
local instance : IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (IsProbabilityMeasure AddCircle.haarAddCircle)

namespace TrigTensor

/-- The arithmetic mean of the materialized tensor includes any stored zero mode. -/
def meanMatrix (A : TrigTensor) (i j : Fin 3) : ℝ := ∫ x : Cell, A.field x i j

theorem meanMatrix_symm (A : TrigTensor) (i j : Fin 3) :
    A.meanMatrix i j = A.meanMatrix j i :=
  integral_congr_ae (Filter.Eventually.of_forall fun x => A.field_symmetric x i j)

/-- Field A at t=0, and its exact constant mean at t=1. -/
def meanPath (A : TrigTensor) (t : ℝ) : TrigTensor where
  frequencies := A.frequencies
  background i j := (1-t) * A.background i j + t * A.meanMatrix i j
  amplitude g i j := ((1-t : ℝ) : ℂ) * A.amplitude g i j
  background_symm i j := by rw [A.background_symm i j, A.meanMatrix_symm i j]
  amplitude_symm g hg i j := by rw [A.amplitude_symm g hg i j]

@[simp] theorem meanPath_frequencies (A : TrigTensor) (t : ℝ) :
    (A.meanPath t).frequencies = A.frequencies := rfl

theorem meanPath_field (A : TrigTensor) (t : ℝ) (x : Cell) (i j : Fin 3) :
    (A.meanPath t).field x i j = (1-t) * A.field x i j + t * A.meanMatrix i j := by
  simp only [field, meanPath, mul_assoc, Complex.re_ofReal_mul, mul_add, Finset.mul_sum]
  have h (g : Index) : 2 * ((1-t) * (A.amplitude g i j * mFourier g x).re) =
      (1-t) * (2 * (A.amplitude g i j * mFourier g x).re) := by ring
  simp only [h]
  ring

@[simp] theorem meanPath_zero_field (A : TrigTensor) : (A.meanPath 0).field = A.field := by
  funext x i j
  simp [meanPath_field]

@[simp] theorem meanPath_one_field (A : TrigTensor) :
    (A.meanPath 1).field = (constantTensor A.meanMatrix A.meanMatrix_symm).field := by
  funext x i j
  simp [meanPath_field]

private theorem integrable_entry (A : TrigTensor) (i j : Fin 3) :
    Integrable (fun x => A.field x i j) :=
  (A.field_continuous i j).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

theorem meanPath_meanMatrix (A : TrigTensor) (t : ℝ) : (A.meanPath t).meanMatrix = A.meanMatrix := by
  funext i j
  change (∫ x : Cell, (A.meanPath t).field x i j) = A.meanMatrix i j
  simp_rw [meanPath_field]
  rw [integral_add ((A.integrable_entry i j).const_mul _) (integrable_const _), integral_const_mul,
    integral_const]
  change (1-t)*A.meanMatrix i j + _ = _
  simp
  ring

/-- The exact zero Fourier coefficient is the spatial mean. -/
theorem coefficient_zero_eq_meanMatrix (A : TrigTensor) (i j : Fin 3) :
    A.coefficient 0 i j = (A.meanMatrix i j : ℂ) := by
  rw [← A.coefficient_eq_integral]
  simp [mFourierCoeff, mFourier_zero, meanMatrix]
  exact integral_ofReal (𝕜 := ℂ)

@[simp] theorem meanPath_zero_coefficient (A : TrigTensor) (t : ℝ) (i j : Fin 3) :
    (A.meanPath t).coefficient 0 i j = A.coefficient 0 i j := by
  rw [coefficient_zero_eq_meanMatrix, meanPath_meanMatrix, coefficient_zero_eq_meanMatrix]

/-- Each nonzero Fourier coefficient is multiplied by the same scalar. For t<1
this also preserves the actual nonzero displacements after combining redundancies. -/
theorem meanPath_nonzero_coefficient (A : TrigTensor) (t : ℝ) {h : Index} (hh : h ≠ 0) (i j : Fin 3) :
    (A.meanPath t).coefficient h i j = ((1-t : ℝ) : ℂ) * A.coefficient h i j := by
  classical
  simp only [coefficient, ite_eq_right hh, zero_add, meanPath, map_mul, Complex.conj_ofReal,
    Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro g _
  split_ifs <;> ring

/-- Averaging a uniform lower quadratic bound preserves the same constant. -/
theorem meanMatrix_elliptic (A : TrigTensor) {a : ℝ} (hA : RealElliptic A.field a) :
    RealElliptic (fun _ => A.meanMatrix) a := by
  intro _ v
  let f (i j : Fin 3) (x : Cell) := A.field x i j * (v i * v j)
  have hf (i j : Fin 3) : Integrable (f i j) := (A.integrable_entry i j).mul_const _
  have hs (i : Fin 3) : Integrable (fun x => ∑ j, f i j x) :=
    integrable_finsetSum _ fun j _ => hf i j
  have h := integral_mono (μ := (volume : Measure Cell)) (integrable_const (a * ∑ i, v i^2))
    (integrable_finsetSum Finset.univ fun i _ => hs i) (fun x => hA x v)
  rw [integral_finsetSum _ fun i _ => hs i] at h
  simp_rw [integral_finsetSum _ fun j _ => hf _ j] at h
  simpa [f, integral_mul_const, meanMatrix] using h

theorem meanPath_elliptic (A : TrigTensor) {a t : ℝ} (hA : RealElliptic A.field a)
    (ht : t ∈ Icc (0 : ℝ) 1) : RealElliptic (A.meanPath t).field a := by
  intro x v
  let p (B : Fin 3 → Fin 3 → ℝ) := ∑ i, ∑ j, B i j * (v i * v j)
  have h₁ := mul_le_mul_of_nonneg_left (hA x v) (sub_nonneg.mpr ht.2)
  have h₂ := mul_le_mul_of_nonneg_left (A.meanMatrix_elliptic hA x v) ht.1
  have hq : p ((A.meanPath t).field x) = (1-t) * p (A.field x) + t * p A.meanMatrix := by
    simp only [p, meanPath_field, add_mul, Finset.mul_sum, Finset.sum_add_distrib, mul_assoc]
  change _ ≤ p ((A.meanPath t).field x)
  rw [hq]
  dsimp only [p]
  linarith only [h₁, h₂]

/-- For the fixed-mean path, the exceptional parameters are countable if its fibre
spectra admit global real-analytic lists. The separated phases are obtained from
the particular mean; no isotropy or rationality assumption on that mean is used. -/
theorem meanPath_flatParameters_countable (A : TrigTensor) {a : ℝ} (ha : 0 < a)
    (hA : RealElliptic A.field a)
    (lists : ∀ k : Phase, Nonempty (AnalyticFibreList (fun t => (A.meanPath t).field) (Icc 0 1) k)) :
    {t ∈ Icc (0 : ℝ) 1 | ∃ E, Flat (A.meanPath t).field E}.Countable := by
  have h₀ : a ≤ A.meanMatrix 0 0 := by
    simpa [Fin.sum_univ_three] using A.meanMatrix_elliptic hA (0 : Cell)
      (fun i => if i = 0 then (1 : ℝ) else 0)
  obtain ⟨t, _, hsep⟩ := constantTensor_exists_separated A.meanMatrix A.meanMatrix_symm
    (ha.trans_le h₀) (0 : Phase) 0 univ isOpen_univ univ_nonempty
  apply flatParameters_countable isPreconnected_Icc (lists 0).some (lists (Function.update 0 0 t)).some
    (t₀ := 1) (by simp)
  simpa only [A.meanPath_one_field] using hsep

/-- Along this support- and mean-preserving path, parameters arbitrarily close to
the original tensor give all-energy absence under the analytic-list assumption. -/
theorem meanPath_exists_noFlat_near_zero (A : TrigTensor) {a : ℝ} (ha : 0 < a)
    (hA : RealElliptic A.field a)
    (lists : ∀ k : Phase, Nonempty (AnalyticFibreList (fun t => (A.meanPath t).field) (Icc 0 1) k))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ t, 0 < t ∧ t < min ε 1 ∧ NoFlatOn (A.meanPath t).field univ := by
  obtain ⟨t, ht, hgood⟩ := dense_iff_inter_open.mp
    ((A.meanPath_flatParameters_countable ha hA lists).dense_compl ℝ)
    (Ioo 0 (min ε 1)) isOpen_Ioo (nonempty_Ioo.mpr (lt_min hε zero_lt_one))
  refine ⟨t, ht.1, ht.2, (noFlatOn_iff_not_flat _ _).mpr (fun E _ he => hgood ?_)⟩
  exact ⟨⟨ht.1.le, ht.2.le.trans (min_le_right _ _)⟩, E, he⟩

end TrigTensor
end PeriodicAcoustic
