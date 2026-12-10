import PeriodicAcoustic.ScalarFourierReality
import PeriodicAcoustic.ScalarInverse

/-! All-energy exclusion for scalar modulations of positive constant tensors. -/

noncomputable section

open Filter MeasureTheory Set UnitAddTorus
open scoped ComplexConjugate InnerProductSpace

namespace PeriodicAcoustic

attribute [local instance] circleHaarMeasureSpace

theorem continuous_boundedPotential {f : Cell → ℝ} (hf : Continuous f) : BoundedPotential f where
  measurable := hf.aestronglyMeasurable
  bound := by
    obtain ⟨C, hC⟩ := (isCompact_range hf.abs).bddAbove
    exact ⟨C, Eventually.of_forall fun x => hC (mem_range_self x)⟩

private def hessianValue (B : Fin 3 → Fin 3 → ℝ) (S : Finset Index) (b : Index → ℂ)
    (x : Cell) : ℂ :=
  ∑ i, ∑ j, (B i j : ℂ) * scalarFourierValue S (scalarDCoeff (scalarDCoeff b j) i) x

private theorem hessianValue_continuous (B : Fin 3 → Fin 3 → ℝ) (S : Finset Index)
    (b : Index → ℂ) : Continuous (hessianValue B S b) := by
  unfold hessianValue
  apply continuous_finsetSum _
  intro i _
  apply continuous_finsetSum _
  intro j _
  exact continuous_const.mul (scalarFourierValue_continuous _ _)

private theorem hessianValue_real (B : Fin 3 → Fin 3 → ℝ) (S : Finset Index) (b : Index → ℂ)
    (hS : ∀ r, -r ∈ S ↔ r ∈ S) (hb : ∀ r ∈ S, conj (b r) = b (-r)) (x : Cell) :
    (↑(hessianValue B S b x).re : ℂ) = hessianValue B S b x := by
  apply Complex.conj_eq_iff_re.mp
  simp only [hessianValue, map_sum, map_mul, Complex.conj_ofReal,
    scalarFourierValue_hessian_real S b hS hb]

private theorem hessianCorrection_ae (B : Fin 3 → Fin 3 → ℝ) (S : Finset Index) (b : Index → ℂ)
    (u : CellL2) :
    ∀ᵐ x ∂(volume : Measure Cell), scalarHessianCorrection B S b u x = hessianValue B S b x * u x := by
  classical
  let T (i j : Fin 3) := fourierScalarL2Mul S (scalarDCoeff (scalarDCoeff b j) i) u
  have he (i j : Fin 3) : ∀ᵐ x ∂(volume : Measure Cell), ((B i j : ℂ) • T i j) x =
      (B i j : ℂ) * scalarFourierValue S (scalarDCoeff (scalarDCoeff b j) i) x * u x := by
    filter_upwards [Lp.coeFn_smul (B i j : ℂ) (T i j),
      fourierScalarL2Mul_ae S (scalarDCoeff (scalarDCoeff b j) i) u] with x hx hy
    simp only [hx, Pi.smul_apply, smul_eq_mul, T, hy, scalarFourierValue, mul_assoc]
  have hs (i : Fin 3) : ∀ᵐ x ∂(volume : Measure Cell),
      (∑ j, (B i j : ℂ) • T i j) x =
        ∑ j, (B i j : ℂ) * scalarFourierValue S (scalarDCoeff (scalarDCoeff b j) i) x * u x := by
    filter_upwards [Lp.coeFn_finsetSum Finset.univ (fun j => (B i j : ℂ) • T i j),
      ae_all_iff.mpr (he i)] with x hx h
    simp only [hx, Finset.sum_apply, h]
  simp only [scalarHessianCorrection, sum_apply, smul_apply]
  change ∀ᵐ x ∂(volume : Measure Cell), (∑ i, ∑ j, (B i j : ℂ) • T i j) x = _
  filter_upwards [Lp.coeFn_finsetSum Finset.univ (fun i => ∑ j, (B i j : ℂ) • T i j),
    ae_all_iff.mpr hs] with x hx h
  simp only [hx, Finset.sum_apply, h, hessianValue, Finset.sum_mul]

private def scalarCorrection (B : Fin 3 → Fin 3 → ℝ) (S : Finset Index) (b : Index → ℂ)
    (E : ℝ) (x : Cell) : ℝ :=
  -(hessianValue B S b x).re / (scalarFourierValue S b x).re -
    E / (scalarFourierValue S b x).re ^ 2

private theorem scalarCorrection_bounded (B : Fin 3 → Fin 3 → ℝ) (S : Finset Index)
    (b : Index → ℂ) (E : ℝ) (hn : ∀ x, (scalarFourierValue S b x).re ≠ 0) :
    BoundedPotential (scalarCorrection B S b E) := by
  apply continuous_boundedPotential
  exact ((Complex.continuous_re.comp (hessianValue_continuous B S b)).neg.div
    (Complex.continuous_re.comp (scalarFourierValue_continuous S b)) hn).sub
    (continuous_const.div ((Complex.continuous_re.comp (scalarFourierValue_continuous S b)).pow 2)
      (fun x => pow_ne_zero 2 (hn x)))

private theorem scalarCorrection_pairing (B : Fin 3 → Fin 3 → ℝ) (S : Finset Index)
    (b : Index → ℂ) (hS : ∀ r, -r ∈ S ↔ r ∈ S) (hb : ∀ r ∈ S, conj (b r) = b (-r))
    (E : ℝ) (hn : ∀ x, (scalarFourierValue S b x).re ≠ 0) (v u : CellL2) :
    inner ℂ (fourierScalarL2Mul S b v)
        (potentialOperator (scalarCorrection B S b E) (scalarCorrection_bounded B S b E hn)
          (fourierScalarL2Mul S b u)) =
      -(inner ℂ v (scalarHessianCorrection B S b (fourierScalarL2Mul S b u))) -
        (E : ℂ) * inner ℂ v u := by
  simp only [L2.inner_def, ← integral_neg, ← integral_const_mul]
  have hI : Integrable (fun x => -inner ℂ (v x)
      ((scalarHessianCorrection B S b (fourierScalarL2Mul S b u)) x)) (volume : Measure Cell) :=
    (L2.integrable_inner (𝕜 := ℂ) v (scalarHessianCorrection B S b (fourierScalarL2Mul S b u))).neg
  rw [← integral_sub hI ((L2.integrable_inner (𝕜 := ℂ) v u).const_mul (E : ℂ))]
  apply integral_congr_ae
  filter_upwards [fourierScalarL2Mul_ae S b v, fourierScalarL2Mul_ae S b u,
    potentialOperator_ae (scalarCorrection B S b E) (scalarCorrection_bounded B S b E hn)
      (fourierScalarL2Mul S b u), hessianCorrection_ae B S b (fourierScalarL2Mul S b u)]
      with x hv hu hw hh
  change (fourierScalarL2Mul S b v) x = scalarFourierValue S b x * v x at hv
  change (fourierScalarL2Mul S b u) x = scalarFourierValue S b x * u x at hu
  simp only [hv, hw, hh, hu, RCLike.inner_apply, map_mul, scalarFourierValue_real S b hS hb x]
  have hf := Complex.conj_eq_iff_re.mp (scalarFourierValue_real S b hS hb x)
  have hne : scalarFourierValue S b x ≠ 0 := fun hz => hn x (by simp [hz])
  unfold scalarCorrection
  push_cast
  rw [hf, hessianValue_real B S b hS hb x]
  field_simp

/-- At each real phase, conductivity at energy E is equivalent to the
constant-tensor weak equation at zero with its bounded scalar correction. -/
theorem present_scalarFourier_iff_constantPotential (B : Fin 3 → Fin 3 → ℝ)
    (hB : ∀ i j, B i j = B j i) (S : Finset Index) (b : Index → ℂ)
    (hS : ∀ r, -r ∈ S ↔ r ∈ S) (hb : ∀ r ∈ S, conj (b r) = b (-r))
    (m : ℝ) (hm : 0 < m) (hpos : ∀ x, m ≤ (scalarFourierValue S b x).re)
    (A : Field) (hA : BoundedField A)
    (hscale : ∀ x i j, (A x i j : ℂ) = (B i j : ℂ) * scalarFourierValue S b x ^ 2)
    (E : ℝ) :
    ∃ W : CellL2 →L[ℂ] CellL2, ∀ k,
      Present A k E ↔ PresentWithPotential (constantTensor B hB).field W k 0 := by
  let hn : ∀ x, (scalarFourierValue S b x).re ≠ 0 := fun x => (hm.trans_le (hpos x)).ne'
  let W := potentialOperator (scalarCorrection B S b E) (scalarCorrection_bounded B S b E hn)
  refine ⟨W, fun k => ?_⟩
  let e := formGraphEquiv k
  let M := fourierScalarGraphMul k S b
  have hbij : Function.Bijective M := fourierScalarGraphMul_bijective k S b m hm hpos
  have hform (v u : formGraph k) :
      weakForm (constantTensor B hB).field (e (M v)) (e (M u)) +
        inner ℂ (e (M v)).val (W (e (M u)).val) =
      weakForm A (e v) (e u) - (E : ℂ) * inner ℂ (e v).val (e u).val := by
    rw [scalar_congruence_form B hB S b (scalarFourierValue_real S b hS hb)
      (scalarFourierValue_derivative_antiReal S b hS hb) A hA hscale k v u]
    change _ + inner ℂ (formGraphValue k (M v)) (W (formGraphValue k (M u))) = _
    rw [fourierScalarGraphMul_value, fourierScalarGraphMul_value,
      scalarCorrection_pairing B S b hS hb E hn]
    change _ = weakForm A (e v) (e u) -
      (E : ℂ) * inner ℂ (formGraphValue k v) (formGraphValue k u)
    ring
  have hval (u : formGraph k) : (e u).val ≠ 0 ↔ u ≠ 0 := by
    change formGraphValue k u ≠ 0 ↔ u ≠ 0
    exact not_congr ⟨formGraph_zero_of_value_zero k u, fun hz => hz ▸ (formGraphValue k).map_zero⟩
  have hM (u : formGraph k) : M u ≠ 0 ↔ u ≠ 0 := by
    exact not_congr ⟨fun hz => hbij.1 (hz.trans M.map_zero.symm), fun hz => hz ▸ M.map_zero⟩
  constructor
  · rintro ⟨u, hu, heq⟩
    obtain ⟨u, rfl⟩ := e.surjective u
    refine ⟨e (M u), (hval (M u)).2 ((hM u).2 ((hval u).1 hu)), ?_⟩
    intro v
    obtain ⟨v, rfl⟩ := e.surjective v
    obtain ⟨v, rfl⟩ := hbij.2 v
    rw [hform, heq, sub_self]
    simp
  · rintro ⟨u, hu, heq⟩
    obtain ⟨u, rfl⟩ := e.surjective u
    obtain ⟨u, rfl⟩ := hbij.2 u
    refine ⟨e u, (hval u).2 ((hM u).1 ((hval (M u)).1 hu)), ?_⟩
    intro v
    obtain ⟨v, rfl⟩ := e.surjective v
    apply sub_eq_zero.mp
    rw [← hform, heq]
    simp

/-- Scalar modulation omits every fixed energy in every nonempty open phase region. -/
theorem scalarFourier_omitted_in_open (B : Fin 3 → Fin 3 → ℝ)
    (hB : ∀ i j, B i j = B j i) (a : ℝ) (ha : 0 < a)
    (hell : RealElliptic (constantTensor B hB).field a) (S : Finset Index) (b : Index → ℂ)
    (hS : ∀ r, -r ∈ S ↔ r ∈ S) (hb : ∀ r ∈ S, conj (b r) = b (-r))
    (m : ℝ) (hm : 0 < m) (hpos : ∀ x, m ≤ (scalarFourierValue S b x).re)
    (A : Field) (hA : BoundedField A)
    (hscale : ∀ x i j, (A x i j : ℂ) = (B i j : ℂ) * scalarFourierValue S b x ^ 2)
    (E : ℝ) (U : Set Phase) (ho : IsOpen U) (hne : U.Nonempty) :
    ∃ k ∈ U, ¬ Present A k E := by
  obtain ⟨W, hW⟩ := present_scalarFourier_iff_constantPotential B hB S b hS hb m hm hpos A hA hscale E
  obtain ⟨k, hk, hmiss⟩ := constantTensor_potential_omitted_in_open B hB a ha hell W 0 U ho hne
  exact ⟨k, hk, fun h => hmiss ((hW k).mp h)⟩

theorem scalarFourier_noFlatOn_univ (B : Fin 3 → Fin 3 → ℝ)
    (hB : ∀ i j, B i j = B j i) (a : ℝ) (ha : 0 < a)
    (hell : RealElliptic (constantTensor B hB).field a) (S : Finset Index) (b : Index → ℂ)
    (hS : ∀ r, -r ∈ S ↔ r ∈ S) (hb : ∀ r ∈ S, conj (b r) = b (-r))
    (m : ℝ) (hm : 0 < m) (hpos : ∀ x, m ≤ (scalarFourierValue S b x).re)
    (A : Field) (hA : BoundedField A)
    (hscale : ∀ x i j, (A x i j : ℂ) = (B i j : ℂ) * scalarFourierValue S b x ^ 2) :
    NoFlatOn A univ := by
  intro E _
  obtain ⟨k, _, hk⟩ := scalarFourier_omitted_in_open B hB a ha hell S b hS hb m hm hpos A hA hscale
    E univ isOpen_univ univ_nonempty
  exact ⟨k, hk⟩

end PeriodicAcoustic
