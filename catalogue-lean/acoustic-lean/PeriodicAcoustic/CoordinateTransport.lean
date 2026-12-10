import PeriodicAcoustic.ScalarConductivityLimit

/-! Transport between real weak fibres by a volume-changing torus chart.
`F` maps source coordinates to target coordinates. The graph map pulls a
target function back to the source, including its Bloch phase factor. -/

noncomputable section

open MeasureTheory UnitAddTorus Set Filter
open scoped InnerProductSpace ComplexConjugate BigOperators

namespace PeriodicAcoustic

attribute [local instance] circleHaarMeasureSpace

/-- The data needed of a change of coordinates on a pair of real fibres.
`D x i j` is the j-th partial derivative of the i-th component of the chart.
The unimodular phase factor incorporates the Bloch trivializations. -/
structure FibreCoordinatePullback (F : Cell → Cell) (D : Field) (k q : Phase) where
  map : formGraph q ≃L[ℂ] formGraph k
  phase : Cell → ℂ
  phase_unit : ∀ᵐ x ∂(volume : Measure Cell), conj (phase x) * phase x = 1
  value_ae : ∀ u : formGraph q, ∀ᵐ x ∂(volume : Measure Cell),
    formGraphValue k (map u) x = phase x * formGraphValue q u (F x)
  grad_ae : ∀ (u : formGraph q) (p : Fin 3), ∀ᵐ x ∂(volume : Measure Cell),
    formGraphGrad k p (map u) x = phase x * ∑ i, (D x i p : ℂ) * formGraphGrad q i u (F x)

/-- Integration and principal-coefficient identities of a volume change.
`jac` is the absolute Jacobian in source coordinates and `density` its inverse
in target coordinates. -/
structure ConductivityChange (F : Cell → Cell) (D A C : Field) (jac density : Cell → ℝ) : Prop where
  integrate : ∀ g : Cell → ℂ, (∫ y, g y) = ∫ x, (jac x : ℂ) * g (F x)
  inverseJacobian : ∀ᵐ x ∂(volume : Measure Cell), jac x * density (F x) = 1
  matrix : ∀ᵐ x ∂(volume : Measure Cell), ∀ i j, jac x * C (F x) i j =
    ∑ p, ∑ r, D x i p * A x p r * D x j r

private theorem unit_inner {z : ℂ} (hz : conj z * z = 1) (a b : ℂ) :
    inner ℂ (z*a) (z*b) = inner ℂ a b := by
  simp only [RCLike.inner_apply, map_mul]
  calc
    _ = (b * conj a) * (conj z * z) := by ring
    _ = _ := by rw [hz, mul_one]

set_option maxHeartbeats 4000000 in
private theorem transformed_pair (F : Cell → Cell) (D A C : Field) (jac : Cell → ℝ)
    (x : Cell) {η : ℂ} (hη : conj η * η = 1)
    (hm : ∀ i j, jac x * C (F x) i j = ∑ p, ∑ r, D x i p * A x p r * D x j r)
    (v u : Fin 3 → ℂ) :
    pairing A x (fun p => η * ∑ i, (D x i p : ℂ)*v i) (fun r => η * ∑ j, (D x j r : ℂ)*u j) =
      (jac x : ℂ)*pairing C (F x) v u := by
  have hc (i j : Fin 3) : (jac x : ℂ)*(C (F x) i j : ℂ) =
      ∑ p, ∑ r, (D x i p : ℂ)*(A x p r : ℂ)*(D x j r : ℂ) := by exact_mod_cast hm i j
  simp only [pairing, unit_inner hη]
  conv_rhs => simp only [Finset.mul_sum]
  simp_rw [← mul_assoc (jac x : ℂ), hc]
  simp only [RCLike.inner_apply, map_sum, map_mul, Complex.conj_ofReal]
  simp only [Fin.sum_univ_three]
  ring

theorem ConductivityChange.weakForm_pullback {F : Cell → Cell} {D A C : Field}
    {jac density : Cell → ℝ} (h : ConductivityChange F D A C jac density)
    {k q : Phase} (P : FibreCoordinatePullback F D k q) (v u : formGraph q) :
    weakForm A (formGraphEquiv k (P.map v)) (formGraphEquiv k (P.map u)) =
      weakForm C (formGraphEquiv q v) (formGraphEquiv q u) := by
  unfold weakForm
  rw [h.integrate (fun y => pairing C y (fun i => (formGraphEquiv q v).grad i y)
    (fun j => (formGraphEquiv q u).grad j y))]
  apply integral_congr_ae
  filter_upwards [ae_all_iff.mpr (P.grad_ae v), ae_all_iff.mpr (P.grad_ae u),
    P.phase_unit, h.matrix] with x hv hu hz hm
  change pairing A x (fun i => formGraphGrad k i (P.map v) x) (fun j => formGraphGrad k j (P.map u) x) =
    (jac x : ℂ) * pairing C (F x) (fun i => formGraphGrad q i v (F x))
      (fun j => formGraphGrad q j u (F x))
  simp only [hv, hu]
  exact transformed_pair F D A C jac x hz hm _ _

theorem ConductivityChange.mass_pullback {F : Cell → Cell} {D A C : Field}
    {jac density : Cell → ℝ} (h : ConductivityChange F D A C jac density)
    {k q : Phase} (P : FibreCoordinatePullback F D k q) (hr : BoundedPotential density)
    (v u : formGraph q) :
    inner ℂ (formGraphValue k (P.map v)) (formGraphValue k (P.map u)) =
      inner ℂ (formGraphValue q v) (potentialOperator density hr (formGraphValue q u)) := by
  rw [inner_potentialOperator, h.integrate, L2.inner_def]
  apply integral_congr_ae
  filter_upwards [P.value_ae v, P.value_ae u, P.phase_unit, h.inverseJacobian] with x hv hu hη hj
  simp only [hv, hu, unit_inner hη, RCLike.inner_apply]
  have hc : (jac x : ℂ)*(density (F x) : ℂ) = 1 := by exact_mod_cast hj
  linear_combination -(formGraphValue q u (F x) * conj (formGraphValue q v (F x))) * hc

/-- An ordinary-mass eigenvalue in the source corresponds exactly to the
target equation with the inverse Jacobian as mass density. -/
theorem ConductivityChange.present_iff_weighted {F : Cell → Cell} {D A C : Field}
    {jac density : Cell → ℝ} (h : ConductivityChange F D A C jac density)
    {k q : Phase} (P : FibreCoordinatePullback F D k q) (hr : BoundedPotential density) (E : ℝ) :
    Present A k E ↔ PresentWithPotential C (-(E : ℂ) • potentialOperator density hr) q 0 := by
  rw [← presentWithPotential_zero]
  apply potential_present_congr A C k q E 0 _ P.map.symm.toContinuousLinearMap P.map.symm.bijective
  intro v u
  let v' := P.map.symm v
  let u' := P.map.symm u
  have hw := h.weakForm_pullback P v' u'
  have hmass := h.mass_pullback P hr v' u'
  simp only [v', u', P.map.apply_symm_apply] at hw hmass
  change weakForm C (formGraphEquiv q (P.map.symm v)) (formGraphEquiv q (P.map.symm u)) +
    inner ℂ (formGraphValue q (P.map.symm v)) ((-(E : ℂ) • potentialOperator density hr)
      (formGraphValue q (P.map.symm u))) = _
  rw [← hw, hmass]
  simp only [smul_apply, inner_smul_right, zero_apply, inner_zero_right,
    add_zero, neg_mul, sub_eq_add_neg]

/-- An open change of phase coordinates accommodates a different marking
of the target period lattice. -/
theorem ConductivityChange.scalar_omitted_in_open_of_phase_map {ι : Type*} {l : Filter ι} [l.NeBot]
    {B : Fin 3 → Fin 3 → ℝ} {f : Cell → ℝ} (p : ScalarMultiplierApproximation l B f)
    (hB : ∀ i j, B i j = B j i) (m : ℝ) (hm : 0 < m) (hf : ∀ᵐ x ∂(volume : Measure Cell), m ≤ f x)
    {F : Cell → Cell} {D A C : Field} {jac density : Cell → ℝ} (h : ConductivityChange F D A C jac density)
    (hr : BoundedPotential density) (phaseMap : Phase → Phase) (hopen : IsOpenMap phaseMap)
    (P : ∀ k, FibreCoordinatePullback F D k (phaseMap k))
    (hC : BoundedField C) (hs : ∀ x i j, C x i j = B i j * f x ^ 2)
    (a : ℝ) (ha : 0 < a) (hell : RealElliptic (constantTensor B hB).field a)
    (E : ℝ) (U : Set Phase) (ho : IsOpen U) (hne : U.Nonempty) :
    ∃ k ∈ U, ¬ Present A k E := by
  obtain ⟨q, ⟨k, hk, rfl⟩, he⟩ := p.perturbed_omitted_in_open hB m hm hf C hC hs a ha hell
    (-(E : ℂ) • potentialOperator density hr) 0 (phaseMap '' U) (hopen U ho) (hne.image phaseMap)
  exact ⟨k, hk, fun hu => he ((h.present_iff_weighted (P k) hr E).mp hu)⟩

/-- The coordinate and scalar data give omission in every open phase
region in the original marking. -/
theorem ConductivityChange.scalar_omitted_in_open {ι : Type*} {l : Filter ι} [l.NeBot]
    {B : Fin 3 → Fin 3 → ℝ} {f : Cell → ℝ} (p : ScalarMultiplierApproximation l B f)
    (hB : ∀ i j, B i j = B j i) (m : ℝ) (hm : 0 < m) (hf : ∀ᵐ x ∂(volume : Measure Cell), m ≤ f x)
    {F : Cell → Cell} {D A C : Field} {jac density : Cell → ℝ} (h : ConductivityChange F D A C jac density)
    (hr : BoundedPotential density) (P : ∀ k, FibreCoordinatePullback F D k k)
    (hC : BoundedField C) (hs : ∀ x i j, C x i j = B i j * f x ^ 2)
    (a : ℝ) (ha : 0 < a) (hell : RealElliptic (constantTensor B hB).field a)
    (E : ℝ) (U : Set Phase) (ho : IsOpen U) (hne : U.Nonempty) :
    ∃ k ∈ U, ¬ Present A k E :=
  h.scalar_omitted_in_open_of_phase_map p hB m hm hf hr id (fun V hV => by simpa using hV)
    P hC hs a ha hell E U ho hne

end PeriodicAcoustic
