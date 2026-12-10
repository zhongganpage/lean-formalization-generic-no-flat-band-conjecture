import PeriodicAcoustic.EtaSchurRectangles
import PeriodicAcoustic.RationalSchurSearch

/-! Exact Fourier data for a Schur certificate of an amplitude–energy box
of the literal unmatched tensor. The exterior chart and finite trials are
shared by the midpoint and all corners. -/

open Set Matrix ContinuousLinearMap UnitAddTorus
open scoped BigOperators Matrix

namespace PeriodicAcoustic.Inertia.R159

attribute [local instance] circleHaarMeasureSpace

open RationalTrigTensor ComplexResidual

/-- Four upper bounds for each residual and for the effective deviation,
with the effective lower bound taken at the midpoint. -/
structure EtaSchurRectangleWitness (S : Finset Index) where
  cubeRadius : ℕ
  phaseBound : ℚ
  left : Fin 4 → GaussianGramWitness S
  right : Fin 4 → GaussianGramWitness S
  midpoint : GaussianGramWitness S
  deviation : Fin 4 → GaussianGramWitness S

/-- Raw encodable rectangle data. The real phase uses zero imaginary shift,
and `cap` permits a single exterior chart on any smaller energy interval. -/
structure EtaSchurRectangleData where
  box : EtaRationalRectangle
  floor : ℚ
  cap : ℚ
  retained : Finset Index
  exterior : Finset Index
  trial : SchurTrial retained exterior
  witness : EtaSchurRectangleWitness retained

private instance : Encodable EtaRationalRectangle :=
  Encodable.ofLeftInverse
    (fun c => (c.amplitudeLo, c.amplitudeHi, c.energyLo, c.energyHi, c.phase))
    (fun p : ℚ × ℚ × ℚ × ℚ × (Fin 3 → ℚ) =>
      let ⟨al, ar, el, er, q⟩ := p
      ⟨al, ar, el, er, q⟩)
    (fun ⟨_, _, _, _, _⟩ => rfl)

private instance (S : Finset Index) : Encodable (EtaSchurRectangleWitness S) :=
  letI : Encodable (GaussianGramWitness S) := gaussianGramWitnessEncodable
  let G := GaussianGramWitness S
  Encodable.ofLeftInverse (fun c => (c.cubeRadius, c.phaseBound, c.left, c.right, c.midpoint, c.deviation))
    (fun p : ℕ × ℚ × (Fin 4 → G) × (Fin 4 → G) × G × (Fin 4 → G) =>
      let ⟨radius, bound, left, right, mid, delta⟩ := p
      ⟨radius, bound, left, right, mid, delta⟩)
    (fun ⟨_, _, _, _, _, _⟩ => rfl)

private instance (S F : Finset Index) : Encodable (SchurTrial S F) := schurTrialEncodable S F

namespace EtaSchurRectangleData

instance : Encodable EtaSchurRectangleData :=
  Encodable.ofLeftInverse (fun c => (c.box, c.floor, c.cap, ⟨c.retained,c.exterior,c.trial,c.witness⟩))
    (fun p : EtaRationalRectangle × ℚ × ℚ ×
        (Σ S F : Finset Index, SchurTrial S F × EtaSchurRectangleWitness S) =>
      let (rect, a, cap, ⟨S,F,X,w⟩) := p
      ⟨rect, a, cap, S, F, X, w⟩)
    (fun ⟨_, _, _, _, _, _, _⟩ => rfl)

/-- Enumerate lower/lower, lower/upper, upper/lower, upper/upper. -/
def corner (c : EtaSchurRectangleData) (i : Fin 4) : ℚ × ℚ :=
  ![(c.box.amplitudeLo,c.box.energyLo), (c.box.amplitudeLo,c.box.energyHi),
    (c.box.amplitudeHi,c.box.energyLo), (c.box.amplitudeHi,c.box.energyHi)] i

def midpoint (c : EtaSchurRectangleData) : ℚ × ℚ :=
  ((c.box.amplitudeLo+c.box.amplitudeHi)/2, (c.box.energyLo+c.box.energyHi)/2)

def q (c : EtaSchurRectangleData) : Fin 3 → GaussianRat := fun j => QuadraticAlgebra.C (c.box.phase j)

def weight (c : EtaSchurRectangleData) (n : Index) : ℚ :=
  rationalSharpExteriorWeight c.floor 0 c.cap c.box.phase (fun _ => 0) n

def cornerMax {α : Type*} [LinearOrder α] (f : Fin 4 → α) : α :=
  max (max (f 0) (f 1)) (max (f 2) (f 3))

theorem le_cornerMax {α : Type*} [LinearOrder α] (f : Fin 4 → α) (i : Fin 4) : f i ≤ cornerMax f := by
  fin_cases i
  · exact (le_max_left _ _).trans (le_max_left _ _)
  · exact (le_max_right _ _).trans (le_max_left _ _)
  · exact (le_max_left _ _).trans (le_max_right _ _)
  · exact (le_max_right _ _).trans (le_max_right _ _)

theorem cornerMax_le {α : Type*} [LinearOrder α] (f : Fin 4 → α) {u : α} (h : ∀ i, f i ≤ u) :
    cornerMax f ≤ u := max_le (max_le (h 0) (h 1)) (max_le (h 2) (h 3))

@[simp] theorem cornerMax_const {α : Type*} [LinearOrder α] (u : α) : cornerMax (fun _ => u) = u := by
  simp [cornerMax]

def leftBound (c : EtaSchurRectangleData) : ℚ := cornerMax fun i => (c.witness.left i).bound
def rightBound (c : EtaSchurRectangleData) : ℚ := cornerMax fun i => (c.witness.right i).bound
def deviationBound (c : EtaSchurRectangleData) : ℚ := cornerMax fun i => (c.witness.deviation i).bound

def effectiveAt (c : EtaSchurRectangleData) (η e : ℚ) : Matrix c.retained c.retained GaussianRat :=
  (etaRationalTensor η).trialSchurMatrix c.q e c.trial

def floorPass (c : EtaSchurRectangleData) : Bool :=
  rationalExteriorFloorPasses c.floor 0 c.cap c.box.phase (fun _ => 0) c.retained
    c.witness.cubeRadius c.witness.phaseBound

def leftPass (c : EtaSchurRectangleData) (i : Fin 4) : Bool :=
  let A := etaRationalTensor (c.corner i).1
  let G := A.schurExteriorRows c.retained c.exterior
  (c.witness.left i).passesUpper (A.leftSchurResidual c.q (c.corner i).2 c.trial G)ᴴ
    (fun _ => 1) (fun n : G => (c.weight n.1)⁻¹)

def rightPass (c : EtaSchurRectangleData) (i : Fin 4) : Bool :=
  let A := etaRationalTensor (c.corner i).1
  let G := A.schurExteriorRows c.retained c.exterior
  (c.witness.right i).passesUpper (A.rightSchurResidual c.q (c.corner i).2 c.trial G)
    (fun _ => 1) (fun n : G => (c.weight n.1)⁻¹)

def midpointPass (c : EtaSchurRectangleData) : Bool :=
  c.witness.midpoint.passesLower (c.effectiveAt c.midpoint.1 c.midpoint.2) (fun _ => 1) (fun _ => 1)

def deviationPass (c : EtaSchurRectangleData) (i : Fin 4) : Bool :=
  (c.witness.deviation i).passesUpper
    (c.effectiveAt (c.corner i).1 (c.corner i).2 - c.effectiveAt c.midpoint.1 c.midpoint.2)
    (fun _ => 1) (fun _ => 1)

abbrev BoundsValid (c : EtaSchurRectangleData) : Prop :=
  Disjoint c.exterior c.retained ∧ c.box.amplitudeLo ≤ c.box.amplitudeHi ∧ c.box.energyLo ≤ c.box.energyHi ∧
  c.box.energyHi ≤ c.cap ∧ 0 < c.floor ∧ c.floor ≤ min (1/50) (1-max |c.box.amplitudeLo| |c.box.amplitudeHi|)

abbrev HasMargin (c : EtaSchurRectangleData) : Prop :=
  c.leftBound * c.rightBound < c.witness.midpoint.bound - c.deviationBound

def Passes (c : EtaSchurRectangleData) : Prop :=
  c.BoundsValid ∧ c.floorPass = true ∧ c.midpointPass = true ∧
    (∀ i, c.leftPass i = true ∧ c.rightPass i = true ∧ c.deviationPass i = true) ∧ c.HasMargin

/-- Verify all matrix witnesses using only Gaussian-rational operations. -/
def check (c : EtaSchurRectangleData) : Bool :=
  decide c.BoundsValid && c.floorPass && c.midpointPass &&
    decide (∀ i, c.leftPass i = true ∧ c.rightPass i = true ∧ c.deviationPass i = true) && decide c.HasMargin

theorem check_iff (c : EtaSchurRectangleData) : c.check = true ↔ c.Passes := by
  simp only [check, Passes, Bool.and_eq_true, decide_eq_true_eq, and_assoc]

theorem weight_pos (c : EtaSchurRectangleData) (h : c.floorPass = true) (n : Index) (hn : n ∉ c.retained) :
    0 < c.weight n := (rationalExteriorFloorPasses_sound _ _ _ _ _ _ _ _ h).2 n hn

theorem elliptic_of_boundsValid (c : EtaSchurRectangleData) (h : c.BoundsValid)
    {η : ℝ} (hη : η ∈ c.box.amplitudeInterval) : |η| < 1 ∧ RealElliptic (etaField η) (c.floor : ℝ) := by
  obtain ⟨_,_,_,_,hpos,hfloor⟩ := h
  have hf : (0 : ℝ) < c.floor := by exact_mod_cast hpos
  have hlo : (c.floor : ℝ) ≤ (1/50 : ℝ) := by
    have hq : (c.floor : ℝ) ≤ ((1/50 : ℚ) : ℝ) := Rat.cast_le.mpr (le_min_iff.mp hfloor).1
    push_cast at hq
    exact hq
  have hhi : (c.floor : ℝ) ≤ 1-max |(c.box.amplitudeLo : ℝ)| |(c.box.amplitudeHi : ℝ)| := by
    exact_mod_cast (le_min_iff.mp hfloor).2
  have habs : |η| ≤ max |(c.box.amplitudeLo : ℝ)| |(c.box.amplitudeHi : ℝ)| := by
    rw [abs_le]
    exact ⟨(neg_le_neg (le_max_left _ _)).trans ((neg_abs_le _).trans hη.1),
      hη.2.trans ((le_abs_self _).trans (le_max_right _ _))⟩
  have hc : (c.floor : ℝ) ≤ 1-|η| := hhi.trans (sub_le_sub_left habs _)
  exact ⟨sub_pos.mp (hf.trans_le hc),fun x v =>
    (mul_le_mul_of_nonneg_right (le_min hlo hc) (Finset.sum_nonneg fun _ _ => sq_nonneg _)).trans
      (etaField_elliptic η x v)⟩

end EtaSchurRectangleData

noncomputable section

section effectiveDifference

variable (A₁ A₀ : RationalTrigTensor) (q : Fin 3 → GaussianRat) (e₁ e₀ : ℚ) {S F : Finset Index}
  (X : SchurTrial S F) (hFS : Disjoint F S) (W : ComparableFourierWeight)

/-- Changing coefficients and energy together changes the physical effective
matrix by the same exact dimensionless difference, scaled by `4π²`. -/
theorem physicalTrialEffective_sub_norm (v : EuclideanSpace ℂ S) :
    ‖(A₁.physicalTrialEffective q e₁ X hFS W - A₀.physicalTrialEffective q e₀ X hFS W) v‖ =
      fourierEnergyUnit * Inertia.complexWeightedNorm (fun _ : S => 1)
        (GaussianRat.complexMatrix (A₁.trialSchurMatrix q e₁ X - A₀.trialSchurMatrix q e₀ X) *ᵥ v.ofLp) := by
  apply norm_lowRows_eq_scaledWeightedNorm
  intro n
  change A₁.physicalTrialEffective q e₁ X hFS W v n - A₀.physicalTrialEffective q e₀ X hFS W v n = _
  rw [A₁.physicalTrialSchurRow q e₁ X hFS W v n, A₀.physicalTrialSchurRow q e₀ X hFS W v n]
  simp [GaussianRat.complexMatrix, Matrix.map_sub, Matrix.sub_mulVec, mul_sub]

theorem physicalTrialEffective_sub_opNorm_le_of_gram (g : GaussianGramWitness S)
    (h : g.passesUpper (A₁.trialSchurMatrix q e₁ X - A₀.trialSchurMatrix q e₀ X)
      (fun _ => 1) (fun _ => 1) = true) :
    ‖A₁.physicalTrialEffective q e₁ X hFS W - A₀.physicalTrialEffective q e₀ X hFS W‖ ≤
      fourierEnergyUnit * (g.bound : ℝ) := by
  have hg : (0 : ℝ) ≤ g.bound := by exact_mod_cast g.bound_nonneg_of_passesUpper _ _ _ h
  apply opNorm_le_bound _ (mul_nonneg fourierEnergyUnit_pos.le hg)
  intro v
  rw [physicalTrialEffective_sub_norm A₁ A₀ q e₁ e₀ X hFS W,
    norm_euclidean_eq_complexWeightedNorm_one, mul_assoc]
  exact mul_le_mul_of_nonneg_left (g.upper_sound _ _ _ (fun _ => zero_le_one) (fun _ => zero_le_one) h v.ofLp)
    fourierEnergyUnit_pos.le

/-- Every valid rational upper bound on the physical defect of the effective
matrix admits a finite exact Gram witness. -/
theorem exists_effectiveDifferenceGram_of_opNorm_le (r : ℚ) (hr : 0 ≤ r)
    (h : ‖A₁.physicalTrialEffective q e₁ X hFS W - A₀.physicalTrialEffective q e₀ X hFS W‖ ≤
      fourierEnergyUnit * (r : ℝ)) :
    ∃ g : GaussianGramWitness S, g.bound = r ∧
      g.passesUpper (A₁.trialSchurMatrix q e₁ X - A₀.trialSchurMatrix q e₀ X)
        (fun _ => 1) (fun _ => 1) = true := by
  apply GaussianGramWitness.exists_passesUpper _ _ _ r hr (fun _ => zero_le_one) (fun _ => zero_le_one)
  intro x
  let v : EuclideanSpace ℂ S := WithLp.toLp 2 x
  let T := A₁.physicalTrialEffective q e₁ X hFS W - A₀.physicalTrialEffective q e₀ X hFS W
  have hV := (T.le_opNorm v).trans (mul_le_mul_of_nonneg_right h (norm_nonneg v))
  change ‖(A₁.physicalTrialEffective q e₁ X hFS W - A₀.physicalTrialEffective q e₀ X hFS W) v‖ ≤ _ at hV
  rw [physicalTrialEffective_sub_norm A₁ A₀ q e₁ e₀ X hFS W,
    norm_euclidean_eq_complexWeightedNorm_one, mul_assoc] at hV
  exact (mul_le_mul_iff_right₀ fourierEnergyUnit_pos).mp hV

end effectiveDifference

namespace EtaSchurRectangleData

theorem q_eq_realPhase (c : EtaSchurRectangleData) :
    rationalPhysicalComplexPhase c.q = phaseWithImaginaryPart (normalizedRationalRealPhase c.box.phase) 0 := by
  rw [rationalPhysicalComplexPhase_eq_split]
  congr 1
  ext j
  simp [q, physicalPhase]

theorem sharp_weight_eq (c : EtaSchurRectangleData) (n : Index) :
    sharpExteriorFourierWeight (c.floor : ℝ) (normalizedRationalRealPhase c.box.phase) 0
      (fourierEnergyUnit * (c.cap : ℝ)) n = fourierEnergyUnit * (c.weight n : ℝ) := by
  simpa only [Rat.cast_zero, zero_mul, normalizedRationalRealPhase, weight] using
    rationalSharpExteriorWeight_eq_physical c.floor 0 c.cap c.box.phase (fun _ => 0) n

theorem exists_common_chart (c : EtaSchurRectangleData) (h : c.floorPass = true) :
    ∃ W : ComparableFourierWeight, ∀ n ∉ c.retained, W.weight n =
      sharpExteriorFourierWeight (c.floor : ℝ) (normalizedRationalRealPhase c.box.phase) 0
        (fourierEnergyUnit * (c.cap : ℝ)) n := by
  have ha : 0 < c.floor := (rationalExteriorFloorPasses_sound _ _ _ _ _ _ _ _ h).1
  refine exists_comparable_sharpExteriorWeight (by exact_mod_cast ha) _ _ _ _ (fun n hn => ?_)
  rw [c.sharp_weight_eq]
  exact mul_pos fourierEnergyUnit_pos (by exact_mod_cast c.weight_pos h n hn)

variable (c : EtaSchurRectangleData) (hFS : Disjoint c.exterior c.retained) (W : ComparableFourierWeight)

theorem physical_midpoint_lower (h : c.midpointPass = true) (v : EuclideanSpace ℂ c.retained) :
    (fourierEnergyUnit * (c.witness.midpoint.bound : ℝ)) * ‖v‖ ≤
      ‖(etaRationalTensor c.midpoint.1).physicalTrialEffective c.q c.midpoint.2 c.trial hFS W v‖ :=
  (etaRationalTensor c.midpoint.1).physicalTrialSchur_lower_of_gram c.q c.midpoint.2 c.trial hFS W
    c.witness.midpoint h v

theorem physical_deviation_corner_upper (i : Fin 4) (h : c.deviationPass i = true) :
    ‖(etaRationalTensor (c.corner i).1).physicalTrialEffective c.q (c.corner i).2 c.trial hFS W -
      (etaRationalTensor c.midpoint.1).physicalTrialEffective c.q c.midpoint.2 c.trial hFS W‖ ≤
      fourierEnergyUnit * (c.deviationBound : ℝ) := by
  have hi : (c.witness.deviation i).bound ≤ c.deviationBound := le_cornerMax (fun j => (c.witness.deviation j).bound) i
  exact (physicalTrialEffective_sub_opNorm_le_of_gram _ _ _ _ _ _ _ _ _ h).trans
    (mul_le_mul_of_nonneg_left (by exact_mod_cast hi) fourierEnergyUnit_pos.le)

variable (hfloor : c.floorPass = true)
  (hW : ∀ n ∉ c.retained, W.weight n = fourierEnergyUnit * (c.weight n : ℝ))

include hfloor hW

theorem physical_left_corner_upper (i : Fin 4) (h : c.leftPass i = true) :
    ‖(etaRationalTensor (c.corner i).1).physicalLeftResidual c.q (c.corner i).2 c.trial hFS W‖ ≤
      Real.sqrt fourierEnergyUnit * (c.leftBound : ℝ) := by
  let A := etaRationalTensor (c.corner i).1
  let G := A.schurExteriorRows c.retained c.exterior
  have hret (n : G) : n.1 ∉ c.retained := (Finset.mem_sdiff.mp n.2).2
  have hi : (c.witness.left i).bound ≤ c.leftBound := le_cornerMax (fun j => (c.witness.left j).bound) i
  exact (A.physicalLeftResidual_opNorm_le c.q (c.corner i).2 c.trial hFS W (fun n => c.weight n.1)
    (fun n => c.weight_pos hfloor n.1 (hret n)) (fun n => hW n.1 (hret n)) (c.witness.left i) h).trans
    (mul_le_mul_of_nonneg_left (by exact_mod_cast hi) (Real.sqrt_nonneg _))

theorem physical_right_corner_upper (i : Fin 4) (h : c.rightPass i = true) :
    ‖(etaRationalTensor (c.corner i).1).physicalRightResidual c.q (c.corner i).2 c.trial hFS W‖ ≤
      Real.sqrt fourierEnergyUnit * (c.rightBound : ℝ) := by
  let A := etaRationalTensor (c.corner i).1
  let G := A.schurExteriorRows c.retained c.exterior
  have hret (n : G) : n.1 ∉ c.retained := (Finset.mem_sdiff.mp n.2).2
  have hi : (c.witness.right i).bound ≤ c.rightBound := le_cornerMax (fun j => (c.witness.right j).bound) i
  exact (A.physicalRightResidual_opNorm_le c.q (c.corner i).2 c.trial hFS W (fun n => c.weight n.1)
    (fun n => c.weight_pos hfloor n.1 (hret n)) (fun n => hW n.1 (hret n)) (c.witness.right i) h).trans
    (mul_le_mul_of_nonneg_left (by exact_mod_cast hi) (Real.sqrt_nonneg _))

end EtaSchurRectangleData

private theorem congr_on_boundedField {T : Type*} (f : (A : Field) → BoundedField A → T)
    {A B : Field} (h : A = B) (hA : BoundedField A) (hB : BoundedField B) : f A hA = f B hB := by
  subst B
  rfl

section literalTransfer

variable (η : ℚ) (q : Fin 3 → GaussianRat) (e : ℚ) {S F : Finset Index}
  (X : SchurTrial S F) (hFS : Disjoint F S) (W : ComparableFourierWeight)

theorem etaRational_physicalRight_eq_literal :
    (etaRationalTensor η).physicalRightResidual q e X hFS W =
      massWeightedRightResidualOfRaw (etaField η) (etaField_bounded η) (fourierEnergyUnit * (e : ℝ))
        (rationalPhysicalComplexPhase q) S W (X.rawRight hFS) :=
  congr_on_boundedField
    (fun A hA => massWeightedRightResidualOfRaw A hA (fourierEnergyUnit * (e : ℝ))
      (rationalPhysicalComplexPhase q) S W (X.rawRight hFS)) (etaRationalTensor_field_eq η) _ _

theorem etaRational_physicalLeft_eq_literal :
    (etaRationalTensor η).physicalLeftResidual q e X hFS W =
      massWeightedLeftResidualOfRaw (etaField η) (etaField_bounded η) (fourierEnergyUnit * (e : ℝ))
        (rationalPhysicalComplexPhase q) S W (X.rawLeftAdjoint hFS) :=
  congr_on_boundedField
    (fun A hA => massWeightedLeftResidualOfRaw A hA (fourierEnergyUnit * (e : ℝ))
      (rationalPhysicalComplexPhase q) S W (X.rawLeftAdjoint hFS)) (etaRationalTensor_field_eq η) _ _

theorem etaRational_physicalEffective_eq_literal :
    (etaRationalTensor η).physicalTrialEffective q e X hFS W =
      massWeightedTrialEffectiveOfRaw (etaField η) (etaField_bounded η) (fourierEnergyUnit * (e : ℝ))
        (rationalPhysicalComplexPhase q) S W (X.rawRight hFS) (X.rawLeftAdjoint hFS) :=
  congr_on_boundedField
    (fun A hA => massWeightedTrialEffectiveOfRaw A hA (fourierEnergyUnit * (e : ℝ))
      (rationalPhysicalComplexPhase q) S W (X.rawRight hFS) (X.rawLeftAdjoint hFS)) (etaRationalTensor_field_eq η) _ _

end literalTransfer

end

end PeriodicAcoustic.Inertia.R159
