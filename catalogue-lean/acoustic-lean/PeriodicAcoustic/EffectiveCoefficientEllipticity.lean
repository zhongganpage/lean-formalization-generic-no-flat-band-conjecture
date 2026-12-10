import PeriodicAcoustic.Class120LiteralRandomness
import PeriodicAcoustic.UniformApproximationExceptionComputation

/-! Enumerate compact rational coefficient boxes with a certified positive
ellipticity floor, independently of all spectral tests. -/

noncomputable section

open Encodable MeasureTheory Set UnitAddTorus
open scoped Topology

namespace PeriodicAcoustic.EffectiveCoefficients

open Inertia.R159 RationalTrigTensor UniformAffineChecker UniformAffineChecker.RationalTensorEllipticGrid

attribute [local instance] circleHaarMeasureSpace UniformAffineCover.rationalPrimcodable

/-- Coordinate triples, proposed rational floor, and spatial grid size.
The coordinate order is lower endpoint, reference, upper endpoint. -/
abbrev EllipticBox (n : ℕ) := List.Vector (ℚ × ℚ × ℚ) n × ℚ × ℕ

variable {n : ℕ}

def EllipticBox.lower (b : EllipticBox n) (i : Fin n) : ℚ := (b.1.get i).1

def EllipticBox.center (b : EllipticBox n) (i : Fin n) : ℚ := (b.1.get i).2.1

def EllipticBox.upper (b : EllipticBox n) (i : Fin n) : ℚ := (b.1.get i).2.2

/-- Construct a typed ellipticity box. No energy or phase is supplied. -/
def EllipticBox.ofBounds (l u q : Fin n → ℚ) (a : ℚ) (N : ℕ) : EllipticBox n :=
  (List.Vector.ofFn (fun i => (l i,q i,u i)),a,N)

@[simp] theorem ellipticBox_ofBounds_lower (l u q : Fin n → ℚ) (a : ℚ) (N : ℕ) :
    (EllipticBox.ofBounds l u q a N).lower = l := by
  funext i
  simp [EllipticBox.ofBounds,EllipticBox.lower]

@[simp] theorem ellipticBox_ofBounds_center (l u q : Fin n → ℚ) (a : ℚ) (N : ℕ) :
    (EllipticBox.ofBounds l u q a N).center = q := by
  funext i
  simp [EllipticBox.ofBounds,EllipticBox.center]

@[simp] theorem ellipticBox_ofBounds_upper (l u q : Fin n → ℚ) (a : ℚ) (N : ℕ) :
    (EllipticBox.ofBounds l u q a N).upper = u := by
  funext i
  simp [EllipticBox.ofBounds,EllipticBox.upper]

/-- The exact finite grid check with a strictly positive proposed floor. -/
def ellipticBoxPass (ex : CoordinateBoxExecutableName n) (b : EllipticBox n) : Bool :=
  ratLtCode (encode (0 : ℚ)) (encode b.2.1) &&
    tensorApproximationFloorCode (ex.referenceCode (List.ofFn fun i => encode (b.center i)),
      encode b.2.1,ex.radiusCode (encodeCoordinateWords b.lower b.upper b.center),b.2.2)

theorem ellipticBoxPass_iff (ex : CoordinateBoxExecutableName n) (b : EllipticBox n) :
    ellipticBoxPass ex b = true ↔
      0 < b.2.1 ∧ tensorApproximationFloorCode
        (encodeTensorCoefficients (ex.reference b.center),encode b.2.1,
          encode (ex.radius b.lower b.upper b.center),b.2.2) = true := by
  simp only [ellipticBoxPass,ex.referenceCode_correct,ex.radiusCode_correct,
    ratLtCode_encode,Bool.and_eq_true,decide_eq_true_eq]

private theorem computable_boxCoord (i : Fin n) :
    Computable (fun b : EllipticBox n => b.1.get i) :=
  Computable.vector_get.comp Computable.fst (Computable.const i)

theorem computable_ellipticBoxPass (ex : CoordinateBoxExecutableName n) :
    Computable (ellipticBoxPass ex) := by
  let X := EllipticBox n
  have ha : Computable (fun b : X => encode b.2.1) :=
    Computable.encode.comp (Computable.fst.comp Computable.snd)
  have hN : Computable (fun b : X => b.2.2) := Computable.snd.comp Computable.snd
  have hcs : Computable (fun b : X => List.ofFn (fun i => encode (b.center i))) :=
    Computable.list_ofFn (fun i => Computable.encode.comp
      (Computable.fst.comp (Computable.snd.comp (computable_boxCoord i))))
  have hwords : Computable (fun b : X => encodeCoordinateWords b.lower b.upper b.center) := by
    apply Computable.list_ofFn
    intro i
    have hc := computable_boxCoord i
    exact (Computable.encode.comp (Computable.fst.comp hc)).pair
      ((Computable.encode.comp (Computable.fst.comp (Computable.snd.comp hc))).pair
        (Computable.encode.comp (Computable.snd.comp (Computable.snd.comp hc))))
  have hinput := (ex.referenceCode_computable.comp hcs).pair
    (ha.pair ((ex.radiusCode_computable.comp hwords).pair hN))
  exact Primrec.and.to_comp.comp (primrec_ratLtCode.to_comp.comp (Computable.const _) ha)
    (primrec_tensorApproximationFloorCode.to_comp.comp hinput)

/-- The exact open interior of a labelled coordinate box, as rational cuts. -/
def ellipticBoxRegion (b : EllipticBox n) : List (Cut n) :=
  (List.ofFn fun i => (i,true,encode (b.lower i))) ++
    (List.ofFn fun i => (i,false,encode (b.upper i)))

theorem computable_ellipticBoxRegion : Computable (ellipticBoxRegion (n := n)) := by
  apply Computable.list_append.comp
  · apply Computable.list_ofFn
    intro i
    exact (Computable.const i).pair ((Computable.const true).pair
      (Computable.encode.comp (Computable.fst.comp (computable_boxCoord i))))
  · apply Computable.list_ofFn
    intro i
    exact (Computable.const i).pair ((Computable.const false).pair
      (Computable.encode.comp (Computable.snd.comp (Computable.snd.comp (computable_boxCoord i)))))

theorem mem_ellipticBoxRegion_iff (b : EllipticBox n) (v : Fin n → ℝ) :
    v ∈ openRegion (ellipticBoxRegion b) ↔
      ∀ i, (b.lower i : ℝ) < v i ∧ v i < (b.upper i : ℝ) := by
  change (∀ c ∈ ellipticBoxRegion b, Cut.holds c v) ↔ _
  constructor
  · intro h i
    have hL := h (i,true,encode (b.lower i))
      (List.mem_append_left _ (List.mem_ofFn.mpr ⟨i,rfl⟩))
    have hU := h (i,false,encode (b.upper i))
      (List.mem_append_right _ (List.mem_ofFn.mpr ⟨i,rfl⟩))
    exact ⟨by simpa [Cut.holds,encodek] using hL,by simpa [Cut.holds,encodek] using hU⟩
  · intro h c hc
    rcases List.mem_append.mp hc with hl | hu
    · obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hl
      simpa [Cut.holds,encodek] using (h i).1
    · obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hu
      simpa [Cut.holds,encodek] using (h i).2

private theorem pointwise_error (A B : Field) (δ : ℝ)
    (hA : ∀ i j, Continuous (fun x => A x i j)) (hB : ∀ i j, Continuous (fun x => B x i j))
    (hAB : EntrywiseUniformError A B δ) (x : Cell) (i j : Fin 3) :
    |A x i j-B x i j| ≤ δ := by
  let _ : (volume : Measure UnitAddCircle).IsOpenPosMeasure :=
    inferInstanceAs (AddCircle.haarAddCircle : Measure UnitAddCircle).IsOpenPosMeasure
  let _ : IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
    inferInstanceAs (IsProbabilityMeasure (AddCircle.haarAddCircle : Measure UnitAddCircle))
  let S : Set Cell := {x | |A x i j-B x i j| ≤ δ}
  have hS : IsClosed S := isClosed_le ((hA i j).sub (hB i j)).abs continuous_const
  have hd : Dense S := (volume : Measure Cell).dense_of_ae (hAB i j)
  change x ∈ S
  rw [← hS.closure_eq,hd.closure_eq]
  exact mem_univ x

variable (ex : CoordinateBoxExecutableName n) (A : (Fin n → ℝ) → Field)
variable (hcont : ∀ v i j, Continuous (fun x => A v x i j))
variable (herr : ∀ l u q v, v ∈ closedBox l u →
  EntrywiseUniformError (A v) (ex.reference q).toTrig.field (ex.radius l u q : ℝ))

include hcont herr in
/-- Every coefficient in the closed box has the same certified positive floor. -/
theorem ellipticBoxPass_sound (b : EllipticBox n) (hb : ellipticBoxPass ex b = true) :
    0 < b.2.1 ∧ ∀ v ∈ closedBox b.lower b.upper, RealElliptic (A v) (b.2.1 : ℝ) := by
  obtain ⟨ha,hgrid⟩ := (ellipticBoxPass_iff ex b).mp hb
  refine ⟨ha,fun v hv => ?_⟩
  let B := ex.reference b.center
  have herror (x : Cell) (i j : Fin 3) :
      |A v x i j-B.toTrig.field x i j| ≤ (ex.radius b.lower b.upper b.center : ℝ) :=
    pointwise_error (A v) B.toTrig.field _ (hcont v) B.toTrig.field_continuous
      (herr b.lower b.upper b.center v hv) x i j
  exact elliptic_on_interval_of_tensorApproximationFloorCode (fun _ => A v) B b.2.1 _
    0 0 b.2.2 hgrid (fun _ _ => herror) 0 ⟨le_rfl,le_rfl⟩

variable (hsmall : ∀ v, (∃ γ > 0, RealElliptic (A v) γ) → ∀ η : ℝ, 0 < η →
  ∃ l u q : Fin n → ℚ, (∀ i, (l i : ℝ) < v i ∧ v i < (u i : ℝ)) ∧ (ex.radius l u q : ℝ) < η)

include hcont herr hsmall in
/-- Every elliptic tensor is in the interior of a passing rational box. -/
theorem exists_passing_ellipticBox {v : Fin n → ℝ} (hv : ∃ γ > 0, RealElliptic (A v) γ) :
    ∃ b : EllipticBox n, ellipticBoxPass ex b = true ∧ v ∈ openRegion (ellipticBoxRegion b) := by
  obtain ⟨γ,hγ,hell⟩ := hv
  obtain ⟨a,ha,hlt⟩ := exists_rat_btwn (show 0 < γ/2 by positivity)
  obtain ⟨l,u,q,hinterior,hρ⟩ := hsmall v ⟨γ,hγ,hell⟩ (γ/12) (by positivity)
  let B := ex.reference q
  have hclosed : v ∈ closedBox l u := fun j => ⟨(hinterior j).1.le,(hinterior j).2.le⟩
  have herror (x : Cell) (i j : Fin 3) :
      |A v x i j-B.toTrig.field x i j| ≤ (ex.radius l u q : ℝ) :=
    pointwise_error (A v) B.toTrig.field _ (hcont v) B.toTrig.field_continuous (herr l u q v hclosed) x i j
  obtain ⟨N,hN⟩ := exists_tensorApproximationFloorCode_of_pointwise_approximation
    (A v) B a (ex.radius l u q) (ex.radius_nonneg l u q)
    (by linarith only [hlt,hρ]) hell herror
  refine ⟨EllipticBox.ofBounds l u q a N,?_,?_⟩
  · rw [ellipticBoxPass_iff,ellipticBox_ofBounds_lower,ellipticBox_ofBounds_upper,ellipticBox_ofBounds_center]
    exact ⟨Rat.cast_pos.mp ha,hN⟩
  · rw [mem_ellipticBoxRegion_iff,ellipticBox_ofBounds_lower,ellipticBox_ofBounds_upper]
    exact hinterior

/-- This is an enumeration of boxes, with rejected or undecodable inputs
represented by `none`. -/
def passingEllipticBox (ex : CoordinateBoxExecutableName n) (code : ℕ) : Option (EllipticBox n) :=
  (decode (α := EllipticBox n) code).bind fun b => bif ellipticBoxPass ex b then some b else none

theorem computable_passingEllipticBox (ex : CoordinateBoxExecutableName n) :
    Computable (passingEllipticBox ex) := by
  have h : Computable (fun p : ℕ × EllipticBox n =>
      bif ellipticBoxPass ex p.2 then some p.2 else none) :=
    Computable.cond ((computable_ellipticBoxPass ex).comp Computable.snd)
      (Computable.option_some_iff.mpr Computable.snd) (Computable.const none)
  exact Computable.option_bind Computable.decode h.to₂

theorem passingEllipticBox_encode (ex : CoordinateBoxExecutableName n)
    (b : EllipticBox n) (hb : ellipticBoxPass ex b = true) :
    passingEllipticBox ex (encode b) = some b := by
  simp [passingEllipticBox,encodek,hb]

private theorem passingEllipticBox_sound {ex : CoordinateBoxExecutableName n} {code : ℕ}
    {b : EllipticBox n} (hb : passingEllipticBox ex code = some b) :
    ellipticBoxPass ex b = true := by
  unfold passingEllipticBox at hb
  cases h : decode (α := EllipticBox n) code with
  | none => simp [h] at hb
  | some d =>
    cases hp : ellipticBoxPass ex d with
    | false => simp [h,hp] at hb
    | true =>
      have he : d = b := by simpa [h,hp] using hb
      exact he ▸ hp

include hcont herr hsmall in
/-- The uniformly elliptic locus is the union of the certified compact
rational boxes from the same executable enumeration. -/
theorem uniformlyElliptic_eq_union_certified_closedBoxes :
    {v | ∃ γ > 0, RealElliptic (A v) γ} =
      ⋃ k, (passingEllipticBox ex k).elim ∅ (fun b => closedBox b.lower b.upper) := by
  ext v
  constructor
  · intro hv
    obtain ⟨b,hb,hint⟩ := exists_passing_ellipticBox ex A hcont herr hsmall hv
    refine mem_iUnion.mpr ⟨encode b,?_⟩
    rw [passingEllipticBox_encode ex b hb]
    exact fun i => ⟨((mem_ellipticBoxRegion_iff b v).mp hint i).1.le,
      ((mem_ellipticBoxRegion_iff b v).mp hint i).2.le⟩
  · intro hv
    obtain ⟨k,hk⟩ := mem_iUnion.mp hv
    cases h : passingEllipticBox ex k with
    | none => simp [h] at hk
    | some b =>
      rw [h] at hk
      obtain ⟨ha,hell⟩ := ellipticBoxPass_sound ex A hcont herr b (passingEllipticBox_sound h)
      exact ⟨(b.2.1 : ℝ),Rat.cast_pos.mpr ha,hell v hk⟩

include hcont herr hsmall in
/-- The interiors of the accepted boxes give an effective open
enumeration of the same elliptic locus. -/
theorem effectivelyOpen_uniformlyElliptic_of_coefficientBoxName :
    EffectivelyOpen {v | ∃ γ > 0, RealElliptic (A v) γ} := by
  refine ⟨fun k => (passingEllipticBox ex k).map ellipticBoxRegion,
    Computable.option_map (computable_passingEllipticBox ex)
      (computable_ellipticBoxRegion.comp Computable.snd).to₂,?_⟩
  ext v
  constructor
  · intro hv
    obtain ⟨b,hb,hint⟩ := exists_passing_ellipticBox ex A hcont herr hsmall hv
    refine mem_iUnion.mpr ⟨encode b,?_⟩
    simpa only [passingEllipticBox_encode ex b hb,Option.map_some,listedRegion,Option.elim_some]
      using hint
  · intro hv
    obtain ⟨k,hk⟩ := mem_iUnion.mp hv
    cases h : passingEllipticBox ex k with
    | none => simp [h,listedRegion] at hk
    | some b =>
      have hint : v ∈ openRegion (ellipticBoxRegion b) := by simpa [h,listedRegion] using hk
      obtain ⟨ha,hell⟩ := ellipticBoxPass_sound ex A hcont herr b (passingEllipticBox_sound h)
      refine ⟨(b.2.1 : ℝ),Rat.cast_pos.mpr ha,hell v ?_⟩
      exact fun i => ⟨((mem_ellipticBoxRegion_iff b v).mp hint i).1.le,
        ((mem_ellipticBoxRegion_iff b v).mp hint i).2.le⟩

/-- The closed coefficient boxes are compact in the ambient finite-dimensional space. -/
theorem isCompact_ellipticBox_closedBox (b : EllipticBox n) :
    IsCompact (closedBox b.lower b.upper) := by
  have he : closedBox b.lower b.upper =
      Icc (fun i => (b.lower i : ℝ)) (fun i => (b.upper i : ℝ)) := by
    ext v
    simp only [closedBox,mem_ofPred_eq,mem_Icc,Pi.le_def,forall_and]
  rw [he]
  exact isCompact_Icc

end PeriodicAcoustic.EffectiveCoefficients

namespace PeriodicAcoustic.Class120

open EffectiveCoefficients

variable {n : ℕ}

private theorem literal_coordinateBoxError (S : Finset Index) (hzero : 0 ∉ S)
    (order : Fin n ≃ RealFourierCoordinate S) (l u q : Fin n → ℚ) (v : Fin n → ℝ)
    (hv : v ∈ closedBox l u) :
    EntrywiseUniformError (enumeratedTensor S hzero order v).field
      ((literalCoordinateBoxName S order).reference q).toTrig.field
      ((literalCoordinateBoxName S order).radius l u q : ℝ) :=
  tensorAt_box_error S hzero (l ∘ order.symm) (u ∘ order.symm) (q ∘ order.symm)
    (fun j => hv (order.symm j))

private theorem literal_coordinateBoxSmall (S : Finset Index) (hzero : 0 ∉ S)
    (order : Fin n ≃ RealFourierCoordinate S) (v : Fin n → ℝ)
    (hv : ∃ γ > 0, RealElliptic (enumeratedTensor S hzero order v).field γ)
    (η : ℝ) (hη : 0 < η) :
    ∃ l u q : Fin n → ℚ, (∀ i, (l i : ℝ) < v i ∧ v i < (u i : ℝ)) ∧
      ((literalCoordinateBoxName S order).radius l u q : ℝ) < η := by
  have hv' : v ∘ order.symm ∈ admissible S hzero :=
    (positiveField_iff_uniform (enumeratedTensor S hzero order v).field_continuous).mpr hv
  obtain ⟨l,u,q,hi,_,_,he⟩ := exists_small_box S (admissible_isOpen S hzero) hv' hη
  refine ⟨l ∘ order,u ∘ order,q ∘ order,?_,?_⟩
  · intro i
    simpa only [Function.comp_apply,Equiv.symm_apply_apply] using hi (order i)
  · have hcancel (r : RealFourierCoordinate S → ℚ) : (r ∘ order) ∘ order.symm = r :=
      funext fun j => congrArg r (order.apply_symm_apply j)
    change (boxError S ((l ∘ order) ∘ order.symm) ((u ∘ order) ∘ order.symm)
      ((q ∘ order) ∘ order.symm) : ℝ) < η
    rwa [hcancel,hcancel,hcancel]

private theorem enumeratedAdmissible_eq_uniformlyElliptic (S : Finset Index) (hzero : 0 ∉ S)
    (order : Fin n ≃ RealFourierCoordinate S) :
    enumeratedAdmissible S hzero order =
      {v | ∃ γ > 0, RealElliptic (enumeratedTensor S hzero order v).field γ} := by
  ext v
  exact positiveField_iff_uniform (enumeratedTensor S hzero order v).field_continuous

/-- The admissible literal coefficient vectors are exactly covered by
certified compact rational boxes in the full variable-mean coordinate space. -/
theorem enumeratedAdmissible_eq_union_certified_closedBoxes (S : Finset Index) (hzero : 0 ∉ S)
    (order : Fin n ≃ RealFourierCoordinate S) :
    enumeratedAdmissible S hzero order =
      ⋃ k, (passingEllipticBox (literalCoordinateBoxName S order) k).elim ∅
        (fun b => closedBox b.lower b.upper) := by
  rw [enumeratedAdmissible_eq_uniformlyElliptic]
  exact uniformlyElliptic_eq_union_certified_closedBoxes (literalCoordinateBoxName S order)
    (fun v => (enumeratedTensor S hzero order v).field)
    (fun v => (enumeratedTensor S hzero order v).field_continuous)
    (literal_coordinateBoxError S hzero order) (literal_coordinateBoxSmall S hzero order)

/-- The literal variable-mean elliptic locus is effectively open,
with an exact grid-certified enumeration. -/
theorem effectivelyOpen_enumeratedAdmissible (S : Finset Index) (hzero : 0 ∉ S)
    (order : Fin n ≃ RealFourierCoordinate S) :
    EffectivelyOpen (enumeratedAdmissible S hzero order) := by
  rw [enumeratedAdmissible_eq_uniformlyElliptic]
  exact effectivelyOpen_uniformlyElliptic_of_coefficientBoxName (literalCoordinateBoxName S order)
    (fun v => (enumeratedTensor S hzero order v).field)
    (fun v => (enumeratedTensor S hzero order v).field_continuous)
    (literal_coordinateBoxError S hzero order) (literal_coordinateBoxSmall S hzero order)

end PeriodicAcoustic.Class120
