import PeriodicAcoustic.EffectiveCoefficientRandomness
import PeriodicAcoustic.RationalIntervalCoverCode
import PeriodicAcoustic.UniformApproximationAffineChecker
import Mathlib.Computability.RE
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.MeasureTheory.Measure.Continuity

/-! Exact finite-volume computations for effectively open tests on
finite-dimensional real coefficient spaces. -/

open Encodable Filter MeasureTheory Set
open scoped BigOperators ENNReal Topology

namespace PeriodicAcoustic.EffectiveCoefficients

/-- Closed, axis-aligned rational boxes may be empty or have zero volume. -/
structure RationalAxisBox (n : ℕ) where
  lo : Fin n → ℚ
  hi : Fin n → ℚ

namespace RationalAxisBox

variable {n : ℕ}

def region (B : RationalAxisBox n) : Set (Fin n → ℝ) := closedBox B.lo B.hi

def openInterior (B : RationalAxisBox n) : Set (Fin n → ℝ) :=
  Set.pi Set.univ (fun i => Ioo (B.lo i : ℝ) (B.hi i : ℝ))

theorem region_eq_Icc (B : RationalAxisBox n) :
    B.region = Icc (fun i => (B.lo i : ℝ)) (fun i => (B.hi i : ℝ)) := by
  ext x
  simp only [region,closedBox,mem_ofPred_eq,mem_Icc,Pi.le_def,forall_and]

theorem isClosed_region (B : RationalAxisBox n) : IsClosed B.region :=
  B.region_eq_Icc ▸ isClosed_Icc

theorem measurableSet_region (B : RationalAxisBox n) : MeasurableSet B.region :=
  B.isClosed_region.measurableSet

theorem isOpen_openInterior (B : RationalAxisBox n) : IsOpen B.openInterior :=
  isOpen_set_pi finite_univ fun _ _ => isOpen_Ioo

theorem openInterior_ae_eq_region (B : RationalAxisBox n) :
    B.openInterior =ᵐ[(volume : Measure (Fin n → ℝ))] B.region := by
  rw [region_eq_Icc]
  exact Measure.univ_pi_Ioo_ae_eq_Icc

def inter (B D : RationalAxisBox n) : RationalAxisBox n :=
  ⟨fun i => max (B.lo i) (D.lo i),fun i => min (B.hi i) (D.hi i)⟩

theorem region_inter (B D : RationalAxisBox n) : (B.inter D).region = B.region ∩ D.region := by
  ext x
  simp only [region,closedBox,inter,mem_ofPred_eq,mem_inter_iff,Rat.cast_max,Rat.cast_min,
    max_le_iff,le_min_iff,forall_and]
  tauto

def content (B : RationalAxisBox n) : ℚ :=
  ∏ i, max 0 (B.hi i - B.lo i)

theorem measureReal_region (B : RationalAxisBox n) :
    (volume : Measure (Fin n → ℝ)).real B.region = (B.content : ℝ) := by
  rw [region_eq_Icc,measureReal_def,Real.volume_Icc_pi]
  simp only [content,ENNReal.toReal_prod,ENNReal.toReal_ofReal',Rat.cast_prod,Rat.cast_max,
    Rat.cast_zero,Rat.cast_sub,max_comm]

theorem measure_region_ne_top (B : RationalAxisBox n) :
    (volume : Measure (Fin n → ℝ)) B.region ≠ ∞ := by
  rw [region_eq_Icc,Real.volume_Icc_pi]
  exact ENNReal.prod_ne_top fun _ _ => ENNReal.ofReal_ne_top

/-- A finite union of closed rational boxes. -/
def unionList (L : List (RationalAxisBox n)) : Set (Fin n → ℝ) :=
  ⋃ B ∈ L, B.region

@[simp] theorem unionList_nil : unionList ([] : List (RationalAxisBox n)) = ∅ := by
  simp [unionList]

@[simp] theorem unionList_cons (B : RationalAxisBox n) (L : List (RationalAxisBox n)) :
    unionList (B :: L) = B.region ∪ unionList L := by
  ext x
  simp [unionList, List.mem_cons]

theorem measurableSet_unionList (L : List (RationalAxisBox n)) : MeasurableSet (unionList L) := by
  induction L with
  | nil => simp
  | cons B L ih => simpa only [unionList_cons] using B.measurableSet_region.union ih

/-- Keep the original signed boxes and append the signed intersections
with the opposite signs. -/
def subtractBox (L : List (Bool × RationalAxisBox n)) (D : RationalAxisBox n) :
    List (Bool × RationalAxisBox n) :=
  L ++ L.map fun (b,B) => (!b,B.inter D)

private def signedContent (L : List (Bool × RationalAxisBox n)) : ℚ :=
  (L.map fun (b,B) => if b then B.content else -B.content).sum

/-- The volume of a closed rational box minus a finite union of closed
rational boxes is computed by rational additions and products. -/
def differenceContent (B : RationalAxisBox n) (L : List (RationalAxisBox n)) : ℚ :=
  signedContent (L.foldl subtractBox [(true,B)])

private noncomputable def relativeSignedContent (U : Set (Fin n → ℝ)) (L : List (Bool × RationalAxisBox n)) : ℝ :=
  (L.map fun (b,B) =>
    if b then (volume : Measure (Fin n → ℝ)).real (B.region \ U)
    else -(volume : Measure (Fin n → ℝ)).real (B.region \ U)).sum

private theorem volumeReal_box_sdiff_union (B D : RationalAxisBox n) {U : Set (Fin n → ℝ)}
    (hU : MeasurableSet U) :
    (volume : Measure (Fin n → ℝ)).real (B.region \ (D.region ∪ U)) =
      (volume : Measure (Fin n → ℝ)).real (B.region \ U) - (volume : Measure (Fin n → ℝ)).real ((B.inter D).region \ U) := by
  let X := B.region \ U
  let Y := (B.inter D).region \ U
  have hY : Y ⊆ X := by
    intro x hx
    dsimp only [Y] at hx
    rw [region_inter] at hx
    exact ⟨hx.1.1,hx.2⟩
  have hMeas := (B.inter D).measurableSet_region.diff hU
  have hFin := measure_ne_top_of_subset (Set.sdiff_subset (s := B.region) (t := U)) B.measure_region_ne_top
  have hEq : X \ Y = B.region \ (D.region ∪ U) := by
    dsimp only [X,Y]
    rw [region_inter]
    ext x
    simp only [Set.mem_sdiff,mem_inter_iff,mem_union]
    tauto
  rw [← hEq]
  exact measureReal_sdiff hY hMeas hFin

private theorem relativeSignedContent_subtract (D : RationalAxisBox n) (U : Set (Fin n → ℝ))
    (hU : MeasurableSet U) (L : List (Bool × RationalAxisBox n)) :
    relativeSignedContent U (subtractBox L D) = relativeSignedContent (D.region ∪ U) L := by
  simp only [relativeSignedContent,subtractBox,List.map_append,List.sum_append,List.map_map]
  induction L with
  | nil => simp
  | cons z L ih =>
    rcases z with ⟨b,B⟩
    simp only [Function.comp_def] at ih
    simp only [List.map_cons,List.sum_cons,Function.comp_def]
    cases b <;> simp only [Bool.not_false,Bool.not_true,Bool.false_eq_true,ite_false,ite_true,
      volumeReal_box_sdiff_union B D hU] <;> linarith only [ih]

private theorem cast_signedContent (L : List (Bool × RationalAxisBox n)) :
    (signedContent L : ℝ) = relativeSignedContent ∅ L := by
  induction L with
  | nil => simp [signedContent,relativeSignedContent]
  | cons z L ih =>
    rcases z with ⟨b,B⟩
    cases b <;> simp only [signedContent,relativeSignedContent,List.map_cons,List.sum_cons,
      Bool.false_eq_true,ite_false,ite_true,Rat.cast_add,Rat.cast_neg,sdiff_empty,measureReal_region] at ih ⊢ <;> rw [ih]

private theorem fold_subtract_content (L : List (RationalAxisBox n)) (S : List (Bool × RationalAxisBox n)) :
    (signedContent (L.foldl subtractBox S) : ℝ) = relativeSignedContent (unionList L) S := by
  induction L generalizing S with
  | nil => simpa only [List.foldl_nil,unionList_nil] using cast_signedContent S
  | cons D L ih =>
    simp only [List.foldl_cons,unionList_cons]
    exact (ih (subtractBox S D)).trans (relativeSignedContent_subtract D (unionList L) (measurableSet_unionList L) S)

/-- The signed finite computation gives the exact volume. -/
theorem differenceContent_eq_measureReal (B : RationalAxisBox n) (L : List (RationalAxisBox n)) :
    (B.differenceContent L : ℝ) = (volume : Measure (Fin n → ℝ)).real (B.region \ unionList L) := by
  rw [differenceContent,fold_subtract_content]
  simp only [relativeSignedContent,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,ite_true,add_zero]

end RationalAxisBox

/-! The wire format stores a list of canonical rational endpoint pairs.
All functions on codes are total. Typed input gives equal dimensions. -/

open UniformAffineChecker

abbrev AxisBoxWire := List (ℕ × ℕ)

def encodeAxisBox {n : ℕ} (B : RationalAxisBox n) : AxisBoxWire :=
  List.ofFn (fun i => (encode (B.lo i),encode (B.hi i)))

private def ratMinWire (a b : ℕ) : ℕ := bif ratLeCode a b then a else b

private theorem primrec_ratMinWire : Primrec₂ ratMinWire :=
  (Primrec.cond primrec_ratLeCode Primrec.fst Primrec.snd).to₂

private theorem ratMinWire_encode (a b : ℚ) : ratMinWire (encode a) (encode b) = encode (min a b) := by
  rw [ratMinWire,ratLeCode_encode]
  by_cases h : a ≤ b
  · simp [h]
  · simp [h,min_eq_right (le_of_not_ge h)]

private def defaultAxisPair : ℕ × ℕ := (encode (0 : ℚ),encode (0 : ℚ))

private def interPairWire (u v : ℕ × ℕ) : ℕ × ℕ :=
  (ratMaxCode u.1 v.1,ratMinWire u.2 v.2)

private theorem primrec_interPairWire : Primrec₂ interPairWire :=
  ((primrec_ratMaxCode.comp (Primrec.fst.comp Primrec.fst) (Primrec.fst.comp Primrec.snd)).pair
    (primrec_ratMinWire.comp (Primrec.snd.comp Primrec.fst) (Primrec.snd.comp Primrec.snd))).to₂

private def axisBoxInterWire (U V : AxisBoxWire) : AxisBoxWire :=
  (List.range U.length).map (fun i => interPairWire (U.getD i defaultAxisPair) (V.getD i defaultAxisPair))

private theorem primrec_axisBoxInterWire : Primrec₂ axisBoxInterWire := by
  let X := AxisBoxWire × AxisBoxWire
  have hU : Primrec₂ (fun (x : X) (i : ℕ) => x.1.getD i defaultAxisPair) :=
    (Primrec.list_getD _).comp₂ (Primrec.fst.comp₂ Primrec₂.left) Primrec₂.right
  have hV : Primrec₂ (fun (x : X) (i : ℕ) => x.2.getD i defaultAxisPair) :=
    (Primrec.list_getD _).comp₂ (Primrec.snd.comp₂ Primrec₂.left) Primrec₂.right
  exact (Primrec.list_map (Primrec.list_range.comp (Primrec.list_length.comp Primrec.fst))
    (primrec_interPairWire.comp₂ hU hV)).to₂

private theorem encodeAxisBox_length {n : ℕ} (B : RationalAxisBox n) :
    (encodeAxisBox B).length = n := by simp [encodeAxisBox]

private theorem encodeAxisBox_getD {n : ℕ} (B : RationalAxisBox n) (i : Fin n) :
    (encodeAxisBox B).getD i.val defaultAxisPair = (encode (B.lo i),encode (B.hi i)) := by
  simp [encodeAxisBox,List.getD_eq_getElem?_getD,i.isLt]

private theorem range_eq_ofFn_val (n : ℕ) : List.range n = List.ofFn (fun i : Fin n => i.val) := by
  apply List.ext_getElem (by simp)
  intros
  simp

private theorem axisBoxInterWire_encode {n : ℕ} (B D : RationalAxisBox n) :
    axisBoxInterWire (encodeAxisBox B) (encodeAxisBox D) = encodeAxisBox (B.inter D) := by
  rw [axisBoxInterWire,encodeAxisBox_length,range_eq_ofFn_val,List.map_ofFn]
  simp only [Function.comp_def,encodeAxisBox_getD,interPairWire,ratMinWire_encode,ratMaxCode_encode]
  rfl

private def axisWidthWire (p : ℕ × ℕ) : ℕ := ratMaxCode (encode (0 : ℚ)) (ratSubCode p.2 p.1)

private theorem primrec_axisWidthWire : Primrec axisWidthWire :=
  primrec_ratMaxCode.comp (Primrec.const _) (primrec_ratSubCode.comp Primrec.snd Primrec.fst)

private def boxContentWire (B : AxisBoxWire) : ℕ :=
  B.foldr (fun p r => ratMulCode (axisWidthWire p) r) (encode (1 : ℚ))

private theorem primrec_boxContentWire : Primrec boxContentWire := by
  have h : Primrec₂ (fun (_ : AxisBoxWire) (p : (ℕ × ℕ) × ℕ) => ratMulCode (axisWidthWire p.1) p.2) :=
    primrec_ratMulCode.comp₂ (primrec_axisWidthWire.comp₂ (Primrec.fst.comp₂ Primrec₂.right))
      (Primrec.snd.comp₂ Primrec₂.right)
  exact Primrec.list_foldr Primrec.id (Primrec.const _) h

private theorem boxContentWire_map (L : List (ℚ × ℚ)) :
    boxContentWire (L.map (fun p => (encode p.1,encode p.2))) =
      encode ((L.map (fun p => max 0 (p.2 - p.1))).prod) := by
  induction L with
  | nil => rfl
  | cons p L ih =>
    change ratMulCode (axisWidthWire (encode p.1,encode p.2))
      (boxContentWire (L.map (fun p => (encode p.1,encode p.2)))) =
        encode (max 0 (p.2-p.1)*(L.map (fun p => max 0 (p.2-p.1))).prod)
    rw [ih,axisWidthWire,ratSubCode_encode,ratMaxCode_encode,ratMulCode_encode]

private theorem boxContentWire_encode {n : ℕ} (B : RationalAxisBox n) :
    boxContentWire (encodeAxisBox B) = encode B.content := by
  let L := List.ofFn (fun i : Fin n => (B.lo i,B.hi i))
  have hp : L.map (fun p => (encode p.1,encode p.2)) = encodeAxisBox B := by
    simp only [L,List.map_ofFn,Function.comp_def,encodeAxisBox]
  rw [← hp,boxContentWire_map]
  simp only [L,List.map_ofFn,Function.comp_def,List.prod_ofFn,RationalAxisBox.content]

private abbrev SignedBoxWire := Bool × AxisBoxWire

private def signedOneBoxContentWire (x : SignedBoxWire) : ℕ :=
  bif x.1 then boxContentWire x.2 else ratNegCode (boxContentWire x.2)

private theorem primrec_signedOneBoxContentWire : Primrec signedOneBoxContentWire :=
  Primrec.cond Primrec.fst (primrec_boxContentWire.comp Primrec.snd)
    (primrec_ratNegCode.comp (primrec_boxContentWire.comp Primrec.snd))

private def signedListContentWire (L : List SignedBoxWire) : ℕ :=
  L.foldr (fun B s => ratAddCode (signedOneBoxContentWire B) s) (encode (0 : ℚ))

private theorem primrec_signedListContentWire : Primrec signedListContentWire := by
  have h : Primrec₂ (fun (_ : List SignedBoxWire) (p : SignedBoxWire × ℕ) =>
      ratAddCode (signedOneBoxContentWire p.1) p.2) :=
    primrec_ratAddCode.comp₂ (primrec_signedOneBoxContentWire.comp₂ (Primrec.fst.comp₂ Primrec₂.right))
      (Primrec.snd.comp₂ Primrec₂.right)
  exact Primrec.list_foldr Primrec.id (Primrec.const _) h

private def encodeSignedBox {n : ℕ} (B : Bool × RationalAxisBox n) : SignedBoxWire :=
  (B.1,encodeAxisBox B.2)

private theorem signedListContentWire_encode {n : ℕ} (L : List (Bool × RationalAxisBox n)) :
    signedListContentWire (L.map encodeSignedBox) = encode (RationalAxisBox.signedContent L) := by
  induction L with
  | nil => rfl
  | cons B L ih =>
    change ratAddCode (signedOneBoxContentWire (encodeSignedBox B)) (signedListContentWire (L.map encodeSignedBox)) =
      encode ((if B.1 then B.2.content else -B.2.content)+RationalAxisBox.signedContent L)
    rw [ih]
    rcases B with ⟨b,B⟩
    cases b <;> simp only [signedOneBoxContentWire,encodeSignedBox,boxContentWire_encode,Bool.cond_true,Bool.cond_false,
      Bool.false_eq_true,ite_false,ite_true,ratNegCode_encode,ratAddCode_encode]

private def subtractBoxWire (L : List SignedBoxWire) (D : AxisBoxWire) : List SignedBoxWire :=
  L ++ L.map (fun B => (!B.1,axisBoxInterWire B.2 D))

private theorem primrec_subtractBoxWire : Primrec₂ subtractBoxWire := by
  let X := List SignedBoxWire × AxisBoxWire
  have h : Primrec₂ (fun (x : X) (B : SignedBoxWire) => (!B.1,axisBoxInterWire B.2 x.2)) :=
    Primrec₂.pair.comp₂ (Primrec.not.comp₂ (Primrec.fst.comp₂ Primrec₂.right))
      (primrec_axisBoxInterWire.comp₂ (Primrec.snd.comp₂ Primrec₂.right) (Primrec.snd.comp₂ Primrec₂.left))
  exact (Primrec.list_append.comp Primrec.fst (Primrec.list_map Primrec.fst h)).to₂

private theorem subtractBoxWire_encode {n : ℕ} (L : List (Bool × RationalAxisBox n)) (D : RationalAxisBox n) :
    subtractBoxWire (L.map encodeSignedBox) (encodeAxisBox D) =
      (RationalAxisBox.subtractBox L D).map encodeSignedBox := by
  simp only [subtractBoxWire,RationalAxisBox.subtractBox,List.map_append,List.map_map,Function.comp_def,
    encodeSignedBox,axisBoxInterWire_encode]

/-- Compute the exact rational volume score of one box with a finite
list of closed removals. -/
def differenceContentWire (B : AxisBoxWire) (L : List AxisBoxWire) : ℕ :=
  signedListContentWire (L.foldl subtractBoxWire [(true,B)])

theorem primrec_differenceContentWire : Primrec₂ differenceContentWire := by
  let X := AxisBoxWire × List AxisBoxWire
  have hinit : Primrec (fun x : X => [(true,x.1)]) :=
    Primrec.list_cons.comp ((Primrec.const true).pair Primrec.fst) (Primrec.const [])
  have hstep : Primrec₂ (fun (_ : X) (p : List SignedBoxWire × AxisBoxWire) => subtractBoxWire p.1 p.2) :=
    primrec_subtractBoxWire.comp₂ (Primrec.fst.comp₂ Primrec₂.right) (Primrec.snd.comp₂ Primrec₂.right)
  exact (primrec_signedListContentWire.comp (Primrec.list_foldl Primrec.snd hinit hstep)).to₂

private theorem foldl_subtractBoxWire_encode {n : ℕ} (T : List (Bool × RationalAxisBox n))
    (L : List (RationalAxisBox n)) :
    (L.map encodeAxisBox).foldl subtractBoxWire (T.map encodeSignedBox) =
      (L.foldl RationalAxisBox.subtractBox T).map encodeSignedBox := by
  induction L generalizing T with
  | nil => rfl
  | cons D L ih => simp only [List.map_cons,List.foldl_cons,subtractBoxWire_encode,ih]

theorem differenceContentWire_encode {n : ℕ} (B : RationalAxisBox n) (L : List (RationalAxisBox n)) :
    differenceContentWire (encodeAxisBox B) (L.map encodeAxisBox) = encode (B.differenceContent L) := by
  change signedListContentWire ((L.map encodeAxisBox).foldl subtractBoxWire ([(true,B)].map encodeSignedBox)) = _
  rw [foldl_subtractBoxWire_encode,signedListContentWire_encode]
  rfl


section TightenedComplement

variable {n : ℕ}

/-- Move each strict cut inward by a positive rational distance and then
include its boundary. An invalid encoded cut still determines no points. -/
private def tightenedCut (δ : ℚ) (c : Cut n) (x : Fin n → ℝ) : Prop :=
  (decode (α := ℚ) c.2.2).elim False fun a =>
    if c.2.1 then (a+δ : ℚ) ≤ x c.1 else x c.1 ≤ (a-δ : ℚ)

private def tightenedRegion (δ : ℚ) (C : Option (List (Cut n))) : Set (Fin n → ℝ) :=
  C.elim ∅ fun L => {x | ∀ c ∈ L, tightenedCut δ c x}

private theorem tightenedCut_closed (δ : ℚ) (c : Cut n) :
    IsClosed {x | tightenedCut δ c x} := by
  unfold tightenedCut
  rcases h : decode (α := ℚ) c.2.2 with _ | a
  · simpa only [h,Option.elim_none,Set.ofPred_false] using (isClosed_empty : IsClosed (∅ : Set (Fin n → ℝ)))
  · cases hb : c.2.1
    · simpa only [h,hb,Option.elim_some,Bool.false_eq_true,ite_false] using
        (isClosed_le (continuous_apply c.1) (continuous_const (y := ((a-δ : ℚ) : ℝ))))
    · simpa only [h,hb,Option.elim_some,ite_true] using
        (isClosed_le (continuous_const (y := ((a+δ : ℚ) : ℝ))) (continuous_apply c.1))

private theorem tightenedRegion_closed (δ : ℚ) (C : Option (List (Cut n))) : IsClosed (tightenedRegion δ C) := by
  cases C with
  | none => exact isClosed_empty
  | some L =>
    have hSet : tightenedRegion δ (some L) =
        ⋂ c : {c : Cut n // c ∈ L}, {x | tightenedCut δ c.val x} := by
      ext x
      change (∀ c ∈ L, tightenedCut δ c x) ↔ _
      simp only [mem_iInter,mem_ofPred_eq,Subtype.forall]
    rw [hSet]
    exact isClosed_iInter (fun c => tightenedCut_closed δ c.val)

private theorem tightenedRegion_mono {δ₁ δ₂ : ℚ} (hδ : δ₁ ≤ δ₂) (C : Option (List (Cut n))) :
    tightenedRegion δ₂ C ⊆ tightenedRegion δ₁ C := by
  cases C with
  | none => exact Subset.rfl
  | some L =>
    intro x hx c hc
    have h := hx c hc
    have hε : (δ₁ : ℝ) ≤ (δ₂ : ℝ) := Rat.cast_le.mpr hδ
    rcases hd : decode (α := ℚ) c.2.2 with _ | a
    · simp only [tightenedCut,hd,Option.elim_none] at h
    · cases hb : c.2.1 <;>
        simp only [tightenedCut,hd,hb,Option.elim_some,Bool.false_eq_true,ite_false,ite_true,
          Rat.cast_add,Rat.cast_sub] at h ⊢ <;> linarith only [h,hε]

private theorem tightenedRegion_subset_listedRegion {δ : ℚ} (hδ : 0 < δ) (C : Option (List (Cut n))) :
    tightenedRegion δ C ⊆ listedRegion C := by
  cases C with
  | none => exact Subset.rfl
  | some L =>
    intro x hx c hc
    have h := hx c hc
    have hε : (0 : ℝ) < δ := Rat.cast_pos.mpr hδ
    rcases hd : decode (α := ℚ) c.2.2 with _ | a
    · simp only [tightenedCut,hd,Option.elim_none] at h
    · cases hb : c.2.1 <;>
        simp only [tightenedCut,Cut.holds,hd,hb,Option.elim_some,Bool.false_eq_true,ite_false,ite_true,
          Rat.cast_add,Rat.cast_sub] at h ⊢ <;> linarith only [h,hε]

/-- A rational margin decreasing to zero. -/
def shrinkMargin (N : ℕ) : ℚ := 1/((N : ℚ)+1)

theorem shrinkMargin_pos (N : ℕ) : 0 < shrinkMargin N := by unfold shrinkMargin; positivity

theorem shrinkMargin_antitone : Antitone shrinkMargin := by
  intro a b hab
  exact one_div_le_one_div_of_le (by positivity) (by
    linarith only [show (a : ℚ) ≤ b from Nat.cast_le.mpr hab])

private theorem shrinkMargin_tendsto : Tendsto (fun N => (shrinkMargin N : ℝ)) atTop (𝓝 0) := by
  simpa only [shrinkMargin,Rat.cast_div,Rat.cast_add,Rat.cast_natCast,Rat.cast_one]
    using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))

private theorem eventually_tightenedCut_of_holds {c : Cut n} {x : Fin n → ℝ}
    (h : Cut.holds c x) : ∀ᶠ N in atTop, tightenedCut (shrinkMargin N) c x := by
  rcases hd : decode (α := ℚ) c.2.2 with _ | a
  · simp only [Cut.holds,hd,Option.elim_none] at h
  · cases hb : c.2.1
    · have hx : x c.1 < (a : ℝ) := by simpa only [Cut.holds,hd,hb,Option.elim_some,Bool.false_eq_true,ite_false] using h
      have hε : ∀ᶠ N in atTop, (shrinkMargin N : ℝ) < (a : ℝ)-x c.1 :=
        (tendsto_order.mp shrinkMargin_tendsto).2 _ (sub_pos.mpr hx)
      filter_upwards [hε] with N hN
      simp only [tightenedCut,hd,hb,Option.elim_some,Bool.false_eq_true,ite_false,Rat.cast_sub]
      linarith only [hN]
    · have hx : (a : ℝ) < x c.1 := by simpa only [Cut.holds,hd,hb,Option.elim_some,ite_true] using h
      have hε : ∀ᶠ N in atTop, (shrinkMargin N : ℝ) < x c.1-(a : ℝ) :=
        (tendsto_order.mp shrinkMargin_tendsto).2 _ (sub_pos.mpr hx)
      filter_upwards [hε] with N hN
      simp only [tightenedCut,hd,hb,Option.elim_some,ite_true,Rat.cast_add]
      linarith only [hN]

private theorem eventually_tightenedRegion_of_mem {C : Option (List (Cut n))} {x : Fin n → ℝ}
    (h : x ∈ listedRegion C) : ∀ᶠ N in atTop, x ∈ tightenedRegion (shrinkMargin N) C := by
  cases C with
  | none => exact False.elim h
  | some L =>
    change ∀ c ∈ L, Cut.holds c x at h
    change ∀ᶠ N in atTop, ∀ c ∈ L, tightenedCut (shrinkMargin N) c x
    induction L with
    | nil => simp
    | cons c L ih =>
      have hc := eventually_tightenedCut_of_holds (h c List.mem_cons_self)
      have hL := ih (fun q hq => h q (List.mem_cons_of_mem _ hq))
      filter_upwards [hc,hL] with N hc' hL' q hq
      rcases List.mem_cons.mp hq with rfl | hq
      · exact hc'
      · exact hL' q hq

private def removedRegion (f : ℕ → Option (List (Cut n))) (N : ℕ) : Set (Fin n → ℝ) :=
  ⋃ j : Fin N, tightenedRegion (shrinkMargin N) (f j.val)

private theorem removedRegion_closed (f : ℕ → Option (List (Cut n))) (N : ℕ) :
    IsClosed (removedRegion f N) :=
  isClosed_iUnion_of_finite fun j => tightenedRegion_closed (shrinkMargin N) (f j.val)

private theorem removedRegion_mono (f : ℕ → Option (List (Cut n))) : Monotone (removedRegion f) := by
  intro a b hab x hx
  obtain ⟨j,hj⟩ := mem_iUnion.mp hx
  exact mem_iUnion.mpr ⟨⟨j.val,lt_of_lt_of_le j.isLt hab⟩,
    tightenedRegion_mono (shrinkMargin_antitone hab) _ hj⟩

private theorem union_removedRegion (f : ℕ → Option (List (Cut n))) :
    (⋃ N, removedRegion f N) = ⋃ j, listedRegion (f j) := by
  ext x
  constructor
  · intro hx
    obtain ⟨N,hN⟩ := mem_iUnion.mp hx
    obtain ⟨j,hj⟩ := mem_iUnion.mp hN
    exact mem_iUnion.mpr ⟨j.val,tightenedRegion_subset_listedRegion (shrinkMargin_pos N) _ hj⟩
  · intro hx
    obtain ⟨j,hj⟩ := mem_iUnion.mp hx
    obtain ⟨N,hN⟩ := eventually_atTop.mp (eventually_tightenedRegion_of_mem hj)
    let m := max N (j+1)
    have hjm : j < m := (Nat.lt_succ_self j).trans_le (le_max_right _ _)
    exact mem_iUnion.mpr ⟨m,mem_iUnion.mpr ⟨⟨j,hjm⟩,hN m (le_max_left _ _)⟩⟩

/-- Inner approximation of the enumerated open complement gives a
decreasing sequence of open neighborhoods of the compact null set. -/
def closedNullLevel (B : RationalAxisBox n) (f : ℕ → Option (List (Cut n))) (N : ℕ) : Set (Fin n → ℝ) :=
  B.openInterior \ removedRegion f N

theorem closedNullLevel_isOpen (B : RationalAxisBox n) (f : ℕ → Option (List (Cut n))) (N : ℕ) :
    IsOpen (closedNullLevel B f N) :=
  B.isOpen_openInterior.sdiff (removedRegion_closed f N)

theorem closedNullLevel_antitone (B : RationalAxisBox n) (f : ℕ → Option (List (Cut n))) :
    Antitone (closedNullLevel B f) := by
  intro a b hab x hx
  exact ⟨hx.1,fun hy => hx.2 (removedRegion_mono f hab hy)⟩

theorem iInter_closedNullLevel (B : RationalAxisBox n) (f : ℕ → Option (List (Cut n)))
    {C : Set (Fin n → ℝ)} (hC : Cᶜ = ⋃ j, listedRegion (f j)) (hB : C ⊆ B.openInterior) :
    (⋂ N, closedNullLevel B f N) = C := by
  ext x
  simp only [mem_iInter,closedNullLevel,Set.mem_sdiff]
  constructor
  · intro h
    have hnot : x ∉ ⋃ N, removedRegion f N := by
      intro hx
      obtain ⟨j,hj⟩ := mem_iUnion.mp hx
      exact (h j).2 hj
    rw [union_removedRegion,← hC] at hnot
    exact not_not.mp hnot
  · intro hx N
    refine ⟨hB hx,fun hN => ?_⟩
    have hU : x ∈ ⋃ j, listedRegion (f j) := union_removedRegion f ▸ mem_iUnion.mpr ⟨N,hN⟩
    rw [← hC] at hU
    exact hU hx

theorem volume_closedNullLevel_tendsto_zero (B : RationalAxisBox n) (f : ℕ → Option (List (Cut n)))
    {C : Set (Fin n → ℝ)} (hC : Cᶜ = ⋃ j, listedRegion (f j)) (hB : C ⊆ B.openInterior)
    (hnull : volume C = 0) :
    Tendsto (fun N => volume (closedNullLevel B f N)) atTop (𝓝 0) := by
  have hFin : ∃ N, volume (closedNullLevel B f N) ≠ ∞ := by
    refine ⟨0,measure_ne_top_of_subset (Set.sdiff_subset) ?_⟩
    rw [measure_congr B.openInterior_ae_eq_region]
    exact B.measure_region_ne_top
  have hlim := tendsto_measure_iInter_atTop
    (fun N => (closedNullLevel_isOpen B f N).measurableSet.nullMeasurableSet)
    (closedNullLevel_antitone B f) hFin
  simpa only [Function.comp_def,iInter_closedNullLevel B f hC hB,hnull] using hlim

end TightenedComplement


section ClippedRemoval

variable {n : ℕ}

private def clippedAt (B : RationalAxisBox n) (i : Fin n) (greater : Bool) (a δ : ℚ) :
    RationalAxisBox n :=
  if greater then
    ⟨Function.update B.lo i (max (B.lo i) (a+δ)),B.hi⟩
  else
    ⟨B.lo,Function.update B.hi i (min (B.hi i) (a-δ))⟩

private theorem clippedAt_region (B : RationalAxisBox n) (i : Fin n) (greater : Bool) (a δ : ℚ) :
    (clippedAt B i greater a δ).region =
      B.region ∩ {x | if greater then ((a+δ : ℚ) : ℝ) ≤ x i else x i ≤ ((a-δ : ℚ) : ℝ)} := by
  ext x
  change (∀ j, ((clippedAt B i greater a δ).lo j : ℝ) ≤ x j ∧ x j ≤ ((clippedAt B i greater a δ).hi j : ℝ)) ↔
    (∀ j, (B.lo j : ℝ) ≤ x j ∧ x j ≤ (B.hi j : ℝ)) ∧
      (if greater then ((a+δ : ℚ) : ℝ) ≤ x i else x i ≤ ((a-δ : ℚ) : ℝ))
  cases greater
  · simp only [clippedAt,Bool.false_eq_true,ite_false]
    constructor
    · intro h
      have hi := h i
      rw [Function.update_self,Rat.cast_min,le_min_iff] at hi
      refine ⟨fun j => ?_,hi.2.2⟩
      by_cases hj : j = i
      · subst j
        exact ⟨hi.1,hi.2.1⟩
      · simpa only [Function.update_of_ne hj] using h j
    · rintro ⟨h,hi⟩ j
      by_cases hj : j = i
      · subst j
        simpa only [Function.update_self,Rat.cast_min,le_min_iff] using ⟨(h i).1,(h i).2,hi⟩
      · simpa only [Function.update_of_ne hj] using h j
  · simp only [clippedAt,ite_true]
    constructor
    · intro h
      have hi := h i
      rw [Function.update_self,Rat.cast_max,max_le_iff] at hi
      refine ⟨fun j => ?_,hi.1.2⟩
      by_cases hj : j = i
      · subst j
        exact ⟨hi.1.1,hi.2⟩
      · simpa only [Function.update_of_ne hj] using h j
    · rintro ⟨h,hi⟩ j
      by_cases hj : j = i
      · subst j
        simpa only [Function.update_self,Rat.cast_max,max_le_iff] using ⟨⟨(h i).1,hi⟩,(h i).2⟩
      · simpa only [Function.update_of_ne hj] using h j

private def optionalBoxRegion (x : Option (RationalAxisBox n)) : Set (Fin n → ℝ) :=
  x.elim ∅ RationalAxisBox.region

private def clipStep (δ : ℚ) (B : Option (RationalAxisBox n)) (c : Cut n) : Option (RationalAxisBox n) :=
  B.bind fun b => (decode (α := ℚ) c.2.2).map (fun a => clippedAt b c.1 c.2.1 a δ)

private theorem clipStep_region (δ : ℚ) (B : Option (RationalAxisBox n)) (c : Cut n) :
    optionalBoxRegion (clipStep δ B c) = optionalBoxRegion B ∩ {x | tightenedCut δ c x} := by
  cases B with
  | none => simp [clipStep,optionalBoxRegion]
  | some b =>
    cases ha : decode (α := ℚ) c.2.2 with
    | none => simp [clipStep,optionalBoxRegion,tightenedCut,ha]
    | some a =>
      simp only [clipStep,Option.bind_some,ha,Option.map_some,optionalBoxRegion,Option.elim_some,
        clippedAt_region,tightenedCut]

private theorem clipSteps_region (δ : ℚ) (B : Option (RationalAxisBox n)) (L : List (Cut n)) :
    optionalBoxRegion (L.foldl (clipStep δ) B) =
      optionalBoxRegion B ∩ tightenedRegion δ (some L) := by
  induction L generalizing B with
  | nil => simp [tightenedRegion]
  | cons c L ih =>
    rw [List.foldl_cons,ih,clipStep_region]
    ext x
    simp only [tightenedRegion,Option.elim_some,mem_inter_iff,Set.mem_ofPred_eq,List.forall_mem_cons,and_assoc]

private def clipTightened (δ : ℚ) (B : RationalAxisBox n) (C : Option (List (Cut n))) :
    Option (RationalAxisBox n) :=
  C.bind (fun L => L.foldl (clipStep δ) (some B))

private theorem clipTightened_region (δ : ℚ) (B : RationalAxisBox n) (C : Option (List (Cut n))) :
    optionalBoxRegion (clipTightened δ B C) = B.region ∩ tightenedRegion δ C := by
  cases C with
  | none => simp [clipTightened,optionalBoxRegion,tightenedRegion]
  | some L => exact clipSteps_region δ (some B) L

private def clippedBoxes (B : RationalAxisBox n) (f : ℕ → Option (List (Cut n))) (N : ℕ) :
    List (RationalAxisBox n) :=
  ((List.range N).map f).filterMap (clipTightened (shrinkMargin N) B)

private theorem union_clippedBoxes (B : RationalAxisBox n) (f : ℕ → Option (List (Cut n))) (N : ℕ) :
    RationalAxisBox.unionList (clippedBoxes B f N) = B.region ∩ removedRegion f N := by
  ext x
  constructor
  · intro hx
    obtain ⟨D,hD,hxD⟩ := by simpa only [RationalAxisBox.unionList,mem_iUnion] using hx
    obtain ⟨C,hC,hCT⟩ := List.mem_filterMap.mp hD
    obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hC
    have h := clipTightened_region (shrinkMargin N) B (f j)
    rw [hCT] at h
    have hmem : x ∈ B.region ∩ tightenedRegion (shrinkMargin N) (f j) := h ▸ hxD
    exact ⟨hmem.1,mem_iUnion.mpr ⟨⟨j,List.mem_range.mp hj⟩,hmem.2⟩⟩
  · rintro ⟨hx,h⟩
    obtain ⟨j,hj⟩ := mem_iUnion.mp h
    have hT := clipTightened_region (shrinkMargin N) B (f j.val)
    cases hd : clipTightened (shrinkMargin N) B (f j.val) with
    | none =>
      rw [hd] at hT
      have hh : x ∈ optionalBoxRegion (none : Option (RationalAxisBox n)) := hT.symm ▸ ⟨hx,hj⟩
      exact False.elim hh
    | some D =>
      rw [hd] at hT
      have hxD : x ∈ optionalBoxRegion (some D) := hT.symm ▸ ⟨hx,hj⟩
      refine mem_iUnion.mpr ⟨D,mem_iUnion.mpr ⟨List.mem_filterMap.mpr ?_,hxD⟩⟩
      exact ⟨f j.val,List.mem_map.mpr ⟨j.val,List.mem_range.mpr j.isLt,rfl⟩,hd⟩

/-- The level's measure is exactly this rational score. -/
def closedNullLevelContent (B : RationalAxisBox n) (f : ℕ → Option (List (Cut n))) (N : ℕ) : ℚ :=
  B.differenceContent (clippedBoxes B f N)

theorem closedNullLevelContent_eq_measureReal (B : RationalAxisBox n)
    (f : ℕ → Option (List (Cut n))) (N : ℕ) :
    (closedNullLevelContent B f N : ℝ) = (volume : Measure (Fin n → ℝ)).real (closedNullLevel B f N) := by
  unfold closedNullLevelContent closedNullLevel
  rw [RationalAxisBox.differenceContent_eq_measureReal,union_clippedBoxes]
  have hSet : B.region \ (B.region ∩ removedRegion f N) = B.region \ removedRegion f N := by
    ext x
    simp only [Set.mem_sdiff,mem_inter_iff]
    tauto
  rw [hSet,measureReal_def,measureReal_def]
  have hAE : B.openInterior \ removedRegion f N =ᵐ[(volume : Measure (Fin n → ℝ))] B.region \ removedRegion f N := by
    filter_upwards [B.openInterior_ae_eq_region] with x hx
    change (B.openInterior x ∧ x ∉ removedRegion f N) = (B.region x ∧ x ∉ removedRegion f N)
    rw [hx]
  exact congrArg ENNReal.toReal (measure_congr hAE).symm

end ClippedRemoval


section OpenWireRegions

variable {n : ℕ}

/-- The open subset represented by a finite union of cut regions. -/
def regionListSet (P : List (List (Cut n))) : Set (Fin n → ℝ) :=
  ⋃ p ∈ P, openRegion p

private def boxCutsWire (n : ℕ) (B : AxisBoxWire) (outside : Bool) : List (Cut n) :=
  ((List.finRange n).map (fun i => (i,!outside,(B.getD i.val defaultAxisPair).1))) ++
    (List.finRange n).map (fun i => (i,outside,(B.getD i.val defaultAxisPair).2))

private theorem primrec_boxCutsWire (n : ℕ) (outside : Bool) :
    Primrec (fun B => boxCutsWire n B outside) := by
  let X := AxisBoxWire × Fin n
  have hi : Primrec (fun x : X => x.2.val) := (Primrec.encode : Primrec (encode : Fin n → ℕ)).comp Primrec.snd
  have hp : Primrec (fun x : X => x.1.getD x.2.val defaultAxisPair) :=
    (Primrec.list_getD _).comp Primrec.fst hi
  have hl : Primrec (fun x : X => (x.2,!outside,(x.1.getD x.2.val defaultAxisPair).1)) :=
    Primrec.snd.pair ((Primrec.const (!outside)).pair (Primrec.fst.comp hp))
  have hu : Primrec (fun x : X => (x.2,outside,(x.1.getD x.2.val defaultAxisPair).2)) :=
    Primrec.snd.pair ((Primrec.const outside).pair (Primrec.snd.comp hp))
  exact Primrec.list_append.comp (Primrec.list_map (Primrec.const (List.finRange n)) hl.to₂)
    (Primrec.list_map (Primrec.const (List.finRange n)) hu.to₂)

private theorem openRegion_boxCutsWire (B : RationalAxisBox n) :
    openRegion (boxCutsWire n (encodeAxisBox B) false) = B.openInterior := by
  ext x
  simp only [openRegion,boxCutsWire,List.mem_append,List.mem_map,List.mem_finRange,true_and,encodeAxisBox_getD,
    RationalAxisBox.openInterior,mem_ofPred_eq,Set.mem_pi,mem_univ,true_implies,mem_Ioo,Bool.not_false]
  constructor
  · intro h i
    have hl := h (i,true,encode (B.lo i)) (Or.inl ⟨i,rfl⟩)
    have hu := h (i,false,encode (B.hi i)) (Or.inr ⟨i,rfl⟩)
    exact ⟨by simpa [Cut.holds,encodek] using hl,by simpa [Cut.holds,encodek] using hu⟩
  · rintro h c (⟨i,rfl⟩|⟨i,rfl⟩)
    · simpa [Cut.holds,encodek] using (h i).1
    · simpa [Cut.holds,encodek] using (h i).2

private def boxesOutsideWire (n : ℕ) (B : AxisBoxWire) : List (List (Cut n)) :=
  (boxCutsWire n B true).map (fun c => [c])

private theorem primrec_boxesOutsideWire (n : ℕ) : Primrec (boxesOutsideWire n) :=
  Primrec.list_map (primrec_boxCutsWire n true)
    ((Primrec.list_cons.comp Primrec.id (Primrec.const [])).comp₂ Primrec₂.right)

private theorem outsideWire_eq (B : RationalAxisBox n) :
    regionListSet (boxesOutsideWire n (encodeAxisBox B)) = B.regionᶜ := by
  ext x
  have hEx : x ∈ regionListSet (boxesOutsideWire n (encodeAxisBox B)) ↔
      ∃ c ∈ boxCutsWire n (encodeAxisBox B) true, Cut.holds c x := by
    simp only [regionListSet,boxesOutsideWire,mem_iUnion,List.mem_map,openRegion,Set.mem_ofPred_eq]
    constructor
    · rintro ⟨_,⟨c,hc,rfl⟩,h⟩
      exact ⟨c,hc,h c List.mem_cons_self⟩
    · rintro ⟨c,hc,h⟩
      exact ⟨[c],⟨c,hc,rfl⟩,fun q hq => by simpa only [List.mem_singleton.mp hq] using h⟩
  rw [hEx]
  simp only [boxCutsWire,List.mem_append,List.mem_map,List.mem_finRange,true_and,encodeAxisBox_getD,
    Bool.not_true,RationalAxisBox.region,closedBox,mem_compl_iff,mem_ofPred_eq,not_forall,not_and_or,not_le]
  constructor
  · rintro ⟨_,(⟨i,rfl⟩|⟨i,rfl⟩),h⟩
    · exact ⟨i,Or.inl (by simpa [Cut.holds,encodek] using h)⟩
    · exact ⟨i,Or.inr (by simpa [Cut.holds,encodek] using h)⟩
  · rintro ⟨i,h|h⟩
    · exact ⟨_,Or.inl ⟨i,rfl⟩,by simpa [Cut.holds,encodek] using h⟩
    · exact ⟨_,Or.inr ⟨i,rfl⟩,by simpa [Cut.holds,encodek] using h⟩

private def intersectCutLists (P Q : List (List (Cut n))) : List (List (Cut n)) :=
  P.flatMap (fun p => Q.map (p++ · ))

private theorem primrec_intersectCutLists (n : ℕ) :
    Primrec₂ (intersectCutLists (n := n)) := by
  let X := List (List (Cut n)) × List (List (Cut n))
  have h : Primrec₂ (fun (x : X) (p : List (Cut n)) => x.2.map (p++ · )) :=
    (Primrec.list_map (Primrec.snd.comp Primrec.fst)
      (Primrec.list_append.comp₂ (Primrec.snd.comp₂ Primrec₂.left) Primrec₂.right)).to₂
  exact (Primrec.list_flatMap Primrec.fst h).to₂

private theorem regionListSet_intersect (P Q : List (List (Cut n))) :
    regionListSet (intersectCutLists P Q) = regionListSet P ∩ regionListSet Q := by
  ext x
  simp only [regionListSet,intersectCutLists,mem_iUnion,mem_inter_iff,List.mem_flatMap,List.mem_map]
  constructor
  · rintro ⟨_,⟨p,hp,q,hq,rfl⟩,hx⟩
    exact ⟨⟨p,hp,fun c hc => hx c (List.mem_append_left _ hc)⟩,
      ⟨q,hq,fun c hc => hx c (List.mem_append_right _ hc)⟩⟩
  · rintro ⟨⟨p,hp,hx⟩,⟨q,hq,hy⟩⟩
    refine ⟨p++q,⟨p,hp,q,hq,rfl⟩,fun c hc => ?_⟩
    rcases List.mem_append.mp hc with hc | hc
    · exact hx c hc
    · exact hy c hc

/-- Open cut regions for the complement of finitely many closed boxes
inside one open box. Each output region is an intersection of open cuts. -/
def differenceOpenRegionsWire (n : ℕ) (B : AxisBoxWire) (L : List AxisBoxWire) : List (List (Cut n)) :=
  L.foldl (fun P D => intersectCutLists P (boxesOutsideWire n D)) [boxCutsWire n B false]

theorem primrec_differenceOpenRegionsWire (n : ℕ) : Primrec₂ (differenceOpenRegionsWire n) := by
  let X := AxisBoxWire × List AxisBoxWire
  have hi : Primrec (fun x : X => [boxCutsWire n x.1 false]) :=
    Primrec.list_cons.comp ((primrec_boxCutsWire n false).comp Primrec.fst) (Primrec.const [])
  have hstep : Primrec₂ (fun (_ : X) (p : List (List (Cut n)) × AxisBoxWire) =>
      intersectCutLists p.1 (boxesOutsideWire n p.2)) :=
    (primrec_intersectCutLists n).comp₂ (Primrec.fst.comp₂ Primrec₂.right)
      ((primrec_boxesOutsideWire n).comp₂ (Primrec.snd.comp₂ Primrec₂.right))
  exact (Primrec.list_foldl Primrec.snd hi hstep).to₂

private theorem regions_fold_outside (P : List (List (Cut n))) (L : List (RationalAxisBox n)) :
    regionListSet ((L.map encodeAxisBox).foldl (fun P D => intersectCutLists P (boxesOutsideWire n D)) P) =
      regionListSet P \ RationalAxisBox.unionList L := by
  induction L generalizing P with
  | nil => simp [regionListSet]
  | cons D L ih =>
    simp only [List.map_cons,List.foldl_cons,ih,regionListSet_intersect,outsideWire_eq,RationalAxisBox.unionList_cons]
    ext x
    simp only [Set.mem_sdiff,mem_inter_iff,mem_compl_iff,mem_union]
    tauto

theorem differenceOpenRegionsWire_spec (B : RationalAxisBox n) (L : List (RationalAxisBox n)) :
    regionListSet (differenceOpenRegionsWire n (encodeAxisBox B) (L.map encodeAxisBox)) =
      B.openInterior \ RationalAxisBox.unionList L := by
  rw [differenceOpenRegionsWire,regions_fold_outside]
  have h : regionListSet [boxCutsWire n (encodeAxisBox B) false] = B.openInterior := by
    simpa only [regionListSet,List.mem_singleton,iUnion_iUnion_eq_left] using openRegion_boxCutsWire B
  rw [h]

end OpenWireRegions


section ClippedRemovalWire

variable {n : ℕ}

private def clipPairWire (p : ℕ × ℕ) (greater : Bool) (a δ : ℕ) : ℕ × ℕ :=
  bif greater then (ratMaxCode p.1 (ratAddCode a δ),p.2)
  else (p.1,ratMinWire p.2 (ratSubCode a δ))

private theorem primrec_clipPairWire :
    Primrec (fun x : (ℕ × ℕ) × Bool × ℕ × ℕ => clipPairWire x.1 x.2.1 x.2.2.1 x.2.2.2) := by
  let X := (ℕ × ℕ) × Bool × ℕ × ℕ
  have hl : Primrec (fun x : X => x.1.1) := Primrec.fst.comp Primrec.fst
  have hu : Primrec (fun x : X => x.1.2) := Primrec.snd.comp Primrec.fst
  have hg : Primrec (fun x : X => x.2.1) := Primrec.fst.comp Primrec.snd
  have ha : Primrec (fun x : X => x.2.2.1) := Primrec.fst.comp (Primrec.snd.comp Primrec.snd)
  have hδ : Primrec (fun x : X => x.2.2.2) := Primrec.snd.comp (Primrec.snd.comp Primrec.snd)
  exact Primrec.cond hg
    ((primrec_ratMaxCode.comp hl (primrec_ratAddCode.comp ha hδ)).pair hu)
    (hl.pair (primrec_ratMinWire.comp hu (primrec_ratSubCode.comp ha hδ)))

private def clipStepWire (δ : ℕ) (B : Option AxisBoxWire) (c : Cut n) : Option AxisBoxWire :=
  bif (decode (α := ℚ) c.2.2).isSome then
    B.map (fun L => L.set c.1.val (clipPairWire (L.getD c.1.val defaultAxisPair) c.2.1 c.2.2 δ))
  else none

set_option maxHeartbeats 1000000 in
private theorem primrec_clipStepWire (n : ℕ) :
    Primrec (fun x : ℕ × Option AxisBoxWire × Cut n => clipStepWire x.1 x.2.1 x.2.2) := by
  let X := ℕ × Option AxisBoxWire × Cut n
  let Y := X × AxisBoxWire
  have hC : Primrec (fun x : X => x.2.2) := Primrec.snd.comp Primrec.snd
  have ha : Primrec (fun x : X => x.2.2.2.2) := Primrec.snd.comp (Primrec.snd.comp hC)
  have hB : Primrec (fun x : X => x.2.1) := Primrec.fst.comp Primrec.snd
  have hi : Primrec (fun x : X => x.2.2.1.val) := (Primrec.encode : Primrec (encode : Fin n → ℕ)).comp (Primrec.fst.comp hC)
  have hs : Primrec (fun x : X => x.2.2.2.1) := Primrec.fst.comp (Primrec.snd.comp hC)
  have hidx : Primrec (fun y : Y => y.1.2.2.1.val) := hi.comp Primrec.fst
  have hp : Primrec (fun y : Y => y.2.getD y.1.2.2.1.val defaultAxisPair) :=
    (Primrec.list_getD _).comp Primrec.snd hidx
  have hclip : Primrec (fun y : Y => clipPairWire (y.2.getD y.1.2.2.1.val defaultAxisPair)
      y.1.2.2.2.1 y.1.2.2.2.2 y.1.1) :=
    primrec_clipPairWire.comp (hp.pair ((hs.comp Primrec.fst).pair
      ((ha.comp Primrec.fst).pair (Primrec.fst.comp Primrec.fst))))
  exact Primrec.cond (primrec_rationalDecode_isSome.comp ha)
    (Primrec.option_map hB ((Primrec.list_set.comp Primrec.snd (hidx.pair hclip)).to₂))
    (Primrec.const none)

private theorem encodeAxisBox_clippedAt (B : RationalAxisBox n) (i : Fin n) (greater : Bool) (a δ : ℚ) :
    (encodeAxisBox B).set i.val (clipPairWire ((encodeAxisBox B).getD i.val defaultAxisPair) greater (encode a) (encode δ)) =
      encodeAxisBox (clippedAt B i greater a δ) := by
  rw [encodeAxisBox_getD]
  apply List.ext_getElem (by simp only [List.length_set,encodeAxisBox_length])
  intro j h₁ h₂
  have hj : j < n := by simpa only [encodeAxisBox_length] using h₂
  by_cases h : j = i.val
  · subst j
    cases greater <;> simp only [encodeAxisBox,clipPairWire,Bool.cond_false,Bool.cond_true,ratSubCode_encode,
      ratAddCode_encode,ratMaxCode_encode,ratMinWire_encode,List.getElem_set_self,List.getElem_ofFn,
      clippedAt,Bool.false_eq_true,ite_false,ite_true,Fin.eta,Function.update_self]
  · have hjne : (⟨j,hj⟩ : Fin n) ≠ i := fun he => h (congrArg Fin.val he)
    cases greater <;> simp only [encodeAxisBox,List.getElem_set_ne (Ne.symm h),List.getElem_ofFn,clippedAt,
      Bool.false_eq_true,ite_false,ite_true,Function.update_of_ne hjne]

private theorem clipStepWire_encode (δ : ℚ) (B : Option (RationalAxisBox n)) (c : Cut n) :
    clipStepWire (encode δ) (B.map encodeAxisBox) c = (clipStep δ B c).map encodeAxisBox := by
  cases B with
  | none =>
    cases h : decode (α := ℚ) c.2.2 <;> simp [clipStepWire,clipStep,h]
  | some B =>
    cases h : decode (α := ℚ) c.2.2 with
    | none => simp [clipStepWire,clipStep,h]
    | some a =>
      simp only [clipStepWire,clipStep,h,Option.map_some,Option.bind_some,Option.isSome_some,Bool.cond_true]
      rw [← encode_rat_of_decode h,encodeAxisBox_clippedAt]

private def clipTightenedWire (δ : ℕ) (B : AxisBoxWire) (C : Option (List (Cut n))) :
    Option AxisBoxWire :=
  C.bind (fun L => L.foldl (clipStepWire δ) (some B))

set_option maxHeartbeats 1000000 in
private theorem primrec_clipTightenedWire (n : ℕ) :
    Primrec (fun x : ℕ × AxisBoxWire × Option (List (Cut n)) => clipTightenedWire x.1 x.2.1 x.2.2) := by
  let X := ℕ × AxisBoxWire × Option (List (Cut n))
  let Y := X × List (Cut n)
  have hC : Primrec (fun x : X => x.2.2) := Primrec.snd.comp Primrec.snd
  have hinit : Primrec (fun y : Y => some y.1.2.1) :=
    Primrec.option_some_iff.mpr (Primrec.fst.comp (Primrec.snd.comp Primrec.fst))
  have harg : Primrec (fun z : Y × Option AxisBoxWire × Cut n => (z.1.1.1,z.2.1,z.2.2)) :=
    (Primrec.fst.comp (Primrec.fst.comp Primrec.fst)).pair Primrec.snd
  have hstep : Primrec₂ (fun (y : Y) (p : Option AxisBoxWire × Cut n) => clipStepWire y.1.1 p.1 p.2) :=
    (Primrec.comp (f := fun x : ℕ × Option AxisBoxWire × Cut n => clipStepWire x.1 x.2.1 x.2.2)
      (g := fun z : Y × Option AxisBoxWire × Cut n => (z.1.1.1,z.2.1,z.2.2))
      (primrec_clipStepWire n) harg).to₂
  have hf : Primrec₂ (fun (x : X) (L : List (Cut n)) => L.foldl (clipStepWire x.1) (some x.2.1)) :=
    (Primrec.list_foldl Primrec.snd hinit hstep).to₂
  exact Primrec.option_bind hC hf

private theorem clipTightenedWire_encode (δ : ℚ) (B : RationalAxisBox n) (C : Option (List (Cut n))) :
    clipTightenedWire (encode δ) (encodeAxisBox B) C = (clipTightened δ B C).map encodeAxisBox := by
  have h (L : List (Cut n)) (T : Option (RationalAxisBox n)) :
      L.foldl (clipStepWire (encode δ)) (T.map encodeAxisBox) =
        (L.foldl (clipStep δ) T).map encodeAxisBox := by
    induction L generalizing T with
    | nil => rfl
    | cons c L ih => simp only [List.foldl_cons,clipStepWire_encode,ih]
  cases C with
  | none => rfl
  | some L => exact h L (some B)

private def clippedBoxesWire (n : ℕ) (x : ℕ × AxisBoxWire × List (Option (List (Cut n)))) : List AxisBoxWire :=
  x.2.2.filterMap (clipTightenedWire x.1 x.2.1)

private theorem primrec_clippedBoxesWire (n : ℕ) : Primrec (clippedBoxesWire n) := by
  let X := ℕ × AxisBoxWire × List (Option (List (Cut n)))
  have hC : Primrec (fun x : X => x.2.2) := Primrec.snd.comp Primrec.snd
  have hf : Primrec₂ (fun (x : X) (c : Option (List (Cut n))) => clipTightenedWire x.1 x.2.1 c) :=
    (primrec_clipTightenedWire n).comp₂
      (Primrec₂.pair.comp₂ (Primrec.fst.comp₂ Primrec₂.left)
        (Primrec₂.pair.comp₂ ((Primrec.fst.comp (Primrec.snd : Primrec (Prod.snd : X → _))).comp₂ Primrec₂.left)
          Primrec₂.right))
  exact Primrec.listFilterMap hC hf

private theorem clippedBoxesWire_encode (B : RationalAxisBox n) (f : ℕ → Option (List (Cut n))) (N : ℕ) :
    clippedBoxesWire n (encode (shrinkMargin N),encodeAxisBox B,(List.range N).map f) =
      (clippedBoxes B f N).map encodeAxisBox := by
  simp only [clippedBoxesWire,clippedBoxes,clipTightenedWire_encode,List.map_filterMap]

end ClippedRemovalWire


section MartinLofTests

variable {n : ℕ}

/-- A standard uniformly effectively open test, with level k allowed
Lebesgue measure at most 2 to the power minus k. -/
structure MartinLofTest (n : ℕ) where
  enum : ℕ × ℕ → Option (List (Cut n))
  computable_enum : Computable enum
  volume_le : ∀ k, volume (⋃ j, listedRegion (enum (k,j))) ≤ ENNReal.ofReal (1/((2 : ℝ)^k))

def MartinLofTest.level (T : MartinLofTest n) (k : ℕ) : Set (Fin n → ℝ) :=
  ⋃ j, listedRegion (T.enum (k,j))

def MartinLofRandom (v : Fin n → ℝ) : Prop :=
  ∀ T : MartinLofTest n, ∃ k, v ∉ T.level k

private def rationalFromNatWire (k : ℕ) : ℕ := Nat.pair (2*k) 1

private theorem primrec_rationalFromNatWire : Primrec rationalFromNatWire :=
  Primrec₂.natPair.comp (Primrec.nat_mul.comp (Primrec.const 2) Primrec.id) (Primrec.const 1)

private theorem rationalFromNatWire_encode (k : ℕ) : rationalFromNatWire k = encode (k : ℚ) := by
  change Nat.pair (encode (k : ℤ)) 1 = _
  rw [← Int.cast_natCast]
  change Nat.pair (encode (k : ℤ)) 1 = Nat.pair (encode ((k : ℤ) : ℚ).num) ((k : ℤ) : ℚ).den
  simp

private def shrinkMarginWire (N : ℕ) : ℕ :=
  ratDivCode (encode (1 : ℚ)) (rationalFromNatWire (N+1))

private theorem primrec_shrinkMarginWire : Primrec shrinkMarginWire :=
  primrec_ratDivCode.comp (Primrec.const _) (primrec_rationalFromNatWire.comp Primrec.succ)

private theorem shrinkMarginWire_encode (N : ℕ) : shrinkMarginWire N = encode (shrinkMargin N) := by
  simp only [shrinkMarginWire,rationalFromNatWire_encode,ratDivCode_encode,Nat.cast_add,Nat.cast_one,shrinkMargin]

private def mlBudget (k : ℕ) : ℚ := 1/((2 : ℚ)^k)

private def mlBudgetWire (k : ℕ) : ℕ :=
  ratDivCode (encode (1 : ℚ)) (rationalFromNatWire (2^k))

private theorem primrec_mlBudgetWire : Primrec mlBudgetWire := by
  have hpow : Primrec (fun k : ℕ => (2 : ℕ)^k) := by
    have hstep : Primrec₂ (fun (_ : ℕ) (acc : ℕ) => acc*2) :=
      Primrec.nat_mul.comp₂ Primrec₂.right (Primrec.const 2).to₂
    apply (Primrec.nat_rec₁ (1 : ℕ) hstep).of_eq
    intro k
    induction k with
    | zero => rfl
    | succ k ih =>
      change (Nat.rec 1 (fun _ a => a*2) k)*2 = _
      rw [ih,pow_succ]
  exact primrec_ratDivCode.comp (Primrec.const _) (primrec_rationalFromNatWire.comp hpow)

private theorem mlBudgetWire_encode (k : ℕ) : mlBudgetWire k = encode (mlBudget k) := by
  simp only [mlBudgetWire,rationalFromNatWire_encode,ratDivCode_encode,Nat.cast_pow,Nat.cast_ofNat,mlBudget]

private theorem computable_prefix {τ : Type*} [Primcodable τ] {f : ℕ → τ} (hf : Computable f) :
    Computable (fun N => (List.range N).map f) := by
  let X := ℕ × ℕ × List τ
  have hstep : Computable₂ (fun (_ : ℕ) (p : ℕ × List τ) => p.2 ++ [f p.1]) :=
    (Computable.list_concat.comp (Computable.snd.comp (Computable.snd : Computable (Prod.snd : X → _)))
      (hf.comp (Computable.fst.comp Computable.snd))).to₂
  apply (Computable.nat_rec Computable.id (Computable.const ([] : List τ)) hstep).of_eq
  intro N
  induction N with
  | zero => rfl
  | succ N ih =>
    change (Nat.rec (motive := fun _ => List τ) [] (fun j out => out++[f j]) N) ++ [f N] =
      (List.range (N+1)).map f
    rw [show (Nat.rec (motive := fun _ => List τ) [] (fun j out => out++[f j]) N) =
      (List.range N).map f from ih]
    simp only [List.range_succ,List.map_append,List.map_cons,List.map_nil]

private def clippedPrefixWire (B : RationalAxisBox n) (f : ℕ → Option (List (Cut n))) (N : ℕ) :
    List AxisBoxWire :=
  clippedBoxesWire n (shrinkMarginWire N,encodeAxisBox B,(List.range N).map f)

private theorem computable_clippedPrefixWire (B : RationalAxisBox n) {f : ℕ → Option (List (Cut n))}
    (hf : Computable f) : Computable (clippedPrefixWire B f) :=
  (primrec_clippedBoxesWire n).to_comp.comp
    (primrec_shrinkMarginWire.to_comp.pair ((Computable.const _).pair (computable_prefix hf)))

private theorem clippedPrefixWire_encode (B : RationalAxisBox n)
    (f : ℕ → Option (List (Cut n))) (N : ℕ) :
    clippedPrefixWire B f N = (clippedBoxes B f N).map encodeAxisBox := by
  rw [clippedPrefixWire,shrinkMarginWire_encode,clippedBoxesWire_encode]

private def levelWireScore (B : RationalAxisBox n) (f : ℕ → Option (List (Cut n))) (N : ℕ) : ℕ :=
  differenceContentWire (encodeAxisBox B) (clippedPrefixWire B f N)

private theorem computable_levelWireScore (B : RationalAxisBox n) {f : ℕ → Option (List (Cut n))}
    (hf : Computable f) : Computable (levelWireScore B f) :=
  primrec_differenceContentWire.to_comp.comp (Computable.const _) (computable_clippedPrefixWire B hf)

private theorem levelWireScore_encode (B : RationalAxisBox n) (f : ℕ → Option (List (Cut n))) (N : ℕ) :
    levelWireScore B f N = encode (closedNullLevelContent B f N) := by
  rw [levelWireScore,clippedPrefixWire_encode,differenceContentWire_encode,closedNullLevelContent]

private def levelWireRegions (B : RationalAxisBox n) (f : ℕ → Option (List (Cut n))) (N : ℕ) :
    List (List (Cut n)) :=
  differenceOpenRegionsWire n (encodeAxisBox B) (clippedPrefixWire B f N)

private theorem computable_levelWireRegions (B : RationalAxisBox n) {f : ℕ → Option (List (Cut n))}
    (hf : Computable f) : Computable (levelWireRegions B f) :=
  (primrec_differenceOpenRegionsWire n).to_comp.comp (Computable.const _) (computable_clippedPrefixWire B hf)

theorem regionListSet_levelWireRegions (B : RationalAxisBox n) (f : ℕ → Option (List (Cut n))) (N : ℕ) :
    regionListSet (levelWireRegions B f N) = closedNullLevel B f N := by
  rw [levelWireRegions,clippedPrefixWire_encode,differenceOpenRegionsWire_spec,union_clippedBoxes]
  ext x
  simp only [closedNullLevel,Set.mem_sdiff,mem_inter_iff]
  have hsub : B.openInterior ⊆ B.region := by
    intro y hy i
    exact ⟨(hy i (mem_univ i)).1.le,(hy i (mem_univ i)).2.le⟩
  constructor
  · exact fun hx => ⟨hx.1,fun h => hx.2 ⟨hsub hx.1,h⟩⟩
  · exact fun hx => ⟨hx.1,fun h => hx.2 h.2⟩

private def mlBudgetAccept (B : RationalAxisBox n) (f : ℕ → Option (List (Cut n)))
    (x : ℕ × ℕ) : Bool :=
  ratLeCode (levelWireScore B f x.2) (mlBudgetWire x.1)

private theorem computable_mlBudgetAccept (B : RationalAxisBox n) {f : ℕ → Option (List (Cut n))}
    (hf : Computable f) : Computable (mlBudgetAccept B f) :=
  primrec_ratLeCode.to_comp.comp ((computable_levelWireScore B hf).comp Computable.snd)
    (primrec_mlBudgetWire.to_comp.comp Computable.fst)

private theorem closedNullLevel_volume_eq (B : RationalAxisBox n) (f : ℕ → Option (List (Cut n))) (N : ℕ) :
    volume (closedNullLevel B f N) = ENNReal.ofReal (closedNullLevelContent B f N : ℝ) := by
  rw [closedNullLevelContent_eq_measureReal,measureReal_def,ENNReal.ofReal_toReal]
  apply measure_ne_top_of_subset (Set.sdiff_subset (s := B.openInterior) (t := removedRegion f N))
  rw [measure_congr B.openInterior_ae_eq_region]
  exact B.measure_region_ne_top

private theorem mlBudgetAccept_iff (B : RationalAxisBox n) (f : ℕ → Option (List (Cut n))) (k N : ℕ) :
    mlBudgetAccept B f (k,N) = true ↔ volume (closedNullLevel B f N) ≤ ENNReal.ofReal (1/((2 : ℝ)^k)) := by
  rw [mlBudgetAccept,levelWireScore_encode,mlBudgetWire_encode,ratLeCode_encode,decide_eq_true_eq,
    closedNullLevel_volume_eq]
  have h : (mlBudget k : ℝ) = 1/((2 : ℝ)^k) := by
    simp only [mlBudget,Rat.cast_div,Rat.cast_pow,Rat.cast_one,Rat.cast_ofNat]
  rw [← h,ENNReal.ofReal_le_ofReal_iff (by rw [h]; positivity),Rat.cast_le]

private theorem exists_mlBudgetAccept (B : RationalAxisBox n) (f : ℕ → Option (List (Cut n)))
    {C : Set (Fin n → ℝ)} (hC : Cᶜ = ⋃ j, listedRegion (f j)) (hB : C ⊆ B.openInterior)
    (hnull : volume C = 0) (k : ℕ) : ∃ N, mlBudgetAccept B f (k,N) = true := by
  have hlim := volume_closedNullLevel_tendsto_zero B f hC hB hnull
  have hε : 0 < ENNReal.ofReal (1/((2 : ℝ)^k)) := ENNReal.ofReal_pos.mpr (by positivity)
  obtain ⟨N,hN⟩ := eventually_atTop.mp ((tendsto_order.mp hlim).2 _ hε)
  exact ⟨N,(mlBudgetAccept_iff B f k N).mpr (hN N le_rfl).le⟩

private theorem levelRegions_getElem_union (L : List (List (Cut n))) :
    (⋃ i : ℕ, listedRegion L[i]?) = regionListSet L := by
  ext x
  constructor
  · intro hx
    obtain ⟨i,hi⟩ := mem_iUnion.mp hx
    cases h : L[i]? with
    | none => simp only [h,listedRegion,Option.elim_none,mem_empty_iff_false] at hi
    | some C =>
      have hmem := List.mem_of_getElem? h
      exact mem_iUnion.mpr ⟨C,mem_iUnion.mpr ⟨hmem,by simpa only [h,listedRegion,Option.elim_some] using hi⟩⟩
  · intro hx
    simp only [regionListSet,mem_iUnion] at hx
    obtain ⟨C,hC,hx⟩ := hx
    obtain ⟨i,hi,hget⟩ := List.mem_iff_getElem.mp hC
    exact mem_iUnion.mpr ⟨i,by simpa only [List.getElem?_eq_getElem hi,hget,listedRegion,Option.elim_some] using hx⟩

/-- An effectively closed null set contained in the interior of a rational
box is covered by all levels of one standard Martin-Löf test. -/
theorem exists_martinLofTest_cover_of_bounded_effectivelyClosed_null
    {C : Set (Fin n → ℝ)} (hC : EffectivelyClosed C) (hnull : volume C = 0)
    (B : RationalAxisBox n) (hB : C ⊆ B.openInterior) :
    ∃ T : MartinLofTest n, ∀ k, C ⊆ T.level k := by
  obtain ⟨f,hf,hComp⟩ := hC
  have hTerm (k : ℕ) := exists_mlBudgetAccept B f hComp hB hnull k
  let stage (k : ℕ) := Nat.find (hTerm k)
  have hStage : Computable stage := Computable.find
    ⟨inferInstance,(computable_mlBudgetAccept B hf).of_eq (fun _ => by simp)⟩ hTerm
  let L (k : ℕ) := levelWireRegions B f (stage k)
  have hL : Computable L := (computable_levelWireRegions B hf).comp hStage
  let T : MartinLofTest n :=
    ⟨fun ki => (L ki.1)[ki.2]?,
      Computable.list_getElem?.comp (hL.comp Computable.fst) Computable.snd,
      fun k => by
        change volume (⋃ i : ℕ, listedRegion (L k)[i]?) ≤ _
        rw [levelRegions_getElem_union,regionListSet_levelWireRegions]
        exact (mlBudgetAccept_iff B f k (stage k)).mp (Nat.find_spec (hTerm k))⟩
  refine ⟨T,fun k x hx => ?_⟩
  change x ∈ ⋃ i : ℕ, listedRegion (L k)[i]?
  rw [levelRegions_getElem_union,regionListSet_levelWireRegions]
  have hI : x ∈ ⋂ N, closedNullLevel B f N := by
    simpa only [iInter_closedNullLevel B f hComp hB] using hx
  exact mem_iInter.mp hI (stage k)

/-- The usual Martin-Löf randomness condition implies the Kurtz
condition used for the all-energy Fourier coefficient theorem. -/
theorem kurtzRandom_of_martinLofRandom {v : Fin n → ℝ} (hv : MartinLofRandom v) : KurtzRandom v := by
  intro C hC hnull hvC
  obtain ⟨l,u,hvB,_⟩ := exists_closedBox_subset_open (isOpen_univ : IsOpen (Set.univ : Set (Fin n → ℝ))) (mem_univ v)
  let D := C ∩ closedBox l u
  have hDec : EffectivelyClosed D := by
    unfold EffectivelyClosed D
    rw [compl_inter]
    exact hC.union (effectivelyOpen_closedBox_compl l u)
  have hDnull : volume D = 0 := measure_mono_null inter_subset_left hnull
  let B : RationalAxisBox n := ⟨fun i => l i-1,fun i => u i+1⟩
  have hSub : D ⊆ B.openInterior := by
    intro x hx i _
    have hBounds := hx.2 i
    simp only [B,Rat.cast_sub,Rat.cast_add,Rat.cast_one,mem_Ioo]
    constructor <;> linarith only [hBounds.1,hBounds.2]
  obtain ⟨T,hT⟩ := exists_martinLofTest_cover_of_bounded_effectivelyClosed_null hDec hDnull B hSub
  obtain ⟨k,hk⟩ := hv T
  exact hk (hT k ⟨hvC,hvB⟩)

end MartinLofTests


end PeriodicAcoustic.EffectiveCoefficients
