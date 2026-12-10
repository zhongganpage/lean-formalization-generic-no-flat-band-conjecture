import PeriodicAcoustic.EtaExteriorFloorCode
import PeriodicAcoustic.EtaRationalSchurRectangleData

/-! Scalar bounds and margins of the exact rectangle test in the
primitive-recursive code model. -/

namespace PeriodicAcoustic.Inertia.R159

open Encodable

private def ratMaxCode (a b : ℕ) : ℕ := bif ratLeCode a b then b else a

private theorem primrec_ratMaxCode : Primrec₂ ratMaxCode :=
  (Primrec.cond primrec_ratLeCode Primrec.snd Primrec.fst).to₂

private theorem ratMaxCode_encode (a b : ℚ) : ratMaxCode (encode a) (encode b) = encode (max a b) := by
  unfold ratMaxCode
  by_cases h : a ≤ b
  · simp [ratLeCode_encode,h]
  · simp [ratLeCode_encode,h,max_eq_left (le_of_not_ge h)]

private def ratAbsCode (a : ℕ) : ℕ := bif ratLeCode (encode (0 : ℚ)) a then a else ratNegCode a

private theorem primrec_ratAbsCode : Primrec ratAbsCode :=
  Primrec.cond (primrec_ratLeCode.comp (Primrec.const _) Primrec.id) Primrec.id primrec_ratNegCode

private theorem ratAbsCode_encode (a : ℚ) : ratAbsCode (encode a) = encode |a| := by
  unfold ratAbsCode
  by_cases h : 0 ≤ a
  · simp [ratLeCode_encode,h,abs_of_nonneg h]
  · simp [ratLeCode_encode,ratNegCode_encode,h,abs_of_neg (lt_of_not_ge h)]

private theorem primrec_mem_labelCodes : PrimrecRel (fun (i : ℕ) (L : List ℕ) => i ∈ L) := by
  let X := ℕ × List ℕ
  have ht : PrimrecPred (fun y : X × ℕ => y.2 = y.1.1) :=
    Primrec.eq.comp Primrec.snd (Primrec.fst.comp Primrec.fst)
  have h : Primrec (fun x : X => x.2.any (fun j => decide (j = x.1))) :=
    primrec_listAny Primrec.snd ht.decide.to₂
  apply Primrec₂.primrecRel
  exact h.to₂.of_eq (fun _ _ => by apply Bool.eq_iff_iff.mpr; simp [List.any_eq_true])

def etaTrialLabelsDisjointCode (S F : List ℕ) : Bool := F.all (fun i => decide (i ∉ S))

theorem primrec_etaTrialLabelsDisjointCode : Primrec₂ etaTrialLabelsDisjointCode :=
  (primrec_listAll Primrec.snd
    (primrec_mem_labelCodes.comp Primrec.snd (Primrec.fst.comp Primrec.fst)).not.decide.to₂).to₂

private theorem mem_orderedTrialLabels (S : Finset Index) (n : ℕ) :
    n ∈ orderedTrialLabels S ↔ ∃ i ∈ S, encode i = n := by
  simp only [orderedTrialLabels,List.mem_map,Encodable.mem_sortedUniv,true_and]
  exact ⟨fun ⟨i,hi⟩ => ⟨i.val,i.property,hi⟩,fun ⟨i,hi,he⟩ => ⟨⟨i,hi⟩,he⟩⟩

theorem etaTrialLabelsDisjointCode_encode (S F : Finset Index) :
    etaTrialLabelsDisjointCode (orderedTrialLabels S) (orderedTrialLabels F) = decide (Disjoint F S) := by
  apply Bool.eq_iff_iff.mpr
  simp only [etaTrialLabelsDisjointCode,List.all_eq_true,decide_eq_true_eq,mem_orderedTrialLabels]
  constructor
  · intro h
    apply Finset.disjoint_left.mpr
    intro i hF hS
    exact h (encode i) ⟨i,hF,rfl⟩ ⟨i,hS,rfl⟩
  · intro h i ⟨m,hm,hi⟩ ⟨n,hn,he⟩
    have hnm : n = m := encode_injective (he.trans hi.symm)
    exact Finset.disjoint_left.mp h hm (hnm ▸ hn)

abbrev BoundsGuardInput := (ℕ × ℕ) × (ℕ × ℕ) × (ℕ × ℕ) × List ℕ × List ℕ

/-- Ordered amplitude and energy ends, floor and cap, and the trial labels. -/
def etaRectangleBoundsCode (x : BoundsGuardInput) : Bool :=
  let ((al,ar),(el,er),(a,cap),S,F) := x
  etaTrialLabelsDisjointCode S F && ratLeCode al ar && ratLeCode el er && ratLeCode er cap &&
    ratLtCode (encode (0 : ℚ)) a && ratLeCode a (encode (1/50 : ℚ)) &&
    ratLeCode a (ratSubCode (encode (1 : ℚ)) (ratMaxCode (ratAbsCode al) (ratAbsCode ar)))

theorem primrec_etaRectangleBoundsCode : Primrec etaRectangleBoundsCode := by
  let X := BoundsGuardInput
  have ha : Primrec (fun x : X => x.1) := Primrec.fst
  have he : Primrec (fun x : X => x.2.1) := Primrec.fst.comp Primrec.snd
  have htail : Primrec (fun x : X => x.2.2) := Primrec.snd.comp Primrec.snd
  have hac : Primrec (fun x : X => x.2.2.1) := Primrec.fst.comp htail
  have hsf : Primrec (fun x : X => x.2.2.2) := Primrec.snd.comp htail
  have hl := Primrec.fst.comp ha
  have hr := Primrec.snd.comp ha
  have hEl := Primrec.fst.comp he
  have hEr := Primrec.snd.comp he
  have hfloor := Primrec.fst.comp hac
  have hcap := Primrec.snd.comp hac
  have hg := primrec_etaTrialLabelsDisjointCode.comp (Primrec.fst.comp hsf) (Primrec.snd.comp hsf)
  have hA := primrec_ratLeCode.comp hl hr
  have hE := primrec_ratLeCode.comp hEl hEr
  have hC := primrec_ratLeCode.comp hEr hcap
  have hp := primrec_ratLtCode.comp (Primrec.const (encode (0 : ℚ))) hfloor
  have h50 := primrec_ratLeCode.comp hfloor (Primrec.const (encode (1/50 : ℚ)))
  have hh := primrec_ratLeCode.comp hfloor (primrec_ratSubCode.comp (Primrec.const (encode (1 : ℚ)))
    (primrec_ratMaxCode.comp (primrec_ratAbsCode.comp hl) (primrec_ratAbsCode.comp hr)))
  exact Primrec.and.comp (Primrec.and.comp (Primrec.and.comp (Primrec.and.comp
    (Primrec.and.comp (Primrec.and.comp hg hA) hE) hC) hp) h50) hh

theorem etaRectangleBoundsCode_encode (c : EtaSchurRectangleData) :
    etaRectangleBoundsCode ((encode c.box.amplitudeLo,encode c.box.amplitudeHi),
      (encode c.box.energyLo,encode c.box.energyHi),(encode c.floor,encode c.cap),
      orderedTrialLabels c.retained,orderedTrialLabels c.exterior) = decide c.BoundsValid := by
  apply Bool.eq_iff_iff.mpr
  simp only [etaRectangleBoundsCode,etaTrialLabelsDisjointCode_encode,ratLeCode_encode,ratLtCode_encode,
    ratAbsCode_encode,ratMaxCode_encode,ratSubCode_encode,Bool.and_eq_true,decide_eq_true_eq,
    EtaSchurRectangleData.BoundsValid,le_min_iff,and_assoc]

/-- The midpoint of a single rational interval given by endpoint codes. -/
def etaMidpointCode (lo hi : ℕ) : ℕ := ratDivCode (ratAddCode lo hi) (encode (2 : ℚ))

theorem primrec_etaMidpointCode : Primrec₂ etaMidpointCode :=
  (primrec_ratDivCode.comp primrec_ratAddCode (Primrec.const _)).to₂

theorem etaMidpointCode_encode (lo hi : ℚ) : etaMidpointCode (encode lo) (encode hi) = encode ((lo+hi)/2) := by
  simp [etaMidpointCode,ratAddCode_encode,ratDivCode_encode]

private def etaCornerMaxCode (L : List ℕ) : ℕ :=
  let a := fun i => L.getD i (encode (0 : ℚ))
  ratMaxCode (ratMaxCode (a 0) (a 1)) (ratMaxCode (a 2) (a 3))

private theorem primrec_etaCornerMaxCode : Primrec etaCornerMaxCode := by
  have h (i : ℕ) : Primrec (fun L : List ℕ => L.getD i (encode (0 : ℚ))) :=
    (Primrec.list_getD _).comp Primrec.id (Primrec.const i)
  exact primrec_ratMaxCode.comp (primrec_ratMaxCode.comp (h 0) (h 1))
    (primrec_ratMaxCode.comp (h 2) (h 3))

private theorem etaCornerMaxCode_encode (f : Fin 4 → ℚ) : etaCornerMaxCode (List.ofFn (fun i => encode (f i))) =
    encode (EtaSchurRectangleData.cornerMax f) := by
  have h (i : Fin 4) : (List.ofFn (fun i => encode (f i))).getD i (encode (0 : ℚ)) = encode (f i) := by
    have hi : i.val < (List.ofFn (fun i => encode (f i))).length := by simp
    simp only [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hi,Option.getD_some,List.getElem_ofFn]
  change ratMaxCode (ratMaxCode ((List.ofFn _).getD (0 : Fin 4).val _) ((List.ofFn _).getD (1 : Fin 4).val _))
      (ratMaxCode ((List.ofFn _).getD (2 : Fin 4).val _) ((List.ofFn _).getD (3 : Fin 4).val _)) = _
  simp only [h,ratMaxCode_encode,EtaSchurRectangleData.cornerMax]

abbrev MarginGuardInput := List ℕ × List ℕ × ℕ × List ℕ

/-- Strict Schur margin from the three lists of four upper bounds and the
single lower bound at the midpoint. -/
def etaRectangleMarginCode (x : MarginGuardInput) : Bool :=
  let (left,right,mid,dev) := x
  ratLtCode (ratMulCode (etaCornerMaxCode left) (etaCornerMaxCode right))
    (ratSubCode mid (etaCornerMaxCode dev))

theorem primrec_etaRectangleMarginCode : Primrec etaRectangleMarginCode := by
  let X := MarginGuardInput
  have hl : Primrec (fun x : X => etaCornerMaxCode x.1) := primrec_etaCornerMaxCode.comp Primrec.fst
  have hr : Primrec (fun x : X => etaCornerMaxCode x.2.1) :=
    primrec_etaCornerMaxCode.comp (Primrec.fst.comp Primrec.snd)
  have hm : Primrec (fun x : X => x.2.2.1) := Primrec.fst.comp (Primrec.snd.comp Primrec.snd)
  have hd : Primrec (fun x : X => etaCornerMaxCode x.2.2.2) :=
    primrec_etaCornerMaxCode.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.snd))
  exact primrec_ratLtCode.comp (primrec_ratMulCode.comp hl hr) (primrec_ratSubCode.comp hm hd)

theorem etaRectangleMarginCode_encode (c : EtaSchurRectangleData) :
    etaRectangleMarginCode (List.ofFn (fun i => encode (c.witness.left i).bound),
      List.ofFn (fun i => encode (c.witness.right i).bound),encode c.witness.midpoint.bound,
      List.ofFn (fun i => encode (c.witness.deviation i).bound)) = decide c.HasMargin := by
  simp only [etaRectangleMarginCode,etaCornerMaxCode_encode,ratMulCode_encode,ratSubCode_encode,
    ratLtCode_encode,EtaSchurRectangleData.HasMargin,EtaSchurRectangleData.leftBound,
    EtaSchurRectangleData.rightBound,EtaSchurRectangleData.deviationBound]
  rfl

end PeriodicAcoustic.Inertia.R159
