import PeriodicAcoustic.EtaTrialSetCode
import PeriodicAcoustic.EtaTrialBlockCode

/-! Connect the standard encoded trial sets to the normalized rational
pencil with exactly the row and column order used by the dependent data. -/

namespace PeriodicAcoustic.Inertia.R159

open Encodable GaussianRat RationalTrigTensor

/-- Read coordinate triples from the already-validated ordered labels. -/
def trialModeCodes (labels : List ℕ) : List ModeCode :=
  labels.map (fun key => (decodeIndexFields key).getD (encodeMode 0))

theorem primrec_trialModeCodes : Primrec trialModeCodes := by
  have hindex : Primrec (fun key => (decodeIndexFields key).getD (encodeMode 0)) :=
    Primrec.option_getD.comp primrec_decodeIndexFields (Primrec.const _)
  exact Primrec.list_map Primrec.id (hindex.comp Primrec.snd).to₂

/-- Decode the signed coordinate triples of the canonically ordered labels. -/
def decodePencilModes (c : ℕ) : Option (List ModeCode) :=
  (decodeTrialSetCode c).map trialModeCodes

theorem primrec_decodePencilModes : Primrec decodePencilModes :=
  (Primrec.option_map₁ primrec_trialModeCodes).comp primrec_decodeTrialSetCode

theorem decodePencilModes_eq_of_decode {c : ℕ} {S : Finset Index}
    (h : decode (α := Finset Index) c = some S) :
    decodePencilModes c = some (encodeModes
      (fun i => ((Encodable.fintypeEquivFin (α := S)).symm i).val)) := by
  simp only [decodePencilModes,decodeTrialSetCode_eq_decode,h,Option.map_some,Option.some.injEq,trialModeCodes]
  have hlen : (orderedTrialLabels S).length = Fintype.card S := by
    simp [orderedTrialLabels,Encodable.length_sortedUniv]
  apply List.ext_getElem (by simp [hlen,encodeModes])
  intro i hi hj
  have hi' : i < Fintype.card S := by simpa [encodeModes] using hj
  have hiLabel : i < (orderedTrialLabels S).length := by simpa [hlen] using hi'
  have he := orderedTrialLabels_getElem? S ⟨i,hi'⟩
  rw [List.getElem?_eq_getElem hiLabel] at he
  have hn := Option.some.inj he
  simp only [List.getElem_map,hn,decodeIndexFields_encode,Option.getD_some,encodeModes,List.getElem_ofFn]
  rfl

theorem trialModeCodes_orderedLabels (S : Finset Index) : trialModeCodes (orderedTrialLabels S) =
    encodeModes (fun i => ((Encodable.fintypeEquivFin (α := S)).symm i).val) := by
  have h := decodePencilModes_eq_of_decode (encodek S)
  simpa only [decodePencilModes,decodeTrialSetCode_eq_decode,encodek,Option.map_some,Option.some.injEq] using h

/-- Compute a pencil from a pair of standard finite-set codes. Reject a
malformed code before applying the exact matrix tabulation. -/
def etaDecodedPencilBlockCode (x : SpectralCode × ℕ × ℕ) : Option GaussianMatrixCode :=
  (decodePencilModes x.2.1).bind fun rows =>
    (decodePencilModes x.2.2).map fun cols => etaPencilMatrixCode (x.1,rows,cols)

theorem primrec_etaDecodedPencilBlockCode : Primrec etaDecodedPencilBlockCode := by
  let X := SpectralCode × ℕ × ℕ
  let Y := X × List ModeCode
  have hr : Primrec (fun x : X => decodePencilModes x.2.1) :=
    primrec_decodePencilModes.comp (Primrec.fst.comp Primrec.snd)
  have hc : Primrec (fun y : Y => decodePencilModes y.1.2.2) :=
    primrec_decodePencilModes.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.fst))
  have hm : Primrec₂ (fun (y : Y) (cols : List ModeCode) => etaPencilMatrixCode (y.1.1,y.2,cols)) :=
    (primrec_etaPencilMatrixCode.comp ((Primrec.fst.comp (Primrec.fst.comp Primrec.fst)).pair
      ((Primrec.snd.comp Primrec.fst).pair Primrec.snd))).to₂
  exact Primrec.option_bind hr (Primrec.option_map hc hm).to₂

theorem etaDecodedPencilBlockCode_eq (η : ℚ) (q : Fin 3 → GaussianRat) (e : ℚ)
    {R C : Finset Index} {r c : ℕ} (hr : decode (α := Finset Index) r = some R)
    (hc : decode (α := Finset Index) c = some C) :
    etaDecodedPencilBlockCode (encodeSpectral η q e,r,c) = some
      (encodeTrialPencilBlock (etaRationalTensor η) q e R C
        (Encodable.fintypeEquivFin (α := R)).symm (Encodable.fintypeEquivFin (α := C)).symm) := by
  simp only [etaDecodedPencilBlockCode,decodePencilModes_eq_of_decode hr,decodePencilModes_eq_of_decode hc,
    Option.bind_some,Option.map_some,etaPencilBlockCode_encode]

end PeriodicAcoustic.Inertia.R159
