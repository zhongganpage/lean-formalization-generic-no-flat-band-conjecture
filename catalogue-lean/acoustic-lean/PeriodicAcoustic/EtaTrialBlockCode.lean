import PeriodicAcoustic.EtaFourierPencilCode
import PeriodicAcoustic.GaussianTrialMatrixCode

/-! Compute the full two-sided finite trial directly from the coded
amplitude, phase, energy, mode orders and trial arrays. -/

namespace PeriodicAcoustic.Inertia.R159

open Encodable GaussianRat RationalTrigTensor

abbrev SpectralCode := ℕ × PhaseCode × ℕ

def encodeSpectral (η : ℚ) (q : Fin 3 → GaussianRat) (e : ℚ) : SpectralCode :=
  (encode η,encodePhase q,encode e)

/-- Keep the supplied finite row order for subsequent matrix products. -/
def encodeModes {n : ℕ} (modes : Fin n → Index) : List ModeCode :=
  List.ofFn fun i => encodeMode (modes i)

abbrev PencilMatrixInput := SpectralCode × List ModeCode × List ModeCode

private def matrixEntryFor (x : PencilMatrixInput) (i j : ℕ) : Code :=
  etaPencilEntryCode (x.1.1,x.1.2.1,x.1.2.2,x.2.1.getD i (encodeMode 0),x.2.2.getD j (encodeMode 0))

private theorem primrec_matrixEntryFor : Primrec₂ (fun (x : PencilMatrixInput) (ij : ℕ × ℕ) =>
    matrixEntryFor x ij.1 ij.2) := by
  let X := PencilMatrixInput × (ℕ × ℕ)
  have hspec : Primrec (fun x : X => x.1.1) := Primrec.fst.comp Primrec.fst
  have hη : Primrec (fun x : X => x.1.1.1) := Primrec.fst.comp hspec
  have hqe : Primrec (fun x : X => x.1.1.2) := Primrec.snd.comp hspec
  have hq : Primrec (fun x : X => x.1.1.2.1) := Primrec.fst.comp hqe
  have he : Primrec (fun x : X => x.1.1.2.2) := Primrec.snd.comp hqe
  have hls : Primrec (fun x : X => x.1.2) := Primrec.snd.comp Primrec.fst
  have hr : Primrec (fun x : X => x.1.2.1.getD x.2.1 (encodeMode 0)) :=
    (Primrec.list_getD _).comp (Primrec.fst.comp hls) (Primrec.fst.comp Primrec.snd)
  have hc : Primrec (fun x : X => x.1.2.2.getD x.2.2 (encodeMode 0)) :=
    (Primrec.list_getD _).comp (Primrec.snd.comp hls) (Primrec.snd.comp Primrec.snd)
  exact (primrec_etaPencilEntryCode.comp (hη.pair (hq.pair (he.pair (hr.pair hc))))).to₂

/-- Rectangular pencil with rows and columns in the supplied label orders. -/
def etaPencilMatrixCode (x : PencilMatrixInput) : GaussianMatrixCode :=
  matrixCodeOfEntries x.2.1.length x.2.2.length (matrixEntryFor x)

theorem primrec_etaPencilMatrixCode : Primrec etaPencilMatrixCode := by
  have hr : Primrec (fun x : PencilMatrixInput => x.2.1.length) :=
    Primrec.list_length.comp (Primrec.fst.comp Primrec.snd)
  have hc : Primrec (fun x : PencilMatrixInput => x.2.2.length) :=
    Primrec.list_length.comp (Primrec.snd.comp Primrec.snd)
  exact (primrec_matrixCodeOfEntriesComp hr hc primrec_matrixEntryFor).of_eq (fun _ => rfl)

private theorem encodeModes_getD {n : ℕ} (row : Fin n → Index) (i : Fin n) :
    (encodeModes row).getD i (encodeMode 0) = encodeMode (row i) := by
  simp [encodeModes,List.getD_eq_getElem?_getD,i.isLt]

theorem etaPencilMatrixCode_encode (η : ℚ) (q : Fin 3 → GaussianRat) (e : ℚ) {r c : ℕ}
    (rows : Fin r → Index) (cols : Fin c → Index) :
    etaPencilMatrixCode (encodeSpectral η q e,encodeModes rows,encodeModes cols) =
      encodeGaussianMatrix (fun i j => (etaRationalTensor η).pencilEntry q e (rows i) (cols j)) := by
  have hlen {n : ℕ} (labels : Fin n → Index) : (encodeModes labels).length = n := by
    simp [encodeModes]
  simp only [etaPencilMatrixCode,hlen]
  apply matrixCodeOfEntries_encode
  intro i j
  simpa only [matrixEntryFor,encodeSpectral,encodeModes_getD] using
    etaPencilEntryCode_encode η q e (rows i) (cols j)

theorem etaPencilBlockCode_encode (η : ℚ) (q : Fin 3 → GaussianRat) (e : ℚ)
    {Y Z : Finset Index} {r c : ℕ} (rows : Fin r ≃ Y) (cols : Fin c ≃ Z) :
    etaPencilMatrixCode (encodeSpectral η q e,encodeModes (fun i => (rows i).val),
      encodeModes (fun j => (cols j).val)) = encodeTrialPencilBlock (etaRationalTensor η) q e Y Z rows cols :=
  etaPencilMatrixCode_encode η q e (fun i => (rows i).val) (fun j => (cols j).val)

abbrev TrialBlocksInput := SpectralCode ×
  (List ModeCode × List ModeCode × List ModeCode) × GaussianMatrixCode × GaussianMatrixCode

/-- In order, the finite right residual, left residual and effective block.
Trial arrays use the same orders as their pencil rows and columns. -/
def etaTrialBlocksCode (x : TrialBlocksInput) : GaussianMatrixCode × GaussianMatrixCode × GaussianMatrixCode :=
  let (spec,(S,F,G),right,left) := x
  let p := fun rows cols => etaPencilMatrixCode (spec,rows,cols)
  (rightSchurResidualCode G.length F.length S.length (p G S) (p G F) right,
    leftSchurResidualCode S.length F.length G.length (p S G) left (p F G),
    trialSchurMatrixCode S.length F.length (p S S) (p S F) (p F S) (p F F) right left)

theorem primrec_etaTrialBlocksCode : Primrec etaTrialBlocksCode := by
  let X := TrialBlocksInput
  have hspec : Primrec (fun x : X => x.1) := Primrec.fst
  have horder : Primrec (fun x : X => x.2.1) := Primrec.fst.comp Primrec.snd
  have hS : Primrec (fun x : X => x.2.1.1) := Primrec.fst.comp horder
  have hF : Primrec (fun x : X => x.2.1.2.1) := Primrec.fst.comp (Primrec.snd.comp horder)
  have hG : Primrec (fun x : X => x.2.1.2.2) := Primrec.snd.comp (Primrec.snd.comp horder)
  have hs := Primrec.list_length.comp hS
  have hf := Primrec.list_length.comp hF
  have hg := Primrec.list_length.comp hG
  have hR : Primrec (fun x : X => x.2.2.1) := Primrec.fst.comp (Primrec.snd.comp Primrec.snd)
  have hL : Primrec (fun x : X => x.2.2.2) := Primrec.snd.comp (Primrec.snd.comp Primrec.snd)
  have p {rows cols : X → List ModeCode} (hr : Primrec rows) (hc : Primrec cols) :
      Primrec (fun x => etaPencilMatrixCode (x.1,rows x,cols x)) :=
    primrec_etaPencilMatrixCode.comp (hspec.pair (hr.pair hc))
  exact (primrec_rightSchurResidualCodeComp hg hf hs (p hG hS) (p hG hF) hR).pair
    ((primrec_leftSchurResidualCodeComp hs hf hg (p hS hG) hL (p hF hG)).pair
      (primrec_trialSchurMatrixCodeComp hs hf (p hS hS) (p hS hF) (p hF hS) (p hF hF) hR hL))

theorem etaTrialBlocksCode_encode (η : ℚ) (q : Fin 3 → GaussianRat) (e : ℚ)
    {S F G : Finset Index} (X : SchurTrial S F) {s f g : ℕ}
    (es : Fin s ≃ S) (ef : Fin f ≃ F) (eg : Fin g ≃ G) :
    etaTrialBlocksCode (encodeSpectral η q e,
      (encodeModes (fun i => (es i).val),encodeModes (fun i => (ef i).val),encodeModes (fun i => (eg i).val)),
      encodeGaussianMatrix (X.right.submatrix ef es),encodeGaussianMatrix (X.left.submatrix es ef)) =
      (encodeGaussianMatrix (((etaRationalTensor η).rightSchurResidual q e X G).submatrix eg es),
        encodeGaussianMatrix (((etaRationalTensor η).leftSchurResidual q e X G).submatrix es eg),
        encodeGaussianMatrix (((etaRationalTensor η).trialSchurMatrix q e X).submatrix es es)) := by
  have hlen {n : ℕ} (labels : Fin n → Index) : (encodeModes labels).length = n := by
    simp [encodeModes]
  simp only [etaTrialBlocksCode,hlen,etaPencilBlockCode_encode,rightSchurResidualCode_pencil,
    leftSchurResidualCode_pencil,trialSchurMatrixCode_pencil]

end PeriodicAcoustic.Inertia.R159
