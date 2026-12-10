import PeriodicAcoustic.UniformApproximationFourierTails

/-! Executable reference names for Fourier truncations on changing finite
supports. Any duplicate-free list representing the support can be
supplied at each accuracy. The compiler sorts its mode codes. -/

open Encodable UnitAddTorus
open scoped BigOperators

namespace PeriodicAcoustic.UniformAffineChecker

open GaussianRat Inertia.R159 RationalTrigTensor

private theorem computable_map_named {β γ : Type*} [Primcodable β] [Primcodable γ]
    (defaultMode : β) {L : ℕ → List β} {f : ℕ × β → γ}
    (hL : Computable L) (hf : Computable f) :
    Computable (fun n => (L n).map (fun b => f (n,b))) := by
  let X := ℕ × ℕ × List γ
  let step : ℕ → ℕ × List γ → List γ :=
    fun n p => p.2 ++ [f (n,(L n).getD p.1 defaultMode)]
  have hn : Computable (Prod.fst : X → ℕ) := Computable.fst
  have hk : Computable (fun x : X => x.2.1) := Computable.fst.comp Computable.snd
  have hacc : Computable (fun x : X => x.2.2) := Computable.snd.comp Computable.snd
  have hget : Computable (fun x : X => (L x.1).getD x.2.1 defaultMode) := by
    simpa only [List.getD_eq_getElem?_getD] using
      Computable.option_getD (Computable.list_getElem?.comp (hL.comp hn) hk)
        (Computable.const defaultMode)
  have hstep : Computable₂ step :=
    (Computable.list_concat.comp hacc (hf.comp (hn.pair hget))).to₂
  refine (Computable.nat_rec (Computable.list_length.comp hL) (Computable.const []) hstep).of_eq ?_
  intro n
  have hrec (k : ℕ) : Nat.rec (motive := fun _ => List γ) [] (fun j acc => step n (j,acc)) k =
      (List.range k).map (fun j => f (n,(L n).getD j defaultMode)) := by
    induction k with
    | zero => rfl
    | succ k ih =>
      change step n (k,Nat.rec [] (fun j acc => step n (j,acc)) k) = _
      simp only [ih, step, List.range_succ, List.map_append, List.map_cons, List.map_nil]
  rw [hrec]
  apply List.ext_getElem (by simp)
  intro i _ hi
  have hi' : i < (L n).length := by simpa only [List.length_map, List.length_range] using hi
  simp only [List.getElem_map, List.getElem_range, List.getD_eq_getElem?_getD,
    List.getElem?_eq_getElem hi', Option.getD_some]

/-- A computable list of stored mode codes and computable entry evaluators
produce the complete encoded tensor table at every accuracy. -/
theorem computable_encodeTensorCoefficients_of_variableSupport
    (B : ℕ → RationalTrigTensor) {L : ℕ → List ModeCode}
    (hL : Computable L) (hL_spec : ∀ n, L n = (canonicalFourierSupport (B n).frequencies).map encodeMode)
    (backgroundCode : Fin 3 → Fin 3 → ℕ → ℕ)
    (amplitudeCode : Fin 3 → Fin 3 → ℕ × ModeCode → Code)
    (hBG : ∀ i j, Computable (backgroundCode i j))
    (hAmp : ∀ i j, Computable (amplitudeCode i j))
    (hBG_spec : ∀ n i j, backgroundCode i j n = encode ((B n).background i j))
    (hAmp_spec : ∀ n g, g ∈ (B n).frequencies → ∀ i j,
      amplitudeCode i j (n,encodeMode g) = encodeCode ((B n).amplitude g i j)) :
    Computable (fun n => encodeTensorCoefficients (B n)) := by
  have hentry (i j : Fin 3) : Computable (fun n => encodeCoefficientTable (B n) i j) := by
    have hconstant : Computable (fun n => (backgroundCode i j n, encode (0 : ℚ))) :=
      (hBG i j).pair (Computable.const _)
    have hmodes : Computable (fun n => (L n).map (fun g => (g, amplitudeCode i j (n,g)))) :=
      computable_map_named (encodeMode 0) hL (Computable.snd.pair (hAmp i j))
    apply (hconstant.pair hmodes).of_eq
    intro n
    simp only [hBG_spec n i j, encodeCoefficientTable, hL_spec n, List.map_map]
    congr 1
    exact List.map_congr_left (fun g hg => by
      simp only [Function.comp_apply, hAmp_spec n g (mem_canonicalFourierSupport.mp hg) i j])
  unfold encodeTensorCoefficients
  exact Computable.list_ofFn (fun k => hentry _ _)

/-- Scalar coefficient names for a Fourier truncation scheme on any given
sequence of lists of stored modes. Off-support output is immaterial. -/
structure FourierTruncationCoefficientCodes (B : ℕ → RationalTrigTensor)
    (modes : ℕ → List ModeCode) where
  modes_spec : ∀ n, (modes n).Perm ((B n).frequencies.toList.map encodeMode)
  background : Fin 3 → Fin 3 → ℕ → ℕ
  amplitude : Fin 3 → Fin 3 → ℕ × ModeCode → Code
  background_computable : ∀ i j, Computable (background i j)
  amplitude_computable : ∀ i j, Computable (amplitude i j)
  background_spec : ∀ n i j, background i j n = encode ((B n).background i j)
  amplitude_spec : ∀ n g, g ∈ (B n).frequencies → ∀ i j,
    amplitude i j (n,encodeMode g) = encodeCode ((B n).amplitude g i j)

theorem FourierTruncationCoefficientCodes.computable {B : ℕ → RationalTrigTensor}
    {modes : ℕ → List ModeCode} (codes : FourierTruncationCoefficientCodes B modes)
    (hModes : Computable modes) : Computable (fun n => encodeTensorCoefficients (B n)) :=
  computable_encodeTensorCoefficients_of_variableSupport B
    (computable_canonicalFourierSupport_codes hModes codes.modes_spec) (fun _ => rfl) codes.background
    codes.amplitude codes.background_computable codes.amplitude_computable codes.background_spec
    codes.amplitude_spec

private def rationalListSumCode (L : List ℕ) : ℕ :=
  L.foldr ratAddCode (encode (0 : ℚ))

private theorem primrec_rationalListSumCode : Primrec rationalListSumCode :=
  Primrec.list_foldr Primrec.id (Primrec.const _)
    (primrec_ratAddCode.comp₂ (Primrec.fst.comp₂ Primrec₂.right) (Primrec.snd.comp₂ Primrec₂.right))

private theorem rationalListSumCode_encode (L : List ℚ) :
    rationalListSumCode (L.map encode) = encode L.sum := by
  induction L with
  | nil => rfl
  | cons a L ih => simp only [rationalListSumCode, List.map_cons, List.foldr_cons,
      show (L.map encode).foldr ratAddCode (encode (0 : ℚ)) = encode L.sum from ih,
      ratAddCode_encode, List.sum_cons]

private def modeMajorantCode (z : Code) : ℕ :=
  ratMulCode (encode (2 : ℚ)) (ratAddCode (ratAbsCode z.1) (ratAbsCode z.2))

private theorem primrec_modeMajorantCode : Primrec modeMajorantCode :=
  primrec_ratMulCode.comp (Primrec.const _)
    (primrec_ratAddCode.comp (primrec_ratAbsCode.comp Primrec.fst) (primrec_ratAbsCode.comp Primrec.snd))

private theorem modeMajorantCode_encode (z : GaussianRat) :
    modeMajorantCode (encodeCode z) = encode (2 * (|z.re| + |z.im|)) := by
  simp only [modeMajorantCode, encodeCode, ratAbsCode_encode, ratAddCode_encode, ratMulCode_encode]

private def tableMajorantCode (T : CoefficientTable) : ℕ :=
  ratAddCode (ratAbsCode T.1.1) (rationalListSumCode (T.2.map (fun g => modeMajorantCode g.2)))

private theorem primrec_tableMajorantCode : Primrec tableMajorantCode :=
  primrec_ratAddCode.comp (primrec_ratAbsCode.comp (Primrec.fst.comp Primrec.fst))
    (primrec_rationalListSumCode.comp (Primrec.list_map Primrec.snd
      ((primrec_modeMajorantCode.comp Primrec.snd).comp₂ Primrec₂.right)))

private theorem tableMajorantCode_encode (A : RationalTrigTensor) (i j : Fin 3) :
    tableMajorantCode (encodeCoefficientTable A i j) = encode (|A.background i j| +
      ∑ g ∈ A.frequencies, 2 * (|(A.amplitude g i j).re| + |(A.amplitude g i j).im|)) := by
  let w (g : Index) : ℚ := 2 * (|(A.amplitude g i j).re| + |(A.amplitude g i j).im|)
  have hmap : ((canonicalFourierSupport A.frequencies).map
      (fun g => (encodeMode g,encodeCode (A.amplitude g i j)))).map
      (fun g => modeMajorantCode g.2) = ((canonicalFourierSupport A.frequencies).map w).map encode := by
    simp only [List.map_map, Function.comp_def, modeMajorantCode_encode, w]
  change ratAddCode (ratAbsCode (encode (A.background i j))) (rationalListSumCode
    (((canonicalFourierSupport A.frequencies).map (fun g => (encodeMode g,encodeCode (A.amplitude g i j)))).map
      (fun g => modeMajorantCode g.2))) = _
  rw [hmap, rationalListSumCode_encode, ratAbsCode_encode, ratAddCode_encode, sum_map_canonicalFourierSupport]

/-- Compute the uniform direction majorant from the nine coded tables. -/
def tensorMajorantCode (T : TensorCoefficientPayload) : ℕ :=
  rationalListSumCode (T.map tableMajorantCode)

theorem primrec_tensorMajorantCode : Primrec tensorMajorantCode :=
  primrec_rationalListSumCode.comp (Primrec.list_map Primrec.id
    (primrec_tableMajorantCode.comp₂ Primrec₂.right))

theorem tensorMajorantCode_encode (A : RationalTrigTensor) :
    tensorMajorantCode (encodeTensorCoefficients A) = encode A.rationalEntryBound := by
  let E (i j : Fin 3) : ℚ := |A.background i j| +
      ∑ g ∈ A.frequencies, 2 * (|(A.amplitude g i j).re| + |(A.amplitude g i j).im|)
  let r (k : Fin 9) : Fin 3 := ⟨k.val/3,by omega⟩
  let c (k : Fin 9) : Fin 3 := ⟨k.val%3,by omega⟩
  change rationalListSumCode ((List.ofFn (fun k => encodeCoefficientTable A (r k) (c k))).map
    tableMajorantCode) = _
  have hmap : (List.ofFn (fun k => encodeCoefficientTable A (r k) (c k))).map tableMajorantCode =
      (List.ofFn (fun k => E (r k) (c k))).map encode := by
    apply List.ext_getElem (by simp)
    intro k _ _
    simp only [List.getElem_map, List.getElem_ofFn, tableMajorantCode_encode, E]
  rw [hmap, rationalListSumCode_encode]
  congr 1
  rw [List.sum_ofFn]
  change (∑ k, E (r k) (c k)) = ∑ i, ∑ j, E i j
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero]
  have hone : (0 : Fin 2).succ = (1 : Fin 3) := by decide
  have htwo : (0 : Fin 1).succ.succ = (2 : Fin 3) := by decide
  simp only [hone, htwo]
  change E 0 0 + (E 0 1 + (E 0 2 + (E 1 0 + (E 1 1 + (E 1 2 + (E 2 0 + (E 2 1 + (E 2 2 + 0)))))))) = _
  ring

namespace CertifiedFourierTruncations

variable {F G : SummableTrigSeries} {S : ℕ → Finset Index}

theorem computable_error_code (P : CertifiedFourierTruncations F S)
    (hR : Computable (fun n => encode (P.roundError n)))
    (hT : Computable (fun n => encode (P.tailError n))) :
    Computable (fun n => encode (P.error n)) :=
  (primrec_ratAddCode.to_comp.comp hR hT).of_eq fun _ => ratAddCode_encode _ _

/-- The paired rational tables and the two scalar budgets are enough to
generate the actual machine reference. The slope bound is computed. -/
noncomputable def executableNameOfTables (P : CertifiedFourierTruncations F S) (Q : CertifiedFourierTruncations G S)
    (hI : Computable (fun n => encodeTensorCoefficients (P.rational n)))
    (hD : Computable (fun n => encodeTensorCoefficients (Q.rational n)))
    (hRP : Computable (fun n => encode (P.roundError n)))
    (hTP : Computable (fun n => encode (P.tailError n)))
    (hRQ : Computable (fun n => encode (Q.roundError n)))
    (hTQ : Computable (fun n => encode (Q.tailError n))) :
    AffineExecutableName (P.toCommonSupport Q).toReferenceName :=
  (P.toCommonSupport Q).toExecutableNameOfCanonicalCodes hI hD
    (P.computable_error_code hRP hTP) (Q.computable_error_code hRQ hTQ)
    ((primrec_tensorMajorantCode.to_comp.comp hD).of_eq fun n => tensorMajorantCode_encode (Q.rational n))

/-- Assemble an affine reference from scalar coefficient and error names
on a computable list of modes at each accuracy. -/
noncomputable def executableNameOfScalarCodes (P : CertifiedFourierTruncations F S)
    (Q : CertifiedFourierTruncations G S) {modes : ℕ → List ModeCode} (hModes : Computable modes)
    (I : FourierTruncationCoefficientCodes P.rational modes)
    (D : FourierTruncationCoefficientCodes Q.rational modes)
    (hRP : Computable (fun n => encode (P.roundError n)))
    (hTP : Computable (fun n => encode (P.tailError n)))
    (hRQ : Computable (fun n => encode (Q.roundError n)))
    (hTQ : Computable (fun n => encode (Q.tailError n))) :
    AffineExecutableName (P.toCommonSupport Q).toReferenceName :=
  P.executableNameOfTables Q (I.computable hModes) (D.computable hModes) hRP hTP hRQ hTQ

end CertifiedFourierTruncations

/-- Certified Fourier tails and computable scalar names give the signed
rational name of every exceptional parameter on the elliptic affine path. -/
theorem hasComputableSignedRationalName_of_fourierScalarCodes_flat
    {F G : SummableTrigSeries} {S : ℕ → Finset Index}
    (P : CertifiedFourierTruncations F S) (Q : CertifiedFourierTruncations G S)
    {modes : ℕ → List ModeCode} (hModes : Computable modes)
    (I : FourierTruncationCoefficientCodes P.rational modes)
    (D : FourierTruncationCoefficientCodes Q.rational modes)
    (hRP : Computable (fun n => encode (P.roundError n)))
    (hTP : Computable (fun n => encode (P.tailError n)))
    (hRQ : Computable (fun n => encode (Q.roundError n)))
    (hTQ : Computable (fun n => encode (Q.tailError n)))
    (hbase : ∃ a > 0, RealElliptic F.field a) (hanchor : NoFlatOn F.field Set.univ)
    {s E : ℝ} (hs : s ∈ incrementEllipticityDomain F.field G.field)
    (hflat : Flat (affineField F.field G.field s) E) : HasComputableSignedRationalName s :=
  hasComputableSignedRationalName_of_fourierTails_flat P Q
    (P.executableNameOfScalarCodes Q hModes I D hRP hTP hRQ hTQ) hbase hanchor hs hflat

end PeriodicAcoustic.UniformAffineChecker
