import PeriodicAcoustic.Class120LiteralCoordinates
import PeriodicAcoustic.EffectiveCoefficientBoxChecker
import PeriodicAcoustic.UniformApproximationExceptionComputation

/-! Exact finite-coordinate encoding for literal variable-mean real
Fourier tensors. All scalar reads use the canonical rational code. -/

noncomputable section

open Encodable Set
open scoped BigOperators

namespace PeriodicAcoustic.Class120

open EffectiveCoefficients UniformAffineChecker RationalTrigTensor GaussianRat Inertia.R159

attribute [local instance] UniformAffineCover.rationalPrimcodable

private def readRat (c : ℕ) : ℚ := (decode (α := ℚ) c).getD 0

private theorem primrec_readRat : Primrec readRat :=
  Primrec.option_getD.comp Primrec.decode (Primrec.const (0 : ℚ))

private def center (L : List ℕ) (i : Fin n) : ℚ :=
  readRat (L.getD i.val (encode (0 : ℚ)))

private theorem primrec_centerCode (i : Fin n) : Primrec (fun L : List ℕ => encode (center L i)) :=
  Primrec.encode.comp (primrec_readRat.comp
    ((Primrec.list_getD (encode (0 : ℚ))).comp Primrec.id (Primrec.const i.val)))

private theorem center_encode (q : Fin n → ℚ) :
    center (List.ofFn fun i => encode (q i)) = q := by
  funext i
  simp [center,readRat,List.getD_eq_getElem?_getD,i.isLt,encodek]

private def boxWord (L : List CoordinateWord) (i : Fin n) : CoordinateWord :=
  L.getD i.val (encode (0 : ℚ),encode (0 : ℚ),encode (0 : ℚ))

private theorem primrec_boxWord (i : Fin n) : Primrec (fun L : List CoordinateWord => boxWord L i) :=
  (Primrec.list_getD _).comp Primrec.id (Primrec.const i.val)

private def lower (L : List CoordinateWord) (i : Fin n) : ℚ := readRat (boxWord L i).1

private def upper (L : List CoordinateWord) (i : Fin n) : ℚ := readRat (boxWord L i).2.2

private def middle (L : List CoordinateWord) (i : Fin n) : ℚ := readRat (boxWord L i).2.1

private theorem boxWords_encode (l u q : Fin n → ℚ) :
    lower (encodeCoordinateWords l u q) = l ∧
      upper (encodeCoordinateWords l u q) = u ∧
      middle (encodeCoordinateWords l u q) = q := by
  refine ⟨funext fun i => ?_,funext fun i => ?_,funext fun i => ?_⟩ <;>
    simp [lower,upper,middle,boxWord,readRat,encodeCoordinateWords,List.getD_eq_getElem?_getD,i.isLt,encodek]

/-- Rational reference at a point in the finite coordinate order. The
background is read from the six mean coordinates. -/
def literalBoxReference (S : Finset Index) (order : Fin n ≃ RealFourierCoordinate S)
    (q : Fin n → ℚ) : RationalTrigTensor := tensorAt S (q ∘ order.symm)

/-- Uniform physical entrywise error budget for a literal coordinate box. -/
def literalBoxRadius (S : Finset Index) (order : Fin n ≃ RealFourierCoordinate S)
    (l u q : Fin n → ℚ) : ℚ := boxError S (l ∘ order.symm) (u ∘ order.symm) (q ∘ order.symm)

theorem literalBoxRadius_eq_sum (S : Finset Index) (order : Fin n ≃ RealFourierCoordinate S)
    (l u q : Fin n → ℚ) :
    literalBoxRadius S order l u q = ∑ i, max |l i-q i| |u i-q i| :=
  Equiv.sum_comp order.symm (fun i => max |l i-q i| |u i-q i|)

/-- Exact coefficient table of the decoded rational center. -/
def literalReferenceCode (S : Finset Index) (order : Fin n ≃ RealFourierCoordinate S)
    (L : List ℕ) : TensorCoefficientPayload :=
  encodeTensorCoefficients (literalBoxReference S order (center L))

/-- Exact code of the decoded box's coordinate radius. -/
def literalRadiusCode (S : Finset Index) (order : Fin n ≃ RealFourierCoordinate S)
    (L : List CoordinateWord) : ℕ :=
  encode (literalBoxRadius S order (lower L) (upper L) (middle L))

theorem literalReferenceCode_encode (S : Finset Index) (order : Fin n ≃ RealFourierCoordinate S)
    (q : Fin n → ℚ) :
    literalReferenceCode S order (List.ofFn fun i => encode (q i)) =
      encodeTensorCoefficients (literalBoxReference S order q) := by
  rw [literalReferenceCode,center_encode]

theorem literalRadiusCode_encode (S : Finset Index) (order : Fin n ≃ RealFourierCoordinate S)
    (l u q : Fin n → ℚ) :
    literalRadiusCode S order (encodeCoordinateWords l u q) = encode (literalBoxRadius S order l u q) := by
  obtain ⟨hl,hu,hq⟩ := boxWords_encode l u q
  rw [literalRadiusCode,hl,hu,hq]

theorem computable_literalReferenceCode (S : Finset Index) (order : Fin n ≃ RealFourierCoordinate S) :
    Computable (literalReferenceCode S order) := by
  let B (c : ℕ) := literalBoxReference S order (center (Denumerable.ofNat (List ℕ) c))
  have hq (x : RealFourierCoordinate S) : Primrec (fun c : ℕ =>
      encode (center (Denumerable.ofNat (List ℕ) c) (order.symm x))) :=
    (primrec_centerCode (order.symm x)).comp (Primrec.ofNat (List ℕ))
  have hbackground (i j : Fin 3) : Computable (fun c : ℕ => encode ((B c).background i j)) :=
    (hq (.inl (symmetricEntry i j))).to_comp
  have hamplitude (g : Index) (hg : g ∈ S) (i j : Fin 3) :
      Computable (fun c : ℕ => encodeCode ((B c).amplitude g i j)) := by
    have hleft := primrec_ratDivCode.comp (hq (.inr (⟨g,hg⟩,symmetricEntry i j,false)))
      (Primrec.const (encode (2 : ℚ)))
    have hright := primrec_ratNegCode.comp (primrec_ratDivCode.comp
      (hq (.inr (⟨g,hg⟩,symmetricEntry i j,true))) (Primrec.const (encode (2 : ℚ))))
    refine (hleft.pair hright).to_comp.of_eq fun c => ?_
    simp only [B,literalBoxReference,tensorAt,dite_eq_left hg,encodeCode,Function.comp_apply,
      ratDivCode_encode,ratNegCode_encode]
  have hB := computable_encodeTensorCoefficients_of_fixedSupport B S
    (fun _ => rfl) hbackground hamplitude
  exact (hB.comp Computable.encode).of_eq fun L => by
    dsimp only [B,literalReferenceCode,Function.comp_apply]
    rw [Denumerable.ofNat_encode]

private theorem primrec_ratSum {T : Type*} [Primcodable T] {m : ℕ}
    (f : T → Fin m → ℚ) (h : ∀ j, Primrec (fun t => encode (f t j))) :
    Primrec (fun t => encode (∑ j, f t j)) := by
  induction m with
  | zero =>
    simp only [Fin.sum_univ_zero]
    exact Primrec.const _
  | succ m ih =>
    have hsum := ih (fun t j => f t j.succ) (fun j => h j.succ)
    refine (primrec_ratAddCode.comp (h 0) hsum).of_eq fun t => ?_
    simp only [ratAddCode_encode,Fin.sum_univ_succ]

theorem primrec_literalRadiusCode (S : Finset Index) (order : Fin n ≃ RealFourierCoordinate S) :
    Primrec (literalRadiusCode S order) := by
  have hr : Primrec (fun L : List CoordinateWord =>
      encode (∑ i : Fin n, max |lower L i-middle L i| |upper L i-middle L i|)) := by
    apply primrec_ratSum
    intro i
    have h := primrec_boxWord i
    have hl : Primrec (fun L : List CoordinateWord => encode (lower L i)) :=
      Primrec.encode.comp (primrec_readRat.comp (Primrec.fst.comp h))
    have hu : Primrec (fun L : List CoordinateWord => encode (upper L i)) :=
      Primrec.encode.comp (primrec_readRat.comp (Primrec.snd.comp (Primrec.snd.comp h)))
    have hq : Primrec (fun L : List CoordinateWord => encode (middle L i)) :=
      Primrec.encode.comp (primrec_readRat.comp (Primrec.fst.comp (Primrec.snd.comp h)))
    exact (primrec_ratMaxCode.comp (primrec_ratAbsCode.comp (primrec_ratSubCode.comp hl hq))
      (primrec_ratAbsCode.comp (primrec_ratSubCode.comp hu hq))).of_eq fun L => by
        simp only [ratSubCode_encode,ratAbsCode_encode,ratMaxCode_encode]
  exact hr.of_eq fun L => by rw [literalRadiusCode,literalBoxRadius_eq_sum]

/-- Executable name of the variable-mean coordinate box, ready to use
with the exact Schur certificate checker. -/
noncomputable def literalCoordinateBoxName (S : Finset Index)
    (order : Fin n ≃ RealFourierCoordinate S) : CoordinateBoxExecutableName n where
  reference := literalBoxReference S order
  radius := literalBoxRadius S order
  radius_nonneg l u q := boxError_nonneg S (l ∘ order.symm) (u ∘ order.symm) (q ∘ order.symm)
  referenceCode := literalReferenceCode S order
  radiusCode := literalRadiusCode S order
  referenceCode_computable := computable_literalReferenceCode S order
  radiusCode_computable := (primrec_literalRadiusCode S order).to_comp
  referenceCode_correct := literalReferenceCode_encode S order
  radiusCode_correct := literalRadiusCode_encode S order

end PeriodicAcoustic.Class120
