import PeriodicAcoustic.UniformApproximationNamedEnumeration

/-! Exact affine combination of computable rational Fourier coefficient
tables with common support. The existing reference-name checker can use
the two approximant sequences directly. -/

open Encodable Filter MeasureTheory UnitAddTorus
open scoped BigOperators Topology

namespace PeriodicAcoustic.UniformAffineChecker

open RationalTrigTensor GaussianRat Inertia.R159

attribute [local instance] circleHaarMeasureSpace

/-- Combine the backgrounds and the stored Gaussian amplitudes. The
shared support uses exactly the same finite order in both encodings. -/
def rationalAffineOnCommonSupport (A B : RationalTrigTensor) (h : B.frequencies = A.frequencies)
    (t : ℚ) : RationalTrigTensor where
  frequencies := A.frequencies
  background i j := A.background i j+t*B.background i j
  amplitude g i j := A.amplitude g i j+QuadraticAlgebra.C t*B.amplitude g i j
  background_symm i j := by rw [A.background_symm i j,B.background_symm i j]
  amplitude_symm g hg i j := by
    change g ∈ A.frequencies at hg
    rw [A.amplitude_symm g hg i j,B.amplitude_symm g (h.symm ▸ hg) i j]

/-- The exact finite combination realizes the ordinary physical affine
field for every rational parameter. -/
theorem rationalAffineOnCommonSupport_field (A B : RationalTrigTensor) (h : B.frequencies = A.frequencies)
    (t : ℚ) :
    (rationalAffineOnCommonSupport A B h t).toTrig.field = affineField A.toTrig.field B.toTrig.field (t : ℝ) := by
  funext x i j
  have ht (g : Index) : 2*(GaussianRat.toComplex (A.amplitude g i j+QuadraticAlgebra.C t*B.amplitude g i j) *
      mFourier g x).re = 2*(GaussianRat.toComplex (A.amplitude g i j)*mFourier g x).re+
        (t : ℝ)*(2*(GaussianRat.toComplex (B.amplitude g i j)*mFourier g x).re) := by
    simp only [map_add,map_mul,GaussianRat.toComplex_real,add_mul,mul_assoc,Complex.add_re,Complex.mul_re,
      Complex.ratCast_re,Complex.ratCast_im,zero_mul,sub_zero]
    ring
  simp only [rationalAffineOnCommonSupport,RationalTrigTensor.toTrig,TrigTensor.field,affineField,h,
    Rat.cast_add,Rat.cast_mul,ht,Finset.sum_add_distrib,← Finset.mul_sum]
  ring

private theorem primrec_zipWith {α β γ τ : Type*} [Primcodable α] [Primcodable β] [Primcodable γ] [Primcodable τ]
    (b₀ : β) (c₀ : γ) {f : α → List β} {g : α → List γ} {F : α → β × γ → τ}
    (hf : Primrec f) (hg : Primrec g) (hF : Primrec₂ F) :
    Primrec (fun x => List.zipWith (fun b c => F x (b,c)) (f x) (g x)) := by
  have hb : Primrec₂ (fun (x : α) (i : ℕ) => (f x).getD i b₀) :=
    (Primrec.list_getD b₀).comp₂ (hf.comp₂ Primrec₂.left) Primrec₂.right
  have hc : Primrec₂ (fun (x : α) (i : ℕ) => (g x).getD i c₀) :=
    (Primrec.list_getD c₀).comp₂ (hg.comp₂ Primrec₂.left) Primrec₂.right
  have hlen := Primrec.nat_min.comp (Primrec.list_length.comp hf) (Primrec.list_length.comp hg)
  have hbc : Primrec₂ (fun (x : α) (i : ℕ) => ((f x).getD i b₀,(g x).getD i c₀)) :=
    Primrec₂.pair.comp₂ hb hc
  apply (Primrec.list_map (Primrec.list_range.comp hlen) (hF.comp₂ Primrec₂.left hbc)).of_eq
  intro x
  apply List.ext_getElem (by simp only [List.length_map,List.length_range,List.length_zipWith])
  intro i _ hi
  simp only [List.length_zipWith,Nat.lt_min] at hi
  simp only [List.getElem_map,List.getElem_range,List.getElem_zipWith,List.getD_eq_getElem?_getD,
    List.getElem?_eq_getElem hi.1,List.getElem?_eq_getElem hi.2,Option.getD_some]

private theorem zipWith_maps_same {α β γ τ : Type*} (L : List α) (f : α → β) (g : α → γ) (F : β → γ → τ) :
    List.zipWith F (L.map f) (L.map g) = L.map (fun x => F (f x) (g x)) := by
  induction L with
  | nil => rfl
  | cons x L ih => simp only [List.map_cons,List.zipWith_cons_cons,ih]

private def affineGaussianCode (t : ℕ) (z w : Code) : Code :=
  addCode z (mulCode (t,encode (0 : ℚ)) w)

private theorem primrec_affineGaussianCode :
    Primrec (fun x : ℕ × Code × Code => affineGaussianCode x.1 x.2.1 x.2.2) :=
  primrec_addCode.comp (Primrec.fst.comp Primrec.snd)
    (primrec_mulCode.comp (Primrec.fst.pair (Primrec.const _)) (Primrec.snd.comp Primrec.snd))

private theorem affineGaussianCode_encode (t : ℚ) (z w : GaussianRat) :
    affineGaussianCode (encode t) (encodeCode z) (encodeCode w) =
      encodeCode (z+QuadraticAlgebra.C t*w) := by
  have ht : (encode t,encode (0 : ℚ)) = encodeCode (QuadraticAlgebra.C t : GaussianRat) := rfl
  simp only [affineGaussianCode,ht,mulCode_encode,addCode_encode]

private def affineCoefficientSliceCode (t : ℕ) (u v : ModeCode × Code) : ModeCode × Code :=
  (u.1,affineGaussianCode t u.2 v.2)

attribute [local irreducible] affineGaussianCode in
private theorem primrec_affineCoefficientSliceCode :
    Primrec (fun x : ℕ × (ModeCode × Code) × (ModeCode × Code) => affineCoefficientSliceCode x.1 x.2.1 x.2.2) := by
  let X := ℕ × (ModeCode × Code) × (ModeCode × Code)
  have hU : Primrec (fun x : X => x.2.1) := Primrec.fst.comp Primrec.snd
  have hV : Primrec (fun x : X => x.2.2) := Primrec.snd.comp Primrec.snd
  have hG : Primrec (fun x : X => (x.1,x.2.1.2,x.2.2.2)) :=
    Primrec.fst.pair ((Primrec.snd.comp hU).pair (Primrec.snd.comp hV))
  have hMode : Primrec (fun x : X => x.2.1.1) := Primrec.fst.comp hU
  have hValue : Primrec (fun x : X => affineGaussianCode x.1 x.2.1.2 x.2.2.2) :=
    Primrec.comp (f := fun x : ℕ × Code × Code => affineGaussianCode x.1 x.2.1 x.2.2)
      (g := fun x : X => (x.1,x.2.1.2,x.2.2.2)) primrec_affineGaussianCode hG
  exact (hMode.pair hValue).of_eq (fun x => rfl)

private def affineCoefficientTableCode (t : ℕ) (U V : CoefficientTable) : CoefficientTable :=
  (affineGaussianCode t U.1 V.1,List.zipWith (affineCoefficientSliceCode t) U.2 V.2)

attribute [local irreducible] affineGaussianCode affineCoefficientSliceCode in
private theorem primrec_affineCoefficientTableCode :
    Primrec (fun x : ℕ × CoefficientTable × CoefficientTable => affineCoefficientTableCode x.1 x.2.1 x.2.2) := by
  let X := ℕ × CoefficientTable × CoefficientTable
  let Y := ModeCode × Code
  have hU : Primrec (fun x : X => x.2.1) := Primrec.fst.comp Primrec.snd
  have hV : Primrec (fun x : X => x.2.2) := Primrec.snd.comp Primrec.snd
  have hconst : Primrec (fun x : X => (x.1,x.2.1.1,x.2.2.1)) :=
    Primrec.fst.pair ((Primrec.fst.comp hU).pair (Primrec.fst.comp hV))
  have ha : Primrec (fun x : X => affineGaussianCode x.1 x.2.1.1 x.2.2.1) :=
    Primrec.comp (f := fun x : ℕ × Code × Code => affineGaussianCode x.1 x.2.1 x.2.2)
      (g := fun x : X => (x.1,x.2.1.1,x.2.2.1)) primrec_affineGaussianCode hconst
  have hps : Primrec (fun x : X × Y × Y => (x.1.1,x.2.1,x.2.2)) :=
    (Primrec.fst.comp Primrec.fst).pair Primrec.snd
  have hf : Primrec₂ (fun (x : X) (z : Y × Y) => affineCoefficientSliceCode x.1 z.1 z.2) :=
    (Primrec.comp (f := fun x : ℕ × Y × Y => affineCoefficientSliceCode x.1 x.2.1 x.2.2)
      (g := fun x : X × Y × Y => (x.1.1,x.2.1,x.2.2)) primrec_affineCoefficientSliceCode hps).to₂
  have hb : Primrec (fun x : X => List.zipWith (affineCoefficientSliceCode x.1) x.2.1.2 x.2.2.2) :=
    primrec_zipWith (encodeMode 0,encodeCode 0) (encodeMode 0,encodeCode 0)
      (f := fun x : X => x.2.1.2) (g := fun x : X => x.2.2.2)
      (F := fun x z => affineCoefficientSliceCode x.1 z.1 z.2)
      (Primrec.snd.comp hU) (Primrec.snd.comp hV) hf
  exact (ha.pair hb).of_eq (fun x => rfl)

/-- Exact assembly for paired coefficient tables. The lists are zipped in
their existing order. Correctly typed inputs have identical labels at
each position, and the function on raw codes is total. -/
def affineTensorCoefficientCode (x : TensorCoefficientPayload × TensorCoefficientPayload × ℕ) :
    TensorCoefficientPayload :=
  List.zipWith (affineCoefficientTableCode x.2.2) x.1 x.2.1

attribute [local irreducible] affineCoefficientTableCode in
theorem primrec_affineTensorCoefficientCode : Primrec affineTensorCoefficientCode := by
  let X := TensorCoefficientPayload × TensorCoefficientPayload × ℕ
  have hf : Primrec₂ (fun (x : X) (p : CoefficientTable × CoefficientTable) =>
      affineCoefficientTableCode x.2.2 p.1 p.2) :=
    (primrec_affineCoefficientTableCode.comp
      ((Primrec.snd.comp (Primrec.snd.comp Primrec.fst)).pair Primrec.snd)).to₂
  exact primrec_zipWith (encodeCode 0,[]) (encodeCode 0,[]) Primrec.fst (Primrec.fst.comp Primrec.snd) hf

private theorem affineCoefficientTableCode_encode (A B : RationalTrigTensor) (h : B.frequencies = A.frequencies)
    (t : ℚ) (i j : Fin 3) :
    affineCoefficientTableCode (encode t) (encodeCoefficientTable A i j) (encodeCoefficientTable B i j) =
      encodeCoefficientTable (rationalAffineOnCommonSupport A B h t) i j := by
  have hb : QuadraticAlgebra.C (A.background i j)+QuadraticAlgebra.C t*QuadraticAlgebra.C (B.background i j) =
      (QuadraticAlgebra.C (A.background i j+t*B.background i j) : GaussianRat) := by
    rw [QuadraticAlgebra.C_add,QuadraticAlgebra.C_mul]
  simp only [affineCoefficientTableCode,encodeCoefficientTable,rationalAffineOnCommonSupport,h,
    affineGaussianCode_encode,hb,zipWith_maps_same,affineCoefficientSliceCode]

private def tensorRow (i : Fin 9) : Fin 3 := ⟨i.val/3,by omega⟩

private def tensorColumn (i : Fin 9) : Fin 3 := ⟨i.val%3,by omega⟩

private theorem encodeTensorCoefficients_rows (A : RationalTrigTensor) :
    encodeTensorCoefficients A =
      (List.finRange 9).map (fun i => encodeCoefficientTable A (tensorRow i) (tensorColumn i)) := by
  simp only [List.finRange,List.map_ofFn,Function.comp_def]
  rfl

theorem affineTensorCoefficientCode_encode (A B : RationalTrigTensor) (h : B.frequencies = A.frequencies)
    (t : ℚ) :
    affineTensorCoefficientCode (encodeTensorCoefficients A,encodeTensorCoefficients B,encode t) =
      encodeTensorCoefficients (rationalAffineOnCommonSupport A B h t) := by
  simp only [affineTensorCoefficientCode,encodeTensorCoefficients_rows,zipWith_maps_same,
    affineCoefficientTableCode_encode A B h t]

theorem computable_affineTensorCoefficientCode_from_names {F G : ℕ → TensorCoefficientPayload}
    (hF : Computable F) (hG : Computable G) :
    Computable (fun x : ℕ × ℕ => affineTensorCoefficientCode (F x.1,G x.1,x.2)) :=
  primrec_affineTensorCoefficientCode.to_comp.comp ((hF.comp Computable.fst).pair
    ((hG.comp Computable.fst).pair Computable.snd))

private theorem computable_staticList_map {ι τ : Type*} [Primcodable τ]
    (L : List ι) (f : ℕ → ι → τ) (hf : ∀ i ∈ L, Computable (fun n => f n i)) :
    Computable (fun n => L.map (f n)) := by
  induction L with
  | nil => exact Computable.const []
  | cons i L ih =>
    exact Primrec.list_cons.to_comp.comp (hf i List.mem_cons_self)
      (ih (fun j hj => hf j (List.mem_cons_of_mem _ hj)))

/-- For a fixed finite support, computable scalar coefficient names give
a computable table name. The proof uses a fixed finite list of modes. -/
theorem computable_encodeTensorCoefficients_of_fixedSupport (B : ℕ → RationalTrigTensor) (S : Finset Index)
    (hS : ∀ n, (B n).frequencies = S)
    (hBackground : ∀ i j, Computable (fun n => encode ((B n).background i j)))
    (hAmplitude : ∀ g ∈ S, ∀ i j, Computable (fun n => encodeCode ((B n).amplitude g i j))) :
    Computable (fun n => encodeTensorCoefficients (B n)) := by
  have hEntry (i j : Fin 3) : Computable (fun n => encodeCoefficientTable (B n) i j) := by
    have hBG : Computable (fun n => encodeCode (QuadraticAlgebra.C ((B n).background i j))) := by
      exact (hBackground i j).pair (Computable.const (encode (0 : ℚ)))
    have hModes : Computable (fun n => (canonicalFourierSupport S).map
        (fun g => (encodeMode g,encodeCode ((B n).amplitude g i j)))) := by
      apply computable_staticList_map
      intro g hg
      exact (Computable.const (encodeMode g)).pair (hAmplitude g (mem_canonicalFourierSupport.mp hg) i j)
    exact (hBG.pair hModes).of_eq (fun n => by simp only [encodeCoefficientTable,hS n])
  apply (computable_staticList_map (List.finRange 9)
    (fun n i => encodeCoefficientTable (B n) (tensorRow i) (tensorColumn i)) (fun i _ => hEntry _ _)).of_eq
  intro n
  exact (encodeTensorCoefficients_rows (B n)).symm

/-- The mathematical certificates for two rational approximants at each
accuracy index. Their stored supports agree at each index. The uniform
coefficient error bounds tend to zero. -/
structure CommonSupportAffineApproximants (A C : Field) where
  intercept : ℕ → RationalTrigTensor
  direction : ℕ → RationalTrigTensor
  commonSupport : ∀ n, (direction n).frequencies = (intercept n).frequencies
  errorA : ℕ → ℚ
  errorC : ℕ → ℚ
  directionBound : ℕ → ℚ
  errorA_nonneg : ∀ n, 0 ≤ errorA n
  errorC_nonneg : ∀ n, 0 ≤ errorC n
  directionBound_nonneg : ∀ n, 0 ≤ directionBound n
  errorA_tendsto : Tendsto (fun n => (errorA n : ℝ)) atTop (𝓝 0)
  errorC_tendsto : Tendsto (fun n => (errorC n : ℝ)) atTop (𝓝 0)
  errorA_sound : ∀ n, EntrywiseUniformError A (intercept n).toTrig.field (errorA n : ℝ)
  errorC_sound : ∀ n, EntrywiseUniformError C (direction n).toTrig.field (errorC n : ℝ)
  directionBound_sound : ∀ n i j, ∀ᵐ x : Cell ∂volume,
    |(direction n).toTrig.field x i j| ≤ (directionBound n : ℝ)

namespace CommonSupportAffineApproximants

/-- Construct the required rational reference tensor at every named
accuracy and rational amplitude. -/
def toReferenceName {A C : Field} (p : CommonSupportAffineApproximants A C) : AffineReferenceName A C where
  intercept := p.intercept
  direction := p.direction
  reference n t := rationalAffineOnCommonSupport (p.intercept n) (p.direction n) (p.commonSupport n) t
  errorA := p.errorA
  errorC := p.errorC
  directionBound := p.directionBound
  errorA_nonneg := p.errorA_nonneg
  errorC_nonneg := p.errorC_nonneg
  directionBound_nonneg := p.directionBound_nonneg
  errorA_tendsto := p.errorA_tendsto
  errorC_tendsto := p.errorC_tendsto
  errorA_sound := p.errorA_sound
  errorC_sound := p.errorC_sound
  directionBound_sound := p.directionBound_sound
  reference_eq n t := rationalAffineOnCommonSupport_field (p.intercept n) (p.direction n) (p.commonSupport n) t

/-- Build the executable name from actual code functions for each
approximant and its three certified scalar bounds. -/
def toExecutableName {A C : Field} (p : CommonSupportAffineApproximants A C)
    (I D : ℕ → TensorCoefficientPayload) (bounds : ℕ → ℕ × ℕ × ℕ)
    (hI : Computable I) (hD : Computable D) (hb : Computable bounds)
    (hIeq : ∀ n, I n = encodeTensorCoefficients (p.intercept n))
    (hDeq : ∀ n, D n = encodeTensorCoefficients (p.direction n))
    (hBeq : ∀ n, bounds n = (encode (p.errorA n),encode (p.errorC n),encode (p.directionBound n))) :
    AffineExecutableName p.toReferenceName where
  referenceCode x := affineTensorCoefficientCode (I x.1,D x.1,x.2)
  errorsCode := bounds
  referenceCode_computable := computable_affineTensorCoefficientCode_from_names hI hD
  errorsCode_computable := hb
  referenceCode_correct n t := by
    rw [hIeq n,hDeq n]
    exact affineTensorCoefficientCode_encode (p.intercept n) (p.direction n) (p.commonSupport n) t
  errorsCode_correct := hBeq

/-- It is also enough to verify computability of the canonical encoded
tables and bounds directly. -/
noncomputable def toExecutableNameOfCanonicalCodes {A C : Field} (p : CommonSupportAffineApproximants A C)
    (hI : Computable (fun n => encodeTensorCoefficients (p.intercept n)))
    (hD : Computable (fun n => encodeTensorCoefficients (p.direction n)))
    (hA : Computable (fun n => encode (p.errorA n)))
    (hC : Computable (fun n => encode (p.errorC n)))
    (hB : Computable (fun n => encode (p.directionBound n))) :
    AffineExecutableName p.toReferenceName :=
  p.toExecutableName _ _ _ hI hD (hA.pair (hC.pair hB)) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)

end CommonSupportAffineApproximants


end PeriodicAcoustic.UniformAffineChecker
