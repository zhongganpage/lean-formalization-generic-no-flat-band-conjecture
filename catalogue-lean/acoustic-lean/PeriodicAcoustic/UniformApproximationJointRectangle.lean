import PeriodicAcoustic.UniformApproximationEllipticCompiler
import PeriodicAcoustic.UniformApproximationRectangleGuard
import PeriodicAcoustic.UniformApproximationPhysicalNormGuard
import PeriodicAcoustic.EtaRectangleGuardCode
import PeriodicAcoustic.SmoothScalarConductivity

/-! The joint finite test for one affine parameter and normalized-energy
rectangle. The reference point and its Gram stencils are shared by the
ellipticity, chart, residual and perturbation checks. -/

open Encodable MeasureTheory UnitAddTorus
open scoped Matrix BigOperators

namespace PeriodicAcoustic.UniformAffineChecker

open RationalTrigTensor Inertia.R159 GaussianRat ComplexResidual

attribute [local instance] circleHaarMeasureSpace

/-- Amplitude endpoints and reference amplitude, then normalized energy ends. -/
abbrev AffineBoxCode := (ℕ × ℕ × ℕ) × (ℕ × ℕ)

/-- Ellipticity grid resolution and chart lower comparison, then chart,
left trial and right trial norm budgets. -/
abbrev AffineNormBudgetsCode := (ℕ × ℕ) × (ℕ × ℕ × ℕ)

/-- The outside data consist of a box, the three approximation budgets, and
the norm and ellipticity-grid data. -/
abbrev AffineRectangleAuxCode := AffineBoxCode × (ℕ × ℕ × ℕ) × AffineNormBudgetsCode

abbrev AffineRectangleChecksInput := RealPointCheckInput × AffineRectangleAuxCode

abbrev AffineRectangleRawInput :=
  ((TensorCoefficientPayload × RealPhasePayload × ℕ) × (ℕ × ℕ) × PointStencilInput) × AffineRectangleAuxCode

private def boxErrorCode (x : AffineRectangleAuxCode) : ℕ :=
  affineUniformErrorCode (x.1.1,x.2.1)

private theorem primrec_boxErrorCode : Primrec boxErrorCode :=
  primrec_affineUniformErrorCode.comp ((Primrec.fst.comp Primrec.fst).pair (Primrec.fst.comp Primrec.snd))

private def energyAllowanceCode (x : ℕ × ℕ × ℕ) : ℕ :=
  ratMulCode (encode (64 : ℚ))
    (ratMaxCode (ratAbsCode (ratSubCode x.1 x.2.2)) (ratAbsCode (ratSubCode x.2.1 x.2.2)))

private theorem primrec_energyAllowanceCode : Primrec energyAllowanceCode := by
  let X := ℕ × ℕ × ℕ
  have he : Primrec (fun x : X => x.2.2) := Primrec.snd.comp Primrec.snd
  have hn : Primrec (fun x : X => x.2.1) := Primrec.fst.comp Primrec.snd
  exact primrec_ratMulCode.comp (Primrec.const _) (primrec_ratMaxCode.comp
    (primrec_ratAbsCode.comp (primrec_ratSubCode.comp Primrec.fst he))
    (primrec_ratAbsCode.comp (primrec_ratSubCode.comp hn he)))

private def boxPencilErrorCode (x : AffineRectangleChecksInput) : ℕ :=
  pencilErrorBudgetCode (boxErrorCode x.2,ratMulCode (encode (8 : ℚ)) x.1.2.2.2.1.2,
    energyAllowanceCode (x.2.1.2.1,x.2.1.2.2,x.1.1.2.2))

set_option maxHeartbeats 1000000 in
private theorem primrec_boxPencilErrorCode : Primrec boxPencilErrorCode := by
  let X := AffineRectangleChecksInput
  have he : Primrec (fun x : X => x.1.1.2.2) := Primrec.snd.comp (Primrec.snd.comp (Primrec.fst.comp Primrec.fst))
  have hbox : Primrec (fun x : X => x.2.1.2) := Primrec.snd.comp (Primrec.fst.comp Primrec.snd)
  have hm := Primrec.fst.comp hbox
  have hn := Primrec.snd.comp hbox
  have hK : Primrec (fun x : X => x.1.2.2.2.1.2) :=
    Primrec.snd.comp (Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.fst))))
  have hM : Primrec (fun x : X => ratMulCode (encode (8 : ℚ)) x.1.2.2.2.1.2) :=
    primrec_ratMulCode.comp (Primrec.const (encode (8 : ℚ))) hK
  have hσ : Primrec (fun x : X => energyAllowanceCode (x.2.1.2.1,x.2.1.2.2,x.1.1.2.2)) :=
    primrec_energyAllowanceCode.comp (hm.pair (hn.pair he))
  exact primrec_pencilErrorBudgetCode.comp ((primrec_boxErrorCode.comp Primrec.snd).pair (hM.pair hσ))

private def boxGeometryCode (x : AffineRectangleChecksInput) : Bool :=
  let (a,cap) := x.1.2.1
  let ((α,β,_),(m,n)) := x.2.1
  let (S,F) := x.1.2.2.1.1
  etaTrialLabelsDisjointCode S F && ratLtCode (encode (0 : ℚ)) a &&
    ratLeCode α β && ratLeCode m n && ratLeCode n cap

private theorem primrec_boxGeometryCode : Primrec boxGeometryCode := by
  let X := AffineRectangleChecksInput
  have hg : Primrec (fun x : X => x.1.2.1) := Primrec.fst.comp (Primrec.snd.comp Primrec.fst)
  have hs : Primrec (fun x : X => x.1.2.2.1.1) :=
    Primrec.fst.comp (Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.fst)))
  have ha := Primrec.fst.comp hg
  have hc := Primrec.snd.comp hg
  have hb : Primrec (fun x : X => x.2.1) := Primrec.fst.comp Primrec.snd
  have hL := Primrec.fst.comp (Primrec.fst.comp hb)
  have hU := Primrec.fst.comp (Primrec.snd.comp (Primrec.fst.comp hb))
  have hm := Primrec.fst.comp (Primrec.snd.comp hb)
  have hn := Primrec.snd.comp (Primrec.snd.comp hb)
  exact Primrec.and.comp (Primrec.and.comp (Primrec.and.comp
    (Primrec.and.comp (primrec_etaTrialLabelsDisjointCode.comp (Primrec.fst.comp hs) (Primrec.snd.comp hs))
      (primrec_ratLtCode.comp (Primrec.const _) ha)) (primrec_ratLeCode.comp hL hU))
    (primrec_ratLeCode.comp hm hn)) (primrec_ratLeCode.comp hn hc)

private def boxEllipticityCode (x : AffineRectangleChecksInput) : Bool :=
  RationalTensorEllipticGrid.tensorApproximationFloorCode
    (x.1.1.1,x.1.2.1.1,boxErrorCode x.2,x.2.2.2.1.1)

private theorem primrec_boxEllipticityCode : Primrec boxEllipticityCode := by
  let X := AffineRectangleChecksInput
  have ht : Primrec (fun x : X => x.1.1.1) := Primrec.fst.comp (Primrec.fst.comp Primrec.fst)
  have ha : Primrec (fun x : X => x.1.2.1.1) := Primrec.fst.comp (Primrec.fst.comp (Primrec.snd.comp Primrec.fst))
  have hN : Primrec (fun x : X => x.2.2.2.1.1) := Primrec.fst.comp (Primrec.fst.comp
    (Primrec.snd.comp (Primrec.snd.comp Primrec.snd)))
  exact RationalTensorEllipticGrid.primrec_tensorApproximationFloorCode.comp
    (ht.pair (ha.pair ((primrec_boxErrorCode.comp Primrec.snd).pair hN)))

private def boxChartComparisonCode (x : AffineRectangleChecksInput) : Bool :=
  exteriorComparisonCode ((x.1.2.1.1,x.1.2.1.2,x.2.2.2.1.2,realPhaseAsGaussianCode x.1.1.2.1),
    (realPointOrdersCode x.1).1,x.1.2.2.2.1)

set_option maxHeartbeats 1000000 in
private theorem primrec_boxChartComparisonCode : Primrec boxChartComparisonCode := by
  let X := AffineRectangleChecksInput
  have hp : Primrec (fun x : X => x.1) := Primrec.fst
  have ha : Primrec (fun x : X => x.1.2.1.1) := Primrec.fst.comp (Primrec.fst.comp (Primrec.snd.comp hp))
  have hcap : Primrec (fun x : X => x.1.2.1.2) := Primrec.snd.comp (Primrec.fst.comp (Primrec.snd.comp hp))
  have hμ : Primrec (fun x : X => x.2.2.2.1.2) := Primrec.snd.comp (Primrec.fst.comp
    (Primrec.snd.comp (Primrec.snd.comp Primrec.snd)))
  have hq : Primrec (fun x : X => realPhaseAsGaussianCode x.1.1.2.1) :=
    primrec_realPhaseAsGaussianCode.comp (Primrec.fst.comp (Primrec.snd.comp (Primrec.fst.comp hp)))
  have hS : Primrec (fun x : X => (realPointOrdersCode x.1).1) :=
    Primrec.fst.comp (primrec_realPointOrdersCode.comp hp)
  have hNK : Primrec (fun x : X => x.1.2.2.2.1) :=
    Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp hp)))
  exact primrec_exteriorComparisonCode.comp ((ha.pair (hcap.pair (hμ.pair hq))).pair (hS.pair hNK))

private def boxChartNormCode (x : AffineRectangleChecksInput) : Bool :=
  chartNormGuardCode (x.2.2.2.1.2,x.2.2.2.2.1)

private theorem primrec_boxChartNormCode : Primrec boxChartNormCode := by
  let X := AffineRectangleChecksInput
  have hb : Primrec (fun x : X => x.2.2.2) := Primrec.snd.comp (Primrec.snd.comp Primrec.snd)
  exact primrec_chartNormGuardCode.comp ((Primrec.snd.comp (Primrec.fst.comp hb)).pair
    (Primrec.fst.comp (Primrec.snd.comp hb)))

private def boxTrialOrdersCode (x : AffineRectangleChecksInput) : List ModeCode × List ModeCode :=
  ((realPointOrdersCode x.1).1,(realPointOrdersCode x.1).2.1)

private theorem primrec_boxTrialOrdersCode : Primrec boxTrialOrdersCode := by
  let X := AffineRectangleChecksInput
  have ho := primrec_realPointOrdersCode.comp (Primrec.fst : Primrec (Prod.fst : X → _))
  exact (Primrec.fst.comp ho).pair (Primrec.fst.comp (Primrec.snd.comp ho))

private def boxTrialNormCode (x : AffineRectangleChecksInput) : Bool :=
  let (R,L) := x.1.2.2.1.2
  let (_,l,r) := x.2.2.2.2
  rawTrialNormGuardCode ((boxTrialOrdersCode x,R),r) &&
    rawLeftTrialNormGuardCode ((boxTrialOrdersCode x,L),l)

private theorem primrec_boxTrialNormCode : Primrec boxTrialNormCode := by
  let X := AffineRectangleChecksInput
  have hmat : Primrec (fun x : X => x.1.2.2.1.2) :=
    Primrec.snd.comp (Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.fst)))
  have hbud : Primrec (fun x : X => x.2.2.2.2) :=
    Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.snd))
  have hR := Primrec.fst.comp hmat
  have hL := Primrec.snd.comp hmat
  have hl := Primrec.fst.comp (Primrec.snd.comp hbud)
  have hr := Primrec.snd.comp (Primrec.snd.comp hbud)
  exact Primrec.and.comp (primrec_rawTrialNormGuardCode.comp ((primrec_boxTrialOrdersCode.pair hR).pair hr))
    (primrec_rawLeftTrialNormGuardCode.comp ((primrec_boxTrialOrdersCode.pair hL).pair hl))

private def boxGramBoundCode (x : AffineRectangleChecksInput) (i : ℕ) : ℕ :=
  (x.1.2.2.2.2.getD i (encode (0 : ℚ),[],[],[])).1

private theorem primrec_boxGramBoundCode (i : ℕ) : Primrec (fun x => boxGramBoundCode x i) := by
  let X := AffineRectangleChecksInput
  have hG : Primrec (fun x : X => x.1.2.2.2.2) :=
    Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.fst)))
  exact Primrec.fst.comp ((Primrec.list_getD (encode (0 : ℚ),[],[],[])).comp hG (Primrec.const i))

private def boxMarginCode (x : AffineRectangleChecksInput) : Bool :=
  let L := boxGramBoundCode x 1
  let R := boxGramBoundCode x 0
  let G := boxGramBoundCode x 2
  ratLeCode (encode (0 : ℚ)) L && ratLeCode (encode (0 : ℚ)) R &&
    normalizedSchurMarginCode ((L,R,G),x.2.2.2.2,boxPencilErrorCode x)

private theorem primrec_boxMarginCode : Primrec boxMarginCode := by
  let X := AffineRectangleChecksInput
  have hd : Primrec (fun x : X => x.2.2.2.2) :=
    Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.snd))
  have hL := primrec_boxGramBoundCode 1
  have hR := primrec_boxGramBoundCode 0
  have hG := primrec_boxGramBoundCode 2
  exact Primrec.and.comp
    (Primrec.and.comp (primrec_ratLeCode.comp (Primrec.const _) hL) (primrec_ratLeCode.comp (Primrec.const _) hR))
    (primrec_normalizedSchurMarginCode.comp ((hL.pair (hR.pair hG)).pair (hd.pair primrec_boxPencilErrorCode)))

/-- All checks at one decoded point, with a common set of finite stencils. -/
def affineRectangleChecks (x : AffineRectangleChecksInput) : Bool :=
  boxGeometryCode x && boxEllipticityCode x && realPointSchurCheckCode x.1 &&
    boxChartComparisonCode x && boxChartNormCode x && boxTrialNormCode x && boxMarginCode x

theorem primrec_affineRectangleChecks : Primrec affineRectangleChecks :=
  Primrec.and.comp (Primrec.and.comp (Primrec.and.comp (Primrec.and.comp (Primrec.and.comp
    (Primrec.and.comp primrec_boxGeometryCode primrec_boxEllipticityCode)
    (primrec_realPointSchurCheckCode.comp Primrec.fst)) primrec_boxChartComparisonCode)
    primrec_boxChartNormCode) primrec_boxTrialNormCode) primrec_boxMarginCode

/-- Invalid dependent stencil encodings reject. All the remaining inputs are
ordinary executable codes. -/
def decodedAffineRectangleCheck (x : AffineRectangleRawInput) : Bool :=
  ((decodePointStencil x.1.2.2).map (fun p => affineRectangleChecks ((x.1.1,x.1.2.1,p),x.2))).getD false

theorem primrec_decodedAffineRectangleCheck : Primrec decodedAffineRectangleCheck := by
  let X := AffineRectangleRawInput
  let Y := X × PointStencilPayload
  have hs : Primrec (fun x : X => x.1.2.2) := Primrec.snd.comp (Primrec.snd.comp Primrec.fst)
  have hp := primrec_decodePointStencil.comp hs
  have h₁ : Primrec (fun x : Y => x.1.1.1) := Primrec.fst.comp (Primrec.fst.comp Primrec.fst)
  have h₂ : Primrec (fun x : Y => x.1.1.2.1) :=
    Primrec.fst.comp (Primrec.snd.comp (Primrec.fst.comp Primrec.fst))
  have h₃ : Primrec (fun x : Y => x.1.2) := Primrec.snd.comp Primrec.fst
  have hcheck := primrec_affineRectangleChecks.comp ((h₁.pair (h₂.pair Primrec.snd)).pair h₃)
  exact (Primrec.option_getD.comp (Primrec.option_map hp hcheck.to₂) (Primrec.const false))

/-- Rational data published for one rectangle certificate. Energy values
are in Fourier units, while the point phase is real and normalized. -/
structure AffineRectangleSpec where
  paramLo : ℚ
  paramHi : ℚ
  referenceParam : ℚ
  energyLo : ℚ
  energyHi : ℚ
  referenceEnergy : ℚ
  phase : Fin 3 → ℚ
  floor : ℚ
  cap : ℚ
  chartFloor : ℚ
  chartNorm : ℚ
  leftNorm : ℚ
  rightNorm : ℚ
  ellipticMesh : ℕ

/-- Keep the energy and spectral data and use the single dummy parameter
`0`. This lets the same spectral checker serve an entrywise error bound
over a coefficient box of any dimension. -/
def AffineRectangleSpec.zeroParameter (b : AffineRectangleSpec) : AffineRectangleSpec :=
  { b with paramLo := 0, paramHi := 0, referenceParam := 0 }

def encodeAffineRectangleAux (b : AffineRectangleSpec) (δA δC Mdir : ℚ) : AffineRectangleAuxCode :=
  (((encode b.paramLo,encode b.paramHi,encode b.referenceParam),(encode b.energyLo,encode b.energyHi)),
    (encode δA,encode δC,encode Mdir),
    (b.ellipticMesh,encode b.chartFloor),(encode b.chartNorm,encode b.leftNorm,encode b.rightNorm))

noncomputable def encodeAffineRectangleInput (B : RationalTrigTensor) (b : AffineRectangleSpec)
    (δA δC Mdir : ℚ) {S F : Finset Index} (X : SchurTrial S F) (c : SchurPointWitness S) :
    AffineRectangleRawInput :=
  (((encodeTensorCoefficients B,encodeRealPhasePayload b.phase,encode b.referenceEnergy),
    (encode b.floor,encode b.cap),encodePointStencil X c),encodeAffineRectangleAux b δA δC Mdir)

private noncomputable def typedRectangleChecksInput (B : RationalTrigTensor) (b : AffineRectangleSpec)
    (δA δC Mdir : ℚ) {S F : Finset Index} (X : SchurTrial S F) (c : SchurPointWitness S) :
    AffineRectangleChecksInput :=
  (encodeRealPointCheckInput B b.floor b.cap b.referenceEnergy b.phase X c,encodeAffineRectangleAux b δA δC Mdir)

theorem decodedAffineRectangleCheck_encode (B : RationalTrigTensor) (b : AffineRectangleSpec)
    (δA δC Mdir : ℚ) {S F : Finset Index} (X : SchurTrial S F) (c : SchurPointWitness S) :
    decodedAffineRectangleCheck (encodeAffineRectangleInput B b δA δC Mdir X c) =
      affineRectangleChecks (typedRectangleChecksInput B b δA δC Mdir X c) := by
  simp only [decodedAffineRectangleCheck,encodeAffineRectangleInput,decodePointStencil_eq_orderedPayload,
    Option.map_some,Option.getD_some,typedRectangleChecksInput,encodeRealPointCheckInput]

set_option maxHeartbeats 1000000 in
/-- With a supplied total field error and zero direction, changing the
amplitude interval to the singleton zero leaves every check unchanged. -/
theorem decodedAffineRectangleCheck_zeroParameter (B : RationalTrigTensor) (b : AffineRectangleSpec)
    (δ : ℚ) {S F : Finset Index} (X : SchurTrial S F) (c : SchurPointWitness S)
    (hb : b.paramLo ≤ b.paramHi) :
    decodedAffineRectangleCheck (encodeAffineRectangleInput B b.zeroParameter δ 0 0 X c) =
      decodedAffineRectangleCheck (encodeAffineRectangleInput B b δ 0 0 X c) := by
  rw [decodedAffineRectangleCheck_encode,decodedAffineRectangleCheck_encode]
  have hOrder : ratLeCode (encode b.paramLo) (encode b.paramHi) = true := by
    simpa only [ratLeCode_encode,decide_eq_true_eq] using hb
  simp only [affineRectangleChecks,boxGeometryCode,boxEllipticityCode,boxChartComparisonCode,
    boxChartNormCode,boxTrialNormCode,boxTrialOrdersCode,boxMarginCode,boxGramBoundCode,boxPencilErrorCode,
    typedRectangleChecksInput,encodeAffineRectangleAux,AffineRectangleSpec.zeroParameter,hOrder,
    ratLeCode_encode,le_refl,decide_true,boxErrorCode,affineUniformErrorCode_encode,affineUniformError,
    mul_zero,add_zero]

private def labelsFor (S : Finset Index) : List Index :=
  List.ofFn (fun i => ((fintypeEquivFin (α := S)).symm i).val)

private theorem labelsFor_toFinset (S : Finset Index) : (labelsFor S).toFinset = S := by
  let e := (fintypeEquivFin (α := S)).symm
  ext n
  constructor
  · intro hn
    obtain ⟨i,hi⟩ := List.mem_ofFn.mp (List.mem_toFinset.mp hn)
    exact hi ▸ (e i).property
  · intro hn
    exact List.mem_toFinset.mpr (List.mem_ofFn.mpr
      ⟨e.symm ⟨n,hn⟩,congrArg Subtype.val (e.apply_symm_apply ⟨n,hn⟩)⟩)

private theorem labelsFor_map (S : Finset Index) :
    (labelsFor S).map encodeMode = encodeModes (fun i => ((fintypeEquivFin (α := S)).symm i).val) := by
  simp only [labelsFor,encodeModes,List.map_ofFn,Function.comp_def]

theorem exists_quadratic_upper (A : Field) (h : ∀ i j, Continuous (fun x => A x i j)) :
    ∃ u : ℚ, ∀ x (v : Phase), ∑ i, ∑ j, A x i j*(v i*v j) ≤ (u : ℝ)*(∑ i, v i^2) := by
  have hB (i j : Fin 3) : BddAbove (Set.range (fun x => |A x i j|)) :=
    (isCompact_range ((h i j).abs)).bddAbove
  choose c hc using hB
  let B (i j : Fin 3) := max 0 (c i j)
  let b := ∑ i, ∑ j, B i j
  have hB₀ (i j : Fin 3) : 0 ≤ B i j := le_max_left _ _
  have hb : 0 ≤ b := Finset.sum_nonneg (fun i _ => Finset.sum_nonneg (fun j _ => hB₀ i j))
  have hB₁ (x : Cell) (i j : Fin 3) : |A x i j| ≤ b :=
    (hc i j ⟨x,rfl⟩).trans ((le_max_right _ _).trans
      ((Finset.single_le_sum (fun k _ => hB₀ i k) (Finset.mem_univ j)).trans
        (Finset.single_le_sum (fun k _ => Finset.sum_nonneg (fun t _ => hB₀ k t)) (Finset.mem_univ i))))
  obtain ⟨u,hu⟩ := exists_rat_gt (3*b)
  refine ⟨u,fun x v => ?_⟩
  exact (le_abs_self _).trans ((quadratic_abs_le_of_entry_bound A b hb hB₁ x v).trans
    (mul_le_mul_of_nonneg_right hu.le (Finset.sum_nonneg fun _ _ => sq_nonneg _)))

theorem realPointUpper_irrelevant (B : RationalTrigTensor) (a u cap e : ℚ) (k : Fin 3 → ℚ)
    {S F : Finset Index} (X : SchurTrial S F) (c : SchurPointWitness S) :
    B.schurPointPasses (fun j => QuadraticAlgebra.C (k j)) a u cap e X c =
      B.schurPointPasses (fun j => QuadraticAlgebra.C (k j)) a 0 cap e X c := by
  simp only [schurPointPasses,rationalExteriorFloorPasses,rationalSharpExteriorWeight,QuadraticAlgebra.im_C,
    zero_pow (by decide : (2 : ℕ) ≠ 0),Finset.sum_const_zero,mul_zero,zero_add,sub_zero]

theorem physicalPhase_norm_le (k : Fin 3 → ℚ) {K : ℚ} (hk : ∀ i, |k i| ≤ K) (i : Fin 3) :
    ‖rationalPhysicalComplexPhase (fun j => QuadraticAlgebra.C (k j)) i‖ ≤ ((8*K : ℚ) : ℝ) := by
  have h : (abs ((k i : ℚ) : ℝ)) ≤ (K : ℝ) := by exact_mod_cast hk i
  have hπ : (2*Real.pi : ℝ) ≤ 8 := by linarith [Real.pi_lt_four]
  simp only [rationalPhysicalComplexPhase,GaussianRat.toComplex_real,norm_mul,Complex.norm_real,Complex.norm_ratCast,
    Real.norm_eq_abs,abs_of_nonneg Real.pi_pos.le,abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2),
    Rat.cast_mul,Rat.cast_ofNat]
  exact mul_le_mul hπ h (abs_nonneg _) (by norm_num)

def energyRadius (b : AffineRectangleSpec) : ℚ :=
  64*max |b.energyLo-b.referenceEnergy| |b.energyHi-b.referenceEnergy|

theorem energyRadius_nonneg (b : AffineRectangleSpec) : 0 ≤ energyRadius b := by
  unfold energyRadius
  exact mul_nonneg (by norm_num) ((abs_nonneg _).trans (le_max_left _ _))

theorem physical_energy_error_le (b : AffineRectangleSpec) {E : ℝ}
    (hE : E ∈ Set.Icc (b.energyLo : ℝ) (b.energyHi : ℝ)) :
    |fourierEnergyUnit*E-fourierEnergyUnit*(b.referenceEnergy : ℝ)| ≤ (energyRadius b : ℝ) := by
  let m := (b.energyLo : ℝ) - b.referenceEnergy
  let n := (b.energyHi : ℝ) - b.referenceEnergy
  have hL : m ≤ E-b.referenceEnergy := sub_le_sub_right hE.1 _
  have hU : E-b.referenceEnergy ≤ n := sub_le_sub_right hE.2 _
  have hA : |E-b.referenceEnergy| ≤ max |m| |n| :=
    abs_le.mpr ⟨(neg_le_neg (le_max_left _ _)).trans ((neg_abs_le _).trans hL),
      hU.trans ((le_abs_self _).trans (le_max_right _ _))⟩
  have hC : fourierEnergyUnit ≤ 64 := by
    unfold fourierEnergyUnit
    have h := (sq_le_sq₀ Real.pi_pos.le (by norm_num : (0 : ℝ) ≤ 4)).mpr Real.pi_lt_four.le
    nlinarith only [h]
  rw [← mul_sub,abs_mul,abs_of_nonneg fourierEnergyUnit_pos.le]
  have hR := mul_le_mul hC hA (abs_nonneg _) (by norm_num : (0 : ℝ) ≤ 64)
  simpa only [energyRadius,Rat.cast_mul,Rat.cast_ofNat,Rat.cast_max,Rat.cast_abs,Rat.cast_sub,m,n] using hR

private theorem boxPencilErrorCode_encode (B : RationalTrigTensor) (b : AffineRectangleSpec) (δA δC Mdir : ℚ)
    {S F : Finset Index} (X : SchurTrial S F) (c : SchurPointWitness S) :
    boxPencilErrorCode (typedRectangleChecksInput B b δA δC Mdir X c) =
      encode (pencilErrorBudget (affineUniformError b.paramLo b.paramHi b.referenceParam δA δC Mdir)
        (8*c.phaseBound) (energyRadius b)) := by
  simp only [typedRectangleChecksInput,boxPencilErrorCode,encodeAffineRectangleAux,encodeRealPointCheckInput,
    orderedPointStencilPayload,boxErrorCode,energyAllowanceCode,affineUniformErrorCode_encode,ratSubCode_encode,ratAbsCode_encode,
    ratMaxCode_encode,ratMulCode_encode,energyRadius,pencilErrorBudgetCode_encode]

private theorem boxGramBoundCode_encode (B : RationalTrigTensor) (b : AffineRectangleSpec) (δA δC Mdir : ℚ)
    {S F : Finset Index} (X : SchurTrial S F) (c : SchurPointWitness S) :
    let x := typedRectangleChecksInput B b δA δC Mdir X c
    boxGramBoundCode x 0 = encode c.right.bound ∧
      boxGramBoundCode x 1 = encode c.left.bound ∧ boxGramBoundCode x 2 = encode c.effective.bound := by
  exact ⟨rfl,rfl,rfl⟩

private theorem boxGeometryCode_encode (B : RationalTrigTensor) (b : AffineRectangleSpec) (δA δC Mdir : ℚ)
    {S F : Finset Index} (X : SchurTrial S F) (c : SchurPointWitness S) :
    boxGeometryCode (typedRectangleChecksInput B b δA δC Mdir X c) = true ↔
      Disjoint F S ∧ 0 < b.floor ∧ b.paramLo ≤ b.paramHi ∧ b.energyLo ≤ b.energyHi ∧ b.energyHi ≤ b.cap := by
  change (etaTrialLabelsDisjointCode (orderedTrialLabels S) (orderedTrialLabels F) &&
    ratLtCode (encode (0 : ℚ)) (encode b.floor) && ratLeCode (encode b.paramLo) (encode b.paramHi) &&
    ratLeCode (encode b.energyLo) (encode b.energyHi) && ratLeCode (encode b.energyHi) (encode b.cap)) = true ↔ _
  simp only [etaTrialLabelsDisjointCode_encode,ratLtCode_encode,ratLeCode_encode,Bool.and_eq_true,decide_eq_true_eq,and_assoc]


set_option maxHeartbeats 3200000 in
set_option maxRecDepth 6000 in
/-- A passing code omits the tested real phase throughout the closed
rectangle for the actual affine field. The supplied names are required
to describe the reference field and its coefficient error. -/
theorem decodedAffineRectangleCheck_sound_at_real_phase (A C B₀ D₀ : Field)
    (B : RationalTrigTensor) (b : AffineRectangleSpec) (δA δC Mdir : ℚ)
    {S F : Finset Index} (X : SchurTrial S F) (c : SchurPointWitness S)
    (hAcont : ∀ i j, Continuous (fun x => A x i j))
    (hCcont : ∀ i j, Continuous (fun x => C x i j))
    (hSym : ∀ s x i j, affineField A C s x i j = affineField A C s x j i)
    (hB : B.toTrig.field = affineField B₀ D₀ (b.referenceParam : ℝ))
    (hA : EntrywiseUniformError A B₀ (δA : ℝ))
    (hC : EntrywiseUniformError C D₀ (δC : ℝ))
    (hD : ∀ i j, ∀ᵐ x : Cell ∂volume, |D₀ x i j| ≤ (Mdir : ℝ))
    (hδA : 0 ≤ δA) (hδC : 0 ≤ δC) (hMdir : 0 ≤ Mdir)
    (h : decodedAffineRectangleCheck (encodeAffineRectangleInput B b δA δC Mdir X c) = true) :
    ∀ s ∈ Set.Icc (b.paramLo : ℝ) (b.paramHi : ℝ), ∀ E ∈ Set.Icc (b.energyLo : ℝ) (b.energyHi : ℝ),
      ¬ Present (affineField A C s) (normalizedRationalRealPhase b.phase) (fourierEnergyUnit*E) := by
  rw [decodedAffineRectangleCheck_encode] at h
  let p := typedRectangleChecksInput B b δA δC Mdir X c
  change affineRectangleChecks p = true at h
  simp only [affineRectangleChecks,Bool.and_eq_true,and_assoc] at h
  obtain ⟨hGeo,hEll,hPoint,hCompare,hChart,hTrial,hMargin⟩ := h
  obtain ⟨hFS,hFloor,_,_,hCap⟩ := (boxGeometryCode_encode B b δA δC Mdir X c).mp hGeo
  let δ := affineUniformError b.paramLo b.paramHi b.referenceParam δA δC Mdir
  let q : Fin 3 → GaussianRat := fun i => QuadraticAlgebra.C (b.phase i)
  let M := 8*c.phaseBound
  let ρ := pencilErrorBudget δ M (energyRadius b)
  have hδ : 0 ≤ δ := by unfold δ affineUniformError; positivity
  have hEll' : ∀ s ∈ Set.Icc (b.paramLo : ℝ) (b.paramHi : ℝ), RealElliptic (affineField A C s) (b.floor : ℝ) := by
    have ht : RationalTensorEllipticGrid.tensorApproximationFloorCode (encodeTensorCoefficients B,encode b.floor,
        affineUniformErrorCode ((encode b.paramLo,encode b.paramHi,encode b.referenceParam),encode δA,encode δC,encode Mdir),
        b.ellipticMesh) = true := hEll
    rw [affineUniformErrorCode_encode,RationalTensorEllipticGrid.tensorApproximationFloorCode_encode,
      ← affineUniformErrorCode_encode b.paramLo b.paramHi b.referenceParam δA δC Mdir] at ht
    exact RationalTensorEllipticGrid.affine_elliptic_of_approximationFloorGridCode A C B₀ D₀ B b.floor
      b.paramLo b.paramHi b.referenceParam δA δC Mdir b.ellipticMesh hAcont hCcont hB hA hC hD hδC hMdir ht
  have hPoint₀ : B.schurPointPasses q b.floor 0 b.cap b.referenceEnergy X c = true := by
    simpa only [p,typedRectangleChecksInput,realPointSchurCheckCode_encode,q] using hPoint
  let es := (fintypeEquivFin (α := S)).symm
  let ef := (fintypeEquivFin (α := F)).symm
  have hComp : exteriorComparisonCode ((encode b.floor,encode b.cap,encode b.chartFloor,encodePhase q),
      (labelsFor S).map encodeMode,c.cubeRadius,encode c.phaseBound) = true := by
    have hp : realPointOrdersCode p.1 = (encodeModes (fun i => (es i).val),
        encodeModes (fun i => (ef i).val),orderedExteriorRows B S F) :=
      realPointOrdersCode_encode B b.floor b.cap b.referenceEnergy b.phase X c
    unfold boxChartComparisonCode at hCompare
    rw [hp] at hCompare
    simpa only [p,typedRectangleChecksInput,encodeRealPointCheckInput,encodeAffineRectangleAux,orderedPointStencilPayload,
      realPhaseAsGaussianCode_encode,labelsFor_map,q,es] using hCompare
  have hd' : chartNormGuardCode (encode b.chartFloor,encode b.chartNorm) = true := hChart
  obtain ⟨W,_,hW,hd⟩ := exists_sharpChart_of_guardCodes b.floor b.cap b.chartFloor b.chartNorm b.phase
    (labelsFor S) c.cubeRadius c.phaseBound hComp hd'
  rw [labelsFor_toFinset] at hW hd
  have hKB : 0 ≤ c.phaseBound ∧ ∀ i, |b.phase i| ≤ c.phaseBound := by
    rw [exteriorComparisonCode_encode,labelsFor_toFinset] at hComp
    simp only [exteriorComparisonPasses,decide_eq_true_eq] at hComp
    exact ⟨hComp.2.2.2.1,hComp.2.2.2.2.1⟩
  have hM : 0 ≤ M := mul_nonneg (by norm_num) hKB.1
  have hz : ∀ i, ‖rationalPhysicalComplexPhase q i‖ ≤ (M : ℝ) := physicalPhase_norm_le b.phase hKB.2
  have hTrials : rawTrialNormGuardCode (((encodeModes (fun i => (es i).val),encodeModes (fun i => (ef i).val)),
        encodeGaussianMatrix (X.right.submatrix ef es)),encode b.rightNorm) = true ∧
      rawLeftTrialNormGuardCode (((encodeModes (fun i => (es i).val),encodeModes (fun i => (ef i).val)),
        encodeGaussianMatrix (X.left.submatrix es ef)),encode b.leftNorm) = true := by
    have hOrd : boxTrialOrdersCode p = (encodeModes (fun i => (es i).val),encodeModes (fun i => (ef i).val)) := by
      unfold boxTrialOrdersCode
      have hP := realPointOrdersCode_encode B b.floor b.cap b.referenceEnergy b.phase X c
      change realPointOrdersCode p.1 = _ at hP
      rw [hP]
    unfold boxTrialNormCode at hTrial
    rw [hOrd] at hTrial
    simp only [Bool.and_eq_true,p,typedRectangleChecksInput,encodeRealPointCheckInput,encodeAffineRectangleAux,
      orderedPointStencilPayload,encodedOrderedTrial] at hTrial
    exact hTrial
  have hr := rawRight_norm_le_of_guardCode X hFS es ef b.rightNorm hTrials.1
  have hl := rawLeftAdjoint_norm_le_of_guardCode X hFS es ef b.leftNorm hTrials.2
  have hd₀ : 0 ≤ b.chartNorm := (chartNormGuardCode_encode _ _).mp hd' |>.1
  have hr₀ : 0 ≤ b.rightNorm := Rat.cast_nonneg.mp
    ((ContinuousLinearMap.opNorm_nonneg (rawTrialDifference S (X.rawRight hFS))).trans hr)
  have hl₀ : 0 ≤ b.leftNorm := Rat.cast_nonneg.mp
    ((ContinuousLinearMap.opNorm_nonneg (rawTrialDifference S (X.rawLeftAdjoint hFS))).trans hl)
  have hρ : 0 ≤ ρ := by
    unfold ρ pencilErrorBudget
    exact add_nonneg (mul_nonneg (mul_nonneg (by norm_num) (sq_nonneg _)) hδ) (energyRadius_nonneg b)
  have hMcheck : 0 ≤ c.left.bound ∧ 0 ≤ c.right.bound ∧ normalizedSchurMarginCode
      ((encode c.left.bound,encode c.right.bound,encode c.effective.bound),
        (encode b.chartNorm,encode b.leftNorm,encode b.rightNorm),encode ρ) = true := by
    obtain ⟨hR,hL,hG⟩ := boxGramBoundCode_encode B b δA δC Mdir X c
    have hp : boxPencilErrorCode p = encode ρ := boxPencilErrorCode_encode B b δA δC Mdir X c
    unfold boxMarginCode at hMargin
    rw [hR,hL,hG,hp] at hMargin
    simpa only [p,typedRectangleChecksInput,encodeAffineRectangleAux,Bool.and_eq_true,ratLeCode_encode,
      decide_eq_true_eq,and_assoc] using hMargin
  have hGap := physical_margin_of_marginCode c.left.bound c.right.bound c.effective.bound
    b.chartNorm b.leftNorm b.rightNorm ρ hMcheck.1 hMcheck.2.1 hd₀ hl₀ hr₀ hρ hMcheck.2.2
  intro s hs E hE
  let P := affineField A C s
  have hpcont (i j : Fin 3) : Continuous (fun x => P x i j) :=
    (hAcont i j).add (continuous_const.mul (hCcont i j))
  let hP := continuous_boundedField hpcont
  obtain ⟨u,hu⟩ := exists_quadratic_upper P hpcont
  have hPointu : B.schurPointPasses q b.floor u b.cap b.referenceEnergy X c = true :=
    (realPointUpper_irrelevant B b.floor u b.cap b.referenceEnergy b.phase X c).trans hPoint₀
  have hW' : ∀ n ∉ S, W.weight n = fourierEnergyUnit*(rationalSharpExteriorWeight b.floor u b.cap
      (fun j => (q j).re) (fun j => (q j).im) n : ℝ) := by
    simpa only [q,QuadraticAlgebra.re_C,QuadraticAlgebra.im_C,rationalSharpExteriorWeight,
      zero_pow (by decide : (2 : ℕ) ≠ 0),Finset.sum_const_zero,mul_zero,sub_zero] using hW
  have hAB := affineUniformError_sound A C B₀ D₀ b.paramLo b.paramHi b.referenceParam δA δC Mdir hA hC hD hδC hMdir hs
  rw [← hB] at hAB
  have hEC : fourierEnergyUnit*E ≤ fourierEnergyUnit*(b.cap : ℝ) :=
    mul_le_mul_of_nonneg_left (hE.2.trans (Rat.cast_le.mpr hCap)) fourierEnergyUnit_pos.le
  have hdiff := complexFormPencil_sub_norm_le_uniform_and_energy_error P B.toTrig.field hP B.toTrig.boundedField
    (fourierEnergyUnit*E) (fourierEnergyUnit*(b.referenceEnergy : ℝ)) (rationalPhysicalComplexPhase q)
    (Rat.cast_nonneg.mpr hδ) hAB (Rat.cast_nonneg.mpr hM) hz
  have hρphys : (ρ : ℝ) = 9*(1+(M : ℝ))^2*(δ : ℝ)+(energyRadius b : ℝ) := by
    simp only [ρ,pencilErrorBudget,Rat.cast_add,Rat.cast_mul,Rat.cast_ofNat,Rat.cast_one,Rat.cast_pow]
  have hbd := hdiff.trans (add_le_add le_rfl (physical_energy_error_le b hE))
  rw [← hρphys] at hbd
  have hO := B.not_complexPresent_of_schurPointPasses_pencil_error q b.floor u b.cap b.referenceEnergy X c
    hFS W P hP (hSym s) (hEll' s hs) hu hW' hPointu (fourierEnergyUnit*E) hEC hbd hd hr hl hGap
  have hq : rationalPhysicalComplexPhase q = fun i => (normalizedRationalRealPhase b.phase i : ℂ) := by
    funext i
    simp [q,rationalPhysicalComplexPhase,normalizedRationalRealPhase,physicalPhase]
  rw [hq,complexPresent_real_iff] at hO
  exact hO

theorem computable_decodedAffineRectangleCheck_from_names
    {F : ℕ → TensorCoefficientPayload × RealPhasePayload × ℕ}
    {G : ℕ → (ℕ × ℕ) × PointStencilInput}
    {D : ℕ → AffineRectangleAuxCode} (hF : Computable F) (hG : Computable G) (hD : Computable D) :
    Computable (fun n => decodedAffineRectangleCheck ((F n,(G n).1,(G n).2),D n)) :=
  primrec_decodedAffineRectangleCheck.to_comp.comp ((hF.pair hG).pair hD)


set_option maxHeartbeats 3000000 in
set_option maxRecDepth 5500 in
/-- Assemble the exact machine certificate from its typed finite checks.
All budget and floor conditions refer to the same stencil and reference. -/
theorem decodedAffineRectangleCheck_of_typed_checks (B : RationalTrigTensor) (b : AffineRectangleSpec)
    (δA δC Mdir : ℚ) {S F : Finset Index} (X : SchurTrial S F) (c : SchurPointWitness S)
    (hGeo : Disjoint F S ∧ 0 < b.floor ∧ b.paramLo ≤ b.paramHi ∧ b.energyLo ≤ b.energyHi ∧ b.energyHi ≤ b.cap)
    (hEll : RationalTensorEllipticGrid.tensorApproximationFloorCode (encodeTensorCoefficients B,encode b.floor,
      encode (affineUniformError b.paramLo b.paramHi b.referenceParam δA δC Mdir),b.ellipticMesh) = true)
    (hPoint : B.schurPointPasses (fun i => QuadraticAlgebra.C (b.phase i)) b.floor 0 b.cap b.referenceEnergy X c = true)
    (hComp : exteriorComparisonPasses b.floor b.cap b.chartFloor b.phase S c.cubeRadius c.phaseBound = true)
    (hChart : 0 ≤ b.chartNorm ∧ 1 ≤ b.chartFloor*b.chartNorm^2)
    (hR : rationalRawTrialBudget X.right ≤ b.rightNorm)
    (hL : rationalRawTrialBudget X.leftᴴ ≤ b.leftNorm)
    (hMargin : 0 ≤ c.left.bound ∧ 0 ≤ c.right.bound ∧ normalizedSchurMargin c.left.bound c.right.bound
      c.effective.bound b.chartNorm b.leftNorm b.rightNorm
        (pencilErrorBudget (affineUniformError b.paramLo b.paramHi b.referenceParam δA δC Mdir)
          (8*c.phaseBound) (energyRadius b))) :
    decodedAffineRectangleCheck (encodeAffineRectangleInput B b δA δC Mdir X c) = true := by
  rw [decodedAffineRectangleCheck_encode]
  let p := typedRectangleChecksInput B b δA δC Mdir X c
  change affineRectangleChecks p = true
  simp only [affineRectangleChecks,Bool.and_eq_true,and_assoc]
  refine ⟨(boxGeometryCode_encode B b δA δC Mdir X c).mpr hGeo,?_,?_,?_,?_,?_,?_⟩
  · simpa only [p,typedRectangleChecksInput,boxEllipticityCode,boxErrorCode,encodeRealPointCheckInput,
      encodeAffineRectangleAux,affineUniformErrorCode_encode] using hEll
  · simpa only [p,typedRectangleChecksInput,realPointSchurCheckCode_encode] using hPoint
  · have h : exteriorComparisonCode
        ((encode b.floor,encode b.cap,encode b.chartFloor,encodePhase (fun i => QuadraticAlgebra.C (b.phase i))),
          (labelsFor S).map encodeMode,c.cubeRadius,encode c.phaseBound) = true := by
      rwa [exteriorComparisonCode_encode,labelsFor_toFinset]
    unfold boxChartComparisonCode
    rw [show realPointOrdersCode p.1 = _ from
      realPointOrdersCode_encode B b.floor b.cap b.referenceEnergy b.phase X c]
    simpa only [p,typedRectangleChecksInput,encodeRealPointCheckInput,encodeAffineRectangleAux,orderedPointStencilPayload,
      realPhaseAsGaussianCode_encode,labelsFor_map] using h
  · exact (chartNormGuardCode_encode _ _).mpr hChart
  · let es := (fintypeEquivFin (α := S)).symm
    let ef := (fintypeEquivFin (α := F)).symm
    have hOrd : boxTrialOrdersCode p = (encodeModes (fun i => (es i).val),encodeModes (fun i => (ef i).val)) := by
      unfold boxTrialOrdersCode
      rw [show realPointOrdersCode p.1 = _ from realPointOrdersCode_encode B b.floor b.cap b.referenceEnergy b.phase X c]
    unfold boxTrialNormCode
    rw [hOrd]
    change (rawTrialNormGuardCode (((encodeModes (fun i => (es i).val),encodeModes (fun i => (ef i).val)),
      encodeGaussianMatrix (X.right.submatrix ef es)),encode b.rightNorm) &&
      rawLeftTrialNormGuardCode (((encodeModes (fun i => (es i).val),encodeModes (fun i => (ef i).val)),
        encodeGaussianMatrix (X.left.submatrix es ef)),encode b.leftNorm)) = true
    simp only [rawTrialNormGuardCode_encode,rawLeftTrialNormGuardCode_encode,Bool.and_eq_true,decide_eq_true_eq]
    exact ⟨hR,hL⟩
  · obtain ⟨hR',hL',hG'⟩ := boxGramBoundCode_encode B b δA δC Mdir X c
    unfold boxMarginCode
    rw [hR',hL',hG',show boxPencilErrorCode p = _ from boxPencilErrorCode_encode B b δA δC Mdir X c]
    simp only [p,typedRectangleChecksInput,encodeAffineRectangleAux,Bool.and_eq_true,ratLeCode_encode,
      decide_eq_true_eq,and_assoc,normalizedSchurMarginCode_encode]
    exact hMargin


end PeriodicAcoustic.UniformAffineChecker
