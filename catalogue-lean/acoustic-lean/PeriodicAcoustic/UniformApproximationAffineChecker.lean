import PeriodicAcoustic.UniformApproximationInterval
import PeriodicAcoustic.EtaGramWitnessPayloadCode
import PeriodicAcoustic.EtaTrialBlockCode
import PeriodicAcoustic.EtaOrderedGramCheck
import PeriodicAcoustic.EtaExteriorFloorCode
import PeriodicAcoustic.CanonicalFourierSupport
import Mathlib.Computability.Partrec

/-! Finite stencil decoding and rational error arithmetic for Schur
certificates of an arbitrary uniformly approximable affine path. -/

open Encodable
open MeasureTheory UnitAddTorus
open scoped Matrix

namespace PeriodicAcoustic.UniformAffineChecker

open Inertia.R159 GaussianRat RationalTrigTensor

attribute [local instance] circleHaarMeasureSpace

/-- The retained set, exterior trial set and trial code are followed by
the exterior guard and the three exact Gram witnesses. -/
abbrev PointStencilInput := (ℕ × ℕ × ℕ) × (ℕ × ℕ) × ℕ

abbrev PointStencilPayload := OrderedRawSchurTrial × (ℕ × ℕ) × List GaussianGramPayloadCode

def decodePointStencil (x : PointStencilInput) : Option PointStencilPayload :=
  bif (decode (α := ℚ) x.2.1.2).isSome then
    (decodeSchurTrialWithSets x.1.1 x.1.2.1 x.1.2.2).bind fun t =>
      (decodeGaussianGramArrayPayload (t.1.1.length+t.1.1.length) 3 x.2.2).map
        fun grams => (t,x.2.1,grams)
  else none

theorem primrec_decodePointStencil : Primrec decodePointStencil := by
  let X := PointStencilInput
  let Y := X × OrderedRawSchurTrial
  have hg : Primrec (fun x : X => x.2.1) := Primrec.fst.comp Primrec.snd
  have ht : Primrec (fun x : X => decodeSchurTrialWithSets x.1.1 x.1.2.1 x.1.2.2) :=
    primrec_decodeSchurTrialWithSets.comp Primrec.fst
  have hs : Primrec (fun y : Y => y.2.1.1.length) :=
    Primrec.list_length.comp (Primrec.fst.comp (Primrec.fst.comp Primrec.snd))
  have hw : Primrec (fun y : Y => y.1.2.2) := Primrec.snd.comp (Primrec.snd.comp Primrec.fst)
  have ha := primrec_decodeGaussianGramArrayPayload.comp
    ((Primrec.nat_add.comp hs hs).pair ((Primrec.const 3).pair hw))
  have hOut : Primrec₂ (fun (y : Y) (l : List GaussianGramPayloadCode) => (y.2,y.1.2.1,l)) :=
    Primrec₂.pair.comp₂ (Primrec.snd.comp₂ Primrec₂.left)
      (Primrec₂.pair.comp₂ (hg.comp₂ (Primrec.fst.comp₂ Primrec₂.left)) Primrec₂.right)
  exact Primrec.cond (primrec_rationalDecode_isSome.comp (Primrec.snd.comp hg))
    (Primrec.option_bind ht (Primrec.option_map ha hOut).to₂) (Primrec.const none)

private def pointGrams {S : Finset Index} (c : SchurPointWitness S) : Fin 3 → GaussianGramWitness S :=
  ![c.right,c.left,c.effective]

/-- Canonical coding uses the actual dependent `SchurTrial` encoder and
the existing tagged witness-array encoder. -/
def encodePointStencil {S F : Finset Index} (X : SchurTrial S F) (c : SchurPointWitness S) : PointStencilInput :=
  ((encode S,encode F,@encode _ (schurTrialEncodable S F) X),
    (c.cubeRadius,encode c.phaseBound),
    @encode _ (@Encodable.finPi 3 (fun _ => GaussianGramWitness S) (fun _ => gaussianGramWitnessEncodable))
      (pointGrams c))

theorem decodePointStencil_encode {S F : Finset Index} (X : SchurTrial S F) (c : SchurPointWitness S) :
    decodePointStencil (encodePointStencil X c) =
      some (((orderedTrialLabels S,orderedTrialLabels F),encodedOrderedTrial X),
        (c.cubeRadius,encode c.phaseBound),List.ofFn (fun i => encodedOrderedGram (pointGrams c i))) := by
  simp only [decodePointStencil,encodePointStencil,encodek,Option.isSome_some,Bool.cond_true,
    decodeSchurTrialWithSets_eq_decode,Option.map_some,Option.bind_some]
  have hs : (orderedTrialLabels S).length+(orderedTrialLabels S).length = Fintype.card (S ⊕ S) :=
    by simp [orderedTrialLabels]
  rw [hs,decodeGaussianGramArrayPayload_encode]
  rfl

def ratAbsCode (a : ℕ) : ℕ := bif ratLeCode (encode (0 : ℚ)) a then a else ratNegCode a

theorem primrec_ratAbsCode : Primrec ratAbsCode :=
  Primrec.cond (primrec_ratLeCode.comp (Primrec.const _) Primrec.id) Primrec.id primrec_ratNegCode

theorem ratAbsCode_encode (a : ℚ) : ratAbsCode (encode a) = encode |a| := by
  unfold ratAbsCode
  rw [ratLeCode_encode]
  by_cases ha : 0 ≤ a
  · simp [ha,abs_of_nonneg ha]
  · simp [ha,ratNegCode_encode,abs_of_neg (lt_of_not_ge ha)]

def ratMaxCode (a b : ℕ) : ℕ := bif ratLeCode a b then b else a

theorem primrec_ratMaxCode : Primrec₂ ratMaxCode :=
  (Primrec.cond (primrec_ratLeCode.comp Primrec.fst Primrec.snd) Primrec.snd Primrec.fst).to₂

theorem ratMaxCode_encode (a b : ℚ) : ratMaxCode (encode a) (encode b) = encode (max a b) := by
  unfold ratMaxCode
  rw [ratLeCode_encode]
  by_cases h : a ≤ b
  · simp [h]
  · simp [h,max_eq_left (le_of_not_ge h)]

/-- Coefficient error on an amplitude interval, using the two uniform
approximation errors and a bound on the approximating direction. -/
def affineUniformError (a b t δA δC M : ℚ) : ℚ :=
  δA+max |a| |b| * δC+max |a-t| |b-t| * M

abbrev AffineErrorInput := (ℕ × ℕ × ℕ) × (ℕ × ℕ × ℕ)

def affineUniformErrorCode (x : AffineErrorInput) : ℕ :=
  let ((a,b,t),δA,δC,M) := x
  ratAddCode (ratAddCode δA (ratMulCode (ratMaxCode (ratAbsCode a) (ratAbsCode b)) δC))
    (ratMulCode (ratMaxCode (ratAbsCode (ratSubCode a t)) (ratAbsCode (ratSubCode b t))) M)

theorem primrec_affineUniformErrorCode : Primrec affineUniformErrorCode := by
  let X := AffineErrorInput
  have ha : Primrec (fun x : X => x.1.1) := Primrec.fst.comp Primrec.fst
  have hb : Primrec (fun x : X => x.1.2.1) := Primrec.fst.comp (Primrec.snd.comp Primrec.fst)
  have ht : Primrec (fun x : X => x.1.2.2) := Primrec.snd.comp (Primrec.snd.comp Primrec.fst)
  have hA : Primrec (fun x : X => x.2.1) := Primrec.fst.comp Primrec.snd
  have hC : Primrec (fun x : X => x.2.2.1) := Primrec.fst.comp (Primrec.snd.comp Primrec.snd)
  have hM : Primrec (fun x : X => x.2.2.2) := Primrec.snd.comp (Primrec.snd.comp Primrec.snd)
  have hs := primrec_ratMaxCode.comp (primrec_ratAbsCode.comp ha) (primrec_ratAbsCode.comp hb)
  have hst := primrec_ratMaxCode.comp (primrec_ratAbsCode.comp (primrec_ratSubCode.comp ha ht))
    (primrec_ratAbsCode.comp (primrec_ratSubCode.comp hb ht))
  exact primrec_ratAddCode.comp (primrec_ratAddCode.comp hA (primrec_ratMulCode.comp hs hC))
    (primrec_ratMulCode.comp hst hM)

theorem affineUniformErrorCode_encode (a b t δA δC M : ℚ) :
    affineUniformErrorCode ((encode a,encode b,encode t),encode δA,encode δC,encode M) =
      encode (affineUniformError a b t δA δC M) := by
  simp only [affineUniformErrorCode,affineUniformError,ratSubCode_encode,ratAbsCode_encode,
    ratMaxCode_encode,ratMulCode_encode,ratAddCode_encode]

private theorem abs_le_max_abs_of_mem {a b s : ℝ} (hs : s ∈ Set.Icc a b) : |s| ≤ max |a| |b| :=
  abs_le.mpr ⟨(neg_le_neg (le_max_left |a| |b|)).trans ((neg_abs_le a).trans hs.1),
    hs.2.trans ((le_abs_self b).trans (le_max_right |a| |b|))⟩

/-- The rational endpoint arithmetic bounds the true coefficient error
uniformly on the entire closed amplitude interval. -/
theorem affineUniformError_sound (A C B D : Field) (a b t δA δC M : ℚ)
    (hA : EntrywiseUniformError A B (δA : ℝ)) (hC : EntrywiseUniformError C D (δC : ℝ))
    (hD : ∀ i j, ∀ᵐ x : Cell ∂volume, |D x i j| ≤ (M : ℝ))
    (hδC : 0 ≤ δC) (hM : 0 ≤ M) {s : ℝ} (hs : s ∈ Set.Icc (a : ℝ) (b : ℝ)) :
    EntrywiseUniformError (affineField A C s) (affineField B D (t : ℝ)) (affineUniformError a b t δA δC M : ℚ) := by
  have h := entrywiseUniformError_affine_at_different_parameters A C B D hA hC hD s (t : ℝ)
  have hst : s-(t : ℝ) ∈ Set.Icc ((a : ℝ)-(t : ℝ)) ((b : ℝ)-(t : ℝ)) :=
    ⟨sub_le_sub_right hs.1 _,sub_le_sub_right hs.2 _⟩
  have hUp₁ := mul_le_mul_of_nonneg_right (abs_le_max_abs_of_mem hs) (show (0 : ℝ) ≤ δC by exact_mod_cast hδC)
  have hUp₂ := mul_le_mul_of_nonneg_right (abs_le_max_abs_of_mem hst) (show (0 : ℝ) ≤ M by exact_mod_cast hM)
  have hBudget : (δA : ℝ)+|s| * (δC : ℝ)+|s-(t : ℝ)| * (M : ℝ) ≤ (affineUniformError a b t δA δC M : ℚ) := by
    unfold affineUniformError
    push_cast
    exact add_le_add (add_le_add le_rfl hUp₁) hUp₂
  intro i j
  exact (h i j).mono (fun _ hx => hx.trans hBudget)

/-- Bundle two independently computable error names and a bound name into
the uniform coefficient-error name on the chosen rational box. -/
theorem computable_affineUniformError_from_names {δA δC M : ℕ → ℕ}
    (hA : Computable δA) (hC : Computable δC) (hM : Computable M) (a b t : ℚ) :
    Computable (fun n => affineUniformErrorCode ((encode a,encode b,encode t),δA n,δC n,M n)) :=
  primrec_affineUniformErrorCode.to_comp.comp ((Computable.const _).pair (hA.pair (hC.pair hM)))

/-- The coefficient error and physical energy radius in the graph pencil. -/
def pencilErrorBudget (δ M σ : ℚ) : ℚ := 9*(1+M)^2*δ+σ

def pencilErrorBudgetCode (x : ℕ × ℕ × ℕ) : ℕ :=
  let (δ,M,σ) := x
  let u := ratAddCode (encode (1 : ℚ)) M
  ratAddCode (ratMulCode (ratMulCode (encode (9 : ℚ)) (ratMulCode u u)) δ) σ

theorem primrec_pencilErrorBudgetCode : Primrec pencilErrorBudgetCode := by
  let X := ℕ × ℕ × ℕ
  have hu : Primrec (fun x : X => ratAddCode (encode (1 : ℚ)) x.2.1) :=
    primrec_ratAddCode.comp (Primrec.const _) (Primrec.fst.comp Primrec.snd)
  have hs := primrec_ratMulCode.comp (Primrec.const (encode (9 : ℚ))) (primrec_ratMulCode.comp hu hu)
  exact primrec_ratAddCode.comp (primrec_ratMulCode.comp hs Primrec.fst) (Primrec.snd.comp Primrec.snd)

theorem pencilErrorBudgetCode_encode (δ M σ : ℚ) :
    pencilErrorBudgetCode (encode δ,encode M,encode σ) = encode (pencilErrorBudget δ M σ) := by
  simp only [pencilErrorBudgetCode,pencilErrorBudget,ratAddCode_encode,ratMulCode_encode,pow_two]

/-- A sufficient strict rational margin for the physical error allowance.
The two residual allowances divide by 6, and the effective error by 36. -/
def normalizedSchurMargin (L R G d l r ρ : ℚ) : Prop :=
  (L+d*l*ρ/6)*(R+d*r*ρ/6) < G-l*r*ρ/36

abbrev MarginInput := (ℕ × ℕ × ℕ) × (ℕ × ℕ × ℕ) × ℕ

def normalizedSchurMarginCode (x : MarginInput) : Bool :=
  let ((L,R,G),(d,l,r),ρ) := x
  let err₆ := fun t => ratDivCode (ratMulCode (ratMulCode d t) ρ) (encode (6 : ℚ))
  let err₃₆ := ratDivCode (ratMulCode (ratMulCode l r) ρ) (encode (36 : ℚ))
  ratLtCode (ratMulCode (ratAddCode L (err₆ l)) (ratAddCode R (err₆ r))) (ratSubCode G err₃₆)

theorem primrec_normalizedSchurMarginCode : Primrec normalizedSchurMarginCode := by
  let X := MarginInput
  have h₀ : Primrec (fun x : X => x.1) := Primrec.fst
  have hL : Primrec (fun x : X => x.1.1) := Primrec.fst.comp h₀
  have hR : Primrec (fun x : X => x.1.2.1) := Primrec.fst.comp (Primrec.snd.comp h₀)
  have hG : Primrec (fun x : X => x.1.2.2) := Primrec.snd.comp (Primrec.snd.comp h₀)
  have h₁ : Primrec (fun x : X => x.2.1) := Primrec.fst.comp Primrec.snd
  have hd : Primrec (fun x : X => x.2.1.1) := Primrec.fst.comp h₁
  have hl : Primrec (fun x : X => x.2.1.2.1) := Primrec.fst.comp (Primrec.snd.comp h₁)
  have hr : Primrec (fun x : X => x.2.1.2.2) := Primrec.snd.comp (Primrec.snd.comp h₁)
  have hρ : Primrec (fun x : X => x.2.2) := Primrec.snd.comp Primrec.snd
  have hErr₆ {f : X → ℕ} (hf : Primrec f) : Primrec (fun x =>
      ratDivCode (ratMulCode (ratMulCode x.2.1.1 (f x)) x.2.2) (encode (6 : ℚ))) :=
    primrec_ratDivCode.comp (primrec_ratMulCode.comp (primrec_ratMulCode.comp hd hf) hρ) (Primrec.const _)
  have hErr₃₆ := primrec_ratDivCode.comp (primrec_ratMulCode.comp (primrec_ratMulCode.comp hl hr) hρ)
    (Primrec.const (encode (36 : ℚ)))
  exact primrec_ratLtCode.comp (primrec_ratMulCode.comp (primrec_ratAddCode.comp hL (hErr₆ hl))
    (primrec_ratAddCode.comp hR (hErr₆ hr))) (primrec_ratSubCode.comp hG hErr₃₆)

theorem normalizedSchurMarginCode_encode (L R G d l r ρ : ℚ) :
    normalizedSchurMarginCode ((encode L,encode R,encode G),(encode d,encode l,encode r),encode ρ) = true ↔
      normalizedSchurMargin L R G d l r ρ := by
  simp only [normalizedSchurMarginCode,normalizedSchurMargin,ratMulCode_encode,
    ratDivCode_encode,ratAddCode_encode,ratSubCode_encode,ratLtCode_encode,decide_eq_true_eq]

theorem physical_margin_of_marginCode (L R G d l r ρ : ℚ)
    (hL : 0 ≤ L) (hR : 0 ≤ R) (hd : 0 ≤ d) (hl : 0 ≤ l) (hr : 0 ≤ r) (hρ : 0 ≤ ρ)
    (h : normalizedSchurMarginCode ((encode L,encode R,encode G),(encode d,encode l,encode r),encode ρ) = true) :
    (Real.sqrt fourierEnergyUnit*(L : ℝ)+(d : ℝ)*l*ρ)*
      (Real.sqrt fourierEnergyUnit*(R : ℝ)+(d : ℝ)*r*ρ) < fourierEnergyUnit*(G : ℝ)-(l : ℝ)*r*ρ := by
  have hm := (normalizedSchurMarginCode_encode L R G d l r ρ).mp h
  have hd' : (0 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  have hl' : (0 : ℝ) ≤ (l : ℝ) := by exact_mod_cast hl
  have hr' : (0 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
  have hρ' : (0 : ℝ) ≤ (ρ : ℝ) := by exact_mod_cast hρ
  apply physical_margin_of_normalized_rational_margin (by exact_mod_cast hL) (by exact_mod_cast hR)
    (mul_nonneg (mul_nonneg hd' hl') hρ') (mul_nonneg (mul_nonneg hd' hr') hρ')
    (mul_nonneg (mul_nonneg hl' hr') hρ')
  exact_mod_cast hm

/-- Evaluate an error-dependent rational margin from a chosen name index. -/
def affineCertifiedMarginCode (δA δC M : ℕ → ℕ) (a b t Mphase σ L R G d l r : ℚ) (n : ℕ) : Bool :=
  let δ := affineUniformErrorCode ((encode a,encode b,encode t),δA n,δC n,M n)
  let ρ := pencilErrorBudgetCode (δ,encode Mphase,encode σ)
  normalizedSchurMarginCode ((encode L,encode R,encode G),(encode d,encode l,encode r),ρ)

set_option maxHeartbeats 2000000 in
theorem computable_affineCertifiedMarginCode {δA δC M : ℕ → ℕ} (hA : Computable δA)
    (hC : Computable δC) (hM : Computable M) (a b t Mphase σ L R G d l r : ℚ) :
    Computable (affineCertifiedMarginCode δA δC M a b t Mphase σ L R G d l r) := by
  let δ (n : ℕ) : ℕ := affineUniformErrorCode ((encode a,encode b,encode t),δA n,δC n,M n)
  let ρ (n : ℕ) : ℕ := pencilErrorBudgetCode (δ n,encode Mphase,encode σ)
  let input (n : ℕ) : MarginInput := ((encode L,encode R,encode G),(encode d,encode l,encode r),ρ n)
  have hδ : Computable δ := computable_affineUniformError_from_names hA hC hM a b t
  have h1 : Computable (fun n : ℕ => (δ n,encode Mphase,encode σ)) := hδ.pair (Computable.const _)
  have hρ : Computable ρ := primrec_pencilErrorBudgetCode.to_comp.comp h1
  have hinput : Computable input := (Computable.const _).pair ((Computable.const _).pair hρ)
  exact (primrec_normalizedSchurMarginCode.to_comp.comp hinput).of_eq fun _ => rfl

private def modeEntryCode (i : Fin 3) (n : ModeCode) : ℕ :=
  if i = 0 then n.1 else if i = 1 then n.2.1 else n.2.2

private def phaseEntryCode (i : Fin 3) (q : PhaseCode) : Code :=
  if i = 0 then q.1 else if i = 1 then q.2.1 else q.2.2

private theorem primrec_modeEntryCode (i : Fin 3) : Primrec (modeEntryCode i) := by
  fin_cases i
  · exact Primrec.fst
  · exact Primrec.fst.comp Primrec.snd
  · exact Primrec.snd.comp Primrec.snd

private theorem primrec_phaseEntryCode (i : Fin 3) : Primrec (phaseEntryCode i) := by
  fin_cases i
  · exact Primrec.fst
  · exact Primrec.fst.comp Primrec.snd
  · exact Primrec.snd.comp Primrec.snd

private theorem modeEntryCode_encode (i : Fin 3) (n : Index) :
    modeEntryCode i (encodeMode n) = encode (n i) := by fin_cases i <;> rfl

private theorem phaseEntryCode_encode (i : Fin 3) (q : Fin 3 → GaussianRat) :
    phaseEntryCode i (encodePhase q) = encodeCode (q i) := by fin_cases i <;> rfl

private def scalarCode (a : ℕ) : Code := (a,encode (0 : ℚ))

private theorem primrec_scalarCode : Primrec scalarCode := Primrec.id.pair (Primrec.const _)

private theorem scalarCode_encode (a : ℚ) : scalarCode (encode a) = encodeCode (QuadraticAlgebra.C a) := rfl

private def momentumCode (i : Fin 3) (q : PhaseCode) (n : ModeCode) : Code :=
  addCode (scalarCode (Nat.pair (modeEntryCode i n) 1)) (phaseEntryCode i q)

private theorem primrec_momentumCode (i : Fin 3) : Primrec₂ (momentumCode i) := by
  have hc : Primrec (fun x : PhaseCode × ModeCode => Nat.pair (modeEntryCode i x.2) 1) :=
    Primrec₂.natPair.comp ((primrec_modeEntryCode i).comp Primrec.snd) (Primrec.const 1)
  exact (primrec_addCode.comp (primrec_scalarCode.comp hc) ((primrec_phaseEntryCode i).comp Primrec.fst)).to₂

private theorem momentumCode_encode (i : Fin 3) (q : Fin 3 → GaussianRat) (n : Index) :
    momentumCode i (encodePhase q) (encodeMode n) = encodeCode (QuadraticAlgebra.C (n i : ℚ) + q i) := by
  rw [momentumCode,modeEntryCode_encode,phaseEntryCode_encode,
    show Nat.pair (encode (n i)) 1 = encode ((n i : ℤ) : ℚ) by
      change _ = Nat.pair (encode ((n i : ℚ).num)) (n i : ℚ).den
      simp,
    scalarCode_encode,addCode_encode]

private def subtractCode (z w : Code) : Code := (ratSubCode z.1 w.1,ratSubCode z.2 w.2)

private theorem primrec_subtractCode : Primrec₂ subtractCode :=
  ((primrec_ratSubCode.comp (Primrec.fst.comp Primrec.fst) (Primrec.fst.comp Primrec.snd)).pair
    (primrec_ratSubCode.comp (Primrec.snd.comp Primrec.fst) (Primrec.snd.comp Primrec.snd))).to₂

private theorem subtractCode_encode (z w : GaussianRat) :
    subtractCode (encodeCode z) (encodeCode w) = encodeCode (z-w) := by
  simp [subtractCode,encodeCode,ratSubCode_encode]

private def sumThreeCode (a b c : Code) : Code := addCode (addCode a b) c

private theorem primrec_sumThreeCode_comp {X : Type*} [Primcodable X] {a b c : X → Code}
    (ha : Primrec a) (hb : Primrec b) (hc : Primrec c) : Primrec (fun x => sumThreeCode (a x) (b x) (c x)) :=
  primrec_addCode.comp (primrec_addCode.comp ha hb) hc

private theorem sumThreeCode_encode (a b c : GaussianRat) :
    sumThreeCode (encodeCode a) (encodeCode b) (encodeCode c) = encodeCode (a+b+c) := by
  simp only [sumThreeCode,addCode_encode]

/-- A coefficient provider reads one total Fourier coefficient from the
coded approximant tag and mode. Both tensor indices remain explicit. -/
abbrev CoefficientProvider (Tag : Type*) := Fin 3 → Fin 3 → Tag → ModeCode → Code

abbrev PencilInput (Tag : Type*) := Tag × PhaseCode × ℕ × ModeCode × ModeCode

private def pencilTermCode {Tag : Type*} (coef : CoefficientProvider Tag) (i j : Fin 3)
    (x : PencilInput Tag) : Code :=
  let (a,q,_,n,m) := x
  mulCode (mulCode (momentumCode i q n) (coef i j a (subModeCode n m))) (momentumCode j q m)

private theorem primrec_pencilTermCode {Tag : Type*} [Primcodable Tag] {coef : CoefficientProvider Tag}
    (hc : ∀ i j, Primrec₂ (coef i j)) (i j : Fin 3) : Primrec (pencilTermCode coef i j) := by
  let X := PencilInput Tag
  have ha : Primrec (fun x : X => x.1) := Primrec.fst
  have hq : Primrec (fun x : X => x.2.1) := Primrec.fst.comp Primrec.snd
  have hp : Primrec (fun x : X => x.2.2.2) := Primrec.snd.comp (Primrec.snd.comp Primrec.snd)
  have hn := Primrec.fst.comp hp
  have hm := Primrec.snd.comp hp
  exact primrec_mulCode.comp
    (primrec_mulCode.comp ((primrec_momentumCode i).comp hq hn) ((hc i j).comp ha (primrec_subModeCode.comp hn hm)))
    ((primrec_momentumCode j).comp hq hm)

private def pencilRowSumCode {Tag : Type*} (coef : CoefficientProvider Tag) (i : Fin 3)
    (x : PencilInput Tag) : Code :=
  sumThreeCode (pencilTermCode coef i 0 x) (pencilTermCode coef i 1 x) (pencilTermCode coef i 2 x)

/-- Compute the full complex Fourier entry, including all mixed tensor
coefficients, from any coded coefficient provider. -/
def pencilEntryCode {Tag : Type*} (coef : CoefficientProvider Tag) (x : PencilInput Tag) : Code :=
  subtractCode (sumThreeCode (pencilRowSumCode coef 0 x) (pencilRowSumCode coef 1 x) (pencilRowSumCode coef 2 x))
    (if x.2.2.2.1 = x.2.2.2.2 then scalarCode x.2.2.1 else encodeCode 0)

theorem primrec_pencilEntryCode {Tag : Type*} [Primcodable Tag] {coef : CoefficientProvider Tag}
    (hc : ∀ i j, Primrec₂ (coef i j)) : Primrec (pencilEntryCode coef) := by
  let X := PencilInput Tag
  have he : Primrec (fun x : X => x.2.2.1) := Primrec.fst.comp (Primrec.snd.comp Primrec.snd)
  have hp : Primrec (fun x : X => x.2.2.2) := Primrec.snd.comp (Primrec.snd.comp Primrec.snd)
  have hr (i : Fin 3) : Primrec (pencilRowSumCode coef i) :=
    primrec_sumThreeCode_comp (primrec_pencilTermCode hc i 0) (primrec_pencilTermCode hc i 1)
      (primrec_pencilTermCode hc i 2)
  exact primrec_subtractCode.comp (primrec_sumThreeCode_comp (hr 0) (hr 1) (hr 2))
    (Primrec.ite (Primrec.eq.comp (Primrec.fst.comp hp) (Primrec.snd.comp hp))
      (primrec_scalarCode.comp he) (Primrec.const _))

theorem pencilEntryCode_encode {Tag : Type*} (coef : CoefficientProvider Tag)
    (A : RationalTrigTensor) (a : Tag) (h : ∀ i j g, coef i j a (encodeMode g) = encodeCode (A.coefficient g i j))
    (q : Fin 3 → GaussianRat) (e : ℚ) (n m : Index) :
    pencilEntryCode coef (a,encodePhase q,encode e,encodeMode n,encodeMode m) =
      encodeCode (A.pencilEntry q e n m) := by
  simp only [pencilEntryCode,pencilRowSumCode,pencilTermCode,momentumCode_encode,subModeCode_encode,h,
    mulCode_encode,sumThreeCode_encode,RationalTrigTensor.pencilEntry,Fin.sum_univ_three,
    encodeMode_injective.eq_iff,scalarCode_encode]
  split <;> rw [subtractCode_encode]

/-- One tensor entry's real constant coefficient and finite list of
complex Fourier amplitudes before adjoining the conjugate terms. -/
abbrev CoefficientTable := Code × List (ModeCode × Code)

private def coefficientContributionCode (h : ModeCode) (p : ModeCode × Code) : Code :=
  addCode (if p.1 = h then p.2 else encodeCode 0)
    (if subModeCode (encodeMode 0) p.1 = h then starCode p.2 else encodeCode 0)

private theorem primrec_coefficientContributionCode : Primrec₂ coefficientContributionCode := by
  let X := ModeCode × (ModeCode × Code)
  have h : Primrec (fun x : X => x.1) := Primrec.fst
  have hg : Primrec (fun x : X => x.2.1) := Primrec.fst.comp Primrec.snd
  have hc : Primrec (fun x : X => x.2.2) := Primrec.snd.comp Primrec.snd
  have hn := primrec_subModeCode.comp (Primrec.const (encodeMode 0)) hg
  exact (primrec_addCode.comp (Primrec.ite (Primrec.eq.comp hg h) hc (Primrec.const _))
    (Primrec.ite (Primrec.eq.comp hn h) (primrec_starCode.comp hc) (Primrec.const _))).to₂

private theorem coefficientContributionCode_encode (h g : Index) (c : GaussianRat) :
    coefficientContributionCode (encodeMode h) (encodeMode g,encodeCode c) =
      encodeCode ((if g = h then c else 0)+(if -g = h then star c else 0)) := by
  simp only [coefficientContributionCode,subModeCode_encode,zero_sub,encodeMode_injective.eq_iff,starCode_encode]
  split <;> split <;> rw [addCode_encode]

/-- Evaluate one total Fourier coefficient. The other sign is always read
with complex conjugation, including a mode appearing with both signs. -/
def coefficientEntryCode (T : CoefficientTable) (h : ModeCode) : Code :=
  T.2.foldl (fun acc g => addCode acc (coefficientContributionCode h g))
    (if h = encodeMode 0 then T.1 else encodeCode 0)

theorem primrec_coefficientEntryCode : Primrec₂ coefficientEntryCode := by
  let X := CoefficientTable × ModeCode
  let Y := Code × (ModeCode × Code)
  have hh : Primrec (fun x : X => x.2) := Primrec.snd
  have hb : Primrec (fun x : X => x.1.1) := Primrec.fst.comp Primrec.fst
  have hx : Primrec (fun x : X => x.1.2) := Primrec.snd.comp Primrec.fst
  have hinit := Primrec.ite (Primrec.eq.comp hh (Primrec.const (encodeMode 0))) hb (Primrec.const (encodeCode 0))
  have hstep : Primrec₂ (fun (x : X) (y : Y) => addCode y.1 (coefficientContributionCode x.2 y.2)) :=
    primrec_addCode.comp₂ (Primrec.fst.comp₂ Primrec₂.right)
      (primrec_coefficientContributionCode.comp₂ (hh.comp₂ Primrec₂.left) (Primrec.snd.comp₂ Primrec₂.right))
  exact (Primrec.list_foldl hx hinit hstep).to₂

/- The proof representation needs only the amplitudes on their finite
support. The machine reads the resulting list data directly. -/
noncomputable def encodeCoefficientTable (A : RationalTrigTensor) (i j : Fin 3) : CoefficientTable :=
  (encodeCode (QuadraticAlgebra.C (A.background i j)),
    (canonicalFourierSupport A.frequencies).map (fun g => (encodeMode g,encodeCode (A.amplitude g i j))))

private theorem coefficientFold_encode (f : Index → GaussianRat) (h : Index) (l : List Index)
    (z : GaussianRat) :
    (l.map (fun g => (encodeMode g,encodeCode (f g)))).foldl
      (fun acc g => addCode acc (coefficientContributionCode (encodeMode h) g)) (encodeCode z) =
      encodeCode (z + (l.map (fun g => (if g = h then f g else 0)+(if -g = h then star (f g) else 0))).sum) := by
  induction l generalizing z with
  | nil => simp
  | cons a l ih =>
    simp only [List.map_cons,List.foldl_cons,coefficientContributionCode_encode,addCode_encode,ih,List.sum_cons,add_assoc]

theorem coefficientEntryCode_encode (A : RationalTrigTensor) (i j : Fin 3) (h : Index) :
    coefficientEntryCode (encodeCoefficientTable A i j) (encodeMode h) = encodeCode (A.coefficient h i j) := by
  simp only [coefficientEntryCode,encodeCoefficientTable,encodeMode_injective.eq_iff,RationalTrigTensor.coefficient]
  split <;> rw [coefficientFold_encode,sum_map_canonicalFourierSupport]

abbrev TensorCoefficientPayload := List CoefficientTable

private def tensorTableAt (i j : Fin 3) (coeffs : TensorCoefficientPayload) : CoefficientTable :=
  coeffs.getD (3*i.val+j.val) (encodeCode 0,[])

def tensorCoefficientCode : CoefficientProvider TensorCoefficientPayload :=
  fun i j coeffs h => coefficientEntryCode (tensorTableAt i j coeffs) h

theorem primrec_tensorCoefficientCode (i j : Fin 3) : Primrec₂ (tensorCoefficientCode i j) := by
  let X := TensorCoefficientPayload × ModeCode
  have ht : Primrec (fun x : X => tensorTableAt i j x.1) :=
    (Primrec.list_getD (encodeCode 0,[])).comp Primrec.fst (Primrec.const (3*i.val+j.val))
  exact (primrec_coefficientEntryCode.comp ht Primrec.snd).to₂

private def tableRow (k : Fin 9) : Fin 3 := ⟨k.val/3,by omega⟩

private def tableColumn (k : Fin 9) : Fin 3 := ⟨k.val%3,by omega⟩

/-- The nine entries are listed in row-major order. -/
noncomputable def encodeTensorCoefficients (A : RationalTrigTensor) : TensorCoefficientPayload :=
  List.ofFn fun k : Fin 9 => encodeCoefficientTable A (tableRow k) (tableColumn k)

theorem tensorCoefficientCode_encode (A : RationalTrigTensor) (i j : Fin 3) (h : Index) :
    tensorCoefficientCode i j (encodeTensorCoefficients A) (encodeMode h) = encodeCode (A.coefficient h i j) := by
  let k : Fin 9 := ⟨3*i.val+j.val,by omega⟩
  have hi : tableRow k = i := Fin.ext (by change (3*i.val+j.val)/3 = i.val; omega)
  have hj : tableColumn k = j := Fin.ext (by change (3*i.val+j.val)%3 = j.val; omega)
  have hk : (encodeTensorCoefficients A).getD k.val (encodeCode 0,[]) =
      encodeCoefficientTable A (tableRow k) (tableColumn k) := by
    simp only [encodeTensorCoefficients,List.getD_eq_getElem?_getD,List.getElem?_ofFn,k.isLt,dite_eq_left,
      Option.getD_some,Fin.eta]
  change coefficientEntryCode ((encodeTensorCoefficients A).getD k.val (encodeCode 0,[])) (encodeMode h) = _
  rw [hk,hi,hj,coefficientEntryCode_encode]

/-- Full Fourier pencil evaluation on the finite coefficient representation. -/
theorem tensorPencilEntryCode_encode (A : RationalTrigTensor) (q : Fin 3 → GaussianRat) (e : ℚ) (n m : Index) :
    pencilEntryCode tensorCoefficientCode (encodeTensorCoefficients A,encodePhase q,encode e,encodeMode n,encodeMode m) =
      encodeCode (A.pencilEntry q e n m) :=
  pencilEntryCode_encode tensorCoefficientCode A _ (tensorCoefficientCode_encode A) q e n m

/-- Use any computable finite coefficient name to evaluate the exact
Fourier pencil, at the chosen phases and mode pair. -/
theorem computable_tensorPencilEntry_from_names {f : ℕ → TensorCoefficientPayload}
    (hf : Computable f) (q : PhaseCode) (e : ℕ) (n m : ModeCode) :
    Computable (fun i => pencilEntryCode tensorCoefficientCode (f i,q,e,n,m)) :=
  (primrec_pencilEntryCode primrec_tensorCoefficientCode).to_comp.comp (hf.pair (Computable.const (q,e,n,m)))

abbrev SpectralStencil := TensorCoefficientPayload × PhaseCode × ℕ
abbrev GenericPencilMatrixInput := SpectralStencil × List ModeCode × List ModeCode

private def pencilMatrixEntryCode (x : GenericPencilMatrixInput) (i j : ℕ) : Code :=
  pencilEntryCode tensorCoefficientCode
    (x.1.1,x.1.2.1,x.1.2.2,x.2.1.getD i (encodeMode 0),x.2.2.getD j (encodeMode 0))

private theorem primrec_pencilMatrixEntryCode : Primrec₂ (fun (x : GenericPencilMatrixInput) (ij : ℕ × ℕ) =>
    pencilMatrixEntryCode x ij.1 ij.2) := by
  let X := GenericPencilMatrixInput × (ℕ × ℕ)
  have hs : Primrec (fun x : X => x.1.1) := Primrec.fst.comp Primrec.fst
  have hA := Primrec.fst.comp hs
  have hql := Primrec.snd.comp hs
  have hq := Primrec.fst.comp hql
  have he := Primrec.snd.comp hql
  have hls : Primrec (fun x : X => x.1.2) := Primrec.snd.comp Primrec.fst
  have hr := (Primrec.list_getD (encodeMode 0)).comp (Primrec.fst.comp hls) (Primrec.fst.comp Primrec.snd)
  have hc := (Primrec.list_getD (encodeMode 0)).comp (Primrec.snd.comp hls) (Primrec.snd.comp Primrec.snd)
  exact ((primrec_pencilEntryCode primrec_tensorCoefficientCode).comp (hA.pair (hq.pair (he.pair (hr.pair hc))))).to₂

/-- Build the rectangular matrix in any supplied row and column order. -/
def pencilMatrixCode (x : GenericPencilMatrixInput) : GaussianMatrixCode :=
  matrixCodeOfEntries x.2.1.length x.2.2.length (pencilMatrixEntryCode x)

theorem primrec_pencilMatrixCode : Primrec pencilMatrixCode := by
  have hr : Primrec (fun x : GenericPencilMatrixInput => x.2.1.length) :=
    Primrec.list_length.comp (Primrec.fst.comp Primrec.snd)
  have hc : Primrec (fun x : GenericPencilMatrixInput => x.2.2.length) :=
    Primrec.list_length.comp (Primrec.snd.comp Primrec.snd)
  exact (primrec_matrixCodeOfEntriesComp hr hc primrec_pencilMatrixEntryCode).of_eq fun _ => rfl

private theorem encodeModes_getD {n : ℕ} (row : Fin n → Index) (i : Fin n) :
    (encodeModes row).getD i (encodeMode 0) = encodeMode (row i) := by
  simp [encodeModes,List.getD_eq_getElem?_getD,i.isLt]

theorem pencilMatrixCode_encode (A : RationalTrigTensor) (q : Fin 3 → GaussianRat) (e : ℚ) {r c : ℕ}
    (rows : Fin r → Index) (cols : Fin c → Index) :
    pencilMatrixCode ((encodeTensorCoefficients A,encodePhase q,encode e),encodeModes rows,encodeModes cols) =
      encodeGaussianMatrix (fun i j => A.pencilEntry q e (rows i) (cols j)) := by
  have hlen {n : ℕ} (labels : Fin n → Index) : (encodeModes labels).length = n := by simp [encodeModes]
  simp only [pencilMatrixCode,hlen]
  apply matrixCodeOfEntries_encode
  intro i j
  simpa only [pencilMatrixEntryCode,encodeModes_getD] using tensorPencilEntryCode_encode A q e (rows i) (cols j)

abbrev GenericTrialInput := SpectralStencil ×
  (List ModeCode × List ModeCode × List ModeCode) × GaussianMatrixCode × GaussianMatrixCode

abbrev PointTrialBlocks := GaussianMatrixCode × GaussianMatrixCode × GaussianMatrixCode

/-- Right residual, left residual, and effective block for a general
rational trigonometric tensor, in the given finite mode orders. -/
def trialBlocksCode (x : GenericTrialInput) : PointTrialBlocks :=
  let (spec,(S,F,G),right,left) := x
  let p := fun rows cols => pencilMatrixCode (spec,rows,cols)
  (rightSchurResidualCode G.length F.length S.length (p G S) (p G F) right,
    leftSchurResidualCode S.length F.length G.length (p S G) left (p F G),
    trialSchurMatrixCode S.length F.length (p S S) (p S F) (p F S) (p F F) right left)

set_option maxHeartbeats 800000 in
theorem primrec_trialBlocksCode : Primrec trialBlocksCode := by
  let X := GenericTrialInput
  have hspec : Primrec (fun x : X => x.1) := Primrec.fst
  have ho : Primrec (fun x : X => x.2.1) := Primrec.fst.comp Primrec.snd
  have hS := Primrec.fst.comp ho
  have hF := Primrec.fst.comp (Primrec.snd.comp ho)
  have hG := Primrec.snd.comp (Primrec.snd.comp ho)
  have hs := Primrec.list_length.comp hS
  have hf := Primrec.list_length.comp hF
  have hg := Primrec.list_length.comp hG
  have hR : Primrec (fun x : X => x.2.2.1) := Primrec.fst.comp (Primrec.snd.comp Primrec.snd)
  have hL : Primrec (fun x : X => x.2.2.2) := Primrec.snd.comp (Primrec.snd.comp Primrec.snd)
  have p {rows cols : X → List ModeCode} (hr : Primrec rows) (hc : Primrec cols) :
      Primrec (fun x => pencilMatrixCode (x.1,rows x,cols x)) :=
    primrec_pencilMatrixCode.comp (hspec.pair (hr.pair hc))
  exact (primrec_rightSchurResidualCodeComp hg hf hs (p hG hS) (p hG hF) hR).pair
    ((primrec_leftSchurResidualCodeComp hs hf hg (p hS hG) hL (p hF hG)).pair
      (primrec_trialSchurMatrixCodeComp hs hf (p hS hS) (p hS hF) (p hF hS) (p hF hF) hR hL))

set_option maxHeartbeats 1000000 in
theorem trialBlocksCode_encode (A : RationalTrigTensor) (q : Fin 3 → GaussianRat) (e : ℚ)
    {S F G : Finset Index} (X : SchurTrial S F) {s f g : ℕ}
    (es : Fin s ≃ S) (ef : Fin f ≃ F) (eg : Fin g ≃ G) :
    trialBlocksCode ((encodeTensorCoefficients A,encodePhase q,encode e),
      (encodeModes (fun i => (es i).val),encodeModes (fun i => (ef i).val),encodeModes (fun i => (eg i).val)),
      encodeGaussianMatrix (X.right.submatrix ef es),encodeGaussianMatrix (X.left.submatrix es ef)) =
      (encodeGaussianMatrix ((A.rightSchurResidual q e X G).submatrix eg es),
        encodeGaussianMatrix ((A.leftSchurResidual q e X G).submatrix es eg),
        encodeGaussianMatrix ((A.trialSchurMatrix q e X).submatrix es es)) := by
  have hlen {n : ℕ} (labels : Fin n → Index) : (encodeModes labels).length = n := by simp [encodeModes]
  have hmatrix {n m : ℕ} {U V : Finset Index} (u : Fin n ≃ U) (v : Fin m ≃ V) :
      pencilMatrixCode ((encodeTensorCoefficients A,encodePhase q,encode e),
        encodeModes (fun i => (u i).val),encodeModes (fun j => (v j).val)) =
        encodeTrialPencilBlock A q e U V u v := pencilMatrixCode_encode A q e _ _
  simp only [trialBlocksCode,hlen,hmatrix,rightSchurResidualCode_pencil,leftSchurResidualCode_pencil,
    trialSchurMatrixCode_pencil]

private def oneWeightsCode (n : ℕ) : List ℕ := (List.range n).map (fun _ => encode (1 : ℚ))

private theorem primrec_oneWeightsCode : Primrec oneWeightsCode :=
  Primrec.list_map Primrec.list_range (Primrec₂.const (encode (1 : ℚ)))

private theorem oneWeightsCode_eq (n : ℕ) : oneWeightsCode n = List.ofFn (fun _ : Fin n => encode (1 : ℚ)) := by
  apply List.ext_getElem (by simp [oneWeightsCode])
  intro i hi hj
  simp [oneWeightsCode]

private def emptyPointGram : GaussianGramPayloadCode := (encode (0 : ℚ),[],[],[])

abbrev PointGramInput := (ℕ × List ℕ) × PointTrialBlocks × List GaussianGramPayloadCode

/-- Perform the two upper residual Gram tests and the lower effective
Gram test, reading the left residual as a conjugate-transposed matrix. -/
def pointGramChecksCode (x : PointGramInput) : Bool :=
  let ((s,v),(R,L,Q),grams) := x
  let w := oneWeightsCode s
  let g := v.length
  decide (grams.length = 3) &&
    (orderedGramCheck true (((g,s),R,w,v),grams.getD 0 emptyPointGram) &&
      (orderedGramCheck true (((g,s),conjTransposeMatrixCode s g L,w,v),grams.getD 1 emptyPointGram) &&
        orderedGramCheck false (((s,s),Q,w,w),grams.getD 2 emptyPointGram)))

set_option maxHeartbeats 950000 in
theorem primrec_pointGramChecksCode : Primrec pointGramChecksCode := by
  let X := PointGramInput
  have hs : Primrec (fun x : X => x.1.1) := Primrec.fst.comp Primrec.fst
  have hv : Primrec (fun x : X => x.1.2) := Primrec.snd.comp Primrec.fst
  have hw := primrec_oneWeightsCode.comp hs
  have hg := Primrec.list_length.comp hv
  have hB : Primrec (fun x : X => x.2.1) := Primrec.fst.comp Primrec.snd
  have hR := Primrec.fst.comp hB
  have hL := Primrec.fst.comp (Primrec.snd.comp hB)
  have hQ := Primrec.snd.comp (Primrec.snd.comp hB)
  have hW : Primrec (fun x : X => x.2.2) := Primrec.snd.comp Primrec.snd
  have hgW (i : ℕ) : Primrec (fun x : X => x.2.2.getD i emptyPointGram) :=
    (Primrec.list_getD emptyPointGram).comp hW (Primrec.const i)
  have hLen := (Primrec.eq.comp (Primrec.list_length.comp hW) (Primrec.const 3)).decide
  have hRcheck := primrec_orderedGramCheck.comp (Primrec.const true)
    (((hg.pair hs).pair (hR.pair (hw.pair hv))).pair (hgW 0))
  have hLcheck := primrec_orderedGramCheck.comp (Primrec.const true)
    (((hg.pair hs).pair ((primrec_conjTransposeMatrixCodeComp hs hg hL).pair (hw.pair hv))).pair (hgW 1))
  have hQcheck := primrec_orderedGramCheck.comp (Primrec.const false)
    (((hs.pair hs).pair (hQ.pair (hw.pair hw))).pair (hgW 2))
  exact Primrec.and.comp hLen (Primrec.and.comp hRcheck (Primrec.and.comp hLcheck hQcheck))

set_option maxHeartbeats 1900000 in
theorem pointGramChecksCode_encode {S G : Finset Index} {g : ℕ} (eg : Fin g ≃ G)
    (R : Matrix G S GaussianRat) (L : Matrix S G GaussianRat) (Q : Matrix S S GaussianRat)
    (w : G → ℚ) (c : SchurPointWitness S) :
    let s := (Encodable.fintypeEquivFin (α := S)).symm
    pointGramChecksCode ((Fintype.card S,List.ofFn (fun i => encode (w (eg i)))),
      (encodeGaussianMatrix (R.submatrix eg s),encodeGaussianMatrix (L.submatrix s eg),
        encodeGaussianMatrix (Q.submatrix s s)),List.ofFn (fun i => encodedOrderedGram (pointGrams c i))) =
      (c.right.passesUpper R (fun _ => 1) w &&
        (c.left.passesUpper Lᴴ (fun _ => 1) w && c.effective.passesLower Q (fun _ => 1) (fun _ => 1))) := by
  let s := (Encodable.fintypeEquivFin (α := S)).symm
  have hR := orderedGramCheck_encode true eg c.right R (fun _ => 1) w
  have hL := orderedGramCheck_encode true eg c.left Lᴴ (fun _ => 1) w
  have hQ := orderedGramCheck_encode false s c.effective Q (fun _ => 1) (fun _ => 1)
  simp only [pointGramChecksCode,List.length_ofFn,decide_true,Bool.true_and,oneWeightsCode_eq,
    conjTransposeMatrixCode_encode]
  have hgrams : List.ofFn (fun i => encodedOrderedGram (pointGrams c i)) =
      [encodedOrderedGram c.right,encodedOrderedGram c.left,encodedOrderedGram c.effective] := rfl
  rw [hgrams]
  change (orderedGramCheck true (((g,Fintype.card S),encodeGaussianMatrix (R.submatrix eg s),_,_),
       encodedOrderedGram c.right) &&
    (orderedGramCheck true (((g,Fintype.card S),encodeGaussianMatrix (Lᴴ.submatrix eg s),_,_),
       encodedOrderedGram c.left) &&
      orderedGramCheck false (((Fintype.card S,Fintype.card S),encodeGaussianMatrix (Q.submatrix s s),_,_),
        encodedOrderedGram c.effective))) = _
  rw [hR,hL,hQ]
  rfl

private def negateModeCode (n : ModeCode) : ModeCode := subModeCode (encodeMode 0) n

private theorem primrec_negateModeCode : Primrec negateModeCode :=
  primrec_subModeCode.comp (Primrec.const (encodeMode 0)) Primrec.id

private theorem negateModeCode_encode (n : Index) : negateModeCode (encodeMode n) = encodeMode (-n) := by
  simp only [negateModeCode,subModeCode_encode,zero_sub]

private def addModeCode (n m : ModeCode) : ModeCode := subModeCode n (negateModeCode m)

private theorem primrec_addModeCode : Primrec₂ addModeCode :=
  (primrec_subModeCode.comp Primrec.fst (primrec_negateModeCode.comp Primrec.snd)).to₂

private theorem addModeCode_encode (n m : Index) : addModeCode (encodeMode n) (encodeMode m) = encodeMode (n+m) := by
  simp only [addModeCode,negateModeCode_encode,subModeCode_encode,sub_neg_eq_add]

private def signedShiftCodes (f : List ModeCode) : List ModeCode :=
  encodeMode 0 :: (f ++ f.map negateModeCode)

private theorem primrec_signedShiftCodes : Primrec signedShiftCodes :=
  Primrec.list_cons.comp (Primrec.const (encodeMode 0))
    (Primrec.list_append.comp Primrec.id (Primrec.list_map Primrec.id (primrec_negateModeCode.comp₂ Primrec₂.right)))

private theorem signedShiftCodes_encode (f : List Index) :
    signedShiftCodes (f.map encodeMode) = (0 :: (f ++ f.map Neg.neg)).map encodeMode := by
  have h : negateModeCode ∘ encodeMode = encodeMode ∘ (Neg.neg : Index → Index) :=
    funext negateModeCode_encode
  simp only [signedShiftCodes,List.map_cons,List.map_append,List.map_map,h]

abbrev ExteriorRowsInput := List ModeCode × List ModeCode × List ModeCode

private def exteriorCandidatesCode (x : ExteriorRowsInput) : List ModeCode :=
  (x.2.1 ++ x.2.2).flatMap (fun n => (signedShiftCodes x.1).map (fun g => addModeCode g n))

private theorem primrec_exteriorCandidatesCode : Primrec exteriorCandidatesCode := by
  let X := ExteriorRowsInput
  have hl : Primrec (fun x : X => x.2.1 ++ x.2.2) :=
    Primrec.list_append.comp (Primrec.fst.comp Primrec.snd) (Primrec.snd.comp Primrec.snd)
  have hshift : Primrec (fun y : X × ModeCode => signedShiftCodes y.1.1) :=
    primrec_signedShiftCodes.comp (Primrec.fst.comp Primrec.fst)
  have hsum : Primrec₂ (fun (y : X × ModeCode) (g : ModeCode) => addModeCode g y.2) :=
    primrec_addModeCode.comp₂ Primrec₂.right (Primrec.snd.comp₂ Primrec₂.left)
  exact Primrec.list_flatMap hl (Primrec.list_map hshift hsum).to₂

private def deduplicateOutside (S L : List ModeCode) : List ModeCode :=
  L.foldr (fun n acc => if n ∈ S ∨ n ∈ acc then acc else n::acc) []

private theorem primrec_deduplicateOutside : Primrec₂ deduplicateOutside := by
  let X := List ModeCode × List ModeCode
  let Y := ModeCode × List ModeCode
  have hn : Primrec (fun p : X × Y => p.2.1) := Primrec.fst.comp Primrec.snd
  have hS : Primrec (fun p : X × Y => p.1.1) := Primrec.fst.comp Primrec.fst
  have hacc : Primrec (fun p : X × Y => p.2.2) := Primrec.snd.comp Primrec.snd
  have hstep : Primrec₂ (fun (x : X) (y : Y) => if y.1 ∈ x.1 ∨ y.1 ∈ y.2 then y.2 else y.1::y.2) :=
    (Primrec.ite ((primrec_mem_modeList.comp hn hS).or (primrec_mem_modeList.comp hn hacc)) hacc
      (Primrec.list_cons.comp hn hacc)).to₂
  exact (Primrec.list_foldr Primrec.snd (Primrec.const []) hstep).to₂

private theorem mem_deduplicateOutside (S L : List ModeCode) (n : ModeCode) :
    n ∈ deduplicateOutside S L ↔ n ∈ L ∧ n ∉ S := by
  induction L with
  | nil => simp [deduplicateOutside]
  | cons m L ih =>
    change (n ∈ if m ∈ S ∨ m ∈ deduplicateOutside S L then deduplicateOutside S L
      else m :: deduplicateOutside S L) ↔ _
    split
    · rename_i h
      rw [ih,List.mem_cons]
      constructor
      · rintro ⟨hn,hS⟩
        exact ⟨Or.inr hn,hS⟩
      · rintro ⟨hm | hL,hn⟩
        · subst m
          exact h.elim (fun hS => (hn hS).elim) ih.mp
        · exact ⟨hL,hn⟩
    · rename_i h
      rw [List.mem_cons,ih,List.mem_cons]
      constructor
      · rintro (he | ⟨hL,hS⟩)
        · subst m
          exact ⟨Or.inl rfl,fun hn => h (Or.inl hn)⟩
        · exact ⟨Or.inr hL,hS⟩
      · rintro ⟨he | hL,hS⟩
        · exact Or.inl he
        · exact Or.inr ⟨hL,hS⟩

/-- Enumerate exactly the exterior rows reached by the retained and trial
sets under the supplied Fourier support, in a deterministic finite order. -/
def exteriorRowsCode (x : ExteriorRowsInput) : List ModeCode :=
  deduplicateOutside x.2.1 (exteriorCandidatesCode x)

theorem primrec_exteriorRowsCode : Primrec exteriorRowsCode :=
  primrec_deduplicateOutside.comp (Primrec.fst.comp Primrec.snd) primrec_exteriorCandidatesCode

theorem exteriorRowsCode_nodup (x : ExteriorRowsInput) : (exteriorRowsCode x).Nodup := by
  unfold exteriorRowsCode
  induction exteriorCandidatesCode x with
  | nil => simp [deduplicateOutside]
  | cons m L ih =>
    change (if m ∈ x.2.1 ∨ m ∈ deduplicateOutside x.2.1 L then deduplicateOutside x.2.1 L
      else m::deduplicateOutside x.2.1 L).Nodup
    split <;> simp_all

private theorem mem_signedModes (A : RationalTrigTensor) (n : Index) :
    n ∈ 0 :: (canonicalFourierSupport A.frequencies ++ (canonicalFourierSupport A.frequencies).map Neg.neg) ↔
      n = 0 ∨ n ∈ A.frequencies ∨ ∃ m ∈ A.frequencies, -m = n := by
  simp only [List.mem_cons,List.mem_append,List.mem_map,mem_canonicalFourierSupport]

theorem mem_exteriorRowsCode_encode (A : RationalTrigTensor) (S F : List Index) (n : Index) :
    encodeMode n ∈ exteriorRowsCode
      ((canonicalFourierSupport A.frequencies).map encodeMode,S.map encodeMode,F.map encodeMode) ↔
      n ∈ A.schurExteriorRows S.toFinset F.toFinset := by
  simp only [exteriorRowsCode,mem_deduplicateOutside,exteriorCandidatesCode,List.mem_flatMap,
    List.mem_append,List.mem_map,encodeMode_injective.eq_iff,exists_eq_right,
    RationalTrigTensor.schurExteriorRows,RationalTrigTensor.schurBandwidth,Finset.mem_sdiff,List.mem_toFinset]
  constructor
  · rintro ⟨⟨q,hq,g,hg,he⟩,hn⟩
    rw [signedShiftCodes_encode] at hg
    obtain ⟨k,hk,rfl⟩ := List.mem_map.mp hg
    obtain ⟨m,hm,rfl⟩ : ∃ m, (m ∈ S ∨ m ∈ F) ∧ encodeMode m = q := by
      rcases hq with hq | hq
      · obtain ⟨m,hm,rfl⟩ := hq
        exact ⟨m,Or.inl hm,rfl⟩
      · obtain ⟨m,hm,rfl⟩ := hq
        exact ⟨m,Or.inr hm,rfl⟩
    have hEq : k+m = n := encodeMode_injective ((addModeCode_encode k m).symm.trans he)
    refine ⟨Finset.mem_biUnion.mpr ⟨m,by simpa using hm,?_⟩,hn⟩
    rcases (mem_signedModes A k).mp hk with h₀ | hpos | ⟨p,hp,he'⟩
    · rw [h₀,zero_add] at hEq
      exact Finset.mem_insert.mpr (Or.inl hEq.symm)
    · exact Finset.mem_insert_of_mem (Finset.mem_union_left _ (Finset.mem_image.mpr ⟨k,hpos,hEq⟩))
    · exact Finset.mem_insert_of_mem (Finset.mem_union_right _ (Finset.mem_image.mpr
        ⟨p,hp,by simpa only [he'] using hEq⟩))
  · rintro ⟨hm,hn⟩
    obtain ⟨m,hm,hrow⟩ := Finset.mem_biUnion.mp hm
    have hq : (∃ x ∈ S, encodeMode x = encodeMode m) ∨ (∃ x ∈ F, encodeMode x = encodeMode m) := by
      rcases Finset.mem_union.mp hm with hS | hF
      · exact Or.inl ⟨m,List.mem_toFinset.mp hS,rfl⟩
      · exact Or.inr ⟨m,List.mem_toFinset.mp hF,rfl⟩
    refine ⟨⟨encodeMode m,hq,?_⟩,hn⟩
    have hit (k : Index)
        (hk : k ∈ 0 :: (canonicalFourierSupport A.frequencies ++ (canonicalFourierSupport A.frequencies).map Neg.neg))
        (he : k+m = n) : ∃ g ∈ signedShiftCodes ((canonicalFourierSupport A.frequencies).map encodeMode),
          addModeCode g (encodeMode m) = encodeMode n := by
      rw [signedShiftCodes_encode]
      exact ⟨encodeMode k,List.mem_map.mpr ⟨k,hk,rfl⟩,by rw [addModeCode_encode,he]⟩
    rcases Finset.mem_insert.mp hrow with rfl | hrow
    · exact hit 0 (by simp) (zero_add _)
    · rcases Finset.mem_union.mp hrow with hpos | hneg
      · obtain ⟨g,hg,he⟩ := Finset.mem_image.mp hpos
        exact hit g ((mem_signedModes A g).mpr (Or.inr (Or.inl hg))) he
      · obtain ⟨g,hg,he⟩ := Finset.mem_image.mp hneg
        exact hit (-g) ((mem_signedModes A (-g)).mpr (Or.inr (Or.inr ⟨g,hg,rfl⟩))) he

end PeriodicAcoustic.UniformAffineChecker
