import PeriodicAcoustic.EtaRationalSchur
import PeriodicAcoustic.GaussianRationalDotCode

/-! The normalized Fourier pencil of the literal rational amplitude family,
computed by primitive recursive functions on explicit exact codes. -/

namespace PeriodicAcoustic.Inertia.R159

open Encodable GaussianRat

/-- Three signed integer codes in coordinate order. -/
abbrev ModeCode := ℕ × ℕ × ℕ

/-- The real and imaginary rational codes on each of the three axes. -/
abbrev PhaseCode := Code × Code × Code

/-- Encode a Fourier label without a dependent finite-dimensional type. -/
def encodeMode (n : Index) : ModeCode := (encode (n 0),encode (n 1),encode (n 2))

def encodePhase (q : Fin 3 → GaussianRat) : PhaseCode :=
  (encodeCode (q 0),encodeCode (q 1),encodeCode (q 2))

theorem encodeMode_injective : Function.Injective encodeMode := by
  intro n m h
  have h₀ := encode_injective (congrArg Prod.fst h)
  have h₁ := encode_injective (congrArg (fun c : ModeCode => c.2.1) h)
  have h₂ := encode_injective (congrArg (fun c : ModeCode => c.2.2) h)
  funext i
  fin_cases i
  · exact h₀
  · exact h₁
  · exact h₂

/-- Subtract Fourier labels componentwise on their signed codes. -/
def subModeCode (n m : ModeCode) : ModeCode :=
  (intAddCode n.1 (intNegCode m.1),
    intAddCode n.2.1 (intNegCode m.2.1),intAddCode n.2.2 (intNegCode m.2.2))

theorem primrec_subModeCode : Primrec₂ subModeCode := by
  let X := ModeCode × ModeCode
  have h₀ : Primrec (fun x : X => x.1.1) := Primrec.fst.comp Primrec.fst
  have h₁ : Primrec (fun x : X => x.1.2.1) := Primrec.fst.comp (Primrec.snd.comp Primrec.fst)
  have h₂ : Primrec (fun x : X => x.1.2.2) := Primrec.snd.comp (Primrec.snd.comp Primrec.fst)
  have k₀ : Primrec (fun x : X => x.2.1) := Primrec.fst.comp Primrec.snd
  have k₁ : Primrec (fun x : X => x.2.2.1) := Primrec.fst.comp (Primrec.snd.comp Primrec.snd)
  have k₂ : Primrec (fun x : X => x.2.2.2) := Primrec.snd.comp (Primrec.snd.comp Primrec.snd)
  exact ((primrec_intAddCode.comp h₀ (primrec_intNegCode.comp k₀)).pair
    ((primrec_intAddCode.comp h₁ (primrec_intNegCode.comp k₁)).pair
      (primrec_intAddCode.comp h₂ (primrec_intNegCode.comp k₂)))).to₂

theorem subModeCode_encode (n m : Index) : subModeCode (encodeMode n) (encodeMode m) = encodeMode (n-m) := by
  simp only [subModeCode,encodeMode,intNegCode_encode,intAddCode_encode,Pi.sub_apply,sub_eq_add_neg]

private def modeCoordinate (i : Fin 3) (n : ModeCode) : ℕ :=
  if i = 0 then n.1 else if i = 1 then n.2.1 else n.2.2

private def phaseCoordinate (i : Fin 3) (q : PhaseCode) : Code :=
  if i = 0 then q.1 else if i = 1 then q.2.1 else q.2.2

private theorem primrec_modeCoordinate (i : Fin 3) : Primrec (modeCoordinate i) := by
  fin_cases i
  · exact Primrec.fst
  · exact Primrec.fst.comp Primrec.snd
  · exact Primrec.snd.comp Primrec.snd

private theorem primrec_phaseCoordinate (i : Fin 3) : Primrec (phaseCoordinate i) := by
  fin_cases i
  · exact Primrec.fst
  · exact Primrec.fst.comp Primrec.snd
  · exact Primrec.snd.comp Primrec.snd

private theorem modeCoordinate_encode (i : Fin 3) (n : Index) :
    modeCoordinate i (encodeMode n) = encode (n i) := by fin_cases i <;> rfl

private theorem phaseCoordinate_encode (i : Fin 3) (q : Fin 3 → GaussianRat) :
    phaseCoordinate i (encodePhase q) = encodeCode (q i) := by fin_cases i <;> rfl

private def rationalScalarCode (a : ℕ) : Code := (a,encode (0 : ℚ))

private theorem primrec_rationalScalarCode : Primrec rationalScalarCode :=
  Primrec.id.pair (Primrec.const _)

private theorem rationalScalarCode_encode (a : ℚ) :
    rationalScalarCode (encode a) = encodeCode (QuadraticAlgebra.C a : GaussianRat) := rfl

private def momentumCode (i : Fin 3) (q : PhaseCode) (n : ModeCode) : Code :=
  addCode (rationalScalarCode (Nat.pair (modeCoordinate i n) 1)) (phaseCoordinate i q)

private theorem primrec_momentumCode (i : Fin 3) : Primrec₂ (momentumCode i) := by
  have hc : Primrec (fun x : PhaseCode × ModeCode => Nat.pair (modeCoordinate i x.2) 1) :=
    Primrec₂.natPair.comp ((primrec_modeCoordinate i).comp Primrec.snd)
      (Primrec.const 1)
  exact (primrec_addCode.comp (primrec_rationalScalarCode.comp hc)
    ((primrec_phaseCoordinate i).comp Primrec.fst)).to₂

private theorem momentumCode_encode (i : Fin 3) (q : Fin 3 → GaussianRat) (n : Index) :
    momentumCode i (encodePhase q) (encodeMode n) = encodeCode (QuadraticAlgebra.C (n i : ℚ) + q i) := by
  rw [momentumCode,modeCoordinate_encode,phaseCoordinate_encode,
    show Nat.pair (encode (n i)) 1 = encode ((n i : ℤ) : ℚ) by
      change _ = Nat.pair (encode ((n i : ℚ).num)) (n i : ℚ).den
      simp,
    rationalScalarCode_encode,addCode_encode]

private def modeLookup (table : List (ModeCode × Code)) (n : ModeCode) : Code :=
  table.foldr (fun entry tail => if entry.1 = n then entry.2 else tail) (encodeCode 0)

private theorem primrec_modeLookup : Primrec₂ modeLookup := by
  let X := List (ModeCode × Code) × ModeCode
  let Y := (ModeCode × Code) × Code
  have h : Primrec₂ (fun (x : X) (y : Y) => if y.1.1 = x.2 then y.1.2 else y.2) :=
    (Primrec.ite (Primrec.eq.comp (Primrec.fst.comp (Primrec.fst.comp Primrec.snd))
      (Primrec.snd.comp Primrec.fst)) (Primrec.snd.comp (Primrec.fst.comp Primrec.snd))
      (Primrec.snd.comp Primrec.snd)).to₂
  exact (Primrec.list_foldr (Primrec.fst : Primrec (Prod.fst : X → _)) (Primrec.const _) h).to₂

private theorem modeLookup_encode (S : List Index) (f : Index → GaussianRat) (n : Index) :
    modeLookup (S.map fun g => (encodeMode g,encodeCode (f g))) (encodeMode n) =
      if n ∈ S then encodeCode (f n) else encodeCode 0 := by
  induction S with
  | nil => simp [modeLookup]
  | cons g S ih =>
      have h : encodeMode g = encodeMode n ↔ g = n := encodeMode_injective.eq_iff
      have hstep : modeLookup ((g::S).map fun m => (encodeMode m,encodeCode (f m))) (encodeMode n) =
          if encodeMode g = encodeMode n then encodeCode (f g) else
            modeLookup (S.map fun m => (encodeMode m,encodeCode (f m))) (encodeMode n) := rfl
      simp only [hstep,h,ih]
      by_cases he : g = n
      · subst g
        simp
      · simp [he,Ne.symm he]

private def axialModes : List Index :=
  0 :: (List.ofFn Class49.freq ++ List.ofFn (fun j => -Class49.freq j))

private def axialTable : List (ModeCode × Code) :=
  axialModes.map fun n => (encodeMode n,encodeCode ((etaRationalTensor 0).coefficient n 0 0))

private theorem axialTable_correct (η : ℚ) (n : Index) :
    modeLookup axialTable (encodeMode n) = encodeCode ((etaRationalTensor η).coefficient n 0 0) := by
  rw [etaRationalTensor_coefficient_axial,axialTable,modeLookup_encode]
  split
  · rfl
  · rename_i hn
    have h₀ : n ≠ 0 := fun h => hn (by simp [axialModes,h])
    have hp (j : Fin 9) : Class49.freq j ≠ n := fun h => hn (by
      simp only [axialModes,List.mem_cons,List.mem_append,List.mem_ofFn]
      exact Or.inr (Or.inl ⟨j,h⟩))
    have hm (j : Fin 9) : -Class49.freq j ≠ n := fun h => hn (by
      simp only [axialModes,List.mem_cons,List.mem_append,List.mem_ofFn]
      exact Or.inr (Or.inr ⟨j,h⟩))
    rw [etaRationalTensor_coefficient_axial_zero _ _ h₀ hp hm]

private def transverseTermCode (η : ℕ) (n : ModeCode) (u : ModeCode) : Code :=
  if u = n then rationalScalarCode (ratMulCode η (encode (1/2 : ℚ))) else encodeCode 0

private theorem primrec_transverseTermCode (u : ModeCode) :
    Primrec₂ (fun (a : ℕ) (n : ModeCode) => transverseTermCode a n u) :=
  (Primrec.ite (Primrec.eq.comp (Primrec.const u) Primrec.snd)
    (primrec_rationalScalarCode.comp (primrec_ratMulCode.comp Primrec.fst (Primrec.const _)))
    (Primrec.const _)).to₂

private def transverseCoefficientCode (η : ℕ) (n : ModeCode) : Code :=
  addCode (if n = encodeMode 0 then encodeCode 1 else encodeCode 0)
    (addCode (transverseTermCode η n (encodeMode (Class49.g 1 0 0)))
      (transverseTermCode η n (encodeMode (-Class49.g 1 0 0))))

private theorem primrec_transverseCoefficientCode : Primrec₂ transverseCoefficientCode :=
  (primrec_addCode.comp
    (Primrec.ite (Primrec.eq.comp Primrec.snd (Primrec.const (encodeMode 0)))
      (Primrec.const _) (Primrec.const _))
    (primrec_addCode.comp (primrec_transverseTermCode _) (primrec_transverseTermCode _))).to₂

private theorem transverseCoefficientCode_encode (η : ℚ) (n : Index) :
    transverseCoefficientCode (encode η) (encodeMode n) = encodeCode
      ((if n = 0 then QuadraticAlgebra.C 1 else 0) +
        ((if Class49.g 1 0 0 = n then QuadraticAlgebra.C (η/2) else 0) +
          (if -Class49.g 1 0 0 = n then QuadraticAlgebra.C (η/2) else 0)) : GaussianRat) := by
  have hC : (QuadraticAlgebra.C 1 : GaussianRat) = 1 := rfl
  simp only [transverseCoefficientCode,transverseTermCode,encodeMode_injective.eq_iff,
    ratMulCode_encode,rationalScalarCode_encode,hC,div_eq_mul_inv,one_mul]
  split <;> split <;> split <;> simp only [addCode_encode]

/-- Coded diagonal coefficient of the prescribed amplitude family. -/
def etaDiagonalCoefficientCode (i : Fin 3) (η : ℕ) (n : ModeCode) : Code :=
  if i = 0 then modeLookup axialTable n
  else transverseCoefficientCode (if i = 1 then η else ratNegCode η) n

theorem primrec_etaDiagonalCoefficientCode (i : Fin 3) : Primrec₂ (etaDiagonalCoefficientCode i) := by
  fin_cases i
  · exact (primrec_modeLookup.comp (Primrec.const _) Primrec.snd).to₂
  · exact primrec_transverseCoefficientCode
  · exact (primrec_transverseCoefficientCode.comp (primrec_ratNegCode.comp Primrec.fst) Primrec.snd).to₂

theorem etaDiagonalCoefficientCode_encode (i : Fin 3) (η : ℚ) (n : Index) :
    etaDiagonalCoefficientCode i (encode η) (encodeMode n) =
      encodeCode ((etaRationalTensor η).coefficient n i i) := by
  by_cases h : i = 0
  · subst i
    simpa only [etaDiagonalCoefficientCode,ite_true] using axialTable_correct η n
  · by_cases h₁ : i = 1
    · simpa only [etaDiagonalCoefficientCode,ite_eq_right h,ite_eq_left h₁,
        etaRationalTensor_coefficient_transverse η n i h] using transverseCoefficientCode_encode η n
    · simpa only [etaDiagonalCoefficientCode,ite_eq_right h,ite_eq_right h₁,ratNegCode_encode,
        etaRationalTensor_coefficient_transverse η n i h] using transverseCoefficientCode_encode (-η) n

abbrev PencilCodeInput := ℕ × PhaseCode × ℕ × ModeCode × ModeCode

private def diagonalTermCode (i : Fin 3) (x : PencilCodeInput) : Code :=
  let (η,q,_,n,m) := x
  mulCode (mulCode (momentumCode i q n) (etaDiagonalCoefficientCode i η (subModeCode n m)))
    (momentumCode i q m)

private theorem primrec_diagonalTermCode (i : Fin 3) : Primrec (diagonalTermCode i) := by
  let X := PencilCodeInput
  have hη : Primrec (fun x : X => x.1) := Primrec.fst
  have hq : Primrec (fun x : X => x.2.1) := Primrec.fst.comp Primrec.snd
  have hpair : Primrec (fun x : X => x.2.2.2) := Primrec.snd.comp (Primrec.snd.comp Primrec.snd)
  have hn : Primrec (fun x : X => x.2.2.2.1) := Primrec.fst.comp hpair
  have hm : Primrec (fun x : X => x.2.2.2.2) := Primrec.snd.comp hpair
  exact primrec_mulCode.comp (primrec_mulCode.comp ((primrec_momentumCode i).comp hq hn)
    ((primrec_etaDiagonalCoefficientCode i).comp hη (primrec_subModeCode.comp hn hm)))
    ((primrec_momentumCode i).comp hq hm)

private theorem diagonalTermCode_encode (i : Fin 3) (η : ℚ) (q : Fin 3 → GaussianRat) (e : ℚ)
    (n m : Index) : diagonalTermCode i (encode η,encodePhase q,encode e,encodeMode n,encodeMode m) =
    encodeCode ((QuadraticAlgebra.C (n i : ℚ) + q i) * (etaRationalTensor η).coefficient (n-m) i i *
      (QuadraticAlgebra.C (m i : ℚ) + q i)) := by
  simp only [diagonalTermCode,momentumCode_encode,subModeCode_encode,etaDiagonalCoefficientCode_encode,
    mulCode_encode]

private def subtractCode (z w : Code) : Code := (ratSubCode z.1 w.1,ratSubCode z.2 w.2)

private theorem primrec_subtractCode : Primrec₂ subtractCode :=
  ((primrec_ratSubCode.comp (Primrec.fst.comp Primrec.fst) (Primrec.fst.comp Primrec.snd)).pair
    (primrec_ratSubCode.comp (Primrec.snd.comp Primrec.fst) (Primrec.snd.comp Primrec.snd))).to₂

private theorem subtractCode_encode (z w : GaussianRat) :
    subtractCode (encodeCode z) (encodeCode w) = encodeCode (z-w) := by
  simp [subtractCode,encodeCode,ratSubCode_encode]

/-- Exact scalar entry of the normalized complex Fourier pencil for `Aη`. -/
def etaPencilEntryCode (x : PencilCodeInput) : Code :=
  subtractCode (addCode (diagonalTermCode 0 x) (addCode (diagonalTermCode 1 x) (diagonalTermCode 2 x)))
    (if x.2.2.2.1 = x.2.2.2.2 then rationalScalarCode x.2.2.1 else encodeCode 0)

theorem primrec_etaPencilEntryCode : Primrec etaPencilEntryCode := by
  let X := PencilCodeInput
  have he : Primrec (fun x : X => x.2.2.1) := Primrec.fst.comp (Primrec.snd.comp Primrec.snd)
  have hp : Primrec (fun x : X => x.2.2.2) := Primrec.snd.comp (Primrec.snd.comp Primrec.snd)
  exact primrec_subtractCode.comp
    (primrec_addCode.comp (primrec_diagonalTermCode 0)
      (primrec_addCode.comp (primrec_diagonalTermCode 1) (primrec_diagonalTermCode 2)))
    (Primrec.ite (Primrec.eq.comp (Primrec.fst.comp hp) (Primrec.snd.comp hp))
      (primrec_rationalScalarCode.comp he) (Primrec.const _))

theorem etaPencilEntryCode_encode (η : ℚ) (q : Fin 3 → GaussianRat) (e : ℚ) (n m : Index) :
    etaPencilEntryCode (encode η,encodePhase q,encode e,encodeMode n,encodeMode m) =
      encodeCode ((etaRationalTensor η).pencilEntry q e n m) := by
  have hrow (i : Fin 3) :
      (∑ j, (QuadraticAlgebra.C (n i : ℚ) + q i) * (etaRationalTensor η).coefficient (n-m) i j *
        (QuadraticAlgebra.C (m j : ℚ) + q j)) =
      (QuadraticAlgebra.C (n i : ℚ) + q i) * (etaRationalTensor η).coefficient (n-m) i i *
        (QuadraticAlgebra.C (m i : ℚ) + q i) := by
    apply Finset.sum_eq_single_of_mem i (Finset.mem_univ i)
    intro j _ hji
    simp [etaRationalTensor_coefficient_offDiagonal η (n-m) hji.symm]
  simp only [etaPencilEntryCode,diagonalTermCode_encode,RationalTrigTensor.pencilEntry,hrow,
    Fin.sum_univ_three,encodeMode_injective.eq_iff,rationalScalarCode_encode,addCode_encode]
  split <;> rw [subtractCode_encode] <;> congr 2 <;> ac_rfl

abbrev ExteriorWeightInput := ℕ × ℕ × PhaseCode × ModeCode

private def realMomentumSquareCode (i : Fin 3) (k : PhaseCode) (n : ModeCode) : ℕ :=
  let p := (momentumCode i k n).1
  ratMulCode p p

private theorem primrec_realMomentumSquareCode (i : Fin 3) : Primrec₂ (realMomentumSquareCode i) := by
  have hm : Primrec (fun x : PhaseCode × ModeCode => (momentumCode i x.1 x.2).1) :=
    Primrec.fst.comp (primrec_momentumCode i)
  exact (primrec_ratMulCode.comp hm hm).to₂

/-- Exterior comparison weight at a real phase with unit mass, using
the supplied ellipticity floor and upper energy cap. -/
def etaExteriorWeightCode (x : ExteriorWeightInput) : ℕ :=
  let (a,cap,k,n) := x
  let p := fun i => realMomentumSquareCode i k n
  ratSubCode (ratMulCode a (ratAddCode (p 0) (ratAddCode (p 1) (p 2)))) cap

theorem primrec_etaExteriorWeightCode : Primrec etaExteriorWeightCode := by
  let X := ExteriorWeightInput
  have ha : Primrec (fun x : X => x.1) := Primrec.fst
  have hcap : Primrec (fun x : X => x.2.1) := Primrec.fst.comp Primrec.snd
  have hp : Primrec (fun x : X => x.2.2) := Primrec.snd.comp Primrec.snd
  have hsq (i : Fin 3) : Primrec (fun x : X => realMomentumSquareCode i x.2.2.1 x.2.2.2) :=
    (primrec_realMomentumSquareCode i).comp (Primrec.fst.comp hp) (Primrec.snd.comp hp)
  exact primrec_ratSubCode.comp
    (primrec_ratMulCode.comp ha (primrec_ratAddCode.comp (hsq 0) (primrec_ratAddCode.comp (hsq 1) (hsq 2)))) hcap

theorem etaExteriorWeightCode_encode (a cap : ℚ) (k : Fin 3 → ℚ) (n : Index) :
    etaExteriorWeightCode (encode a,encode cap,encodePhase (fun i => QuadraticAlgebra.C (k i)),encodeMode n) =
      encode (rationalSharpExteriorWeight a 0 cap k (fun _ => 0) n) := by
  simp only [etaExteriorWeightCode,realMomentumSquareCode,momentumCode_encode,encodeCode,
    QuadraticAlgebra.re_add,QuadraticAlgebra.re_C,ratMulCode_encode,ratAddCode_encode,ratSubCode_encode,
    rationalSharpExteriorWeight,zero_mul,sub_zero,Fin.sum_univ_three,pow_two]
  congr 1
  ring

def etaExteriorInverseWeightCode (x : ExteriorWeightInput) : ℕ := ratInvCode (etaExteriorWeightCode x)

theorem primrec_etaExteriorInverseWeightCode : Primrec etaExteriorInverseWeightCode :=
  primrec_ratInvCode.comp primrec_etaExteriorWeightCode

theorem etaExteriorInverseWeightCode_encode (a cap : ℚ) (k : Fin 3 → ℚ) (n : Index) :
    etaExteriorInverseWeightCode
      (encode a,encode cap,encodePhase (fun i => QuadraticAlgebra.C (k i)),encodeMode n) =
      encode (rationalSharpExteriorWeight a 0 cap k (fun _ => 0) n)⁻¹ := by
  rw [etaExteriorInverseWeightCode,etaExteriorWeightCode_encode,ratInvCode_encode]

end PeriodicAcoustic.Inertia.R159
