import PeriodicAcoustic.UniformApproximationEllipticGuard

/-! Compile finite rational Fourier coefficient tables to the exact sparse
polynomial read by the ellipticity grid. All code transformations use
primitive recursion on natural numbers and finite lists. -/

open Encodable

namespace PeriodicAcoustic.UniformAffineChecker.RationalTensorEllipticGrid

open Inertia.R159 GaussianRat

abbrev PolynomialPairCode := GridPolynomialCode × GridPolynomialCode

private def constantCode (c : ℕ) : GridPolynomialCode := [(c,[])]

private def variableCode (i : ℕ) : GridPolynomialCode := [(encode (1 : ℚ),[i])]

private theorem primrec_constantCode : Primrec constantCode :=
  Primrec.list_cons.comp (Primrec.id.pair (Primrec.const [])) (Primrec.const [])

private theorem primrec_variableCode : Primrec variableCode :=
  Primrec.list_cons.comp ((Primrec.const _).pair
    (Primrec.list_cons.comp Primrec.id (Primrec.const []))) (Primrec.const [])

private theorem constantCode_encode {d : ℕ} (a : ℚ) :
    constantCode (encode a) = encodeGridPolynomial (GridPolynomial.constant (d := d) a) := rfl

private theorem variableCode_encode {d : ℕ} (i : Fin d) :
    variableCode i.val = encodeGridPolynomial (GridPolynomial.coordinateVariable i) := rfl

private theorem encodeGridPolynomial_append {d : ℕ} (P Q : GridPolynomial d) :
    encodeGridPolynomial (P++Q) = encodeGridPolynomial P++encodeGridPolynomial Q := by
  simp only [encodeGridPolynomial,List.map_append]

private theorem encodeGridPolynomial_flatMap {d : ℕ} {ι : Type*} (L : List ι) (f : ι → GridPolynomial d) :
    encodeGridPolynomial (L.flatMap f) = L.flatMap (fun i => encodeGridPolynomial (f i)) := by
  simp only [encodeGridPolynomial,List.map_flatMap]

private def scaleCode (c : ℕ) (P : GridPolynomialCode) : GridPolynomialCode :=
  P.map (fun (a,m) => (ratMulCode c a,m))

private theorem primrec_scaleCode : Primrec₂ scaleCode := by
  let X := ℕ × GridPolynomialCode
  let T := ℕ × List ℕ
  have h : Primrec (fun p : X × T => (ratMulCode p.1.1 p.2.1,p.2.2)) :=
    (primrec_ratMulCode.comp (Primrec.fst.comp Primrec.fst) (Primrec.fst.comp Primrec.snd)).pair
      (Primrec.snd.comp Primrec.snd)
  exact (Primrec.list_map Primrec.snd h.to₂).to₂

private theorem scaleCode_encode {d : ℕ} (a : ℚ) (P : GridPolynomial d) :
    scaleCode (encode a) (encodeGridPolynomial P) = encodeGridPolynomial (GridPolynomial.scale a P) := by
  simp only [scaleCode,encodeGridPolynomial,GridPolynomial.scale,List.map_map,Function.comp_def,
    ratMulCode_encode]

private def multiplyMonomialCode (p q : ℕ × List ℕ) : ℕ × List ℕ :=
  (ratMulCode p.1 q.1,p.2++q.2)

private theorem primrec_multiplyMonomialCode : Primrec₂ multiplyMonomialCode :=
  ((primrec_ratMulCode.comp (Primrec.fst.comp Primrec.fst) (Primrec.fst.comp Primrec.snd)).pair
    (Primrec.list_append.comp (Primrec.snd.comp Primrec.fst) (Primrec.snd.comp Primrec.snd))).to₂

private def multiplyCode (P Q : GridPolynomialCode) : GridPolynomialCode :=
  P.flatMap (fun p => Q.map (multiplyMonomialCode p))

private theorem primrec_multiplyCode : Primrec₂ multiplyCode := by
  let X := GridPolynomialCode × GridPolynomialCode
  let T := ℕ × List ℕ
  have hmap : Primrec (fun x : X × T => x.1.2.map (multiplyMonomialCode x.2)) :=
    Primrec.list_map (Primrec.snd.comp Primrec.fst)
      (primrec_multiplyMonomialCode.comp₂ (Primrec.snd.comp₂ Primrec₂.left) Primrec₂.right)
  exact (Primrec.list_flatMap Primrec.fst hmap.to₂).to₂

private theorem multiplyCode_encode {d : ℕ} (P Q : GridPolynomial d) :
    multiplyCode (encodeGridPolynomial P) (encodeGridPolynomial Q) =
      encodeGridPolynomial (GridPolynomial.mul P Q) := by
  simp only [multiplyCode,encodeGridPolynomial,GridPolynomial.mul,List.map_flatMap,List.flatMap_map,List.map_map,
    Function.comp_def,multiplyMonomialCode,ratMulCode_encode,List.map_append]

private def complexMultiplyCode (P Q : PolynomialPairCode) : PolynomialPairCode :=
  (multiplyCode P.1 Q.1 ++ scaleCode (encode (-1 : ℚ)) (multiplyCode P.2 Q.2),
    multiplyCode P.1 Q.2 ++ multiplyCode P.2 Q.1)

private theorem primrec_complexMultiplyCode : Primrec₂ complexMultiplyCode := by
  let X := PolynomialPairCode × PolynomialPairCode
  have hP₁ : Primrec (fun p : X => p.1.1) := Primrec.fst.comp Primrec.fst
  have hQ₁ : Primrec (fun p : X => p.2.1) := Primrec.fst.comp Primrec.snd
  have hP₂ : Primrec (fun p : X => p.1.2) := Primrec.snd.comp Primrec.fst
  have hQ₂ : Primrec (fun p : X => p.2.2) := Primrec.snd.comp Primrec.snd
  have h₁ := Primrec.list_append.comp (primrec_multiplyCode.comp hP₁ hQ₁)
    (primrec_scaleCode.comp (Primrec.const (encode (-1 : ℚ))) (primrec_multiplyCode.comp hP₂ hQ₂))
  have h₂ := Primrec.list_append.comp (primrec_multiplyCode.comp hP₁ hQ₂) (primrec_multiplyCode.comp hP₂ hQ₁)
  exact (h₁.pair h₂).to₂

private def encodeComplexPolynomial (P : GridPolynomial 9 × GridPolynomial 9) : PolynomialPairCode :=
  (encodeGridPolynomial P.1,encodeGridPolynomial P.2)

private theorem complexMultiplyCode_encode (P Q : GridPolynomial 9 × GridPolynomial 9) :
    complexMultiplyCode (encodeComplexPolynomial P) (encodeComplexPolynomial Q) =
      encodeComplexPolynomial (complexMul P Q) := by
  simp only [complexMultiplyCode,encodeComplexPolynomial,complexMul,multiplyCode_encode,scaleCode_encode,
    encodeGridPolynomial_append]

private def complexConstantCode (z : Code) : PolynomialPairCode :=
  (constantCode z.1,constantCode z.2)

private theorem primrec_complexConstantCode : Primrec complexConstantCode :=
  (primrec_constantCode.comp Primrec.fst).pair (primrec_constantCode.comp Primrec.snd)

private theorem complexConstantCode_encode (z : GaussianRat) :
    complexConstantCode (encodeCode z) = encodeComplexPolynomial (complexConst z) := rfl

private def complexPowerCode (P : PolynomialPairCode) : ℕ → PolynomialPairCode
  | 0 => (constantCode (encode (1 : ℚ)),constantCode (encode (0 : ℚ)))
  | n+1 => complexMultiplyCode (complexPowerCode P n) P

private theorem primrec_complexPowerCode : Primrec₂ complexPowerCode := by
  have h : Primrec₂ (fun (P : PolynomialPairCode) (x : ℕ × PolynomialPairCode) => complexMultiplyCode x.2 P) :=
    primrec_complexMultiplyCode.comp₂ (Primrec.snd.comp₂ Primrec₂.right) Primrec₂.left
  apply (Primrec.nat_rec (Primrec.const (complexPowerCode ([],[]) 0)) h).of_eq
  intro P n
  induction n with
  | zero => rfl
  | succ n ih =>
    exact congrArg (fun R => complexMultiplyCode R P) ih

private theorem complexPowerCode_encode (P : GridPolynomial 9 × GridPolynomial 9) (n : ℕ) :
    complexPowerCode (encodeComplexPolynomial P) n = encodeComplexPolynomial (complexPow P n) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [complexPowerCode,ih,complexMultiplyCode_encode,complexPow]

private def phasePowerCode (i c : ℕ) : PolynomialPairCode :=
  let R := variableCode i
  let I := variableCode (3+i)
  let Is := bif c.bodd then scaleCode (encode (-1 : ℚ)) I else I
  complexPowerCode (R,Is) (signedCodeMagnitude c)

private theorem primrec_phasePowerCode : Primrec₂ phasePowerCode := by
  have hr : Primrec (fun x : ℕ × ℕ => variableCode x.1) := primrec_variableCode.comp Primrec.fst
  have hi : Primrec (fun x : ℕ × ℕ => variableCode (3+x.1)) :=
    primrec_variableCode.comp (Primrec.nat_add.comp (Primrec.const 3) Primrec.fst)
  have hs := Primrec.cond (Primrec.nat_bodd.comp (Primrec.snd : Primrec (Prod.snd : ℕ × ℕ → ℕ)))
    (primrec_scaleCode.comp (Primrec.const (encode (-1 : ℚ))) hi) hi
  exact (primrec_complexPowerCode.comp (hr.pair hs) (primrec_signedCodeMagnitude.comp Primrec.snd)).to₂

private theorem phasePowerCode_encode (i : Fin 3) (z : ℤ) :
    phasePowerCode i.val (encode z) = encodeComplexPolynomial (phasePower i z) := by
  have hpos : variableCode (3+i.val) = encodeGridPolynomial (GridPolynomial.coordinateVariable (phaseIm i)) :=
    variableCode_encode (phaseIm i)
  change complexPowerCode (variableCode (phaseRe i).val,
    bif (encode z).bodd then scaleCode (encode (-1 : ℚ)) (variableCode (3+i.val)) else variableCode (3+i.val))
    (signedCodeMagnitude (encode z)) = _
  rw [signedCodeMagnitude_encode,variableCode_encode (phaseRe i),hpos]
  cases z with
  | ofNat n =>
    change complexPowerCode _ n = _
    have h : (encode (Int.ofNat n)).bodd = false := by change (2*n).bodd = false; simp
    rw [h]
    simpa only [Bool.cond_false,encodeComplexPolynomial,phasePower] using
      complexPowerCode_encode
        (GridPolynomial.coordinateVariable (phaseRe i),GridPolynomial.coordinateVariable (phaseIm i)) n
  | negSucc n =>
    change complexPowerCode _ (n+1) = _
    have h : (encode (Int.negSucc n)).bodd = true := by change (2*n+1).bodd = true; simp
    rw [h]
    simp only [Bool.cond_true,scaleCode_encode]
    simpa only [encodeComplexPolynomial,phasePower] using complexPowerCode_encode
      (GridPolynomial.coordinateVariable (phaseRe i),GridPolynomial.scale (-1) (GridPolynomial.coordinateVariable (phaseIm i))) (n+1)

private def phasePolynomialCode (g : ModeCode) : PolynomialPairCode :=
  complexMultiplyCode (complexMultiplyCode (phasePowerCode 0 g.1) (phasePowerCode 1 g.2.1))
    (phasePowerCode 2 g.2.2)

private theorem primrec_phasePolynomialCode : Primrec phasePolynomialCode := by
  have hp₀ := primrec_phasePowerCode.comp (Primrec.const 0) (Primrec.fst : Primrec (Prod.fst : ModeCode → ℕ))
  have hp₁ := primrec_phasePowerCode.comp (Primrec.const 1) (Primrec.fst.comp (Primrec.snd : Primrec (Prod.snd : ModeCode → _)))
  have hp₂ := primrec_phasePowerCode.comp (Primrec.const 2) (Primrec.snd.comp (Primrec.snd : Primrec (Prod.snd : ModeCode → _)))
  exact primrec_complexMultiplyCode.comp (primrec_complexMultiplyCode.comp hp₀ hp₁) hp₂

private theorem phasePolynomialCode_encode (g : Index) :
    phasePolynomialCode (encodeMode g) = encodeComplexPolynomial (phasePolynomial g) := by
  have h₀ := phasePowerCode_encode (0 : Fin 3) (g 0)
  have h₁ := phasePowerCode_encode (1 : Fin 3) (g 1)
  have h₂ := phasePowerCode_encode (2 : Fin 3) (g 2)
  change complexMultiplyCode (complexMultiplyCode (phasePowerCode (0 : Fin 3).val (encode (g 0)))
    (phasePowerCode (1 : Fin 3).val (encode (g 1)))) (phasePowerCode (2 : Fin 3).val (encode (g 2))) = _
  rw [h₀,h₁,h₂,complexMultiplyCode_encode,complexMultiplyCode_encode]
  rfl

private def termPolynomialCode (term : ModeCode × Code) : GridPolynomialCode :=
  scaleCode (encode (2 : ℚ)) (complexMultiplyCode (complexConstantCode term.2) (phasePolynomialCode term.1)).1

private theorem primrec_termPolynomialCode : Primrec termPolynomialCode :=
  primrec_scaleCode.comp (Primrec.const _) (Primrec.fst.comp
    (primrec_complexMultiplyCode.comp (primrec_complexConstantCode.comp Primrec.snd)
      (primrec_phasePolynomialCode.comp Primrec.fst)))

private theorem termPolynomialCode_encode (g : Index) (z : GaussianRat) :
    termPolynomialCode (encodeMode g,encodeCode z) =
      encodeGridPolynomial (GridPolynomial.scale 2 ((complexMul (complexConst z) (phasePolynomial g)).1)) := by
  unfold termPolynomialCode
  rw [complexConstantCode_encode,phasePolynomialCode_encode,complexMultiplyCode_encode]
  apply scaleCode_encode

private def entryPolynomialCode (T : CoefficientTable) : GridPolynomialCode :=
  constantCode T.1.1 ++ T.2.flatMap termPolynomialCode

private theorem primrec_entryPolynomialCode : Primrec entryPolynomialCode :=
  Primrec.list_append.comp (primrec_constantCode.comp (Primrec.fst.comp Primrec.fst))
    (Primrec.list_flatMap Primrec.snd (primrec_termPolynomialCode.comp₂ Primrec₂.right))

private theorem entryPolynomialCode_encode (A : RationalTrigTensor) (i j : Fin 3) :
    entryPolynomialCode (encodeCoefficientTable A i j) = encodeGridPolynomial (entryPolynomial A i j) := by
  change constantCode (encode (A.background i j)) ++ ((canonicalFourierSupport A.frequencies).map
    (fun g => (encodeMode g,encodeCode (A.amplitude g i j)))).flatMap termPolynomialCode = _
  simp only [entryPolynomial,encodeGridPolynomial_append,constantCode_encode (d := 9),List.flatMap_map,
    termPolynomialCode_encode,encodeGridPolynomial_flatMap]

private def quadraticTermCode (T : TensorCoefficientPayload) (i j : ℕ) : GridPolynomialCode :=
  let c := T.getD (3*i+j) (encodeCode 0,[])
  multiplyCode (entryPolynomialCode c)
    (multiplyCode (variableCode (6+i)) (variableCode (6+j)))

private theorem primrec_quadraticTermCode : Primrec₂ (fun (T : TensorCoefficientPayload) (p : ℕ × ℕ) =>
    quadraticTermCode T p.1 p.2) := by
  let X := TensorCoefficientPayload × ℕ × ℕ
  have hi : Primrec (fun x : X => x.2.1) := Primrec.fst.comp Primrec.snd
  have hj : Primrec (fun x : X => x.2.2) := Primrec.snd.comp Primrec.snd
  have hc := (Primrec.list_getD (encodeCode 0,[])).comp Primrec.fst
    (Primrec.nat_add.comp (Primrec.nat_mul.comp (Primrec.const 3) hi) hj)
  have hI := primrec_variableCode.comp (Primrec.nat_add.comp (Primrec.const 6) hi)
  have hJ := primrec_variableCode.comp (Primrec.nat_add.comp (Primrec.const 6) hj)
  exact (primrec_multiplyCode.comp (primrec_entryPolynomialCode.comp hc) (primrec_multiplyCode.comp hI hJ)).to₂

private theorem coefficientTableAt_encode (A : RationalTrigTensor) (i j : Fin 3) :
    (encodeTensorCoefficients A).getD (3*i.val+j.val) (encodeCode 0,[]) = encodeCoefficientTable A i j := by
  have hlt : 3*i.val+j.val < 9 := by omega
  simp only [encodeTensorCoefficients,List.getD_eq_getElem?_getD,List.getElem?_ofFn,hlt,dite_true,Option.getD_some]
  congr 1
  · apply Fin.ext
    change (3*i.val+j.val)/3 = i.val
    omega
  · apply Fin.ext
    change (3*i.val+j.val)%3 = j.val
    omega

private theorem quadraticTermCode_encode (A : RationalTrigTensor) (i j : Fin 3) :
    quadraticTermCode (encodeTensorCoefficients A) i.val j.val =
      encodeGridPolynomial (GridPolynomial.mul (entryPolynomial A i j)
        (GridPolynomial.mul (GridPolynomial.coordinateVariable (vectorIx i)) (GridPolynomial.coordinateVariable (vectorIx j)))) := by
  change multiplyCode (entryPolynomialCode ((encodeTensorCoefficients A).getD (3*i.val+j.val) (encodeCode 0,[])))
    (multiplyCode (variableCode (vectorIx i).val) (variableCode (vectorIx j).val)) = _
  rw [coefficientTableAt_encode,entryPolynomialCode_encode]
  rw [variableCode_encode,variableCode_encode,multiplyCode_encode,multiplyCode_encode]

/-- Compile the Fourier coefficient table and the rational ellipticity floor.
The output has exactly the typed objective's monomial ordering. -/
def tensorObjectiveCode (T : TensorCoefficientPayload) (a : ℕ) : GridPolynomialCode :=
  constantCode (ratNegCode a) ++
    (List.range 3).flatMap (fun i => (List.range 3).flatMap (quadraticTermCode T i))

set_option maxHeartbeats 1200000 in
theorem primrec_tensorObjectiveCode : Primrec₂ tensorObjectiveCode := by
  let X := TensorCoefficientPayload × ℕ
  have hf : Primrec₂ (fun (T : TensorCoefficientPayload) (i : ℕ) => (List.range 3).flatMap (quadraticTermCode T i)) := by
    have hT : Primrec (fun x : X × ℕ => x.1.1) := Primrec.fst.comp Primrec.fst
    have hij : Primrec (fun x : X × ℕ => (x.1.2,x.2)) :=
      (Primrec.snd.comp Primrec.fst).pair Primrec.snd
    have hg : Primrec₂ (fun (x : X) (j : ℕ) => quadraticTermCode x.1 x.2 j) :=
      (primrec_quadraticTermCode.comp hT hij).to₂
    exact (Primrec.list_flatMap (Primrec.const (List.range 3)) hg).to₂
  exact (Primrec.list_append.comp (primrec_constantCode.comp (primrec_ratNegCode.comp (Primrec.snd : Primrec (Prod.snd : X → ℕ))))
    (Primrec.list_flatMap (Primrec.const (List.range 3)) (hf.comp₂ (Primrec.fst.comp₂ Primrec₂.left) Primrec₂.right))).to₂

private theorem range_three_eq_map_val : List.range 3 = (List.finRange 3).map Fin.val := by decide

theorem tensorObjectiveCode_encode (A : RationalTrigTensor) (a : ℚ) :
    tensorObjectiveCode (encodeTensorCoefficients A) (encode a) = encodeGridPolynomial (objective A a) := by
  unfold tensorObjectiveCode objective
  rw [encodeGridPolynomial_append,ratNegCode_encode,constantCode_encode (d := 9),range_three_eq_map_val]
  simp only [List.flatMap_map,quadraticTermCode_encode,encodeGridPolynomial_flatMap]

/-- Uniform approximation guard starting directly from the encoded Fourier table. -/
def tensorApproximationFloorCode (x : TensorCoefficientPayload × ℕ × ℕ × ℕ) : Bool :=
  approximationFloorGridCode (tensorObjectiveCode x.1 (encode (0 : ℚ)),x.2)

theorem primrec_tensorApproximationFloorCode : Primrec tensorApproximationFloorCode :=
  primrec_approximationFloorGridCode.comp
    ((primrec_tensorObjectiveCode.comp Primrec.fst (Primrec.const _)).pair Primrec.snd)

theorem tensorApproximationFloorCode_encode (A : RationalTrigTensor) (a δ : ℚ) (N : ℕ) :
    tensorApproximationFloorCode (encodeTensorCoefficients A,encode a,encode δ,N) =
      approximationFloorGridCode (encodeGridPolynomial (objective A 0),encode a,encode δ,N) := by
  simp only [tensorApproximationFloorCode,tensorObjectiveCode_encode]

theorem computable_tensorApproximationFloorCode_from_names
    {A : ℕ → TensorCoefficientPayload} {δ : ℕ → ℕ}
    (hA : Computable A) (hδ : Computable δ) (a : ℚ) :
    Computable (fun (x : ℕ × ℕ) => tensorApproximationFloorCode (A x.1,encode a,δ x.1,x.2)) :=
  primrec_tensorApproximationFloorCode.to_comp.comp ((hA.comp Computable.fst).pair
    ((Computable.const _).pair ((hδ.comp Computable.fst).pair Computable.snd)))

/-- Exact coefficient codes and a passing approximation guard give the
claimed ellipticity floor on the entire closed interval. -/
theorem elliptic_on_interval_of_tensorApproximationFloorCode
    (A : ℝ → Field) (B : RationalTrigTensor) (a δ : ℚ) (l u : ℝ) (N : ℕ)
    (h : tensorApproximationFloorCode (encodeTensorCoefficients B,encode a,encode δ,N) = true)
    (hAB : ∀ s ∈ Set.Icc l u, ∀ x i j, |A s x i j - B.toTrig.field x i j| ≤ (δ : ℝ)) :
    ∀ s ∈ Set.Icc l u, RealElliptic (A s) (a : ℝ) := by
  rw [tensorApproximationFloorCode_encode] at h
  exact elliptic_on_interval_of_approximationFloorGridCode A B a δ l u N h hAB

theorem exists_tensorApproximationFloorCode_of_pointwise_approximation
    (A : Field) (B : RationalTrigTensor) (a δ : ℚ) {b : ℝ}
    (hδ : 0 ≤ δ) (hmargin : (a : ℝ)+6*(δ : ℝ) < b)
    (hA : RealElliptic A b) (hAB : ∀ x i j, |A x i j-B.toTrig.field x i j| ≤ (δ : ℝ)) :
    ∃ N, tensorApproximationFloorCode (encodeTensorCoefficients B,encode a,encode δ,N) = true := by
  simpa only [tensorApproximationFloorCode_encode] using
    exists_approximationFloorGridCode_of_pointwise_approximation A B a δ hδ hmargin hA hAB


end PeriodicAcoustic.UniformAffineChecker.RationalTensorEllipticGrid
