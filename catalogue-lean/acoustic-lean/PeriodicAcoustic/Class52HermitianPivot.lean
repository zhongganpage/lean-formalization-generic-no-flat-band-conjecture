import PeriodicAcoustic.HermitianInertia

/-! Exact one-pivot elimination for a complex Hermitian comparison.
The pivot is the coordinate indexed by `none`. -/

noncomputable section

open Matrix
open scoped Matrix ComplexConjugate

namespace PeriodicAcoustic.Class52

open PeriodicAcoustic.Inertia

variable {ι : Type*}

/-- The real pivot of a Hermitian matrix in the distinguished coordinate. -/
def hermitianPivotValue (A : Matrix (Option ι) (Option ι) ℂ) : ℝ := (A none none).re

theorem hermitianPivotValue_coe {A : Matrix (Option ι) (Option ι) ℂ} (hA : A.IsHermitian) :
    (hermitianPivotValue A : ℂ) = A none none := by
  have hIm := congrArg Complex.im (hA.apply none none)
  change (conj (A none none)).im = (A none none).im at hIm
  rw [Complex.conj_im] at hIm
  apply Complex.ext
  · exact Complex.ofReal_re _
  · rw [Complex.ofReal_im]
    linarith

/-- The matrix left after one exact Hermitian pivot. -/
def hermitianPivotRemainder (A : Matrix (Option ι) (Option ι) ℂ) : Matrix ι ι ℂ :=
  fun i j => A (some i) (some j) -
    A (some i) none * conj (A (some j) none) / (hermitianPivotValue A : ℂ)

theorem hermitianPivotRemainder_isHermitian {A : Matrix (Option ι) (Option ι) ℂ} (hA : A.IsHermitian) :
    (hermitianPivotRemainder A).IsHermitian := by
  apply IsHermitian.ext
  intro i j
  have h : conj (A (some j) (some i)) = A (some i) (some j) := hA.apply (some i) (some j)
  change conj (hermitianPivotRemainder A j i) = hermitianPivotRemainder A i j
  simp only [hermitianPivotRemainder,map_sub,map_div₀,map_mul,Complex.conj_conj,Complex.conj_ofReal,h]
  rw [mul_comm (conj (A (some j) none))]

/-- The remainder in the order used by interval elimination. -/
theorem hermitianPivotRemainder_apply (A : Matrix (Option ι) (Option ι) ℂ) (i j : ι) :
    hermitianPivotRemainder A i j = A (some i) (some j) -
      (A (some i) none / (hermitianPivotValue A : ℂ)) * conj (A (some j) none) := by
  rw [hermitianPivotRemainder,div_mul_eq_mul_div]

/-- The isolated pivot and its remaining diagonal block. -/
def hermitianPivotBlock (p : ℂ) (S : Matrix ι ι ℂ) : Matrix (Option ι) (Option ι) ℂ
  | none, none => p
  | none, some _ => 0
  | some _, none => 0
  | some i, some j => S i j

theorem hermitianPivotBlock_conjTranspose (p : ℂ) (S : Matrix ι ι ℂ) :
    (hermitianPivotBlock p S)ᴴ = hermitianPivotBlock (conj p) Sᴴ := by
  ext i j
  cases i <;> cases j <;> simp [hermitianPivotBlock,Matrix.conjTranspose_apply]

section Finite

variable [Fintype ι] [DecidableEq ι]

omit [DecidableEq ι] in
theorem hermitianPivotBlock_mul (p q : ℂ) (S T : Matrix ι ι ℂ) :
    hermitianPivotBlock p S * hermitianPivotBlock q T = hermitianPivotBlock (p*q) (S*T) := by
  ext i j
  cases i <;> cases j <;> simp [hermitianPivotBlock,Matrix.mul_apply,Fintype.sum_option]

omit [Fintype ι] in
theorem hermitianPivotBlock_one :
    hermitianPivotBlock 1 (1 : Matrix ι ι ℂ) = 1 := by
  ext i j
  cases i <;> cases j <;> simp [hermitianPivotBlock,Matrix.one_apply]

/-- The unit upper triangular shear changes only the distinguished coordinate. -/
def hermitianPivotShear (w : ι → ℂ) : Matrix (Option ι) (Option ι) ℂ
  | none, none => 1
  | none, some j => w j
  | some _, none => 0
  | some i, some j => (1 : Matrix ι ι ℂ) i j

omit [Fintype ι] in
theorem hermitianPivotShear_zero : hermitianPivotShear (0 : ι → ℂ) = 1 := by
  ext i j
  cases i <;> cases j <;> simp [hermitianPivotShear,Matrix.one_apply]

theorem hermitianPivotShear_mul (w z : ι → ℂ) :
    hermitianPivotShear w * hermitianPivotShear z = hermitianPivotShear (w+z) := by
  ext i j
  cases i <;> cases j <;> simp [hermitianPivotShear,Matrix.mul_apply,Fintype.sum_option,
    Matrix.one_apply,mul_ite,Finset.sum_ite_eq',add_comm]

theorem hermitianPivotShear_leftInverse (w : ι → ℂ) :
    hermitianPivotShear (-w) * hermitianPivotShear w = 1 := by
  rw [hermitianPivotShear_mul,neg_add_cancel,hermitianPivotShear_zero]

/-- The exact triangular change of coordinates associated with an axial pivot. -/
def hermitianPivotTransform (A : Matrix (Option ι) (Option ι) ℂ) : Matrix (Option ι) (Option ι) ℂ :=
  hermitianPivotShear (fun j => A none (some j) / (hermitianPivotValue A : ℂ))

private def hermitianPivotBlockSheared (p : ℂ) (S : Matrix ι ι ℂ) (w : ι → ℂ) :
    Matrix (Option ι) (Option ι) ℂ
  | none, none => p
  | none, some j => p*w j
  | some _, none => 0
  | some i, some j => S i j

private theorem hermitianPivotBlock_mul_shear (p : ℂ) (S : Matrix ι ι ℂ) (w : ι → ℂ) :
    hermitianPivotBlock p S * hermitianPivotShear w = hermitianPivotBlockSheared p S w := by
  ext i j
  cases i <;> cases j <;> simp [hermitianPivotBlock,hermitianPivotShear,Matrix.mul_apply,
    hermitianPivotBlockSheared,Fintype.sum_option,Matrix.one_apply,mul_ite,Finset.sum_ite_eq']

/-- Exact LDL congruence for one complex Hermitian pivot. -/
theorem hermitianPivot_congruence {A : Matrix (Option ι) (Option ι) ℂ} (hA : A.IsHermitian)
    (hp : hermitianPivotValue A ≠ 0) :
    A = (hermitianPivotTransform A)ᴴ *
      hermitianPivotBlock (hermitianPivotValue A : ℂ) (hermitianPivotRemainder A) *
      hermitianPivotTransform A := by
  let p : ℂ := hermitianPivotValue A
  have hp' : p ≠ 0 := Complex.ofReal_ne_zero.mpr hp
  have hpc : conj p = p := Complex.conj_ofReal _
  have hcol (i : ι) : conj (A none (some i)) = A (some i) none := hA.apply _ _
  have hrow (j : ι) : conj (A (some j) none) = A none (some j) := hA.apply _ _
  have hCancel (z : ℂ) : p*(z/p) = z := by field_simp [hp']
  have hCancel' (z : ℂ) : (z/p)*p = z := by field_simp [hp']
  change A = (hermitianPivotShear (fun j => A none (some j)/p))ᴴ *
    hermitianPivotBlock p (hermitianPivotRemainder A) * hermitianPivotShear (fun j => A none (some j)/p)
  rw [Matrix.mul_assoc,hermitianPivotBlock_mul_shear]
  ext i j
  cases i <;> cases j
  · simpa [Matrix.mul_apply,Fintype.sum_option,Matrix.conjTranspose_apply,hermitianPivotShear,
      hermitianPivotBlockSheared]
      using (hermitianPivotValue_coe hA).symm
  · simp [Matrix.mul_apply,Fintype.sum_option,Matrix.conjTranspose_apply,hermitianPivotShear,
      hermitianPivotBlockSheared,hCancel]
  · simp [Matrix.mul_apply,Fintype.sum_option,Matrix.conjTranspose_apply,hermitianPivotShear,
      hermitianPivotBlockSheared,map_div₀,hpc,hcol,hCancel']
  · simp [Matrix.mul_apply,Fintype.sum_option,Matrix.conjTranspose_apply,hermitianPivotShear,
      hermitianPivotBlockSheared,Matrix.one_apply,map_div₀,hpc,hcol,hermitianPivotRemainder,hrow,
      ite_mul,hCancel,div_mul_eq_mul_div,p]

theorem hermitianPivotShear_mulVec_none (w : ι → ℂ) (x : Option ι → ℂ) :
    (hermitianPivotShear w *ᵥ x) none = x none + ∑ i, w i * x (some i) := by
  simp [Matrix.mulVec,dotProduct,Fintype.sum_option,hermitianPivotShear]

theorem hermitianPivotShear_mulVec_some (w : ι → ℂ) (x : Option ι → ℂ) (i : ι) :
    (hermitianPivotShear w *ᵥ x) (some i) = x (some i) := by
  simp [Matrix.mulVec,dotProduct,Fintype.sum_option,hermitianPivotShear,Matrix.one_apply,
    ite_mul,Finset.sum_ite_eq]

/-- Completing the square splits off the pivot with no approximation
or loss in the Hermitian quadratic form. -/
theorem hermitianPivot_quadratic {A : Matrix (Option ι) (Option ι) ℂ} (hA : A.IsHermitian)
    (hp : hermitianPivotValue A ≠ 0) (x : Option ι → ℂ) :
    (star x ⬝ᵥ A *ᵥ x).re =
      hermitianPivotValue A *
        ‖x none + ∑ i, (A none (some i) / (hermitianPivotValue A : ℂ))*x (some i)‖^2 +
      (star (fun i => x (some i)) ⬝ᵥ hermitianPivotRemainder A *ᵥ (fun i => x (some i))).re := by
  let p := hermitianPivotValue A
  let w (i : ι) := A none (some i)/(p:ℂ)
  let y := hermitianPivotShear w *ᵥ x
  have he : star x ⬝ᵥ A *ᵥ x =
      star y ⬝ᵥ hermitianPivotBlock (p:ℂ) (hermitianPivotRemainder A) *ᵥ y := by
    conv_lhs => rw [hermitianPivot_congruence hA hp]
    rw [← mulVec_mulVec,← mulVec_mulVec,dotProduct_mulVec,vecMul_conjTranspose,star_star]
    rfl
  have hy₀ : y none = x none+∑ i, w i*x (some i) := hermitianPivotShear_mulVec_none w x
  have hy (i : ι) : y (some i) = x (some i) := hermitianPivotShear_mulVec_some w x i
  have hb : star y ⬝ᵥ hermitianPivotBlock (p:ℂ) (hermitianPivotRemainder A) *ᵥ y =
      (p:ℂ)*(conj (y none)*y none)+
        star (fun i => x (some i)) ⬝ᵥ hermitianPivotRemainder A *ᵥ (fun i => x (some i)) := by
    simp [dotProduct,Matrix.mulVec,Fintype.sum_option,hermitianPivotBlock,hy,mul_left_comm]
  rw [he,hb,mul_comm (conj (y none)),Complex.mul_conj,Complex.normSq_eq_norm_sq,
    ← Complex.ofReal_mul,Complex.add_re,Complex.ofReal_re,hy₀]

omit [Fintype ι] in
private theorem hermitianPivotBlock_diagonal (p : ℂ) (d : ι → ℂ) :
    hermitianPivotBlock p (diagonal d) = diagonal (fun i => i.elim p d) := by
  ext i j
  cases i <;> cases j <;> simp [hermitianPivotBlock,Matrix.diagonal_apply]

omit [DecidableEq ι] in
private theorem ncard_option_elim_real (p : ℝ) (d : ι → ℝ) (P : ℝ → Prop) [Decidable (P p)] :
    {i : Option ι | P (i.elim p d)}.ncard =
      (if P p then 1 else 0) + {i : ι | P (d i)}.ncard := by
  let s := {i : ι | P (d i)}
  have hImage := Set.ncard_image_of_injective s (f := Option.some) (Option.some_injective ι)
  have hNone : (none : Option ι) ∉ Option.some '' s := by simp
  by_cases hp : P p
  · have he : {i : Option ι | P (i.elim p d)} = insert none (Option.some '' s) := by
      ext i
      cases i <;> simp [s,hp]
    rw [he,Set.ncard_insert_of_notMem hNone,hImage,ite_eq_left hp]
    exact Nat.add_comm _ _
  · have he : {i : Option ι | P (i.elim p d)} = Option.some '' s := by
      ext i
      cases i <;> simp [s,hp]
    rw [he,hImage,ite_eq_right hp,zero_add]

private theorem ncard_sum_elim_self {κ : Type*} (d : κ → ℝ) (P : ℝ → Prop) :
    {i : κ ⊕ κ | P (Sum.elim d d i)}.ncard = 2*{i : κ | P (d i)}.ncard := by
  let s := {i : κ | P (d i)}
  have he : {i : κ ⊕ κ | P (Sum.elim d d i)} = Set.sumEquiv.symm (s,s) := by
    ext (i | i) <;> simp [s]
  rw [he,Set.ncard_sumEquiv_symm_apply,two_mul]

private theorem hermitianDiagonal_congruence_counts
    {κ : Type*} [Fintype κ] [DecidableEq κ] {A : Matrix κ κ ℂ}
    (hA : A.IsHermitian) (T V : Matrix κ κ ℂ) (d : κ → ℝ)
    (hi : V*T = 1) (he : A = Tᴴ * diagonal (fun i => (d i : ℂ)) * T) :
    {i | hA.eigenvalues i < 0}.ncard = {i | d i < 0}.ncard ∧
      {i | 0 < hA.eigenvalues i}.ncard = {i | 0 < d i}.ncard := by
  have hRealInv : realify V * realify T = 1 := by
    rw [← realify_mul,hi,realify_one]
  have hReal : realify A = (realify T)ᵀ * diagonal (Sum.elim d d) * realify T := by
    simpa only [realify_mul,realify_adjoint,realify_diagonal] using congrArg realify he
  obtain ⟨hNeg,hPos⟩ := signature_of_congruence _ _ _ _ hRealInv hReal
  obtain ⟨hNegA,hPosA⟩ := PeriodicAcoustic.Inertia.hermitian_eigenvalue_counts hA
  have hn := hNegA.symm.trans (hNeg.trans (ncard_sum_elim_self d (fun x => x < 0)))
  have hp := hPosA.symm.trans (hPos.trans (ncard_sum_elim_self d (fun x => 0 < x)))
  exact ⟨(by omega), (by omega)⟩

private theorem hermitianDiagonal_congruence_nonzero
    {κ : Type*} [Fintype κ] [DecidableEq κ] {A : Matrix κ κ ℂ}
    (hA : A.IsHermitian) (T V : Matrix κ κ ℂ) (d : κ → ℝ)
    (hi : V*T = 1) (he : A = Tᴴ * diagonal (fun i => (d i : ℂ)) * T) :
    (∀ i, hA.eigenvalues i ≠ 0) ↔ ∀ i, d i ≠ 0 := by
  have hT : T.det ≠ 0 := by
    intro h
    have hDet := congrArg Matrix.det hi
    simp [Matrix.det_mul,h] at hDet
  have hAprod : A.det ≠ 0 ↔ ∀ i, hA.eigenvalues i ≠ 0 := by
    rw [hA.det_eq_prod_eigenvalues,Finset.prod_ne_zero_iff]
    simp
  rw [← hAprod,he,Matrix.det_mul,Matrix.det_mul,Matrix.det_diagonal]
  simp [hT,Finset.prod_ne_zero_iff]

/-- One nonzero Hermitian pivot contributes one direction of its sign.
The original matrix has no zero eigenvalue exactly when the Schur
remainder has no zero eigenvalue. -/
theorem hermitianPivot_inertia {A : Matrix (Option ι) (Option ι) ℂ}
    (hA : A.IsHermitian) (hp : hermitianPivotValue A ≠ 0) :
    let hS := hermitianPivotRemainder_isHermitian hA
    {i | hA.eigenvalues i < 0}.ncard =
        (if hermitianPivotValue A < 0 then 1 else 0) + {i | hS.eigenvalues i < 0}.ncard ∧
    {i | 0 < hA.eigenvalues i}.ncard =
        (if 0 < hermitianPivotValue A then 1 else 0) + {i | 0 < hS.eigenvalues i}.ncard ∧
    ((∀ i, hA.eigenvalues i ≠ 0) ↔ ∀ i, hS.eigenvalues i ≠ 0) := by
  intro hS
  let p := hermitianPivotValue A
  let U : Matrix ι ι ℂ := hS.eigenvectorUnitary
  let T := hermitianPivotTransform A
  let V := hermitianPivotShear (fun j => -(A none (some j)/(p:ℂ)))
  let W := hermitianPivotBlock 1 Uᴴ
  let X := hermitianPivotBlock 1 U
  let d (i : Option ι) : ℝ := i.elim p hS.eigenvalues
  have hVT : V*T = 1 := hermitianPivotShear_leftInverse _
  have hUU : U*Uᴴ = 1 := Unitary.coe_mul_star_self hS.eigenvectorUnitary
  have hXW : X*W = 1 := by
    change hermitianPivotBlock 1 U * hermitianPivotBlock 1 Uᴴ = _
    rw [hermitianPivotBlock_mul,hUU,one_mul,hermitianPivotBlock_one]
  have hD : hermitianPivotBlock (p:ℂ) (hermitianPivotRemainder A) =
      Wᴴ * diagonal (fun i => (d i : ℂ)) * W := by
    have hd : (fun i => (d i : ℂ)) = fun i : Option ι => i.elim (p:ℂ)
        (fun j => (hS.eigenvalues j : ℂ)) := by
      funext i
      cases i <;> rfl
    change _ = (hermitianPivotBlock 1 Uᴴ)ᴴ * diagonal (fun i => (d i : ℂ)) * hermitianPivotBlock 1 Uᴴ
    rw [hd,← hermitianPivotBlock_diagonal,hermitianPivotBlock_conjTranspose,conjTranspose_conjTranspose,
      map_one,hermitianPivotBlock_mul,hermitianPivotBlock_mul,one_mul,mul_one]
    exact congrArg (hermitianPivotBlock (p:ℂ)) hS.spectral_theorem
  have hi : (V*X)*(W*T) = 1 := by
    rw [Matrix.mul_assoc,← Matrix.mul_assoc X W T,hXW,Matrix.one_mul,hVT]
  have he : A = (W*T)ᴴ * diagonal (fun i => (d i : ℂ)) * (W*T) := by
    calc
      A = Tᴴ * hermitianPivotBlock (p:ℂ) (hermitianPivotRemainder A) * T := hermitianPivot_congruence hA hp
      _ = _ := by rw [hD,conjTranspose_mul]; simp only [Matrix.mul_assoc]
  obtain ⟨hn,hpos⟩ := hermitianDiagonal_congruence_counts hA (W*T) (V*X) d hi he
  have hz := hermitianDiagonal_congruence_nonzero hA (W*T) (V*X) d hi he
  refine ⟨hn.trans (ncard_option_elim_real p hS.eigenvalues (fun x => x < 0)),
    hpos.trans (ncard_option_elim_real p hS.eigenvalues (fun x => 0 < x)),hz.trans ?_⟩
  exact ⟨fun h j => h (some j),fun h j => by cases j with | none => exact hp | some j => exact h j⟩

end Finite

end PeriodicAcoustic.Class52
