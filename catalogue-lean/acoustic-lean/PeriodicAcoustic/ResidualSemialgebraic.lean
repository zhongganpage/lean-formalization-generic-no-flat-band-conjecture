import PeriodicAcoustic.ResidualCompleteness
import PeriodicAcoustic.ResidualFibreMultiplicity
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Analysis.Normed.Operator.NNNorm
import Mathlib.Tactic.DeriveFintype

/-! An explicit ordered-ring encoding of the fixed finite-section residual
conditions in Class 576. All quantified variables are real scalars, and
the polynomials may be constructed over a coefficient ring mapping into
the reals. -/

noncomputable section

open Set Matrix MvPolynomial
open scoped BigOperators

namespace PeriodicAcoustic.ResidualSemialgebraic

/-- Real variables for phase, energy, trial entries, and a test vector. -/
inductive Variable (F Y : Finset Index) where
  | phase : Fin 3 → Variable F Y
  | energy : Variable F Y
  | trialRe : F → Y → Variable F Y
  | trialIm : F → Y → Variable F Y
  | vectorRe : Y → Variable F Y
  | vectorIm : Y → Variable F Y
  deriving DecidableEq, Fintype

variable {F Y : Finset Index} {K : Type*} [CommRing K]

abbrev CoefficientTable (K : Type*) := Index → Fin 3 → Fin 3 → K

def coordinate (q : Phase) (s : ℝ) (uR uI : F → Y → ℝ) (xR xI : Y → ℝ) : Variable F Y → ℝ
  | .phase i => q i
  | .energy => s
  | .trialRe j n => uR j n
  | .trialIm j n => uI j n
  | .vectorRe n => xR n
  | .vectorIm n => xI n

def entry (c : CoefficientTable K) (m n : Index) : MvPolynomial (Variable F Y) K :=
  ∑ i, ∑ j, (C (m i : K) + X (.phase i))* C (c (m-n) i j) * (C (n j : K) + X (.phase j))

def shiftedRealEntry (c : CoefficientTable K) (m n : Index) : MvPolynomial (Variable F Y) K :=
  entry c m n - (if m=n then X .energy else 0)

def rowRe (cR cI : CoefficientTable K) (m : Index) (n : Y) : MvPolynomial (Variable F Y) K :=
  (∑ j : F, (shiftedRealEntry cR m j.1 * X (.trialRe j n) - entry cI m j.1 * X (.trialIm j n))) -
    C (if m=n.1 then 1 else 0)

def rowIm (cR cI : CoefficientTable K) (m : Index) (n : Y) : MvPolynomial (Variable F Y) K :=
  ∑ j : F, (shiftedRealEntry cR m j.1 * X (.trialIm j n) + entry cI m j.1 * X (.trialRe j n))

def outputRe (cR cI : CoefficientTable K) (m : Index) : MvPolynomial (Variable F Y) K :=
  ∑ n : Y, (rowRe cR cI m n * X (.vectorRe n) - rowIm cR cI m n * X (.vectorIm n))

def outputIm (cR cI : CoefficientTable K) (m : Index) : MvPolynomial (Variable F Y) K :=
  ∑ n : Y, (rowRe cR cI m n * X (.vectorIm n) + rowIm cR cI m n * X (.vectorRe n))

def vectorNormPolynomial : MvPolynomial (Variable F Y) K :=
  ∑ n : Y, (X (.vectorRe n)^2 + X (.vectorIm n)^2)

/-- The quadratic form of the comparison `η I - R*R`, with complex
coordinates split into real and imaginary parts. -/
def opMarginPolynomial (cR cI : CoefficientTable K) (η : K) (T : Finset Index) :
    MvPolynomial (Variable F Y) K :=
  C η * vectorNormPolynomial - ∑ m ∈ T, (outputRe cR cI m ^ 2 + outputIm cR cI m ^ 2)

def frobeniusPolynomial (cR cI : CoefficientTable K) (T : Finset Index) : MvPolynomial (Variable F Y) K :=
  ∑ n : Y, ∑ m ∈ T, (rowRe cR cI m n ^ 2 + rowIm cR cI m n ^ 2)

/-- The exact polynomial version of the normalized Frobenius test with
the energy-dependent threshold used for eventual section completeness. -/
def frobeniusMarginPolynomial (cR cI : CoefficientTable K) (weight : K) (T : Finset Index) :
    MvPolynomial (Variable F Y) K := C weight * (1 - frobeniusPolynomial cR cI T) - X .energy

def evaluation (μ : K →+* ℝ) (q : Phase) (s : ℝ) (uR uI : F → Y → ℝ) (xR xI : Y → ℝ) :
    MvPolynomial (Variable F Y) K →+* ℝ := MvPolynomial.eval₂Hom μ (coordinate q s uR uI xR xI)

def trialFromParts (uR uI : F → Y → ℝ) : Index → Index → ℂ := fun j n =>
  if hj : j ∈ F then if hn : n ∈ Y then ⟨uR ⟨j,hj⟩ ⟨n,hn⟩,uI ⟨j,hj⟩ ⟨n,hn⟩⟩ else 0 else 0

variable (μ : K →+* ℝ) (A : TrigTensor) (cR cI : CoefficientTable K)
  (hR : ∀ g i j, μ (cR g i j) = (A.coefficient g i j).re)
  (hI : ∀ g i j, μ (cI g i j) = (A.coefficient g i j).im)
  (q : Phase) (s : ℝ) (uR uI : F → Y → ℝ) (xR xI : Y → ℝ)

private theorem eval_entry (c : CoefficientTable K) (m n : Index) :
    evaluation μ q s uR uI xR xI (entry c m n) =
      ∑ i, ∑ j, ((m i : ℝ)+q i)*μ (c (m-n) i j)*((n j : ℝ)+q j) := by
  simp only [entry,map_sum,map_add,map_mul,evaluation,MvPolynomial.eval₂Hom_C,MvPolynomial.eval₂Hom_X',coordinate,map_intCast]

include hR in
private theorem eval_shiftedRealEntry (m n : Index) :
    evaluation μ q s uR uI xR xI (shiftedRealEntry cR m n) =
      (A.normalizedEntry q m n - (if m = n then (s : ℂ) else 0)).re := by
  rw [shiftedRealEntry,map_sub,eval_entry]
  by_cases h : m=n <;>
    simp [h,evaluation,coordinate,TrigTensor.normalizedEntry,normalizedMomentum, hR,
      Complex.mul_re,Complex.mul_im,Complex.re_sum]

include hI in
private theorem eval_entryIm (m n : Index) :
    evaluation μ q s uR uI xR xI (entry cI m n) =
      (A.normalizedEntry q m n - (if m=n then (s : ℂ) else 0)).im := by
  rw [eval_entry]
  by_cases h : m=n <;>
    simp [h,TrigTensor.normalizedEntry,normalizedMomentum,hI,Complex.mul_re,Complex.mul_im,Complex.im_sum]

include hR hI in
theorem eval_rowRe (m : Index) (n : Y) :
    evaluation μ q s uR uI xR xI (rowRe cR cI m n) =
      (A.residual q s F (trialFromParts uR uI) m n.1).re := by
  classical
  rw [rowRe, map_sub, map_sum]
  simp only [map_sub,map_mul,eval_shiftedRealEntry μ A cR hR,eval_entryIm μ A cI hI]
  simp only [TrigTensor.residual,Complex.sub_re,Complex.re_sum,Complex.mul_re]
  rw [← Finset.sum_coe_sort F]
  by_cases h : m=n.1 <;> simp [trialFromParts,evaluation,coordinate,h]

include hR hI in
theorem eval_rowIm (m : Index) (n : Y) :
    evaluation μ q s uR uI xR xI (rowIm cR cI m n) =
      (A.residual q s F (trialFromParts uR uI) m n.1).im := by
  classical
  rw [rowIm,map_sum]
  simp only [map_add,map_mul,eval_shiftedRealEntry μ A cR hR,eval_entryIm μ A cI hI]
  simp only [TrigTensor.residual,Complex.sub_im,Complex.im_sum,Complex.mul_im]
  rw [← Finset.sum_coe_sort F]
  have hc : (if m=n.1 then (1 : ℂ) else 0).im = 0 := by by_cases h : m=n.1 <;> simp [h]
  simp [trialFromParts,evaluation,coordinate,hc,mul_comm]

include hR hI in
theorem eval_frobeniusPolynomial (T : Finset Index) :
    evaluation μ q s uR uI xR xI (frobeniusPolynomial cR cI T) =
      ∑ n ∈ Y, ∑ m ∈ T, ‖A.residual q s F (trialFromParts uR uI) m n‖^2 := by
  simp only [frobeniusPolynomial,map_sum,map_add,map_pow,eval_rowRe μ A cR cI hR hI,
    eval_rowIm μ A cR cI hR hI,Complex.sq_norm,Complex.normSq_apply]
  simp only [pow_two]
  exact Finset.sum_coe_sort Y (fun n => ∑ m ∈ T, (
    (A.residual q s F (trialFromParts uR uI) m n).re*(A.residual q s F (trialFromParts uR uI) m n).re +
    (A.residual q s F (trialFromParts uR uI) m n).im*(A.residual q s F (trialFromParts uR uI) m n).im))

/-- The finite matrix of the residual, whose columns act on the observed
Fourier space and whose rows retain every required outgoing coefficient. -/
def finiteResidualOperator (A : TrigTensor) (q : Phase) (s : ℝ) (F Y T : Finset Index)
    (U : Index → Index → ℂ) : EuclideanSpace ℂ Y →L[ℂ] EuclideanSpace ℂ T :=
  (Matrix.toEuclideanLin (Matrix.of (fun m : T => fun n : Y => A.residual q s F U m.1 n.1))).toContinuousLinearMap

def vectorFromParts (xR xI : Y → ℝ) : EuclideanSpace ℂ Y :=
  WithLp.toLp 2 (fun j => (⟨xR j,xI j⟩ : ℂ))

theorem eval_vectorNormPolynomial :
    evaluation μ q s uR uI xR xI vectorNormPolynomial = ‖vectorFromParts xR xI‖^2 := by
  rw [EuclideanSpace.norm_sq_eq]
  simp only [vectorNormPolynomial,map_sum,map_add,map_pow,evaluation,MvPolynomial.eval₂Hom_X',
    coordinate,vectorFromParts,WithLp.ofLp_toLp,Complex.sq_norm,Complex.normSq_apply]
  simp only [pow_two]

include hR hI in
private theorem eval_outputRe (m : Index) :
    evaluation μ q s uR uI xR xI (outputRe cR cI m) =
      (∑ n : Y, A.residual q s F (trialFromParts uR uI) m n.1 * (⟨xR n,xI n⟩ : ℂ)).re := by
  simp only [outputRe,map_sum,map_sub,map_mul,eval_rowRe μ A cR cI hR hI,
    eval_rowIm μ A cR cI hR hI,Complex.re_sum,Complex.mul_re]
  simp [evaluation,coordinate]

include hR hI in
private theorem eval_outputIm (m : Index) :
    evaluation μ q s uR uI xR xI (outputIm cR cI m) =
      (∑ n : Y, A.residual q s F (trialFromParts uR uI) m n.1 * (⟨xR n,xI n⟩ : ℂ)).im := by
  simp only [outputIm,map_sum,map_add,map_mul,eval_rowRe μ A cR cI hR hI,
    eval_rowIm μ A cR cI hR hI,Complex.im_sum,Complex.mul_im]
  simp [evaluation,coordinate,mul_comm]

theorem finiteResidualOperator_apply (T : Finset Index) (U : Index → Index → ℂ)
    (x : EuclideanSpace ℂ Y) (m : T) :
    finiteResidualOperator A q s F Y T U x m = ∑ n : Y, A.residual q s F U m.1 n.1 * x n := rfl

include hR hI in
theorem eval_opMarginPolynomial (η : K) (T : Finset Index) :
    evaluation μ q s uR uI xR xI (opMarginPolynomial cR cI η T) =
      μ η * ‖vectorFromParts xR xI‖^2 -
        ‖finiteResidualOperator A q s F Y T (trialFromParts uR uI) (vectorFromParts xR xI)‖^2 := by
  classical
  rw [opMarginPolynomial,map_sub,map_mul,map_sum,eval_vectorNormPolynomial]
  have hC : evaluation μ q s uR uI xR xI (C η) = μ η := by simp [evaluation]
  rw [hC,EuclideanSpace.norm_sq_eq (finiteResidualOperator A q s F Y T (trialFromParts uR uI) (vectorFromParts xR xI))]
  simp only [map_add,map_pow,eval_outputRe μ A cR cI hR hI,eval_outputIm μ A cR cI hR hI,
    finiteResidualOperator_apply,vectorFromParts,Complex.sq_norm,Complex.normSq_apply]
  congr 1
  symm
  simpa only [Complex.normSq_apply,pow_two] using Finset.sum_coe_sort T (fun m =>
    Complex.normSq (∑ n : Y, A.residual q s F (trialFromParts uR uI) m n.1 * (⟨xR n,xI n⟩ : ℂ)))

private theorem vectorFromParts_re_im (x : EuclideanSpace ℂ Y) :
    vectorFromParts (fun j => (x j).re) (fun j => (x j).im) = x := by
  ext j
  rfl

private theorem opNorm_lt_sqrt_iff_unit (T : Finset Index) (R : EuclideanSpace ℂ Y →L[ℂ] EuclideanSpace ℂ T)
    {η : ℝ} (hη : 0 < η) : ‖R‖ < Real.sqrt η ↔ ∀ x : EuclideanSpace ℂ Y, ‖x‖^2 = 1 → ‖R x‖^2 < η := by
  constructor
  · intro h x hx
    have hx' : ‖x‖ = 1 := by nlinarith only [norm_nonneg x,hx]
    have ha : ‖R x‖ < Real.sqrt η := (by simpa only [hx',mul_one] using R.le_opNorm x : ‖R x‖ ≤ ‖R‖).trans_lt h
    have hs := (sq_lt_sq₀ (norm_nonneg _) (Real.sqrt_nonneg _)).mpr ha
    simpa only [Real.sq_sqrt hη.le] using hs
  · intro h
    by_cases hne : (Metric.sphere (0 : EuclideanSpace ℂ Y) 1).Nonempty
    · obtain ⟨x,hx,hmax⟩ := (isCompact_sphere (0 : EuclideanSpace ℂ Y) 1).exists_isMaxOn hne
        (R.continuous.norm.continuousOn)
      have hx' : ‖x‖^2 = 1 := by rw [mem_sphere_zero_iff_norm.mp hx]; norm_num
      have hlt : ‖R x‖ < Real.sqrt η := (sq_lt_sq₀ (norm_nonneg _) (Real.sqrt_nonneg _)).mp
        (by simpa only [Real.sq_sqrt hη.le] using h x hx')
      have hupper : ∀ z ∈ (fun p : EuclideanSpace ℂ Y => ‖R p‖) '' Metric.sphere 0 1, z ≤ ‖R x‖ := by
        rintro _ ⟨p,hp,rfl⟩
        exact hmax hp
      rw [← R.sSup_sphere_eq_norm]
      exact (csSup_le (hne.image _) hupper).trans_lt hlt
    · rw [← R.sSup_sphere_eq_norm,Set.not_nonempty_iff_eq_empty.mp hne,Set.image_empty,Real.sSup_empty]
      exact Real.sqrt_pos.mpr hη

include hR hI in
/-- Exact operator-norm test expressed solely through real polynomial
inequalities. The universal test vectors are split into finite pairs of
real coordinate lists, and their squared norm is the unit equation. -/
theorem strictOperatorResidual_iff_polynomials (η : K) (hη : 0 < μ η) (T : Finset Index) :
    ‖finiteResidualOperator A q s F Y T (trialFromParts uR uI)‖ < Real.sqrt (μ η) ↔
      ∀ xR xI : Y → ℝ,
        evaluation μ q s uR uI xR xI vectorNormPolynomial = 1 →
        0 < evaluation μ q s uR uI xR xI (opMarginPolynomial cR cI η T) := by
  rw [opNorm_lt_sqrt_iff_unit _ _ hη]
  constructor
  · intro h xR xI hx
    rw [eval_vectorNormPolynomial] at hx
    rw [eval_opMarginPolynomial μ A cR cI hR hI, hx, mul_one, sub_pos]
    exact h _ hx
  · intro h x hx
    let xR (j : Y) := (x j).re
    let xI (j : Y) := (x j).im
    have hx' : vectorFromParts xR xI = x := vectorFromParts_re_im x
    have hx'' : evaluation μ q s uR uI xR xI vectorNormPolynomial = 1 := by rw [eval_vectorNormPolynomial,hx',hx]
    have hm := h xR xI hx''
    rwa [eval_opMarginPolynomial μ A cR cI hR hI,hx',hx,mul_one,sub_pos] at hm

def phaseLowerPolynomial (j : Fin 3) : MvPolynomial (Variable F Y) K := 2*X (.phase j)+1

def phaseUpperPolynomial (j : Fin 3) : MvPolynomial (Variable F Y) K := 1-2*X (.phase j)

/-- The six closed cube inequalities, expressed with integer coefficients. -/
def phaseFormula (μ : K →+* ℝ) (q : Phase) (s : ℝ) (uR uI : F → Y → ℝ) : Prop :=
  ∀ j, 0 ≤ evaluation μ q s uR uI (fun _ => 0) (fun _ => 0) (phaseLowerPolynomial j) ∧
       0 ≤ evaluation μ q s uR uI (fun _ => 0) (fun _ => 0) (phaseUpperPolynomial j)

theorem phaseFormula_iff : phaseFormula μ q s uR uI ↔ ∀ j, |q j| ≤ 1/2 := by
  unfold phaseFormula
  simp only [phaseLowerPolynomial,phaseUpperPolynomial,map_add,map_mul,map_sub,map_one,map_ofNat,
    evaluation, MvPolynomial.eval₂Hom_X', coordinate, abs_le]
  exact ⟨fun h j => ⟨by linarith only [(h j).1],by linarith only [(h j).2]⟩,
    fun h j => ⟨by linarith only [(h j).1],by linarith only [(h j).2]⟩⟩

/-- A fixed-section ordered-ring sentence for the closed energy window.
It contains only scalar quantification, polynomial equality and polynomial
inequalities. Phase and trial lists are finite. -/
def operatorWindowFormula (μ : K →+* ℝ) (cR cI : CoefficientTable K) (η lo hi : K) (T : Finset Index) : Prop :=
  ∀ s ∈ Icc (μ lo) (μ hi), ∃ (q : Phase) (uR uI : F → Y → ℝ),
    phaseFormula μ q s uR uI ∧ ∀ xR xI : Y → ℝ,
      evaluation μ q s uR uI xR xI vectorNormPolynomial = 1 →
      0 < evaluation μ q s uR uI xR xI (opMarginPolynomial cR cI η T)

include hR hI in
theorem operatorWindowFormula_iff (η lo hi : K) (hη : 0 < μ η) (T : Finset Index) :
    operatorWindowFormula (F := F) (Y := Y) μ cR cI η lo hi T ↔
      ∀ s ∈ Icc (μ lo) (μ hi), ∃ (q : Phase) (uR uI : F → Y → ℝ),
        (∀ j, |q j| ≤ 1/2) ∧ ‖finiteResidualOperator A q s F Y T (trialFromParts uR uI)‖ < Real.sqrt (μ η) := by
  simp only [operatorWindowFormula, phaseFormula_iff, strictOperatorResidual_iff_polynomials μ A cR cI hR hI, hη]

/-- The fixed-section Frobenius alternative needs no universally quantified
test vector. The section is still required to cover the full closed window. -/
def frobeniusWindowFormula (μ : K →+* ℝ) (cR cI : CoefficientTable K) (weight lo hi : K) (T : Finset Index) : Prop :=
  ∀ s ∈ Icc (μ lo) (μ hi), ∃ (q : Phase) (uR uI : F → Y → ℝ),
    phaseFormula μ q s uR uI ∧
    0 < evaluation μ q s uR uI (fun _ => 0) (fun _ => 0) (frobeniusMarginPolynomial cR cI weight T)

include hR hI in
theorem eval_frobeniusMarginPolynomial (w : K) (T : Finset Index) :
    evaluation μ q s uR uI xR xI (frobeniusMarginPolynomial cR cI w T) =
      μ w * (1 - ∑ n ∈ Y, ∑ m ∈ T, ‖A.residual q s F (trialFromParts uR uI) m n‖^2) - s := by
  unfold frobeniusMarginPolynomial
  rw [map_sub,map_mul,map_sub,map_one,eval_frobeniusPolynomial μ A cR cI hR hI]
  simp [evaluation,coordinate]

private theorem residual_trialFromParts_re_im (U : Index → Index → ℂ) (m n : Index) (hn : n ∈ Y) :
    A.residual q s F (trialFromParts (fun (j : F) (i : Y) => (U j.1 i.1).re)
      (fun j i => (U j.1 i.1).im)) m n = A.residual q s F U m n := by
  unfold TrigTensor.residual
  congr 1
  apply Finset.sum_congr rfl
  intro j hj
  simp [trialFromParts,hj,hn]

include hR hI in
theorem frobeniusWindowFormula_iff (a : ℝ) (P : ℕ) (w lo hi : K) (hw : μ w = a*((P : ℝ)+1/2)^2) :
    frobeniusWindowFormula (F := F) (Y := modeCube P) μ cR cI w lo hi (A.residualRows (modeCube P) F) ↔
      ∀ s ∈ Icc (μ lo) (μ hi), ∃ (q : Phase) (U : Index → Index → ℂ),
        (∀ j, |q j| ≤ 1/2) ∧ A.strictResidualTest q s a P F U := by
  constructor
  · intro h s hs
    obtain ⟨q,uR,uI,hq,hpass⟩ := h s hs
    refine ⟨q,trialFromParts uR uI,(phaseFormula_iff μ q s uR uI).mp hq,?_⟩
    rw [eval_frobeniusMarginPolynomial μ A cR cI hR hI,hw,sub_pos] at hpass
    exact hpass
  · intro h s hs
    obtain ⟨q,U,hq,hpass⟩ := h s hs
    let uR (j : F) (n : modeCube P) := (U j.1 n.1).re
    let uI (j : F) (n : modeCube P) := (U j.1 n.1).im
    refine ⟨q,uR,uI,(phaseFormula_iff μ q s uR uI).mpr hq,?_⟩
    rw [eval_frobeniusMarginPolynomial μ A cR cI hR hI,hw,sub_pos]
    have hEq : (∑ n ∈ modeCube P, ∑ m ∈ A.residualRows (modeCube P) F,
        ‖A.residual q s F (trialFromParts uR uI) m n‖^2) =
        ∑ n ∈ modeCube P, ∑ m ∈ A.residualRows (modeCube P) F, ‖A.residual q s F U m n‖^2 := by
      apply Finset.sum_congr rfl
      intro n hn
      apply Finset.sum_congr rfl
      intro m _
      rw [residual_trialFromParts_re_im A q s U m n hn]
    rw [hEq]
    exact hpass

include hR hI in
/-- Eventual success of an explicit sequence of fixed-section polynomial
sentences is equivalent to omission of every flat energy in the closed
window. This establishes the input to real-algebraic decision, with no
quantifier-elimination oracle in the theorem. -/
theorem noFlatOn_iff_exists_frobeniusWindowFormula (a : ℝ) (P : ℕ) (w lo hi : K)
    (hw : μ w = a*((P : ℝ)+1/2)^2) (ha : 0 < a) (hell : RealElliptic A.field a)
    (hreserve : ∀ s ∈ Icc (μ lo) (μ hi), s < μ w) :
    NoFlatOn A.field ((fun s : ℝ => 4*Real.pi^2*s) '' Icc (μ lo) (μ hi)) ↔
      ∃ J₀ ≥ P, ∀ J ≥ J₀, frobeniusWindowFormula (F := modeCube J) (Y := modeCube P) μ cR cI w lo hi
        (A.residualRows (modeCube P) (modeCube J)) := by
  constructor
  · intro h
    obtain ⟨J₀,hJ₀,V,q,U,hpass⟩ := (A.noFlatOn_iff_finite_rational_phase_panel a P (Icc (μ lo) (μ hi))
      ha hell isCompact_Icc (by simpa only [hw] using hreserve)).mp h
    refine ⟨J₀,hJ₀,fun J hJ => (frobeniusWindowFormula_iff (F := modeCube J) μ A cR cI hR hI a P w lo hi hw).mpr ?_⟩
    intro s hs
    obtain ⟨i,_,hq,hp⟩ := hpass J hJ s hs
    exact ⟨fun j => (q i j : ℝ),U i,hq,hp⟩
  · rintro ⟨J₀,_,hc⟩ E ⟨s,hs,rfl⟩
    have hh := (frobeniusWindowFormula_iff (F := modeCube J₀) μ A cR cI hR hI a P w lo hi hw).mp (hc J₀ le_rfl)
    obtain ⟨q,U,hq,hpass⟩ := hh s hs
    exact ⟨physicalPhase q,A.omitted_of_residual q s a P (modeCube J₀) _ U ha hell hq (Finset.Subset.refl _) hpass⟩

end PeriodicAcoustic.ResidualSemialgebraic
