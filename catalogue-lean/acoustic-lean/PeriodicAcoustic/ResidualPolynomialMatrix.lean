import PeriodicAcoustic.ResidualPolynomialEquivalence
import PeriodicAcoustic.ResidualPolynomialGram
import PeriodicAcoustic.ResidualPolynomialBasis

/-! The single finite Hermitian matrix at each degree in Class 576.
Its coordinates comprise the scalar multiplier and the finite trial
columns, each in the monomial basis of bounded total degree. -/

noncomputable section

open Set MeasureTheory Matrix
open scoped BigOperators Matrix ComplexOrder

namespace PeriodicAcoustic
namespace ResidualPolynomialSection

/-- The scalar multiplier occupies the `none` slot. Each other slot
belongs to one trial row and observation column. -/
abbrev Slot (K D : ℕ) := Option (↥(modeCube D) × ↥(modeCube K))

abbrev Coordinate (K D : ℕ) := Slot K D × ↥(phaseExponents D)

def slotBasis {K D : ℕ} (slot : Slot K D) (c : Coordinate K D) : ResidualPhasePolynomial :=
  if c.1 = slot then MvPolynomial.monomial c.2.val 1 else 0

def trialBasis (K D : ℕ) (j n : Index) (c : Coordinate K D) : ResidualPhasePolynomial :=
  if hj : j ∈ modeCube D then
    if hn : n ∈ modeCube K then slotBasis (some (⟨j,hj⟩,⟨n,hn⟩)) c else 0
  else 0

theorem linearCombination_slotBasis {K D : ℕ} (x : Coordinate K D → ℂ) (s : Slot K D) :
    PhasePolynomialGram.linearCombination x (slotBasis s) =
      phasePolynomialSynthesis D (fun ν => x (s,ν)) := by
  classical
  unfold PhasePolynomialGram.linearCombination
  rw [Fintype.sum_prod_type]
  calc
    _ = ∑ z : Slot K D, if z = s then phasePolynomialSynthesis D (fun ν => x (z,ν)) else 0 := by
      apply Finset.sum_congr rfl
      intro z _
      by_cases hz : z = s
      · simp [slotBasis,hz,phasePolynomialSynthesis,MvPolynomial.C_mul_monomial]
      · simp [slotBasis,hz]
    _ = _ := by simp

def multiplier {K D : ℕ} (x : Coordinate K D → ℂ) : ResidualPhasePolynomial :=
  PhasePolynomialGram.linearCombination x (slotBasis none)

def trial {K D : ℕ} (x : Coordinate K D → ℂ) (j n : Index) : ResidualPhasePolynomial :=
  PhasePolynomialGram.linearCombination x (trialBasis K D j n)

set_option maxHeartbeats 1200000 in
theorem trial_eq_synthesis {K D : ℕ} (x : Coordinate K D → ℂ)
    {j n : Index} (hj : j ∈ modeCube D) (hn : n ∈ modeCube K) :
    trial x j n = phasePolynomialSynthesis D (fun ν => x (some (⟨j,hj⟩,⟨n,hn⟩),ν)) := by
  have hb : trialBasis K D j n = slotBasis (some (⟨j,hj⟩,⟨n,hn⟩)) := by
    funext c
    unfold trialBasis
    rw [dite_eq_left hj, dite_eq_left hn]
  rw [trial,hb,linearCombination_slotBasis]

def coefficients {K D : ℕ} (p : ResidualPhasePolynomial)
    (v : Index → Index → ResidualPhasePolynomial) (c : Coordinate K D) : ℂ :=
  (c.1.elim p (fun jn => v jn.1.val jn.2.val)).coeff c.2.val

theorem multiplier_coefficients {K D : ℕ} (p : ResidualPhasePolynomial) (hp : p.totalDegree ≤ D)
    (v : Index → Index → ResidualPhasePolynomial) : multiplier (coefficients (K := K) (D := D) p v) = p := by
  rw [multiplier,linearCombination_slotBasis]
  exact phasePolynomialSynthesis_coeff_reconstruct p hp

theorem trial_coefficients {K D : ℕ} (p : ResidualPhasePolynomial)
    (v : Index → Index → ResidualPhasePolynomial)
    {j n : Index} (hj : j ∈ modeCube D) (hn : n ∈ modeCube K) (hv : (v j n).totalDegree ≤ D) :
    trial (coefficients (K := K) (D := D) p v) j n = v j n := by
  rw [trial_eq_synthesis _ hj hn]
  exact phasePolynomialSynthesis_coeff_reconstruct (v j n) hv

abbrev Row (A : TrigTensor) (K D : ℕ) :=
  ↥(modeCube K) × ↥(A.residualRows (modeCube K) (modeCube D))

def rowBasis (A : TrigTensor) (s : ℝ) (K D : ℕ) (r : Row A K D)
    (c : Coordinate K D) : ResidualPhasePolynomial :=
  A.residualPolynomialRow s (modeCube D) (slotBasis none c)
    (fun j n => trialBasis K D j n c) r.2.val r.1.val

theorem linearCombination_rowBasis (A : TrigTensor) (s : ℝ) {K D : ℕ}
    (r : Row A K D) (x : Coordinate K D → ℂ) :
    PhasePolynomialGram.linearCombination x (rowBasis A s K D r) =
      A.residualPolynomialRow s (modeCube D) (multiplier x) (trial x) r.2.val r.1.val :=
  PhasePolynomialGram.linearCombination_residualPolynomialRow A s _ _ _ x _
    (fun c j n => trialBasis K D j n c)

end ResidualPolynomialSection

open ResidualPolynomialSection

/-- Exact Hermitian matrix of the degree-D polynomial residual form. Every
entry is a finite polynomial coefficient sum with rational weights. -/
def TrigTensor.residualPolynomialMatrix (A : TrigTensor) (s η : ℝ) (K D : ℕ) :
    Matrix (Coordinate K D) (Coordinate K D) ℂ :=
  PhasePolynomialGram.contrastMatrix (rowBasis A s K D) (slotBasis none) η

theorem TrigTensor.residualPolynomialMatrix_isHermitian (A : TrigTensor) (s η : ℝ) (K D : ℕ) :
    (A.residualPolynomialMatrix s η K D).IsHermitian :=
  PhasePolynomialGram.contrastMatrix_isHermitian _ _ _

theorem TrigTensor.residualPolynomialMatrix_quadratic (A : TrigTensor) (s η : ℝ) {K D : ℕ}
    (x : Coordinate K D → ℂ) :
    star x ⬝ᵥ (A.residualPolynomialMatrix s η K D *ᵥ x) =
      (A.residualPolynomialForm s η K D (multiplier x) (trial x) : ℂ) := by
  rw [TrigTensor.residualPolynomialMatrix, PhasePolynomialGram.dotProduct_contrastMatrix]
  congr 1
  unfold TrigTensor.residualPolynomialForm
  apply integral_congr_ae
  refine ae_of_all _ (fun q => ?_)
  simp only [linearCombination_rowBasis, Fintype.sum_prod_type, TrigTensor.residualPolynomialIntegrand,
    multiplier]
  let f (n m : Index) :=
    ‖phasePolynomialEval q (A.residualPolynomialRow s (modeCube D) (multiplier x) (trial x) m n)‖^2
  let Y := modeCube K
  let Z := A.residualRows Y (modeCube D)
  have hsum : (∑ n : Y, ∑ m : Z, f n.val m.val) = ∑ n ∈ Y, ∑ m ∈ Z, f n m := by
    calc
      _ = ∑ n : Y, ∑ m ∈ Z, f n.val m :=
        Finset.sum_congr rfl (fun n _ => Finset.sum_coe_sort Z (f n.val))
      _ = _ := Finset.sum_coe_sort Y (fun n => ∑ m ∈ Z, f n m)
  exact congrArg (fun z => z-η*‖phasePolynomialEval q (multiplier x)‖^2) hsum

set_option maxHeartbeats 1200000 in
private theorem residualPolynomialForm_congr (A : TrigTensor) (s η : ℝ) (K D : ℕ)
    (p : ResidualPhasePolynomial) {v w : Index → Index → ResidualPhasePolynomial}
    (h : ∀ j ∈ modeCube D, ∀ n ∈ modeCube K, v j n = w j n) :
    A.residualPolynomialForm s η K D p v = A.residualPolynomialForm s η K D p w := by
  unfold TrigTensor.residualPolynomialForm
  apply integral_congr_ae
  refine ae_of_all _ (fun q => ?_)
  have hrows :
      (∑ n ∈ modeCube K, ∑ m ∈ A.residualRows (modeCube K) (modeCube D),
        ‖phasePolynomialEval q (A.residualPolynomialRow s (modeCube D) p v m n)‖^2) =
      ∑ n ∈ modeCube K, ∑ m ∈ A.residualRows (modeCube K) (modeCube D),
        ‖phasePolynomialEval q (A.residualPolynomialRow s (modeCube D) p w m n)‖^2 := by
    apply Finset.sum_congr rfl
    intro n hn
    apply Finset.sum_congr rfl
    intro m _
    have hr : A.residualPolynomialRow s (modeCube D) p v m n =
        A.residualPolynomialRow s (modeCube D) p w m n := by
      unfold TrigTensor.residualPolynomialRow
      refine congrArg (fun z => _ - z) (Finset.sum_congr rfl fun j hj => ?_)
      rw [h j hj n hn]
    rw [hr]
  exact congrArg (fun z => z - η*‖phasePolynomialEval q p‖^2) hrows

/-- Matrix positive semidefiniteness is equivalent to testing all of the
degree-limited polynomial multiplier and trial columns. -/
theorem TrigTensor.residualPolynomialMatrix_posSemidef_iff (A : TrigTensor) (s η : ℝ) (K D : ℕ) :
    (A.residualPolynomialMatrix s η K D).PosSemidef ↔ A.residualPolynomialPSD s η K D := by
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  constructor
  · rintro ⟨_,h⟩ p v hp hv
    let x := coefficients (K := K) (D := D) p v
    have hn := h x
    rw [A.residualPolynomialMatrix_quadratic,
      multiplier_coefficients p hp v,
      residualPolynomialForm_congr A s η K D p (fun j hj n hn => trial_coefficients p v hj hn (hv j hj n hn))] at hn
    exact RCLike.ofReal_nonneg.mp hn
  · intro h
    refine ⟨A.residualPolynomialMatrix_isHermitian s η K D,fun x => ?_⟩
    rw [A.residualPolynomialMatrix_quadratic]
    apply RCLike.ofReal_nonneg.mpr
    refine h (multiplier x) (trial x) ?_ (fun j hj n hn => ?_)
    · rw [multiplier,linearCombination_slotBasis]
      exact phasePolynomialSynthesis_totalDegree_le _ _
    · rw [trial_eq_synthesis x hj hn]
      exact phasePolynomialSynthesis_totalDegree_le _ _

/-- The actual flat-band condition is equivalent to positive
semidefiniteness of one explicit finite matrix per degree. -/
theorem TrigTensor.flat_iff_residualPolynomialMatrix_posSemidef_all
    (A : TrigTensor) (s a B : ℝ) (K : ℕ) (ha : 0 < a) (hell : RealElliptic A.field a)
    (hsB : s ≤ B) (hreserve : 0 < polynomialMassReserve a B K) :
    Flat A.field (4*Real.pi^2*s) ↔
      ∀ D ≥ K, (A.residualPolynomialMatrix s (polynomialMassReserve a B K) K D).PosSemidef := by
  simpa only [A.residualPolynomialMatrix_posSemidef_iff] using
    A.flat_iff_residualPolynomialPSD_all s a B K ha hell hsB hreserve

end PeriodicAcoustic
