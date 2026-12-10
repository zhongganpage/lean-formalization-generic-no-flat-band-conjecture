import PeriodicAcoustic.ResidualCompleteness
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Analysis.Normed.Module.RCLike.Real
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-! The phase-integrated polynomial test of Class 576. Its input is finite
polynomial data and it uses exactly the outgoing Fourier rows of each trial. -/

noncomputable section

open Set MeasureTheory MvPolynomial
open scoped BigOperators

namespace PeriodicAcoustic

/-- The closed Brillouin cube in normalized phase coordinates. -/
def residualPhaseCube : Set Phase := Metric.closedBall 0 (1/2)

theorem mem_residualPhaseCube (q : Phase) :
    q ∈ residualPhaseCube ↔ ∀ j, |q j| ≤ 1/2 := by
  rw [residualPhaseCube, Metric.mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg (by norm_num)]
  simp [Real.norm_eq_abs]

theorem residualPhaseCube_isCompact : IsCompact residualPhaseCube := isCompact_closedBall _ _

theorem residualPhaseCube_subset_closure_interior :
    residualPhaseCube ⊆ closure (interior residualPhaseCube) := by
  have h : Metric.ball (0 : Phase) (1/2) ⊆ interior residualPhaseCube :=
    interior_maximal Metric.ball_subset_closedBall Metric.isOpen_ball
  calc
    residualPhaseCube = closure (Metric.ball 0 (1/2)) := (closure_ball _ (by norm_num)).symm
    _ ⊆ closure (interior residualPhaseCube) := closure_mono h

abbrev ResidualPhasePolynomial := MvPolynomial (Fin 3) ℂ

/-- Evaluation of a complex coefficient polynomial on real phase variables. -/
def phasePolynomialEval (q : Phase) (p : ResidualPhasePolynomial) : ℂ :=
  MvPolynomial.eval (fun i => (q i : ℂ)) p

/-- The dimensionless Fourier entry as a polynomial in the normalized phase. -/
def TrigTensor.normalizedEntryPolynomial (A : TrigTensor) (m n : Index) : ResidualPhasePolynomial :=
  ∑ i, ∑ j, (MvPolynomial.C ((m i : ℤ) : ℂ) + MvPolynomial.X i) *
    MvPolynomial.C (A.coefficient (m-n) i j) * (MvPolynomial.C ((n j : ℤ) : ℂ) + MvPolynomial.X j)

theorem TrigTensor.eval_normalizedEntryPolynomial (A : TrigTensor) (q : Phase) (m n : Index) :
    phasePolynomialEval q (A.normalizedEntryPolynomial m n) = A.normalizedEntry q m n := by
  simp [phasePolynomialEval, normalizedEntryPolynomial, normalizedEntry, normalizedMomentum]

theorem TrigTensor.totalDegree_normalizedEntryPolynomial_le_two (A : TrigTensor) (m n : Index) :
    (A.normalizedEntryPolynomial m n).totalDegree ≤ 2 := by
  have hlinear (i : Fin 3) (c : ℂ) :
      ((MvPolynomial.C c + MvPolynomial.X i : ResidualPhasePolynomial)).totalDegree ≤ 1 := by
    refine (MvPolynomial.totalDegree_add _ _).trans ?_
    simp [MvPolynomial.totalDegree_C, MvPolynomial.totalDegree_X]
  unfold TrigTensor.normalizedEntryPolynomial
  refine MvPolynomial.totalDegree_finsetSum_le (fun i _ => ?_)
  refine MvPolynomial.totalDegree_finsetSum_le (fun j _ => ?_)
  refine (MvPolynomial.totalDegree_mul _ _).trans ?_
  exact add_le_add ((MvPolynomial.totalDegree_mul _ _).trans
    (by simpa only [MvPolynomial.totalDegree_C,add_zero] using hlinear i (m i))) (hlinear j (n j))

/-- The polynomial row of `p e_n - (H_q-s) I_F v_n`. -/
def TrigTensor.residualPolynomialRow (A : TrigTensor) (s : ℝ) (F : Finset Index)
    (p : ResidualPhasePolynomial) (v : Index → Index → ResidualPhasePolynomial)
    (m n : Index) : ResidualPhasePolynomial :=
  MvPolynomial.C (if m = n then 1 else 0) * p - ∑ j ∈ F,
    (A.normalizedEntryPolynomial m j - MvPolynomial.C (if m = j then (s : ℂ) else 0)) * v j n

theorem TrigTensor.eval_residualPolynomialRow (A : TrigTensor) (s : ℝ) (F : Finset Index)
    (p : ResidualPhasePolynomial) (v : Index → Index → ResidualPhasePolynomial)
    (q : Phase) (m n : Index) :
    phasePolynomialEval q (A.residualPolynomialRow s F p v m n) =
      (if m = n then 1 else 0) * phasePolynomialEval q p -
        ∑ j ∈ F, (A.normalizedEntry q m j - (if m = j then (s : ℂ) else 0)) *
          phasePolynomialEval q (v j n) := by
  have hEntry := A.eval_normalizedEntryPolynomial q
  unfold phasePolynomialEval at hEntry ⊢
  by_cases h : m = n <;> simp [TrigTensor.residualPolynomialRow,hEntry,h]

def TrigTensor.residualFrobeniusSq (A : TrigTensor) (q : Phase) (s : ℝ) (K : ℕ)
    (F : Finset Index) (U : Index → Index → ℂ) : ℝ :=
  ∑ n ∈ modeCube K, ∑ m ∈ A.residualRows (modeCube K) F, ‖A.residual q s F U m n‖^2

theorem TrigTensor.continuous_residualFrobeniusSq (A : TrigTensor) (s : ℝ) (K : ℕ)
    (F : Finset Index) (U : Index → Index → ℂ) :
    Continuous (fun q => A.residualFrobeniusSq q s K F U) := by
  apply continuous_finsetSum
  intro n _
  apply continuous_finsetSum
  intro m _
  exact ((A.continuous_residual_phase_energy F U m n).comp
    (continuous_id.prodMk continuous_const)).norm.pow 2

/-- The mass reserve valid uniformly for energies bounded by `B`. -/
def polynomialMassReserve (a B : ℝ) (K : ℕ) : ℝ := 1-B/(a*((K : ℝ)+1/2)^2)

def TrigTensor.residualPolynomialIntegrand (A : TrigTensor) (s η : ℝ) (K : ℕ) (F : Finset Index)
    (p : ResidualPhasePolynomial) (v : Index → Index → ResidualPhasePolynomial) (q : Phase) : ℝ :=
  (∑ n ∈ modeCube K, ∑ m ∈ A.residualRows (modeCube K) F,
    ‖phasePolynomialEval q (A.residualPolynomialRow s F p v m n)‖^2) - η*‖phasePolynomialEval q p‖^2

/-- The integrated quadratic form in Class 576 with its two terms combined
under the integral. -/
def TrigTensor.residualPolynomialForm (A : TrigTensor) (s η : ℝ) (K D : ℕ)
    (p : ResidualPhasePolynomial) (v : Index → Index → ResidualPhasePolynomial) : ℝ :=
  ∫ q in residualPhaseCube, A.residualPolynomialIntegrand s η K (modeCube D) p v q

/-- Nonnegativity of the integrated form on the finite degree-D trial
space, with the same degree cap for the multiplier and all trial columns. -/
def TrigTensor.residualPolynomialPSD (A : TrigTensor) (s η : ℝ) (K D : ℕ) : Prop :=
  ∀ (p : ResidualPhasePolynomial) (v : Index → Index → ResidualPhasePolynomial),
    p.totalDegree ≤ D →
    (∀ j ∈ modeCube D, ∀ n ∈ modeCube K, (v j n).totalDegree ≤ D) →
    0 ≤ A.residualPolynomialForm s η K D p v

theorem TrigTensor.residualPolynomialIntegrand_scaled (A : TrigTensor) (s η : ℝ) (K : ℕ)
    (F : Finset Index) (p : ResidualPhasePolynomial) (v : Index → Index → ResidualPhasePolynomial)
    (q : Phase) (U : Index → Index → ℂ)
    (hv : ∀ j ∈ F, ∀ n ∈ modeCube K,
      phasePolynomialEval q (v j n) = phasePolynomialEval q p * U j n) :
    A.residualPolynomialIntegrand s η K F p v q =
      ‖phasePolynomialEval q p‖^2*(A.residualFrobeniusSq q s K F U - η) := by
  let c := phasePolynomialEval q p
  have hrow (m n : Index) (hn : n ∈ modeCube K) :
      phasePolynomialEval q (A.residualPolynomialRow s F p v m n) =
        -(c*A.residual q s F U m n) := by
    rw [A.eval_residualPolynomialRow, TrigTensor.residual]
    have hsum : (∑ j ∈ F, (A.normalizedEntry q m j - (if m = j then (s : ℂ) else 0)) *
        phasePolynomialEval q (v j n)) =
        c * ∑ j ∈ F, (A.normalizedEntry q m j - (if m = j then (s : ℂ) else 0)) * U j n := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl (fun j hj => by rw [hv j hj n hn]; change _ = c*_; ring)
    rw [hsum]
    change _ - c*_ = _
    ring
  unfold TrigTensor.residualPolynomialIntegrand TrigTensor.residualFrobeniusSq
  have hsum : (∑ n ∈ modeCube K, ∑ m ∈ A.residualRows (modeCube K) F,
      ‖phasePolynomialEval q (A.residualPolynomialRow s F p v m n)‖^2) =
      ‖c‖^2 * ∑ n ∈ modeCube K, ∑ m ∈ A.residualRows (modeCube K) F, ‖A.residual q s F U m n‖^2 := by
    simp_rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro n hn
    apply Finset.sum_congr rfl
    intro m _
    rw [hrow m n hn, norm_neg, norm_mul, mul_pow]
  rw [hsum]
  change _ - η*‖c‖^2 = _
  ring

/-- For a flat energy, the integrand is nonnegative at each real phase of
the closed cube, even for completely arbitrary phase-dependent trial data. -/
theorem TrigTensor.residualPolynomialIntegrand_nonneg_of_flat
    (A : TrigTensor) (s a B : ℝ) (K : ℕ) (F : Finset Index)
    (ha : 0 < a) (hell : RealElliptic A.field a) (hsB : s ≤ B)
    (hflat : Flat A.field (4*Real.pi^2*s))
    (p : ResidualPhasePolynomial) (v : Index → Index → ResidualPhasePolynomial)
    {q : Phase} (hq : q ∈ residualPhaseCube) :
    0 ≤ A.residualPolynomialIntegrand s (polynomialMassReserve a B K) K F p v q := by
  let η := polynomialMassReserve a B K
  let c := phasePolynomialEval q p
  by_cases hc : c = 0
  · have hz : phasePolynomialEval q p = 0 := hc
    unfold TrigTensor.residualPolynomialIntegrand
    rw [hz, norm_zero, zero_pow (by decide : (2 : ℕ) ≠ 0), mul_zero, sub_zero]
    positivity
  let U (j n : Index) := phasePolynomialEval q (v j n)/c
  have hv (j n : Index) : phasePolynomialEval q (v j n) = phasePolynomialEval q p * U j n := by
    change phasePolynomialEval q (v j n) = c*(phasePolynomialEval q (v j n)/c)
    field_simp
  rw [A.residualPolynomialIntegrand_scaled s η K F p v q U (fun j _ n _ => hv j n)]
  apply mul_nonneg (sq_nonneg _)
  apply sub_nonneg.mpr
  by_contra hsmall
  let W := a*((K : ℝ)+1/2)^2
  have hW : 0 < W := by dsimp [W]; positivity
  have hR : A.residualFrobeniusSq q s K F U < η := lt_of_not_ge hsmall
  have hR' : B/W < 1 - A.residualFrobeniusSq q s K F U := by
    change A.residualFrobeniusSq q s K F U < 1-B/W at hR
    linarith only [hR]
  have hs : s < W*(1-A.residualFrobeniusSq q s K F U) :=
    hsB.trans_lt (by simpa only [mul_comm W] using (div_lt_iff₀ hW).mp hR')
  exact A.omitted_of_residual q s a K F _ U ha hell ((mem_residualPhaseCube q).mp hq)
    (Finset.Subset.refl _) hs (hflat (physicalPhase q))

theorem TrigTensor.residualPolynomialForm_nonneg_of_flat
    (A : TrigTensor) (s a B : ℝ) (K D : ℕ)
    (ha : 0 < a) (hell : RealElliptic A.field a) (hsB : s ≤ B)
    (hflat : Flat A.field (4*Real.pi^2*s))
    (p : ResidualPhasePolynomial) (v : Index → Index → ResidualPhasePolynomial) :
    0 ≤ A.residualPolynomialForm s (polynomialMassReserve a B K) K D p v :=
  setIntegral_nonneg residualPhaseCube_isCompact.measurableSet fun _ hq =>
    A.residualPolynomialIntegrand_nonneg_of_flat s a B K _ ha hell hsB hflat p v hq

end PeriodicAcoustic
