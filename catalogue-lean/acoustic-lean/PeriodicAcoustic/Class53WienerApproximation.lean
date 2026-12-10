import PeriodicAcoustic.Class53BinomialTail
import PeriodicAcoustic.Class53MatrixFourierEnvelope
import PeriodicAcoustic.Class53WienerMajorant

/-! The actual matrix Gram residual of the finite binomial approximation
converges to zero in the matrix Fourier Wiener norm. -/

noncomputable section

open UnitAddTorus MeasureTheory Filter Matrix
open scoped BigOperators Matrix.Norms.L2Operator Matrix Polynomial Topology

namespace PeriodicAcoustic.Class53

attribute [local instance] circleHaarMeasureSpace

/-- Absolute Fourier mass in the matrix L² operator norm. -/
def matrixWienerMass (F : Cell → MaterialMatrix) : ℝ :=
  ∑' r : Index, ‖matrixFourierCoefficient F r‖

theorem matrixWienerMass_nonneg (F : Cell → MaterialMatrix) : 0 ≤ matrixWienerMass F :=
  tsum_nonneg (fun _ => norm_nonneg _)

private theorem matrixFourierCoefficient_smul (a : ℝ) (F : Cell → MaterialMatrix) (r : Index) :
    matrixFourierCoefficient (fun x => a • F x) r = a • matrixFourierCoefficient F r := by
  unfold matrixFourierCoefficient
  have h : (fun x : Cell => mFourier (-r) x • (a • F x)) =
      fun x => a • (mFourier (-r) x • F x) := by
    funext x
    exact smul_comm _ _ _
  rw [h, integral_smul]

/-- Real constant scaling is exact in the matrix Wiener mass. -/
theorem matrixWienerMass_smul (a : ℝ) (F : Cell → MaterialMatrix) :
    matrixWienerMass (fun x => a • F x) = |a| * matrixWienerMass F := by
  simp only [matrixWienerMass, matrixFourierCoefficient_smul, norm_smul, Real.norm_eq_abs, tsum_mul_left]

private theorem matrixFourierCoefficient_sum {ι : Type*} (s : Finset ι)
    (F : ι → Cell → MaterialMatrix) (hF : ∀ j, Continuous (F j)) (r : Index) :
    matrixFourierCoefficient (fun x => ∑ j ∈ s, F j x) r =
      ∑ j ∈ s, matrixFourierCoefficient (F j) r := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [matrixFourierCoefficient]
  | @insert j s hj ih =>
    have hS : Continuous (fun x : Cell => ∑ k ∈ s, F k x) := continuous_finsetSum _ (fun k _ => hF k)
    simp_rw [Finset.sum_insert hj]
    rw [matrixFourierCoefficient_add (hF j) hS, ih]

private theorem matrixStencilPower_coeffNorm_summable (L : MatrixStencil) (N k : ℕ)
    (hL : ∀ p ∈ L, p.1 ∈ modeCube N) :
    Summable (fun r : Index => ‖matrixFourierCoefficient (matrixStencilValue (matrixStencilPower L k)) r‖) := by
  apply summable_of_ne_finset_zero (s := modeCube (k*N))
  intro r hr
  have h : r ∉ (matrixStencilPower L k).map Prod.fst := by
    intro hMem
    obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hMem
    exact hr (matrixStencilPower_mem_modeCube L N k hL p hp)
  rw [matrixFourierCoefficient_stencil_zero _ _ h, norm_zero]

private theorem matrixWienerMass_power_sum_le (L : MatrixStencil) (N : ℕ) (S : Finset ℕ)
    (a : ℕ → ℝ) (hL : ∀ p ∈ L, p.1 ∈ modeCube N) :
    matrixWienerMass (fun x => ∑ k ∈ S, a k • (matrixStencilValue L x)^k) ≤
      ∑ k ∈ S, |a k| * matrixWienerMass (matrixStencilValue (matrixStencilPower L k)) := by
  let F (k : ℕ) : Cell → MaterialMatrix := matrixStencilValue (matrixStencilPower L k)
  let B (r : Index) : ℝ := ∑ k ∈ S, |a k| * ‖matrixFourierCoefficient (F k) r‖
  have hF : ∀ k, Continuous (fun x => a k • F k x) :=
    fun k => (continuous_const : Continuous (fun _ : Cell => a k)).smul (matrixStencilValue_continuous _)
  have hB : HasSum B (∑ k ∈ S, |a k| * matrixWienerMass (F k)) :=
    hasSum_sum (fun k _ => ((matrixStencilPower_coeffNorm_summable L N k hL).hasSum).mul_left |a k|)
  have hBound (r : Index) :
      ‖matrixFourierCoefficient (fun x => ∑ k ∈ S, a k • (matrixStencilValue L x)^k) r‖ ≤ B r := by
    simp_rw [← matrixStencilPower_value]
    change ‖matrixFourierCoefficient (fun x => ∑ k ∈ S, a k • F k x) r‖ ≤ B r
    rw [matrixFourierCoefficient_sum S (fun k x => a k • F k x) hF]
    simp_rw [matrixFourierCoefficient_smul]
    simpa only [B, norm_smul, Real.norm_eq_abs] using
      norm_sum_le (s := S) (f := fun k => a k • matrixFourierCoefficient (F k) r)
  have hSummable := hB.summable.of_nonneg_of_le (fun _ => norm_nonneg _) hBound
  exact (hSummable.tsum_le_tsum hBound hB.summable).trans_eq hB.tsum_eq

private theorem matrix_aeval_isHermitian (X : MaterialMatrix) (hX : X.IsHermitian)
    (p : ℝ[X]) : (Polynomial.aeval X p).IsHermitian := by
  induction p using Polynomial.induction_on' with
  | add r s hr hs => exact (map_add (Polynomial.aeval X) r s) ▸ (hr.add hs)
  | monomial k a =>
    rw [Polynomial.aeval_monomial, ← Algebra.smul_def]
    exact (hX.pow k).smul (IsSelfAdjoint.all a)

/-- The normalized polynomial Gram residual on the actual torus matrix field. -/
def normalizedBinomialGramError (L : MatrixStencil) (m : ℕ) (x : Cell) : MaterialMatrix :=
  let X := matrixStencilValue L x
  let B := Polynomial.aeval X (halfBinomialTruncation m)
  Bᴴ*B-(1+X)

theorem normalizedBinomialGramError_eq_tail (L : MatrixStencil) (m : ℕ) (hm : 1 ≤ m)
    (x : Cell) (hX : (matrixStencilValue L x).IsHermitian) :
    normalizedBinomialGramError L m x =
      ∑ k ∈ Finset.Ico (m+1) (2*m+1), ((halfBinomialSquareError m).coeff k) •
        (matrixStencilValue L x)^k := by
  let X := matrixStencilValue L x
  let B := Polynomial.aeval X (halfBinomialTruncation m)
  have hB : B.IsHermitian := matrix_aeval_isHermitian X hX _
  change Bᴴ*B-(1+X) = _
  calc
    _ = Polynomial.aeval X (halfBinomialSquareError m) := by
      simp only [halfBinomialSquareError, map_sub, map_mul, map_add, map_one,
        Polynomial.aeval_X, hB.eq, B, pow_two]
    _ = _ := by
      have h := congrArg (Polynomial.aeval X) (halfBinomialSquareError_eq_tail m hm)
      rw [map_sum] at h
      simpa only [Polynomial.aeval_monomial, ← Algebra.smul_def, X] using h

/-- The exact normalized Gram error is bounded by the finite scalar tail. -/
theorem normalizedBinomialGramError_wiener_le (L : MatrixStencil) (N m : ℕ) (hm : 1 ≤ m)
    (hL : ∀ p ∈ L, p.1 ∈ modeCube N) (q : ℝ)
    (hq : ∀ x, ‖matrixStencilValue L x‖ ≤ q)
    (hHermitian : ∀ x, (matrixStencilValue L x).IsHermitian) :
    matrixWienerMass (normalizedBinomialGramError L m) ≤
      ∑ k ∈ Finset.Ico (m+1) (2*m+1), halfBinomialWienerMajorant N q k := by
  have hErr : normalizedBinomialGramError L m = fun x =>
      ∑ k ∈ Finset.Ico (m+1) (2*m+1), ((halfBinomialSquareError m).coeff k) •
        (matrixStencilValue L x)^k :=
    funext (fun x => normalizedBinomialGramError_eq_tail L m hm x (hHermitian x))
  rw [hErr]
  refine (matrixWienerMass_power_sum_le L N _
    (fun k => (halfBinomialSquareError m).coeff k) hL).trans ?_
  apply Finset.sum_le_sum
  intro k hk
  have hK : 1 < k := by
    have hh := (Finset.mem_Ico.mp hk).1
    omega
  have hMass :
      matrixWienerMass (matrixStencilValue (matrixStencilPower L k)) ≤ (2*(k : ℝ)*N+1)^3*q^k := by
    have h := matrixStencilPower_Wiener_norm_le L N k (by omega) hL q hq
    simpa only [matrixWienerMass, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one, mul_assoc] using h
  rw [halfBinomialWienerMajorant, mul_assoc]
  exact mul_le_mul (halfBinomialSquareError_coeff_abs_le m k hK) hMass
    (matrixWienerMass_nonneg _) (by positivity : 0 ≤ (k : ℝ)+1)

/-- Uniformly contractive Hermitian finite matrix fields admit finite
binomial Gram errors that vanish in the actual Fourier Wiener mass. -/
theorem tendsto_normalizedBinomialGramError_wiener_zero (L : MatrixStencil) (N : ℕ)
    (hL : ∀ p ∈ L, p.1 ∈ modeCube N) {q : ℝ}
    (hq : 0 ≤ q) (hq1 : q < 1) (hNorm : ∀ x, ‖matrixStencilValue L x‖ ≤ q)
    (hHermitian : ∀ x, (matrixStencilValue L x).IsHermitian) :
    Tendsto (fun m : ℕ => matrixWienerMass (normalizedBinomialGramError L m)) atTop (𝓝 0) := by
  refine squeeze_zero' (Filter.Eventually.of_forall (fun _ => matrixWienerMass_nonneg _)) ?_
    (tendsto_halfBinomialWiener_tail N hq hq1)
  exact (eventually_ge_atTop 1).mono (fun m hm =>
    normalizedBinomialGramError_wiener_le L N m hm hL q hNorm hHermitian)

end PeriodicAcoustic.Class53
