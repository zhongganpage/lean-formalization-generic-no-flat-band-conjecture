import PeriodicAcoustic.Class38FiniteConstantShell
import PeriodicAcoustic.Class39WeightedCoefficientTail

/-! A finite physical Fourier compression has operator norm bounded by
the Frobenius norm of its exact retained matrix. -/

noncomputable section

open Set UnitAddTorus
open scoped BigOperators Classical InnerProductSpace

namespace PeriodicAcoustic.Class39

open Class31 Class37 Class38 Class43

attribute [local instance] circleHaarMeasureSpace

/-- Orthogonal projection onto the finite set of indicated physical modes. -/
def finiteFourierShellProjection (F : Finset Index) : CellL2 →L[ℂ] CellL2 :=
  labelL2Projection (fun n => if n ∈ F then 1 else 0) 1

theorem finiteFourierShellProjection_coeff (F : Finset Index) (f : CellL2) (n : Index) :
    mFourierCoeff (finiteFourierShellProjection F f) n = if n ∈ F then mFourierCoeff f n else 0 := by
  rw [finiteFourierShellProjection,labelL2Projection_coeff]
  split_ifs <;> simp_all

private theorem finiteShell_ext {x y : CellL2} (h : ∀ n, mFourierCoeff x n = mFourierCoeff y n) : x = y := by
  apply mFourierBasis.repr.injective
  apply lp.ext
  funext n
  simpa only [mFourierBasis_repr] using h n

private theorem fourierBasis_mode_coeff (m n : Index) :
    mFourierCoeff (mFourierBasis m) n = if m = n then 1 else 0 := by
  rw [← mFourierBasis_repr,HilbertBasis.repr_self,lp.single_apply,Pi.single_apply]
  by_cases h : m = n
  · simp [h]
  · simp [h,Ne.symm h]

/-- Exact finite Fourier expansion of the shell projection. -/
theorem finiteFourierShellProjection_expand (F : Finset Index) (f : CellL2) :
    finiteFourierShellProjection F f = ∑ n ∈ F, mFourierCoeff f n • mFourierBasis n := by
  apply finiteShell_ext
  intro m
  rw [finiteFourierShellProjection_coeff,← coefficientCLM_apply m (∑ n ∈ F, mFourierCoeff f n • mFourierBasis n),map_sum]
  simp only [map_smul,coefficientCLM_apply,smul_eq_mul,fourierBasis_mode_coeff,mul_ite,mul_one,mul_zero,Finset.sum_ite_eq']

theorem finiteFourierShellProjection_norm_sq (F : Finset Index) (f : CellL2) :
    ‖finiteFourierShellProjection F f‖^2 = ∑ n ∈ F, ‖mFourierCoeff f n‖^2 := by
  rw [← mass_eq_norm,mass]
  have hzero (n : Index) (hn : n ∉ F) : ‖mFourierCoeff (finiteFourierShellProjection F f) n‖^2 = 0 := by
    rw [finiteFourierShellProjection_coeff,ite_eq_right hn,norm_zero,zero_pow (by decide : (2 : ℕ) ≠ 0)]
  rw [tsum_eq_sum hzero]
  exact Finset.sum_congr rfl (fun n hn => by rw [finiteFourierShellProjection_coeff,ite_eq_left hn])

/-- Squared operator norm of the true compression is bounded by the sum
of squared physical Fourier entries on the same finite mask. -/
theorem fourierMask_opNorm_sq_le (F : Finset Index) (K : CellL2 →L[ℂ] CellL2) :
    ‖(finiteFourierShellProjection F).comp (K.comp (finiteFourierShellProjection F))‖^2 ≤
      ∑ m ∈ F, ∑ n ∈ F, ‖mFourierCoeff (K (mFourierBasis n)) m‖^2 := by
  let P := finiteFourierShellProjection F
  let B (m n : Index) : ℂ := mFourierCoeff (K (mFourierBasis n)) m
  let M := ∑ m ∈ F, ∑ n ∈ F, ‖B m n‖^2
  have hM : 0 ≤ M := Finset.sum_nonneg (fun m _ => Finset.sum_nonneg (fun n _ => sq_nonneg _))
  change ‖P.comp (K.comp P)‖^2 ≤ M
  refine ((sq_le_sq₀ (norm_nonneg _) (Real.sqrt_nonneg M)).mpr ?_).trans_eq (Real.sq_sqrt hM)
  apply ContinuousLinearMap.opNorm_le_bound _ (Real.sqrt_nonneg M)
  intro f
  have hcoef (m : Index) : mFourierCoeff (K (P f)) m = ∑ n ∈ F, mFourierCoeff f n * B m n := by
    rw [show P f = ∑ n ∈ F, mFourierCoeff f n • mFourierBasis n from finiteFourierShellProjection_expand F f, map_sum]
    rw [← coefficientCLM_apply m (∑ n ∈ F, K (mFourierCoeff f n • mFourierBasis n)),map_sum]
    simp only [map_smul,coefficientCLM_apply,smul_eq_mul,B]
  have hmass : ∑ n ∈ F, ‖mFourierCoeff f n‖^2 ≤ ‖f‖^2 := by
    rw [← mass_eq_norm f,mass]
    exact (hasSum_sq_mFourierCoeff f).summable.sum_le_tsum F (fun _ _ => sq_nonneg _)
  have hrow (m : Index) : ‖mFourierCoeff (K (P f)) m‖^2 ≤ (∑ n ∈ F, ‖B m n‖^2)*‖f‖^2 := by
    have h₁ : ‖mFourierCoeff (K (P f)) m‖ ≤ ∑ n ∈ F, ‖B m n‖*‖mFourierCoeff f n‖ := by
      rw [hcoef]
      refine (norm_sum_le F (fun n => mFourierCoeff f n * B m n)).trans_eq ?_
      exact Finset.sum_congr rfl fun n _ => (norm_mul _ _).trans (mul_comm _ _)
    calc
      _ ≤ (∑ n ∈ F, ‖B m n‖*‖mFourierCoeff f n‖)^2 := pow_le_pow_left₀ (norm_nonneg _) h₁ 2
      _ ≤ (∑ n ∈ F, ‖B m n‖^2)*(∑ n ∈ F, ‖mFourierCoeff f n‖^2) :=
        Finset.sum_mul_sq_le_sq_mul_sq F (fun n => ‖B m n‖) (fun n => ‖mFourierCoeff f n‖)
      _ ≤ _ := mul_le_mul_of_nonneg_left hmass (Finset.sum_nonneg fun _ _ => sq_nonneg _)
  change ‖P (K (P f))‖ ≤ Real.sqrt M*‖f‖
  apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
  rw [mul_pow,Real.sq_sqrt hM,show ‖P (K (P f))‖^2 = _ from finiteFourierShellProjection_norm_sq F (K (P f))]
  unfold M
  rw [Finset.sum_mul]
  exact Finset.sum_le_sum fun m _ => hrow m

/-- Physical Fourier mode with its axial and transverse labels displayed. -/
def shellMatrixMode (r : ℤ) (n : TransverseIndex) : Index := Fin.cases r n

private def shellMatrixModeEmbedding : (ℤ × TransverseIndex) ↪ Index where
  toFun v := shellMatrixMode v.1 v.2
  inj' := by
    intro x y h
    apply Prod.ext
    · exact congrFun h 0
    · funext j
      exact congrFun h j.succ

private theorem shellMatrixMode_axial_tail (n : Index) : shellMatrixMode (n 0) (finiteHopTransverseIndex n) = n := by
  funext i
  refine Fin.cases ?_ (fun j => ?_) i <;> rfl

private def shellMatrixModeFinset (rows : Finset ℤ) (S : Finset TransverseIndex) : Finset Index :=
  (rows ×ˢ S).map shellMatrixModeEmbedding

private theorem mem_shellMatrixModeFinset (rows : Finset ℤ) (S : Finset TransverseIndex) (n : Index) :
    n ∈ shellMatrixModeFinset rows S ↔ n 0 ∈ rows ∧ finiteHopTransverseIndex n ∈ S := by
  constructor
  · rintro hn
    obtain ⟨⟨r,m⟩,hmem,rfl⟩ := Finset.mem_map.mp hn
    exact Finset.mem_product.mp hmem
  · intro hn
    exact Finset.mem_map.mpr ⟨(n 0,finiteHopTransverseIndex n),Finset.mem_product.mpr hn,
      shellMatrixMode_axial_tail n⟩

/-- Squared Frobenius norm of the finite matrix at transverse displacement `q`. -/
def shellMatrixCoefficientMass (rows : Finset ℤ) (coeff : ℤ → ℤ → TransverseIndex → ℂ)
    (q : TransverseIndex) : ℝ :=
  ∑ r ∈ rows, ∑ s ∈ rows, ‖coeff r s q‖^2

theorem shellMatrixCoefficientMass_nonneg (rows : Finset ℤ) (coeff : ℤ → ℤ → TransverseIndex → ℂ)
    (q : TransverseIndex) : 0 ≤ shellMatrixCoefficientMass rows coeff q :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _

private theorem zeroSlope_shiftedTransversePhase (b : TransversePhase) (r : ℤ) : shiftedTransversePhase b 0 r = b := by
  funext j
  change b j + 0 * _ = b j
  rw [zero_mul,add_zero]

/-- At zero slope all retained axial rows have the same free transverse
shell. A prescribed coefficient matrix for the true physical operator
therefore gives an exact Frobenius upper bound with the displacement `n-m`. -/
theorem constantZeroSlope_shellMatrix_opNorm_sq_le
    (G : Matrix (Fin 2) (Fin 2) ℝ) (E L : ℝ) (b : TransversePhase)
    (rows : Finset ℤ) (S : Finset TransverseIndex) (K : CellL2 →L[ℂ] CellL2)
    (coeff : ℤ → ℤ → TransverseIndex → ℂ)
    (hS : ∀ n, n ∈ S ↔ n ∈ freeTransverseShell G (2*Real.pi) E L b)
    (hK : ∀ r ∈ rows, ∀ s ∈ rows, ∀ n ∈ S, ∀ m ∈ S,
      mFourierCoeff (K (mFourierBasis (shellMatrixMode s m))) (shellMatrixMode r n) = coeff r s (n-m)) :
    let χ := constantFiniteHopShellProjection G E L b 0 rows
    ‖χ.comp (K.comp χ)‖^2 ≤ ∑ n ∈ S, ∑ m ∈ S, shellMatrixCoefficientMass rows coeff (n-m) := by
  dsimp only
  let F := shellMatrixModeFinset rows S
  have hχ : constantFiniteHopShellProjection G E L b 0 rows = finiteFourierShellProjection F := by
    apply ContinuousLinearMap.ext
    intro f
    apply finiteShell_ext
    intro n
    rw [constantFiniteHopShellProjection_coeff,finiteFourierShellProjection_coeff]
    have hm : n ∈ constantFiniteHopShell G E L b 0 rows ↔ n ∈ F := by
      rw [mem_shellMatrixModeFinset,hS]
      change (_ ∧ finiteHopTransverseIndex n ∈ freeTransverseShell G (2*Real.pi) E L
        (shiftedTransversePhase b 0 (n 0))) ↔ _
      rw [zeroSlope_shiftedTransversePhase]
    simp only [hm]
  rw [hχ]
  refine (fourierMask_opNorm_sq_le F K).trans_eq ?_
  change (∑ x ∈ shellMatrixModeFinset rows S, ∑ y ∈ shellMatrixModeFinset rows S,
    ‖mFourierCoeff (K (mFourierBasis y)) x‖^2) = _
  simp only [shellMatrixModeFinset,Finset.sum_map,Finset.sum_product]
  have he : (∑ r ∈ rows, ∑ n ∈ S, ∑ s ∈ rows, ∑ m ∈ S,
      ‖mFourierCoeff (K (mFourierBasis (shellMatrixModeEmbedding (s,m)))) (shellMatrixModeEmbedding (r,n))‖^2) =
      ∑ r ∈ rows, ∑ n ∈ S, ∑ s ∈ rows, ∑ m ∈ S, ‖coeff r s (n-m)‖^2 := by
    apply Finset.sum_congr rfl
    intro r hr
    apply Finset.sum_congr rfl
    intro n hn
    apply Finset.sum_congr rfl
    intro s hs
    apply Finset.sum_congr rfl
    intro m hm
    change ‖mFourierCoeff (K (mFourierBasis (shellMatrixMode s m))) (shellMatrixMode r n)‖^2 = _
    rw [hK r hr s hs n hn m hm]
  rw [he,Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro n _
  calc
    _ = ∑ r ∈ rows, ∑ m ∈ S, ∑ s ∈ rows, ‖coeff r s (n-m)‖^2 :=
      Finset.sum_congr rfl (fun _ _ => Finset.sum_comm)
    _ = _ := Finset.sum_comm

end PeriodicAcoustic.Class39
