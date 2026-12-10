import PeriodicAcoustic.CompactSpectralSeparation
import Mathlib.Analysis.Matrix.Order

/-! Integer equations for the kernel of a positive semidefinite increment.
The rows of the integer matrix can be redundant. A linear section lifts its
image back to physical space, and the squared norm of a complementary
coordinate makes the induced quadratic form positive on the whole target. -/

noncomputable section
open Matrix Set
open scoped BigOperators Matrix
namespace PeriodicAcoustic

/-- A rational kernel is a real subspace defined by finitely many homogeneous
integer equations in the fixed lattice coordinates. -/
def HasRationalKernel (B : Matrix (Fin 3) (Fin 3) ℝ) : Prop :=
  ∃ r : ℕ, ∃ L : Fin r → Fin 3 → ℤ, ∀ v : Phase,
    B *ᵥ v = 0 ↔ (fun i => ∑ j, (L i j : ℝ) * v j) = 0

private theorem coercive_quadratic_pi {ι : Type*} [Fintype ι] [Nonempty ι]
    (H : QuadraticForm ℝ (ι → ℝ)) (hc : Continuous H) (hp : ∀ v ≠ 0, 0 < H v) :
    ∃ a > 0, ∀ v, a * ∑ i, v i ^ 2 ≤ H v := by
  let K := Metric.sphere (0 : ι → ℝ) 1
  have hn : K.Nonempty := ⟨fun _ => 1, by simp [K]⟩
  obtain ⟨p, hpk, hm⟩ := (isCompact_sphere (0 : ι → ℝ) 1).exists_isMinOn hn hc.continuousOn
  have hp1 : ‖p‖ = 1 := by simpa using hpk
  have hp0 : 0 < H p := hp p (fun h => by simp [h] at hp1)
  let N : ℝ := Fintype.card ι
  have hN : 0 < N := by dsimp [N]; exact_mod_cast Fintype.card_pos (α := ι)
  refine ⟨H p / N, div_pos hp0 hN, fun v => ?_⟩
  by_cases hv : v = 0
  · simp [hv]
  have hv0 := norm_pos_iff.mpr hv
  have hunit : ‖v‖⁻¹ • v ∈ K := by simp [K, norm_smul, hv0.ne']
  have hmin := hm hunit
  change H p ≤ H (‖v‖⁻¹ • v) at hmin
  rw [H.map_smul, smul_eq_mul] at hmin
  have hs : H p * ‖v‖^2 ≤ H v := calc
    _ ≤ (‖v‖⁻¹ * ‖v‖⁻¹ * H v) * ‖v‖ ^ 2 :=
      mul_le_mul_of_nonneg_right hmin (sq_nonneg _)
    _ = _ := by field_simp
  have hsum : ∑ i,v i^2 ≤ N*‖v‖^2 := calc
    _ ≤ ∑ _i : ι, ‖v‖^2 := Finset.sum_le_sum fun i _ => by
      simpa [Real.norm_eq_abs] using (sq_le_sq₀ (norm_nonneg (v i)) (norm_nonneg v)).mpr (norm_le_pi_norm v i)
    _ = _ := by simp [N]
  calc
    _ ≤ (H p/N)*(N*‖v‖^2) := mul_le_mul_of_nonneg_left hsum (div_pos hp0 hN).le
    _ = H p * ‖v‖^2 := by field_simp
    _ ≤ _ := hs

private def matrixQuad {ι : Type*} [Fintype ι] [DecidableEq ι] (B : Matrix ι ι ℝ) :
    QuadraticForm ℝ (ι → ℝ) := B.toQuadraticForm'

private theorem matrixQuad_eq {ι : Type*} [Fintype ι] [DecidableEq ι] (B : Matrix ι ι ℝ) (v : ι → ℝ) :
    matrixQuad B v = v ⬝ᵥ (B *ᵥ v) := Matrix.toLinearMap₂'_apply' B v v

private theorem matrixQuad_sum {ι : Type*} [Fintype ι] [DecidableEq ι] (B : Matrix ι ι ℝ) (v : ι → ℝ) :
    matrixQuad B v = ∑ i, ∑ j, B i j*(v i*v j) := by
  simp only [matrixQuad_eq, dotProduct, mulVec, Finset.mul_sum]
  apply Finset.sum_congr rfl; intro i _
  apply Finset.sum_congr rfl; intro j _; ring

private theorem matrixQuad_congr {B : Matrix (Fin 3) (Fin 3) ℝ} (hB : B.PosSemidef)
    {v w : Phase} (h : B *ᵥ v = B *ᵥ w) : matrixQuad B v = matrixQuad B w := by
  have ht : Bᵀ = B := by
    ext i j
    simpa only [conjTranspose_apply, star_trivial, transpose_apply] using congrFun (congrFun hB.isHermitian.eq i) j
  have hswap (x y : Phase) : x ⬝ᵥ (B *ᵥ y) = y ⬝ᵥ (B *ᵥ x) := by
    rw [dotProduct_mulVec, ← mulVec_transpose, ht, dotProduct_comm]
  rw [matrixQuad_eq, matrixQuad_eq, h, hswap v w, h]

/-- The integer equations alone give a factorization through a positive
definite quadratic form. The same integer rows work even if several of them
are linearly dependent. -/
theorem rationalKernel_quadratic_factor (B : Matrix (Fin 3) (Fin 3) ℝ) (hB : B.PosSemidef)
    (hn : B ≠ 0) (hker : HasRationalKernel B) :
    ∃ r : ℕ, ∃ L : Fin r → Fin 3 → ℤ, (∃ i j, L i j ≠ 0) ∧
      ∃ H : QuadraticForm ℝ (Fin r → ℝ),
        (∀ v : Phase, (∑ i,∑ j,B i j*(v i*v j)) = H (fun i => ∑ j,(L i j:ℝ)*v j)) ∧
        ∃ a > 0, ∀ w, a * ∑ i, w i^2 ≤ H w := by
  classical
  obtain ⟨r,L,hL⟩ := hker
  let M : Matrix (Fin r) (Fin 3) ℝ := fun i j => (L i j : ℝ)
  let F := M.mulVecLin
  have hF (v : Phase) : B *ᵥ v = 0 ↔ F v = 0 := hL v
  have hnL : ∃ i j,L i j ≠ 0 := by
    by_contra! hh
    apply hn
    ext i j
    have h := hL (Pi.single j 1)
    have hzero : (fun k => ∑ l, (L k l : ℝ) * (Pi.single j 1 : Phase) l) = 0 := by
      funext k; simp [hh]
    simpa [mulVec, dotProduct, Pi.single_apply] using congrFun (h.mpr hzero) i
  have : Nonempty (Fin r) := ⟨hnL.choose⟩
  let P := (LinearMap.range F).subtype.leftInverse
  have hP (x : LinearMap.range F) : P x.val = x :=
    LinearMap.leftInverse_apply_of_inj (LinearMap.range F).ker_subtype x
  obtain ⟨J, hJ⟩ := F.rangeRestrict.exists_rightInverse_of_surjective F.range_rangeRestrict
  let S := J.comp P
  let D := LinearMap.id (R := ℝ) (M := Fin r → ℝ) - F.comp S
  have hproj (v : Phase) : F (S (F v)) = F v := by
    have hx := LinearMap.congr_fun hJ (F.rangeRestrict v)
    change F.rangeRestrict (J (F.rangeRestrict v)) = F.rangeRestrict v at hx
    change F (J (P (F v))) = F v
    rw [show P (F v) = F.rangeRestrict v from hP (F.rangeRestrict v)]
    exact congrArg Subtype.val hx
  let H := (matrixQuad B).comp S + (matrixQuad (1 : Matrix (Fin r) (Fin r) ℝ)).comp D
  have he (w : Fin r → ℝ) : H w = matrixQuad B (S w) + ∑ i,(D w i)^2 := by
    change matrixQuad B (S w) + matrixQuad (1 : Matrix (Fin r) (Fin r) ℝ) (D w) = _
    rw [matrixQuad_eq (1 : Matrix (Fin r) (Fin r) ℝ), one_mulVec]
    simp [dotProduct, sq]
  have hfac (v : Phase) : (∑ i,∑ j,B i j*(v i*v j)) = H (F v) := by
    rw [he, ← matrixQuad_sum]
    have hd : D (F v) = 0 := sub_eq_zero.mpr (hproj v).symm
    simp only [hd, Pi.zero_apply, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
      Finset.sum_const_zero, add_zero]
    apply matrixQuad_congr hB
    apply sub_eq_zero.mp
    rw [← mulVec_sub]
    exact (hF _).mpr (by rw [map_sub, hproj, sub_self])
  have hp (w : Fin r → ℝ) (hw : w ≠ 0) : 0 < H w := by
    rw [he]
    have hb : 0 ≤ matrixQuad B (S w) := by simpa [matrixQuad_eq] using hB.dotProduct_mulVec_nonneg (S w)
    have hd : 0 ≤ ∑ i,(D w i)^2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
    by_contra! h
    have hz : B *ᵥ (S w) = 0 := (hB.dotProduct_mulVec_zero_iff _).mp (by
      simpa [matrixQuad_eq] using (show matrixQuad B (S w) = 0 by linarith))
    have hFw := (hF _).mp hz
    have hd0 : D w = 0 := funext fun i => by
      have hle : (D w i)^2 ≤ ∑ j,(D w j)^2 :=
        Finset.single_le_sum (fun j _ => sq_nonneg (D w j)) (Finset.mem_univ i)
      change D w i = 0
      nlinarith [sq_nonneg (D w i)]
    change w - F (S w) = 0 at hd0
    exact hw (by simpa [hFw] using hd0)
  have hc : Continuous (fun w => H w) := by
    simp_rw [he, matrixQuad_sum]
    have hSc := S.continuous_of_finiteDimensional
    have hDc := D.continuous_of_finiteDimensional
    fun_prop
  exact ⟨r,L,hnL,H,hfac,coercive_quadratic_pi H hc hp⟩

/-- For a nonzero PSD increment the integer-factor criterion characterizes
the rationality of its kernel exactly. -/
theorem rationalKernel_iff_quadratic_factor (B : Matrix (Fin 3) (Fin 3) ℝ) (hB : B.PosSemidef)
    (hn : B ≠ 0) :
    HasRationalKernel B ↔ ∃ r : ℕ, ∃ L : Fin r → Fin 3 → ℤ, (∃ i j, L i j ≠ 0) ∧
      ∃ H : QuadraticForm ℝ (Fin r → ℝ),
        (∀ v : Phase, (∑ i,∑ j,B i j*(v i*v j)) = H (fun i => ∑ j,(L i j:ℝ)*v j)) ∧
        ∃ a > 0, ∀ w, a * ∑ i, w i^2 ≤ H w := by
  refine ⟨rationalKernel_quadratic_factor B hB hn, ?_⟩
  rintro ⟨r,L,_,H,hfac,a,ha,hl⟩
  refine ⟨r,L,fun v => ?_⟩
  let w := fun i => ∑ j, (L i j : ℝ)*v j
  have hq : matrixQuad B v = H w := (matrixQuad_sum B v).trans (hfac v)
  have hz : matrixQuad B v = 0 ↔ B *ᵥ v = 0 := by
    simpa [matrixQuad_eq] using hB.dotProduct_mulVec_zero_iff v
  rw [← hz,hq]
  change H w = 0 ↔ w = 0
  constructor
  · intro h
    have hs := hl w
    rw [h] at hs
    have hsum : ∑ i, w i^2 ≤ 0 := le_of_not_gt (fun hpos => (mul_pos ha hpos).not_ge hs)
    funext i
    have hle := Finset.single_le_sum (fun j _ => sq_nonneg (w j)) (Finset.mem_univ i)
    change w i = 0
    nlinarith [sq_nonneg (w i)]
  · intro h; simp [h]

theorem rationalKernel_compact_gaps (B : Matrix (Fin 3) (Fin 3) ℝ) (hB : B.PosSemidef)
    (hn : B ≠ 0) (hker : HasRationalKernel B) (k₀ : Phase) (U : Set Phase)
    (hU : IsOpen U) (hne : U.Nonempty) :
    ∃ k∈U, ∀ W : Set ℝ, IsCompact W → ∃ δ>0, ∀ E∈W,
      eitherSpectralGap (range (constantModeEnergy B k₀)) (range (constantModeEnergy B k)) E δ := by
  obtain ⟨_,L,hL,H,hfac,a,ha,hH⟩ := rationalKernel_quadratic_factor B hB hn hker
  exact nonzero_integerFactor_compact_gaps B L hL H hfac a ha hH k₀ U hU hne

end PeriodicAcoustic
