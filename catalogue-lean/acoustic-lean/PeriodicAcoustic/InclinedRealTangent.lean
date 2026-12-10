import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.InnerProductSpace.Projection.Submodule
import Mathlib.LinearAlgebra.Determinant
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Tactic

/-! Combining an inclined pair with an ordered list of real tangent directions. -/

noncomputable section

open scoped InnerProductSpace ComplexConjugate BigOperators
open Set

namespace PeriodicAcoustic.InclinedTangent

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [FiniteDimensional ℂ V]

def compress (K : Submodule ℂ V) (A : Module.End ℂ V) : Module.End ℂ K :=
  K.orthogonalProjectionOnto.toLinearMap.comp (A.comp K.subtype)

private theorem compress_symm (K : Submodule ℂ V) {A : Module.End ℂ V}
    (hA : A.IsSymmetric) : (compress K A).IsSymmetric := by
  intro u v
  change inner ℂ (K.orthogonalProjectionOnto (A u)) v = inner ℂ u (K.orthogonalProjectionOnto (A v))
  rw [Submodule.inner_orthogonalProjectionOnto_eq_of_mem_right,
    Submodule.inner_orthogonalProjectionOnto_eq_of_mem_left]
  exact hA u v

private theorem ker_projection_mul {A B : Module.End ℂ V} (hB : B.IsSymmetric) (hAB : A * B = B * A)
    (x : V) : A (B.ker.starProjection x) = B.ker.starProjection (A x) := by
  let K := B.ker
  have hAB' (x : V) : A (B x) = B (A x) := DFunLike.congr_fun hAB x
  have hK (v : V) (hv : v ∈ K) : A v ∈ K := by
    change B v = 0 at hv
    change B (A v) = 0
    rw [← hAB', hv, map_zero]
  have hO (v : V) (hv : v ∈ Kᗮ) : A v ∈ Kᗮ := by
    have hr : Kᗮ = LinearMap.range B := by
      change B.kerᗮ = LinearMap.range B
      rw [LinearMap.orthogonal_ker, hB.adjoint_eq]
    rw [hr] at hv ⊢
    obtain ⟨y, rfl⟩ := hv
    exact ⟨A y, (hAB' y).symm⟩
  have hxK : K.starProjection x ∈ K := (K.orthogonalProjectionOnto x).property
  have hxO := hO (x - K.starProjection x) (K.sub_starProjection_mem_orthogonal x)
  change A (K.starProjection x) = K.starProjection (A x)
  symm
  apply Submodule.eq_starProjection_of_mem_orthogonal (hK _ hxK)
  simpa only [map_sub] using hxO

private theorem compress_ker_commute {A B Z : Module.End ℂ V}
    (hB : B.IsSymmetric) (hZB : Z * B = B * Z) (hZA : Z * A = A * Z) :
    compress B.ker Z * compress B.ker A = compress B.ker A * compress B.ker Z := by
  ext x
  change B.ker.starProjection (Z (B.ker.starProjection (A x))) =
    B.ker.starProjection (A (B.ker.starProjection (Z x)))
  rw [ker_projection_mul hB hZB]
  have hz (v : V) (hv : B v = 0) : B.ker.starProjection (Z v) = Z v := by
    have hv' : B (Z v) = 0 := by
      rw [← show Z (B v) = B (Z v) from DFunLike.congr_fun hZB v, hv, map_zero]
    exact Submodule.starProjection_mem_subspace_eq_self (⟨Z v, hv'⟩ : B.ker)
  have hproj (y : V) : B.ker.starProjection (B.ker.starProjection y) = B.ker.starProjection y :=
    Submodule.starProjection_mem_subspace_eq_self (B.ker.orthogonalProjectionOnto y)
  rw [hz _ x.property, hproj]
  exact congrArg B.ker.starProjection (DFunLike.congr_fun hZA (x : V))

private theorem compressed_pairing {A B Z : Module.End ℂ V} (hZB : Z * B = B * Z)
    (u : B.ker) : inner ℂ (compress B.ker A u) (compress B.ker Z u) = inner ℂ (A u) (Z u) := by
  have hz : B (Z u) = 0 := by
    rw [← show Z (B u) = B (Z u) from DFunLike.congr_fun hZB (u : V), u.property, map_zero]
  let v : B.ker := ⟨Z u, hz⟩
  change inner ℂ (B.ker.orthogonalProjectionOnto (A u)) (B.ker.orthogonalProjectionOnto (v : V)) = _
  rw [Submodule.orthogonalProjectionOnto_mem_subspace_eq_self,
    Submodule.inner_orthogonalProjectionOnto_eq_of_mem_right]

private theorem compress_add (K : Submodule ℂ V) (A B : Module.End ℂ V) :
    compress K (A + B) = compress K A + compress K B := by
  ext u
  simp [compress, map_add]

private theorem compress_smul (K : Submodule ℂ V) (c : ℂ) (A : Module.End ℂ V) :
    compress K (c • A) = c • compress K A := by
  ext u
  simp [compress, map_smul]

private theorem compress_sum {ι : Type*} (K : Submodule ℂ V) (s : Finset ι) (A : ι → Module.End ℂ V) :
    compress K (∑ i ∈ s, A i) = ∑ i ∈ s, compress K (A i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [compress]
  | insert i s hi ih => simp [Finset.sum_insert hi, compress_add, ih]

/-- An invertible compression of `A` to `ker B` gives an injective real
pencil `A+t B` for every sufficiently large positive `t`. -/
theorem eventually_injective_of_ker_compression (A B : Module.End ℂ V) (hB : B.IsSymmetric)
    (hA : Function.Injective (compress B.ker A)) :
    ∃ T : ℝ, ∀ t ≥ T, Function.Injective (A + (t : ℂ) • B) := by
  let K := B.ker
  let Ac : V →L[ℂ] V := LinearMap.toContinuousLinearMap A
  let Bc : V →L[ℂ] V := LinearMap.toContinuousLinearMap B
  let C := K.orthogonalProjectionOnto.comp Ac
  let S := Metric.sphere (0 : V) 1 ∩ {v | C v = 0}
  have hPB (v : V) : K.orthogonalProjectionOnto (B v) = 0 := by
    apply Submodule.orthogonalProjectionOnto_eq_zero_iff.mpr
    change B v ∈ B.kerᗮ
    rw [LinearMap.orthogonal_ker, hB.adjoint_eq]
    exact ⟨v, rfl⟩
  have hKapply (v : V) (hv : v ∈ K) (hf : C v = 0) : v = 0 := by
    have hh : compress K A ⟨v, hv⟩ = compress K A 0 := by simpa [compress, C, Ac] using hf
    exact congrArg Subtype.val (hA hh)
  obtain ⟨T, hT⟩ : ∃ T : ℝ, ∀ t ≥ T, ∀ v ∈ S,
      ‖A v‖ < t * ‖B v‖ := by
    let : ProperSpace V := FiniteDimensional.proper ℂ V
    by_cases hS : S.Nonempty
    · have hSC : IsCompact S := (isCompact_sphere _ _).inter_right
        (isClosed_eq C.continuous continuous_const)
      obtain ⟨v, hv, hmin⟩ := hSC.exists_isMinOn hS Bc.continuous.norm.continuousOn
      have hnv : v ≠ 0 := by intro he; simpa [he] using hv.1
      have hm : 0 < ‖B v‖ := norm_pos_iff.mpr (fun hb => hnv (hKapply v hb hv.2))
      let M := ‖Ac‖
      refine ⟨(M + 1) / ‖B v‖, fun t ht y hy => ?_⟩
      have ht0 : 0 ≤ t := (div_nonneg (by positivity) hm.le).trans ht
      have hnorm : ‖A y‖ ≤ M := by
        have hnormy : ‖y‖ = 1 := by simpa [Metric.mem_sphere] using hy.1
        simpa [hnormy, Ac, M] using Ac.le_opNorm y
      have hmin' : ‖B v‖ ≤ ‖B y‖ := hmin hy
      have h := (div_le_iff₀ hm).mp ht
      exact hnorm.trans_lt (lt_of_lt_of_le (by linarith) (h.trans (mul_le_mul_of_nonneg_left hmin' ht0)))
    · exact ⟨0, fun _ _ v hv => (hS ⟨v, hv⟩).elim⟩
  refine ⟨T, fun t ht => (LinearMap.ker_eq_bot).mp (le_bot_iff.mp ?_)⟩
  intro v hv
  rw [Submodule.mem_bot]
  by_contra hne
  let c : ℂ := (‖v‖ : ℂ)⁻¹
  let u := c • v
  have hu : ‖u‖ = 1 := by
    simp [u, c, norm_smul, norm_ne_zero_iff.mpr hne]
  have hker : (A + (t : ℂ) • B) u = 0 := by rw [map_smul, hv, smul_zero]
  have hmul : A u = -(t : ℂ) • B u := by
    change A u + (t : ℂ) • B u = 0 at hker
    exact eq_neg_of_add_eq_zero_left hker |>.trans (neg_smul _ _).symm
  have huS : u ∈ S := by
    refine ⟨by simpa [Metric.mem_sphere] using hu, ?_⟩
    change K.orthogonalProjectionOnto (A u) = 0
    rw [hmul, map_smul, hPB, smul_zero]
  have hh := hT t ht u huS
  rw [hmul, norm_smul, norm_neg, Complex.norm_real, Real.norm_eq_abs] at hh
  exact (not_lt_of_ge (mul_le_mul_of_nonneg_right (le_abs_self t) (norm_nonneg _))) hh

private theorem real_pencil_direction (A B : Module.End ℂ V) (z : ℂ)
    (h : Function.Injective (A + z • B)) : ∃ r : ℝ, Function.Injective (A + (r : ℂ) • B) := by
  classical
  let b := Module.finBasis ℂ V
  let A' := LinearMap.toMatrix b b A
  let B' := LinearMap.toMatrix b b B
  let M : Matrix (Fin (Module.finrank ℂ V)) (Fin (Module.finrank ℂ V)) (Polynomial ℂ) :=
    fun i j => Polynomial.C (A' i j) + Polynomial.X * Polynomial.C (B' i j)
  let p := M.det
  have hDet (r : ℂ) : p.eval r = (A + r • B).det := by
    rw [← LinearMap.det_toMatrix b]
    change (Polynomial.evalRingHom r) M.det = (LinearMap.toMatrix b b (A + r • B)).det
    rw [RingHom.map_det]
    congr 1
    ext i j
    change (M i j).eval r = (LinearMap.toMatrix b b (A + r • B)) i j
    simp only [M, A', B', Polynomial.eval_add, Polynomial.eval_C, Polynomial.eval_mul,
      Polynomial.eval_X, map_add, map_smul, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
  have hp : p ≠ 0 := by
    intro hp
    have hd := hDet z
    rw [hp, Polynomial.eval_zero] at hd
    have hker := LinearMap.det_eq_zero_iff_ker_ne_bot.mp hd.symm
    exact hker (LinearMap.ker_eq_bot.mpr h)
  by_contra! hall
  apply hp
  apply Polynomial.eq_zero_of_infinite_isRoot
  apply (Set.infinite_range_of_injective Complex.ofReal_injective).mono
  rintro _ ⟨r, rfl⟩
  change p.eval (r : ℂ) = 0
  rw [hDet, LinearMap.det_eq_zero_iff_ker_ne_bot, Ne, LinearMap.ker_eq_bot]
  exact hall r

/-- A positive inclined-pair pairing and ordered later real tests give an
injective scalar real combination. The commutations hold for sign tests
depending only on preceding sign cuts. -/
theorem ordered_real_combination {n : ℕ} (A₁ A₂ Z : Module.End ℂ V) (η : ℂ)
    (A B : Fin n → Module.End ℂ V)
    (hSym : ∀ i, (A i).IsSymmetric)
    (hZ : ∀ i, Z * A i = A i * Z)
    (hB : ∀ i j, i < j → B i * A j = A j * B i)
    (hpos : ∀ u : V, u ≠ 0 → 0 <
      (inner ℂ ((A₁ + η • A₂) u) (Z u)).re + ∑ i, (inner ℂ (A i u) (B i u)).re) :
    ∃ r : ℝ, ∃ s : Fin n → ℝ,
      Function.Injective (A₁ + (r : ℂ) • A₂ + ∑ i, (s i : ℂ) • A i) := by
  induction n generalizing V with
  | zero =>
    have hi : Function.Injective (A₁ + η • A₂) := by
      apply LinearMap.ker_eq_bot.mp
      refine le_bot_iff.mp fun u hu => ?_
      rw [Submodule.mem_bot]
      by_contra hne
      have hp := hpos u hne
      change (A₁ + η • A₂) u = 0 at hu
      simp [hu] at hp
    obtain ⟨r, hr⟩ := real_pencil_direction A₁ A₂ η hi
    exact ⟨r, Fin.elim0, by simpa using hr⟩
  | succ n ih =>
    let j := Fin.last n
    let D := A j
    let K := D.ker
    have hPrefix (i : Fin n) : i.castSucc < j := Fin.castSucc_lt_last _
    have htest (u : K) (hu : u ≠ 0) : 0 <
        (inner ℂ ((compress K A₁ + η • compress K A₂) u) (compress K Z u)).re +
          ∑ i : Fin n, (inner ℂ (compress K (A i.castSucc) u) (compress K (B i.castSucc) u)).re := by
      have hnu : (u : V) ≠ 0 := fun h => hu (Subtype.ext h)
      have hp := hpos (u : V) hnu
      rw [Fin.sum_univ_castSucc] at hp
      have hz : A (Fin.last n) (u : V) = 0 := u.property
      simp only [hz, inner_zero_left, Complex.zero_re, add_zero] at hp
      rw [← compress_smul, ← compress_add, compressed_pairing (hZ j)]
      have hPair (i : Fin n) :
          inner ℂ (compress K (A i.castSucc) u) (compress K (B i.castSucc) u) =
            inner ℂ (A i.castSucc u) (B i.castSucc u) := compressed_pairing (hB _ j (hPrefix i)) u
      simpa only [hPair] using hp
    obtain ⟨r, s, hS⟩ := ih (compress K A₁) (compress K A₂) (compress K Z)
      (fun i => compress K (A i.castSucc)) (fun i => compress K (B i.castSucc))
      (fun i => compress_symm K (hSym _))
      (fun i => compress_ker_commute (hSym j) (hZ j) (hZ _))
      (fun i k hik => compress_ker_commute (hSym j) (hB _ j (hPrefix i)) (hB _ _ (Fin.castSucc_lt_castSucc_iff.mpr hik)))
      htest
    let P := A₁ + (r : ℂ) • A₂ + ∑ i : Fin n, (s i : ℂ) • A i.castSucc
    have hP : Function.Injective (compress K P) := by
      simpa only [P, compress_add, compress_smul, compress_sum] using hS
    obtain ⟨T, hT⟩ := eventually_injective_of_ker_compression P D (hSym j) hP
    refine ⟨r, Fin.snoc s T, ?_⟩
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.snoc_castSucc, Fin.snoc_last, ← add_assoc]
    exact hT T le_rfl

omit [FiniteDimensional ℂ V] in
private theorem commutes_of_in_sign_algebra {s : Set (Module.End ℂ V)} {A Z : Module.End ℂ V}
    (hSign : ∀ S ∈ s, S * A = A * S) (hZ : Z ∈ Algebra.adjoin ℂ s) : Z * A = A * Z := by
  induction hZ using Algebra.adjoin_induction with
  | mem S hS => exact hSign S hS
  | algebraMap z => exact Algebra.commutes z A
  | add x y _ _ hx hy => rw [add_mul, mul_add, hx, hy]
  | mul x y _ _ hx hy =>
    calc
      _ = x * (y * A) := mul_assoc _ _ _
      _ = (x * A) * y := by rw [hy, mul_assoc]
      _ = _ := by rw [hx, mul_assoc]

/-- Sign-sector tests depending only on the indicated cuts automatically
satisfy the commutations in the ordered tangent criterion. -/
theorem ordered_real_combination_of_sign_tests {n : ℕ}
    (A₁ A₂ Z S₁ S₂ : Module.End ℂ V) (η : ℂ) (A B S : Fin n → Module.End ℂ V)
    (hSym : ∀ i, (A i).IsSymmetric)
    (h₁ : ∀ i, S₁ * A i = A i * S₁) (h₂ : ∀ i, S₂ * A i = A i * S₂)
    (hS : ∀ i j, i ≠ j → S i * A j = A j * S i)
    (hZ : Z ∈ Algebra.adjoin ℂ ({S₁, S₂} : Set (Module.End ℂ V)))
    (hB : ∀ i, B i ∈ Algebra.adjoin ℂ
      (({S₁, S₂} : Set (Module.End ℂ V)) ∪ {T | ∃ j ≤ i, S j = T}))
    (hpos : ∀ u : V, u ≠ 0 → 0 <
      (inner ℂ ((A₁ + η • A₂) u) (Z u)).re + ∑ i, (inner ℂ (A i u) (B i u)).re) :
    ∃ r : ℝ, ∃ s : Fin n → ℝ,
      Function.Injective (A₁ + (r : ℂ) • A₂ + ∑ i, (s i : ℂ) • A i) := by
  have hPair (i : Fin n) (T : Module.End ℂ V) (hT : T ∈ ({S₁, S₂} : Set (Module.End ℂ V))) :
      T * A i = A i * T := by
    rcases hT with h | h
    · rw [h]
      exact h₁ i
    · rw [show T = S₂ from h]
      exact h₂ i
  apply ordered_real_combination A₁ A₂ Z η A B hSym _ _ hpos
  · exact fun i => commutes_of_in_sign_algebra (hPair i) hZ
  · intro i j hij
    apply commutes_of_in_sign_algebra _ (hB i)
    rintro T (hT | ⟨k, hki, rfl⟩)
    · exact hPair j T hT
    · exact hS k j (lt_of_le_of_lt hki hij).ne

/-- Only the part of the last derivative on the actual compressed derivative
kernel enters the broken-cut correction. The actual complement inverse is `R`. -/
theorem broken_cut_kernel_pairing (Q T S μ R : Module.End ℂ V) (hQ : Q.IsSymmetric)
    (hμ : μ * Q = Q * μ)
    (hInv : ∀ x ∈ Q.kerᗮ, Q (R x) = x)
    (hRange : ∀ x ∈ Q.kerᗮ, R x ∈ Q.kerᗮ)
    (u : Q.ker) (hNull : compress Q.ker T u = 0) :
    (S (μ u) - Q.ker.starProjection (S (μ u)) = R ((Q * S - S * Q) (μ u))) ∧
    inner ℂ (T u) (S (μ u)) = inner ℂ (R (T u)) ((Q * S - S * Q) (μ u)) := by
  have hLeft (y : V) : R (Q y) = y - Q.ker.starProjection y := by
    have hQy : Q y ∈ Q.kerᗮ := by
      rw [LinearMap.orthogonal_ker, hQ.adjoint_eq]
      exact ⟨y, rfl⟩
    have hPy : Q (Q.ker.starProjection y) = 0 := (Q.ker.orthogonalProjectionOnto y).property
    have hk : R (Q y) - (y - Q.ker.starProjection y) ∈ Q.ker := by
      change Q (R (Q y) - (y - Q.ker.starProjection y)) = 0
      rw [map_sub, map_sub, hInv _ hQy, hPy, sub_zero, sub_self]
    have ho := Q.kerᗮ.sub_mem (hRange _ hQy) (Q.ker.sub_starProjection_mem_orthogonal y)
    have hko : R (Q y) - (y - Q.ker.starProjection y) ∈ Q.ker ⊓ Q.kerᗮ := ⟨hk, ho⟩
    rw [Q.ker.inf_orthogonal_eq_bot, Submodule.mem_bot] at hko
    exact sub_eq_zero.mp hko
  have hTu : T u ∈ Q.kerᗮ := by
    apply Submodule.orthogonalProjectionOnto_eq_zero_iff.mp
    exact hNull
  have hμu : Q (μ u) = 0 := by
    rw [← show μ (Q u) = Q (μ u) from DFunLike.congr_fun hμ (u : V), u.property, map_zero]
  have hcomm : (Q * S - S * Q) (μ u) = Q (S (μ u)) := by
    simp only [LinearMap.sub_apply, Module.End.mul_apply, hμu, map_zero, sub_zero]
  refine ⟨by rw [hcomm, hLeft], ?_⟩
  rw [hcomm, ← hQ, hInv _ hTu]

end PeriodicAcoustic.InclinedTangent

