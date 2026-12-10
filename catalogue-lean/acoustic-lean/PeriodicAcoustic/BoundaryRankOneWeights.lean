import PeriodicAcoustic.BoundaryRankOnePencil
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.PSeries

/-! Explicit coefficients for the injective rank-one boundary pencil. -/

noncomputable section

open Filter
open scoped Topology ENNReal InnerProductSpace ComplexConjugate

namespace PeriodicAcoustic.BoundaryRankOne

/-- Subexponential tail scale. -/
def decay (n : ℕ) : ℝ := Real.exp (-Real.sqrt ((n : ℝ) + 1))

theorem decay_pos (n : ℕ) : 0 < decay n := Real.exp_pos _

theorem decay_le_one (n : ℕ) : decay n ≤ 1 :=
  Real.exp_le_one_iff.mpr (neg_nonpos.mpr (Real.sqrt_nonneg _))

theorem decay_antitone : Antitone decay := by
  intro j n hj
  exact Real.exp_le_exp.mpr (neg_le_neg (Real.sqrt_le_sqrt (by exact_mod_cast Nat.add_le_add_right hj 1)))

private theorem sqrt_index_tendsto : Tendsto (fun n : ℕ => Real.sqrt ((n : ℝ) + 1)) atTop atTop := by
  have h : Tendsto ((↑) : ℕ → ℝ) atTop atTop := tendsto_natCast_atTop_atTop
  have h' := Real.tendsto_sqrt_atTop.comp (h.comp (tendsto_add_atTop_nat 1))
  convert h' using 1
  funext n
  change Real.sqrt ((n : ℝ) + 1) = Real.sqrt ((n + 1 : ℕ) : ℝ)
  push_cast
  rfl

theorem decay_tendsto_zero : Tendsto decay atTop (𝓝 0) :=
  Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp sqrt_index_tendsto)

theorem decay_summable : Summable decay := by
  have hs : Summable (fun n : ℕ => 1 / ((n : ℝ) + 1) ^ 2) := by
    simpa only [Nat.cast_add, Nat.cast_one] using (summable_nat_add_iff 1).mpr
      (Real.summable_one_div_nat_pow.mpr (by decide : 1 < 2))
  apply hs.of_norm_bounded_eventually_nat
  have hb := (Real.isLittleO_pow_exp_atTop (n := 4)).bound (show (0 : ℝ) < 1 by norm_num)
  filter_upwards [sqrt_index_tendsto.eventually hb] with n hn
  have hN : 0 < (n : ℝ) + 1 := by positivity
  have hsqrt := Real.sq_sqrt hN.le
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (pow_nonneg (Real.sqrt_nonneg _) _),
    abs_of_pos (Real.exp_pos _), one_mul] at hn
  have hpow : (Real.sqrt ((n : ℝ) + 1)) ^ 4 = ((n : ℝ) + 1) ^ 2 := by
    rw [show (4 : ℕ) = 2 * 2 by decide, pow_mul, hsqrt]
  rw [Real.norm_eq_abs, abs_of_pos (decay_pos n), decay, Real.exp_neg, one_div]
  exact (inv_le_inv₀ (Real.exp_pos _) (sq_pos_of_pos hN)).mpr (hpow ▸ hn)

private def large (n : ℕ) : ℝ := (Real.sqrt (1 + decay n ^ 2))⁻¹

private theorem large_pos (n : ℕ) : 0 < large n := inv_pos.mpr (Real.sqrt_pos.mpr (by positivity))

private theorem large_le_one (n : ℕ) : large n ≤ 1 := by
  unfold large
  apply inv_le_one_of_one_le₀
  have h : (1 : ℝ) ≤ 1 + decay n ^ 2 := le_add_of_nonneg_right (sq_nonneg _)
  simpa only [Real.sqrt_one] using Real.sqrt_le_sqrt h

private theorem half_le_large (n : ℕ) : (1 / 2 : ℝ) ≤ large n := by
  have hr : decay n ^ 2 ≤ 1 := by
    simpa only [one_pow] using pow_le_pow_left₀ (decay_pos n).le (decay_le_one n) 2
  have hs : Real.sqrt (1 + decay n ^ 2) ≤ 2 := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]
    apply Real.sqrt_le_sqrt
    nlinarith only [hr]
  simpa only [large, one_div] using
    (inv_le_inv₀ (show (0 : ℝ) < 2 by norm_num) (Real.sqrt_pos.mpr (by positivity))).mpr hs

private theorem large_sq (n : ℕ) : large n ^ 2 = (1 + decay n ^ 2)⁻¹ := by
  rw [large, inv_pow, Real.sq_sqrt (by positivity)]

private def firstWeight (n : ℕ) : ℝ :=
  if n % 2 = 0 then large n else decay n * large n

private def secondWeight (n : ℕ) : ℝ :=
  if n % 2 = 0 then decay n * large n else large n

private theorem firstWeight_pos (n : ℕ) : 0 < firstWeight n := by
  unfold firstWeight
  split
  · exact large_pos n
  · exact mul_pos (decay_pos n) (large_pos n)

private theorem secondWeight_pos (n : ℕ) : 0 < secondWeight n := by
  unfold secondWeight
  split
  · exact mul_pos (decay_pos n) (large_pos n)
  · exact large_pos n

private theorem rotationIdentity (n : ℕ) : firstWeight n ^ 2 + secondWeight n ^ 2 = 1 := by
  have h : large n ^ 2 + (decay n * large n) ^ 2 = 1 := by
    rw [mul_pow, large_sq]
    field_simp
  unfold firstWeight secondWeight
  split
  · exact h
  · simpa only [add_comm] using h

private def rawProfile : Seq := mkSeq (fun n => (decay n : ℂ)) (by
  apply decay_summable.of_nonneg_of_le (fun _ => sq_nonneg _)
  intro n
  rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (decay_pos n), pow_two]
  exact mul_le_of_le_one_left (decay_pos n).le (decay_le_one n))

private theorem rawProfile_norm_pos : 0 < ‖rawProfile‖ := by
  apply norm_pos_iff.mpr
  intro hz
  have h := congrArg (fun x : Seq => x 0) hz
  have h0 : (decay 0 : ℂ) = 0 := by simpa [rawProfile] using h
  exact (Complex.ofReal_ne_zero.mpr (decay_pos 0).ne') h0

private def unitProfile : Seq := ((‖rawProfile‖ : ℂ)⁻¹) • rawProfile

private theorem unitProfile_norm : ‖unitProfile‖ = 1 := by
  rw [unitProfile, norm_smul, norm_inv, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos rawProfile_norm_pos, inv_mul_cancel₀ rawProfile_norm_pos.ne']

private theorem unitProfile_coeff (n : ℕ) : unitProfile n = (decay n / ‖rawProfile‖ : ℝ) := by
  change ((‖rawProfile‖ : ℂ)⁻¹) * (decay n : ℂ) = _
  rw [Complex.ofReal_div, div_eq_mul_inv, mul_comm]

/-- Both rows exchange their large and small weights at alternating labels. -/
def explicitRotation : RotationData where
  a := firstWeight
  b := secondWeight
  a_pos := firstWeight_pos
  b_pos := secondWeight_pos
  rotation := rotationIdentity
  p := unitProfile
  p_norm := unitProfile_norm

theorem explicitRotation_tailWeight (n : ℕ) :
    explicitRotation.tailWeight n = decay n / (1 + decay n ^ 2) := by
  change firstWeight n * secondWeight n = _
  by_cases hn : n % 2 = 0
  · rw [firstWeight, secondWeight, ite_eq_left hn, ite_eq_left hn]
    rw [show large n * (decay n * large n) = decay n * large n ^ 2 by ring, large_sq, div_eq_mul_inv]
  · rw [firstWeight, secondWeight, ite_eq_right hn, ite_eq_right hn]
    rw [show decay n * large n * large n = decay n * large n ^ 2 by ring, large_sq, div_eq_mul_inv]

theorem explicitRotation_tailWeight_bounds (n : ℕ) :
    decay n / 2 ≤ explicitRotation.tailWeight n ∧ explicitRotation.tailWeight n ≤ decay n := by
  rw [explicitRotation_tailWeight]
  have hr : decay n ^ 2 ≤ 1 := by
    simpa only [one_pow] using pow_le_pow_left₀ (decay_pos n).le (decay_le_one n) 2
  constructor
  · exact div_le_div_of_nonneg_left (decay_pos n).le (by positivity) (by linarith)
  · exact div_le_self (decay_pos n).le (le_add_of_nonneg_right (sq_nonneg _))

private theorem tailWeight_strictAnti : StrictAnti explicitRotation.tailWeight := by
  intro j n hj
  have hδ : decay n < decay j := Real.exp_lt_exp.mpr (neg_lt_neg (Real.sqrt_lt_sqrt
    (by positivity) (by exact_mod_cast Nat.add_lt_add_right hj 1)))
  have hδ' : decay n < 1 := Real.exp_lt_one_iff.mpr (neg_neg_of_pos (Real.sqrt_pos.mpr (by positivity)))
  have hProd : decay n * decay j < 1 :=
    (mul_le_of_le_one_right (decay_pos n).le (decay_le_one j)).trans_lt hδ'
  rw [explicitRotation_tailWeight, explicitRotation_tailWeight]
  apply (div_lt_div_iff₀ (by positivity) (by positivity)).mpr
  nlinarith only [mul_pos (sub_pos.mpr hδ) (sub_pos.mpr hProd)]

private theorem large_den_norm_lower (z : ℂ) (hz : z ≠ 0) :
    ∃ l : ℝ, 0 < l ∧ ∃ N : ℕ, ∀ n ≥ N,
      l ≤ ‖(explicitRotation.a n : ℂ) + z * (explicitRotation.b n : ℂ)‖ := by
  have hzN := norm_pos_iff.mpr hz
  let ε := min (1 / (2 * ‖z‖)) (‖z‖ / 2)
  have hε : 0 < ε := lt_min (by positivity) (by positivity)
  have hsmall : ∀ᶠ n in atTop, decay n ≤ ε := decay_tendsto_zero.eventually (ge_mem_nhds hε)
  obtain ⟨N, hN⟩ := eventually_atTop.mp hsmall
  refine ⟨min 1 ‖z‖ / 4, div_pos (lt_min zero_lt_one hzN) (by norm_num), N, ?_⟩
  intro n hn
  have hl := half_le_large n
  have hr := hN n hn
  have h₁ : ‖z‖ * decay n ≤ 1 / 2 := by
    have ht := (le_div_iff₀ (show 0 < 2 * ‖z‖ by positivity)).mp ((show decay n ≤ min _ _ from hr).trans (min_le_left _ _))
    nlinarith only [ht]
  have h₂ : decay n ≤ ‖z‖ / 2 := hr.trans (min_le_right _ _)
  change _ ≤ ‖(firstWeight n : ℂ) + z * (secondWeight n : ℂ)‖
  by_cases hpar : n % 2 = 0
  · rw [firstWeight, secondWeight, ite_eq_left hpar, ite_eq_left hpar, Complex.ofReal_mul]
    rw [show (large n : ℂ) + z * ((decay n : ℂ) * (large n : ℂ)) =
      (large n : ℂ) * (1 + z * (decay n : ℂ)) by ring, norm_mul,
      Complex.norm_real, Real.norm_eq_abs, abs_of_pos (large_pos n)]
    have hnorm : (1 / 2 : ℝ) ≤ ‖1 + z * (decay n : ℂ)‖ := by
      have h := norm_sub_le (1 + z * (decay n : ℂ)) (z * (decay n : ℂ))
      rw [add_sub_cancel_right, norm_one, norm_mul, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos (decay_pos n)] at h
      linarith only [h, h₁]
    calc
      _ ≤ (1 : ℝ) / 4 := div_le_div_of_nonneg_right (min_le_left _ _) (by norm_num)
      _ = (1 / 2) * (1 / 2) := by ring
      _ ≤ _ := mul_le_mul hl hnorm (by norm_num) (large_pos n).le
  · rw [firstWeight, secondWeight, ite_eq_right hpar, ite_eq_right hpar, Complex.ofReal_mul]
    rw [show (decay n : ℂ) * (large n : ℂ) + z * (large n : ℂ) =
      (large n : ℂ) * ((decay n : ℂ) + z) by ring, norm_mul,
      Complex.norm_real, Real.norm_eq_abs, abs_of_pos (large_pos n)]
    have hnorm : ‖z‖ / 2 ≤ ‖(decay n : ℂ) + z‖ := by
      have h := norm_sub_le (z + (decay n : ℂ)) (decay n : ℂ)
      rw [add_sub_cancel_right, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (decay_pos n),
        add_comm z] at h
      linarith only [h, h₂]
    calc
      _ ≤ ‖z‖ / 4 := div_le_div_of_nonneg_right (min_le_right _ _) (by norm_num)
      _ = (1 / 2) * (‖z‖ / 2) := by ring
      _ ≤ _ := mul_le_mul hl hnorm (by positivity) (large_pos n).le

theorem explicitRotation_pencil_has_nonzero_kernel (z : ℂ) (hz : z ≠ 0) :
    ∃ x : OneMore, x ≠ 0 ∧ (1 + z • explicitRotation.transfer + z⁻¹ • explicitRotation.transfer.adjoint) x = 0 :=
  explicitRotation.pencil_has_nonzero_kernel z hz (large_den_norm_lower z hz)

private theorem not_mem_squared_of_constant_subsequence (f : ℕ → ℂ) (m : ℕ → ℕ)
    (hm : Tendsto m atTop atTop) {c : ℂ} (hc : c ≠ 0) (hEq : ∀ n, f (m n) = c) :
    ¬ Memℓp f 2 := by
  intro hf
  have hs : Summable (fun n => ‖f n‖ ^ 2) := by
    simpa only [ENNReal.toReal_ofNat, Real.rpow_two] using hf.summable (by norm_num)
  have h := hs.tendsto_atTop_zero.comp hm
  change Tendsto (fun n => ‖f (m n)‖ ^ 2) atTop (𝓝 0) at h
  have ht : Tendsto (fun _ : ℕ => ‖c‖ ^ 2) atTop (𝓝 0) := by
    simpa only [hEq] using h
  exact (sq_pos_of_pos (norm_pos_iff.mpr hc)).ne' (tendsto_nhds_unique tendsto_const_nhds ht)

theorem explicitRotation_transfer_injective : Function.Injective explicitRotation.transfer := by
  apply explicitRotation.transfer_injective
  refine not_mem_squared_of_constant_subsequence _ (fun n => 2 * n) ?_
    (inv_ne_zero (Complex.ofReal_ne_zero.mpr rawProfile_norm_pos.ne')) ?_
  · apply tendsto_atTop.2
    intro m
    filter_upwards [eventually_ge_atTop m] with n hn
    omega
  · intro n
    let j := 2 * n
    have hj : j % 2 = 0 := by dsimp [j]; omega
    change ((firstWeight j : ℂ) * unitProfile j) / (secondWeight j : ℂ) = (‖rawProfile‖ : ℂ)⁻¹
    rw [firstWeight, secondWeight, ite_eq_left hj, ite_eq_left hj, unitProfile_coeff,
      Complex.ofReal_mul, Complex.ofReal_div]
    field_simp [Complex.ofReal_ne_zero.mpr (decay_pos j).ne',
      Complex.ofReal_ne_zero.mpr (large_pos j).ne', Complex.ofReal_ne_zero.mpr rawProfile_norm_pos.ne']

theorem explicitRotation_transfer_adjoint_injective : Function.Injective explicitRotation.transfer.adjoint := by
  apply explicitRotation.transfer_adjoint_injective
  refine not_mem_squared_of_constant_subsequence _ (fun n => 2 * n + 1) ?_
    (inv_ne_zero (Complex.ofReal_ne_zero.mpr rawProfile_norm_pos.ne')) ?_
  · apply tendsto_atTop.2
    intro m
    filter_upwards [eventually_ge_atTop m] with n hn
    omega
  · intro n
    let j := 2 * n + 1
    have hj : j % 2 ≠ 0 := by dsimp [j]; omega
    change ((secondWeight j : ℂ) * unitProfile j) / (firstWeight j : ℂ) = (‖rawProfile‖ : ℂ)⁻¹
    rw [firstWeight, secondWeight, ite_eq_right hj, ite_eq_right hj, unitProfile_coeff,
      Complex.ofReal_mul, Complex.ofReal_div]
    field_simp [Complex.ofReal_ne_zero.mpr (decay_pos j).ne',
      Complex.ofReal_ne_zero.mpr (large_pos j).ne', Complex.ofReal_ne_zero.mpr rawProfile_norm_pos.ne']

private def scaledProfile (n : ℕ) : ℂ := unitProfile n / (Real.sqrt (explicitRotation.tailWeight n) : ℂ)

private theorem scaledProfile_summable : Summable (fun n => ‖scaledProfile n‖ ^ 2) := by
  apply (decay_summable.mul_left (2 / ‖rawProfile‖ ^ 2)).of_nonneg_of_le (fun _ => sq_nonneg _)
  intro n
  rw [scaledProfile, unitProfile_coeff, norm_div, Complex.norm_real, Complex.norm_real,
    Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _),
    abs_of_nonneg (div_nonneg (decay_pos n).le rawProfile_norm_pos.le), div_pow, div_pow,
    Real.sq_sqrt (explicitRotation.tailWeight_pos n).le]
  calc
    _ ≤ (decay n ^ 2 / ‖rawProfile‖ ^ 2) / (decay n / 2) :=
      div_le_div_of_nonneg_left (by positivity) (half_pos (decay_pos n)) (explicitRotation_tailWeight_bounds n).1
    _ = _ := by field_simp [(decay_pos n).ne', rawProfile_norm_pos.ne']

private def profileColumn : Seq := explicitRotation.A (explicitRotation.A (mkSeq scaledProfile scaledProfile_summable))

private theorem profileColumn_eq_tail (n : ℕ) :
    (Real.sqrt (explicitRotation.tailWeight n) : ℂ) * profileColumn n =
      (explicitRotation.a n : ℂ) ^ 2 * explicitRotation.p n := by
  have h : (Real.sqrt (explicitRotation.tailWeight n) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sqrt_ne_zero'.mpr (explicitRotation.tailWeight_pos n))
  simp only [profileColumn, RotationData.A_apply, mkSeq_apply, scaledProfile]
  change _ = (explicitRotation.a n : ℂ) ^ 2 * unitProfile n
  rw [show _ * (_ * (_ * (_ / _))) = (explicitRotation.a n : ℂ) ^ 2 *
    ((unitProfile n / ((Real.sqrt (explicitRotation.tailWeight n) : ℝ) : ℂ)) *
      ((Real.sqrt (explicitRotation.tailWeight n) : ℝ) : ℂ)) by ring,
    div_mul_cancel₀ _ h]

private theorem explicitRotation_sqrt_tail :
    ∀ ε > 0, ∃ S : Finset ℕ, ∀ n ∉ S, Real.sqrt (explicitRotation.tailWeight n) ≤ ε := by
  intro ε hε
  obtain ⟨N, hN⟩ := eventually_atTop.mp (decay_tendsto_zero.eventually (ge_mem_nhds (sq_pos_of_pos hε)))
  refine ⟨Finset.range N, fun n hn => ?_⟩
  rw [← Real.sqrt_sq hε.le]
  exact Real.sqrt_le_sqrt ((explicitRotation_tailWeight_bounds n).2.trans (hN n (by
    simpa only [Finset.mem_range, not_lt] using hn)))

/-- An explicit compact positive reference for the injective rank-one transfer. -/
def explicitReference : OneMore →L[ℂ] OneMore := explicitRotation.positiveReference profileColumn

theorem explicitReference_compact : IsCompactOperator explicitReference :=
  explicitRotation.positiveReference_isCompactOperator profileColumn explicitRotation_sqrt_tail

theorem explicitReference_symmetric : explicitReference.toLinearMap.IsSymmetric :=
  explicitRotation.positiveReference_symmetric profileColumn

theorem explicitReference_injective : Function.Injective explicitReference :=
  explicitRotation.positiveReference_injective profileColumn

theorem explicitReference_positive (x : OneMore) : 0 ≤ (inner ℂ x (explicitReference x)).re := by
  rw [explicitReference, explicitRotation.positiveReference_inner profileColumn x, Complex.add_re]
  rw [← Complex.ofReal_pow, ← Complex.ofReal_pow, Complex.ofReal_re, Complex.ofReal_re]
  positivity

theorem explicitRotation_transfer_rankOne :
    ∃ v : OneMore, explicitRotation.transfer = explicitReference +
      InnerProductSpace.rankOne ℂ (WithLp.toLp 2 (0, 1)) v :=
  explicitRotation.transfer_rankOne_perturbation profileColumn profileColumn_eq_tail

/-- The compact positive reference is diagonal in a complete Hilbert basis,
with strictly positive real diagonal entries. -/
theorem explicitReference_positive_diagonal :
    ∃ (ι : Type) (B : HilbertBasis ι ℂ OneMore) (d : ι → ℝ),
      ∀ i, 0 < d i ∧ explicitReference (B i) = (d i : ℂ) • B i := by
  let D := explicitReference
  let X (z : Class69.CompactEigenvalue) := Class69.CompactEigenBlock D z
  have hD := explicitReference_symmetric
  obtain ⟨b, _, _, hComplete⟩ := Class69.exists_complete_compactEigenBlock_basis D
    explicitReference_compact hD explicitReference_injective (fun _ => 0) (by intro z x y; simp)
  let ι := Σ z : Class69.CompactEigenvalue, Fin (Module.finrank ℂ (X z))
  let f (i : ι) : OneMore := b i.1 i.2
  have hO : Orthonormal ℂ f := by
    constructor
    · rintro ⟨z, j⟩
      exact (b z).orthonormal.norm_eq_one j
    · rintro ⟨z, i⟩ ⟨w, j⟩ hij
      by_cases hz : z = w
      · subst w
        exact (b z).orthonormal.2 (fun h => hij (by cases h; rfl))
      · exact hD.orthogonalFamily_eigenspaces (fun h => hz (Subtype.ext h)) (b z i) (b w j)
  have hspan : (Submodule.span ℂ (Set.range f))ᗮ = ⊥ := by
    apply (Submodule.eq_bot_iff _).mpr
    intro v hv
    apply hComplete v
    intro z j
    exact (Submodule.mem_orthogonal _ _).mp hv _ (Submodule.subset_span ⟨⟨z, j⟩, rfl⟩)
  let B := HilbertBasis.mkOfOrthogonalEqBot hO hspan
  have hB : ⇑B = f := HilbertBasis.coe_mkOfOrthogonalEqBot hO hspan
  refine ⟨ι, B, fun i => i.1.val.re, fun i => ?_⟩
  have hf : D (f i) = i.1.val • f i := Module.End.mem_eigenspace_iff.mp (b i.1 i.2).property
  have hne : f i ≠ 0 := by
    intro hz
    exact (zero_ne_one : (0 : ℝ) ≠ 1) (by simpa [hz] using hO.norm_eq_one i)
  have he : Module.End.HasEigenvalue D.toLinearMap i.1.val :=
    Module.End.hasEigenvalue_of_hasEigenvector ⟨(b i.1 i.2).property, hne⟩
  have hreal := Complex.conj_eq_iff_re.mp (hD.conj_eigenvalue_eq_self he)
  have hp : 0 ≤ i.1.val.re := by
    have h := explicitReference_positive (f i)
    change 0 ≤ (inner ℂ (f i) (D (f i))).re at h
    rw [hf, inner_smul_right, inner_self_eq_norm_sq_to_K, hO.norm_eq_one] at h
    simpa using h
  have hp' : i.1.val.re ≠ 0 := by
    intro h
    exact i.1.property (by simpa [h] using hreal.symm)
  exact ⟨lt_of_le_of_ne hp hp'.symm, by rw [hB]; simpa only [hreal] using hf⟩

theorem explicitRotation_transfer_compact : IsCompactOperator explicitRotation.transfer := by
  obtain ⟨v, hv⟩ := explicitRotation_transfer_rankOne
  rw [hv]
  apply explicitReference_compact.add
  have h := (isCompactOperator_id_iff_finiteDimensional (𝕜 := ℂ) (E := ℂ)).mpr inferInstance
  exact (h.clm_comp ((ContinuousLinearMap.id ℂ ℂ).smulRight (injScalar 1))).comp_clm (innerSL ℂ v)

theorem explicitRotation_transfer_denseRange : DenseRange explicitRotation.transfer := by
  have hk : explicitRotation.transfer.adjoint.ker = ⊥ :=
    LinearMap.ker_eq_bot.mpr explicitRotation_transfer_adjoint_injective
  have h := explicitRotation.transfer.adjoint.orthogonal_ker
  rw [hk, Submodule.bot_orthogonal_eq_top, ContinuousLinearMap.adjoint_adjoint] at h
  exact Submodule.dense_iff_topologicalClosure_eq_top.mpr h.symm

def HasRealCoordinates (x : OneMore) : Prop := (∀ n, (x.fst n).im = 0) ∧ x.snd.im = 0

private theorem inner_of_real_seq (x y : Seq) (hx : ∀ n, (x n).im = 0) (hy : ∀ n, (y n).im = 0) :
    (inner ℂ x y).im = 0 := by
  have h := (lp.hasSum_inner x y).mapL Complex.imCLM
  change HasSum (fun n => (inner ℂ (x n) (y n)).im) (inner ℂ x y).im at h
  have hzero (n : ℕ) : (inner ℂ (x n) (y n)).im = 0 := by
    simp [Complex.mul_im, hx n, hy n]
  simpa only [hzero, tsum_zero] using h.tsum_eq.symm

private theorem explicitProfile_real (n : ℕ) : (explicitRotation.p n).im = 0 := by
  change (unitProfile n).im = 0
  rw [unitProfile_coeff, Complex.ofReal_im]

private theorem profileColumn_real (n : ℕ) : (profileColumn n).im = 0 := by
  simp [profileColumn, scaledProfile, unitProfile_coeff, ← Complex.ofReal_div, Complex.mul_im]

private theorem real_transfer_snd (x : OneMore) (hx : HasRealCoordinates x) :
    (explicitRotation.transfer x).snd.im = 0 := by
  rw [explicitRotation.transfer_snd, Complex.neg_im, inner_of_real_seq]
  · simp
  · intro n
    simp [Complex.mul_im, explicitProfile_real n]
  · intro n
    simp [Complex.add_im, Complex.mul_im, explicitProfile_real n, hx.1 n, hx.2]

private theorem real_reference_snd (x : OneMore) (hx : HasRealCoordinates x) :
    (explicitReference x).snd.im = 0 := by
  rw [explicitReference, explicitRotation.positiveReference_snd, Complex.add_im, hx.2, add_zero]
  apply inner_of_real_seq _ _ profileColumn_real
  intro n
  simp [Complex.add_im, Complex.mul_im, profileColumn_real n, hx.1 n, hx.2]

/-- The rank-one perturbation may be taken with real vectors. -/
theorem explicitRotation_transfer_real_rankOne :
    ∃ v : OneMore, HasRealCoordinates v ∧ explicitRotation.transfer = explicitReference +
      InnerProductSpace.rankOne ℂ (injScalar 1) v := by
  obtain ⟨v, hv⟩ := explicitRotation_transfer_rankOne
  have hReal (x : OneMore) (hx : HasRealCoordinates x) : (inner ℂ v x).im = 0 := by
    have h := congrArg (fun L : OneMore →L[ℂ] OneMore => (L x).snd.im) hv
    change (explicitRotation.transfer x).snd.im =
      ((explicitReference x).snd + inner ℂ v x * 1).im at h
    rwa [real_transfer_snd x hx, mul_one, Complex.add_im, real_reference_snd x hx, zero_add, eq_comm] at h
  refine ⟨v, ⟨?_, ?_⟩, hv⟩
  · intro n
    have hx : HasRealCoordinates (injSeq (coordinate n)) := by
      refine ⟨fun j => ?_, Complex.zero_im⟩
      change (coordinate n j).im = 0
      simp only [coordinate, lp.single_apply, Pi.single_apply]
      split <;> simp
    have h := hReal (injSeq (coordinate n)) hx
    rw [WithLp.prod_inner_apply] at h
    change (inner ℂ v.fst (coordinate n) + inner ℂ v.snd 0).im = 0 at h
    rw [inner_zero_right, add_zero, ← inner_conj_symm] at h
    simpa [coordinate, lp.inner_single_left] using h
  · have hx : HasRealCoordinates (injScalar 1) := ⟨fun _ => Complex.zero_im, Complex.one_im⟩
    have h := hReal (injScalar 1) hx
    rw [WithLp.prod_inner_apply] at h
    change (inner ℂ v.fst 0 + inner ℂ v.snd 1).im = 0 at h
    simpa [RCLike.inner_apply'] using h

private theorem referenceColumn_positive (n : ℕ) :
    ∃ r : ℝ, 0 < r ∧ explicitRotation.sqrtTail profileColumn n = (r : ℂ) := by
  refine ⟨(explicitRotation.a n) ^ 2 * (decay n / ‖rawProfile‖),
    mul_pos (sq_pos_of_pos (explicitRotation.a_pos n)) (div_pos (decay_pos n) rawProfile_norm_pos), ?_⟩
  rw [explicitRotation.sqrtTail_apply, profileColumn_eq_tail, Complex.ofReal_mul, Complex.ofReal_pow]
  change _ * unitProfile n = _
  rw [unitProfile_coeff]

private theorem profileColumn_ne_zero (n : ℕ) : profileColumn n ≠ 0 := by
  intro h
  obtain ⟨r, hr, hEq⟩ := referenceColumn_positive n
  rw [explicitRotation.sqrtTail_apply, h, mul_zero] at hEq
  exact (Complex.ofReal_ne_zero.mpr hr.ne') hEq.symm

private theorem sqrTail_coordinate (n : ℕ) :
    explicitRotation.sqrtTail (coordinate n) =
      (Real.sqrt (explicitRotation.tailWeight n) : ℂ) • coordinate n := by
  apply lp.ext
  funext j
  change (Real.sqrt (explicitRotation.tailWeight j) : ℂ) * coordinate n j =
    (Real.sqrt (explicitRotation.tailWeight n) : ℂ) * coordinate n j
  by_cases h : j = n
  · rw [h]
  · have h0 : coordinate n j = 0 := by simp [coordinate, lp.single_apply, h]
    rw [h0, mul_zero, mul_zero]

private theorem reference_eigen_coordinate {x : OneMore} {mu : ℝ}
    (h : explicitReference x = (mu : ℂ) • x) (n : ℕ) :
    ((explicitRotation.tailWeight n : ℂ) - (mu : ℂ)) * x.fst n +
      x.snd * explicitRotation.sqrtTail profileColumn n = 0 := by
  have h' := congrArg (fun y : OneMore => y.fst n) h
  change (explicitRotation.positiveReference profileColumn x).fst n = (mu : ℂ) * x.fst n at h'
  rw [explicitRotation.positiveReference_fst] at h'
  linear_combination h'

private theorem reference_eigen_snd_ne_zero {x : OneMore} {mu : ℝ} (hx : x ≠ 0)
    (h : explicitReference x = (mu : ℂ) • x) : x.snd ≠ 0 := by
  intro hs
  have hfst : x.fst ≠ 0 := by
    intro hf
    exact hx ((WithLp.prodContinuousLinearEquiv 2 ℂ Seq ℂ).injective (Prod.ext hf hs))
  obtain ⟨i, hi⟩ : ∃ i, x.fst i ≠ 0 := by
    by_contra! h0
    exact hfst (lp.ext (funext h0))
  have hd (n : ℕ) (hn : x.fst n ≠ 0) : explicitRotation.tailWeight n = mu := by
    have hn' := reference_eigen_coordinate h n
    rw [hs, zero_mul, add_zero] at hn'
    exact Complex.ofReal_injective (sub_eq_zero.mp ((mul_eq_zero.mp hn').resolve_right hn))
  have hcoord : x.fst = x.fst i • coordinate i := by
    apply lp.ext
    funext n
    change x.fst n = x.fst i * coordinate i n
    by_cases hni : n = i
    · simp [hni, coordinate]
    · have hn0 : x.fst n = 0 := by
        by_contra hn
        exact hni (tailWeight_strictAnti.injective ((hd n hn).trans (hd i hi).symm))
      simp [coordinate, lp.single_apply, hni, hn0]
  have hrow := congrArg (fun y : OneMore => y.snd) h
  change (explicitRotation.positiveReference profileColumn x).snd = (mu : ℂ) * x.snd at hrow
  rw [explicitRotation.positiveReference_snd, hs, add_zero, mul_zero] at hrow
  have hFac : explicitRotation.referenceFactor profileColumn x =
      explicitRotation.sqrtTail (x.fst i • coordinate i) := by
    change explicitRotation.sqrtTail x.fst + x.snd • profileColumn = _
    rw [hs, zero_smul, add_zero]
    exact congrArg explicitRotation.sqrtTail hcoord
  rw [hFac, map_smul, sqrTail_coordinate, inner_smul_right, inner_smul_right,
    ← inner_conj_symm] at hrow
  have h0 : (inner ℂ (coordinate i) profileColumn) ≠ 0 := by
    simpa [coordinate, lp.inner_single_left] using profileColumn_ne_zero i
  exact (mul_ne_zero hi (mul_ne_zero
    (Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (explicitRotation.tailWeight_pos i)).ne')
    ((map_ne_zero_iff _ (starRingEnd ℂ).injective).mpr h0))) hrow

private theorem reference_eigen_real {x : OneMore} {mu : ℝ} (hs : x.snd.im = 0) (hx : x.snd ≠ 0)
    (h : explicitReference x = (mu : ℂ) • x) : HasRealCoordinates x := by
  refine ⟨fun n => ?_, hs⟩
  obtain ⟨r, hr, he⟩ := referenceColumn_positive n
  have hc := reference_eigen_coordinate h n
  rw [he, ← Complex.ofReal_sub] at hc
  have hd : explicitRotation.tailWeight n - mu ≠ 0 := by
    intro hd
    rw [hd, Complex.ofReal_zero, zero_mul, zero_add] at hc
    exact (mul_ne_zero hx (Complex.ofReal_ne_zero.mpr hr.ne')) hc
  have hI := congrArg Complex.im hc
  simp only [Complex.add_im, Complex.mul_im, Complex.ofReal_im, Complex.ofReal_re, zero_mul,
    mul_zero, add_zero, hs, Complex.zero_im] at hI
  exact (mul_eq_zero.mp hI).resolve_left hd

/-- The diagonalizing basis can be chosen real in the same coordinates as
the two real vectors of the rank-one change. -/
theorem explicitReference_positive_real_diagonal :
    ∃ (ι : Type) (B : HilbertBasis ι ℂ OneMore) (d : ι → ℝ),
      ∀ i, HasRealCoordinates (B i) ∧ 0 < d i ∧ explicitReference (B i) = (d i : ℂ) • B i := by
  obtain ⟨ι, B, d, hB⟩ := explicitReference_positive_diagonal
  have hs (i : ι) : (B i).snd ≠ 0 :=
    reference_eigen_snd_ne_zero (B.orthonormal.ne_zero i) (hB i).2
  let c (i : ι) : ℂ := (‖(B i).snd‖ : ℂ) / (B i).snd
  have hc (i : ι) : ‖c i‖ = 1 := by
    change ‖(‖(B i).snd‖ : ℂ) / (B i).snd‖ = 1
    rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _),
      div_self (norm_ne_zero_iff.mpr (hs i))]
  have hcne (i : ι) : c i ≠ 0 := norm_ne_zero_iff.mp (by rw [hc]; exact one_ne_zero)
  let f (i : ι) : OneMore := c i • B i
  have hfO : Orthonormal ℂ f := by
    constructor
    · intro i
      change ‖c i • B i‖ = 1
      rw [norm_smul, hc, one_mul, B.orthonormal.norm_eq_one]
    · intro i j hij
      change inner ℂ (c i • B i) (c j • B j) = 0
      rw [inner_smul_left, inner_smul_right, B.orthonormal.2 hij, mul_zero, mul_zero]
  have hfSpan : (Submodule.span ℂ (Set.range f))ᗮ = ⊥ := by
    apply (Submodule.eq_bot_iff _).mpr
    intro x hx
    apply B.repr.injective
    apply lp.ext
    funext i
    have h := (Submodule.mem_orthogonal _ _).mp hx (f i) (Submodule.subset_span ⟨i, rfl⟩)
    change inner ℂ (c i • B i) x = 0 at h
    rw [inner_smul_left] at h
    rw [B.repr_apply_apply, map_zero]
    exact (mul_eq_zero.mp h).resolve_left ((map_ne_zero_iff _ (starRingEnd ℂ).injective).mpr (hcne i))
  let B' := HilbertBasis.mkOfOrthogonalEqBot hfO hfSpan
  have hB' : ⇑B' = f := HilbertBasis.coe_mkOfOrthogonalEqBot hfO hfSpan
  refine ⟨ι, B', d, fun i => ?_⟩
  rw [hB']
  have he : explicitReference (f i) = (d i : ℂ) • f i := by
    change explicitReference (c i • B i) = (d i : ℂ) • c i • B i
    rw [map_smul, (hB i).2, smul_comm (c i) (d i : ℂ)]
  have hscalar : (f i).snd = (‖(B i).snd‖ : ℂ) := by
    change c i * (B i).snd = _
    exact div_mul_cancel₀ _ (hs i)
  refine ⟨reference_eigen_real ?_ (reference_eigen_snd_ne_zero (hfO.ne_zero i) he) he, (hB i).1, he⟩
  rw [hscalar, Complex.ofReal_im]

/-- The transfer is a real rank-one change of a positive diagonal in a single
common coordinate system. -/
theorem explicitRotation_transfer_real_rankOne_of_positive_diagonal :
    ∃ (ι : Type) (B : HilbertBasis ι ℂ OneMore) (d : ι → ℝ) (u v : OneMore),
      (∀ i, 0 < d i) ∧
      (∀ (x : OneMore) i, B.repr (explicitReference x) i = (d i : ℂ) * B.repr x i) ∧
      (∀ i, (B.repr u i).im = 0 ∧ (B.repr v i).im = 0) ∧
      explicitRotation.transfer = explicitReference + InnerProductSpace.rankOne ℂ u v := by
  obtain ⟨ι, B, d, hB⟩ := explicitReference_positive_real_diagonal
  obtain ⟨v, hv, hC⟩ := explicitRotation_transfer_real_rankOne
  let u := injScalar 1
  have hu : HasRealCoordinates u := ⟨fun _ => Complex.zero_im, Complex.one_im⟩
  have hRepr (x : OneMore) (hx : HasRealCoordinates x) (i : ι) : (B.repr x i).im = 0 := by
    have hBi := (hB i).1
    rw [B.repr_apply_apply, WithLp.prod_inner_apply, Complex.add_im]
    change (inner ℂ (B i).fst x.fst).im + (inner ℂ (B i).snd x.snd).im = 0
    rw [inner_of_real_seq (B i).fst x.fst hBi.1 hx.1, zero_add]
    simp [Complex.mul_im, hBi.2, hx.2]
  refine ⟨ι, B, d, u, v, fun i => (hB i).2.1, fun x i => ?_, fun i => ⟨hRepr u hu i, hRepr v hv i⟩, hC⟩
  have hS : inner ℂ (explicitReference (B i)) x = inner ℂ (B i) (explicitReference x) :=
    explicitReference_symmetric (B i) x
  rw [B.repr_apply_apply, B.repr_apply_apply, ← hS, (hB i).2.2, inner_smul_left, Complex.conj_ofReal]

private def liftedCoordinate (n : ℕ) : OneMore := injSeq (coordinate n)

private theorem coordSupport (N : ℕ) (x : OneMore)
    (hx : x ∈ Submodule.span ℂ (Set.range (fun i : Fin (N + 1) => liftedCoordinate i))) :
    x.snd = 0 ∧ ∀ j > N, x.fst j = 0 := by
  refine Submodule.span_induction (p := fun x _ => x.snd = 0 ∧ ∀ j > N, x.fst j = 0) ?_ ?_ ?_ ?_ hx
  · rintro _ ⟨i, rfl⟩
    refine ⟨rfl, fun j hj => ?_⟩
    have hne : j ≠ (i : ℕ) := by have := i.isLt; omega
    simp [liftedCoordinate, coordinate, lp.single_apply, hne]
  · exact ⟨rfl, fun _ _ => rfl⟩
  · intro x y _ _ hx hy
    refine ⟨?_, fun j hj => ?_⟩
    · change x.snd + y.snd = 0
      rw [hx.1, hy.1, add_zero]
    · change x.fst j + y.fst j = 0
      rw [hx.2 j hj, hy.2 j hj, add_zero]
  · intro c x _ hx
    refine ⟨?_, fun j hj => ?_⟩
    · change c * x.snd = 0
      rw [hx.1, mul_zero]
    · change c * x.fst j = 0
      rw [hx.2 j hj, mul_zero]

private theorem reference_bound_on_prefix (N : ℕ) (x : OneMore)
    (hx : x ∈ Submodule.span ℂ (Set.range (fun i : Fin (N + 1) => liftedCoordinate i))) :
    decay N / 2 * ‖x‖ ≤ ‖explicitReference x‖ := by
  have h := coordSupport N x hx
  have hn : ‖x‖ = ‖x.fst‖ := by
    rw [WithLp.prod_norm_eq_of_L2, h.1, norm_zero, zero_pow (by decide : (2 : ℕ) ≠ 0),
      add_zero, Real.sqrt_sq (norm_nonneg _)]
  apply le_trans _ (WithLp.norm_fst_le Seq (explicitReference x))
  apply (sq_le_sq₀ (mul_nonneg (half_pos (decay_pos N)).le (norm_nonneg _)) (norm_nonneg _)).mp
  rw [hn, mul_pow, seqNorm x.fst, seqNorm (explicitReference x).fst, ← tsum_mul_left]
  apply ((seqSummable x.fst).mul_left _).tsum_le_tsum _ (seqSummable (explicitReference x).fst)
  intro j
  rw [explicitReference, explicitRotation.positiveReference_fst, h.1, zero_mul, add_zero,
    norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (explicitRotation.tailWeight_pos j), mul_pow]
  by_cases hj : j ≤ N
  · have hδ := (div_le_div_of_nonneg_right (decay_antitone hj) (by norm_num : (0 : ℝ) ≤ 2)).trans
      (explicitRotation_tailWeight_bounds j).1
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (half_pos (decay_pos N)).le hδ 2) (sq_nonneg _)
  · rw [h.2 j (by omega), norm_zero]
    simp

/-- Every rank-at-most-`N` approximation to the positive reference has error
at least half the explicit decay at `N`. -/
theorem explicitReference_finite_rank_error_lower (N : ℕ) (A : OneMore →L[ℂ] OneMore)
    [FiniteDimensional ℂ A.range] (hA : Module.finrank ℂ A.range ≤ N) :
    decay N / 2 ≤ ‖explicitReference - A‖ := by
  let v (i : Fin (N + 1)) := liftedCoordinate i
  let W := Submodule.span ℂ (Set.range v)
  let : FiniteDimensional ℂ W := FiniteDimensional.span_of_finite ℂ (Set.finite_range v)
  let S : W →ₗ[ℂ] OneMore := A.toLinearMap.comp W.subtype
  have hI : Function.Injective injSeq := by
    intro x y h
    exact congrArg (fun z : OneMore => z.fst) h
  have hv : LinearIndependent ℂ v := by
    exact (coordinate_orthonormal.linearIndependent.comp _ Fin.val_injective).map' injSeq.toLinearMap
      (LinearMap.ker_eq_bot.mpr hI)
  have hW : Module.finrank ℂ W = N + 1 := by
    simpa only [W, Fintype.card_fin] using finrank_span_eq_card hv
  have hs : Module.finrank ℂ S.range ≤ N :=
    (Submodule.finrank_mono (show S.range ≤ A.range from fun _ ⟨x, h⟩ => ⟨x, h⟩)).trans hA
  have hker : S.ker ≠ ⊥ := by
    intro h
    have hd := S.finrank_range_add_finrank_ker
    rw [h, finrank_bot, add_zero, hW] at hd
    omega
  obtain ⟨x, hx, hx0⟩ := S.ker.ne_bot_iff.mp hker
  have hx' : A x = 0 := hx
  have hnorm : 0 < ‖(x : OneMore)‖ := norm_pos_iff.mpr (fun h => hx0 (Subtype.ext h))
  apply le_of_mul_le_mul_right _ hnorm
  refine (reference_bound_on_prefix N x x.property).trans ?_
  simpa only [sub_apply, hx', sub_zero] using (explicitReference - A).le_opNorm (x : OneMore)

/-- Removing the first `N` diagonal coordinates and the two remaining rows or
columns leaves an operator of norm at most the explicit decay at `N`. -/
theorem explicitReference_finite_rank_error_upper (N : ℕ) :
    ∃ A : OneMore →L[ℂ] OneMore, FiniteDimensional ℂ A.range ∧
      Module.finrank ℂ A.range ≤ N + 2 ∧ ‖explicitReference - A‖ ≤ decay N := by
  classical
  let d := explicitRotation.tailWeight
  let g (j : ℕ) : ℂ := if j < N then 0 else (d j : ℂ)
  have hg (j : ℕ) : ‖g j‖ ≤ decay N := by
    by_cases h : j < N
    · simpa [g, h] using (decay_pos N).le
    · change ‖if j < N then 0 else (d j : ℂ)‖ ≤ decay N
      rw [ite_eq_right h, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos (explicitRotation.tailWeight_pos j)]
      exact (explicitRotation_tailWeight_bounds j).2.trans (decay_antitone (by omega))
  let M := seqMultiplier g (decay N) hg
  let E := extendedMultiplier M
  let A := explicitReference - E
  let q := explicitRotation.sqrtTail profileColumn
  let v : Fin N ⊕ Bool → OneMore
    | .inl i => liftedCoordinate i
    | .inr false => injSeq q
    | .inr true => injScalar 1
  let W := Submodule.span ℂ (Set.range v)
  let : FiniteDimensional ℂ W := FiniteDimensional.span_of_finite ℂ (Set.finite_range v)
  have hAW : A.range ≤ W := by
    rintro _ ⟨x, rfl⟩
    change (explicitReference - E) x ∈ W
    let H := ∑ j ∈ Finset.range N, ((d j : ℂ) * x.fst j) • liftedCoordinate j
    have hx : (explicitReference - E) x =
        H + x.snd • injSeq q + (explicitReference x).snd • injScalar 1 := by
      apply (WithLp.prodContinuousLinearEquiv 2 ℂ Seq ℂ).injective
      refine Prod.ext ?_ ?_
      · change fstL ((explicitReference - E) x) = fstL (H + x.snd • injSeq q + (explicitReference x).snd • injScalar 1)
        rw [sub_apply, map_sub, map_add, map_add, map_smul, map_smul]
        unfold H
        rw [map_sum]
        simp only [map_smul, fstL_apply, injSeq_apply, injScalar_apply, WithLp.toLp_fst,
          smul_zero, add_zero]
        apply lp.ext
        funext i
        simp only [lp.coeFn_sub, lp.coeFn_add, lp.coeFn_sum, lp.coeFn_smul, Pi.add_apply, Pi.sub_apply,
          Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
        change (explicitReference x).fst i - M x.fst i =
          (∑ j ∈ Finset.range N, (d j : ℂ) * x.fst j * coordinate j i) + x.snd * q i
        rw [explicitReference, explicitRotation.positiveReference_fst, seqMultiplier_apply]
        simp only [coordinate, lp.single_apply, Pi.single_apply, mul_ite, mul_one, mul_zero,
          Finset.sum_ite_eq, Finset.mem_range]
        by_cases hi : i < N <;> simp [g, hi, d, q]
      · change sndL ((explicitReference - E) x) = sndL (H + x.snd • injSeq q + (explicitReference x).snd • injScalar 1)
        rw [sub_apply, map_sub, map_add, map_add, map_smul, map_smul]
        unfold H
        rw [map_sum]
        simp [map_smul, E, liftedCoordinate]
    rw [hx]
    apply W.add_mem (W.add_mem ?_ ?_) ?_
    · exact W.sum_mem (fun j hj => W.smul_mem _ (Submodule.subset_span
        ⟨.inl ⟨j, Finset.mem_range.mp hj⟩, rfl⟩))
    · exact W.smul_mem _ (Submodule.subset_span ⟨.inr false, rfl⟩)
    · exact W.smul_mem _ (Submodule.subset_span ⟨.inr true, rfl⟩)
  refine ⟨A, Submodule.finiteDimensional_of_le hAW, ?_, ?_⟩
  · exact (Submodule.finrank_mono hAW).trans (by
      change (Set.range v).finrank ℂ ≤ N + 2
      simpa only [Fintype.card_sum, Fintype.card_fin, Fintype.card_bool] using
        (finrank_range_le_card (R := ℂ) v))
  · rw [show explicitReference - A = E by simp [A]]
    exact (extendedMultiplier_norm_le M).trans (seqMultiplier_norm_le g (decay N) hg)

/-- The operator-norm error of best approximation by rank at most `N`.
For compact Hilbert-space operators these are the singular values, indexed
from zero. -/
def rankApproximationError (D : OneMore →L[ℂ] OneMore) (N : ℕ) : ℝ :=
  sInf {e | ∃ A : OneMore →L[ℂ] OneMore, FiniteDimensional ℂ A.range ∧
    Module.finrank ℂ A.range ≤ N ∧ e = ‖D - A‖}

theorem explicitReference_singular_size (N : ℕ) :
    decay N / 2 ≤ rankApproximationError explicitReference N ∧
      rankApproximationError explicitReference (N + 2) ≤ decay N := by
  constructor
  · unfold rankApproximationError
    apply le_csInf
    · refine ⟨‖explicitReference - 0‖, 0, ?_, ?_, rfl⟩
      · change FiniteDimensional ℂ (LinearMap.range (0 : OneMore →ₗ[ℂ] OneMore))
        rw [LinearMap.range_zero]
        infer_instance
      · change Module.finrank ℂ (LinearMap.range (0 : OneMore →ₗ[ℂ] OneMore)) ≤ N
        rw [LinearMap.range_zero, finrank_bot]
        exact Nat.zero_le N
    · rintro _ ⟨A, hDim, hA, rfl⟩
      exact @explicitReference_finite_rank_error_lower N A hDim hA
  · obtain ⟨A, hDim, hA, h⟩ := explicitReference_finite_rank_error_upper N
    refine le_trans ?_ h
    unfold rankApproximationError
    apply csInf_le
    · exact ⟨0, by rintro _ ⟨B, _, _, rfl⟩; exact norm_nonneg _⟩
    · exact ⟨A, hDim, hA, rfl⟩

end PeriodicAcoustic.BoundaryRankOne
