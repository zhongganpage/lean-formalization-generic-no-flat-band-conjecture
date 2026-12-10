import PeriodicAcoustic.Class47RankOnePivot
import Mathlib.Analysis.Complex.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-! The finite-order Class 47 tests can read the rank-one minors along
the two-variable paths `(s, λ*s²)`. The tests use ordinary coefficients
with no factorial normalization. -/

noncomputable section

open Filter
open scoped Topology ComplexConjugate

namespace PeriodicAcoustic.Class47

variable {ι : Type*} [Fintype ι]

/-- An entry of the Schur matrix on a parabolic real phase line. -/
def parabolicSchurEntry (S : ℝ × ℝ → Matrix (Option ι) (Option ι) ℂ)
    (θ : ℝ) (i j : Option ι) (s : ℝ) : ℂ :=
  S (s,θ*s^2) i j

/-- The entry after normalization by a power of the axial parameter. -/
def parabolicSchurScaledEntry (S : ℝ × ℝ → Matrix (Option ι) (Option ι) ℂ)
    (θ : ℝ) (i j : Option ι) (n : ℕ) (s : ℝ) : ℂ :=
  parabolicSchurEntry S θ i j s / (s:ℂ)^n

/-- Balancing the powers in a vanishing pivot minor gives an exact identity
between the resulting limits on a real parabola. -/
theorem parabolicSchur_pivot_limit
    {S : ℝ × ℝ → Matrix (Option ι) (Option ι) ℂ}
    (hS : ∀ᶠ x : ℝ × ℝ in 𝓝 (0,0), (S x).IsHermitian ∧ (S x).rank ≤ 1)
    (θ : ℝ) (i j : ι) {m n r t : ℕ} (hOrders : m+n = r+t) {a v u w : ℂ}
    (ha : Tendsto (parabolicSchurScaledEntry S θ none none m) (𝓝[≠] 0) (𝓝 a))
    (hv : Tendsto (parabolicSchurScaledEntry S θ (some i) (some j) n) (𝓝[≠] 0) (𝓝 v))
    (hu : Tendsto (parabolicSchurScaledEntry S θ (some i) none r) (𝓝[≠] 0) (𝓝 u))
    (hw : Tendsto (parabolicSchurScaledEntry S θ (some j) none t) (𝓝[≠] 0) (𝓝 w)) :
    a*v = u*conj w := by
  let p (s : ℝ) := (s,θ*s^2)
  have hp : Tendsto p (𝓝[≠] 0) (𝓝 (0,0)) := by
    have hc : Continuous p := continuous_id.prodMk (continuous_const.mul (continuous_id.pow 2))
    simpa only [p,zero_pow (by decide : (2:ℕ) ≠ 0),mul_zero] using
      (hc.continuousAt (x := (0:ℝ))).tendsto.mono_left nhdsWithin_le_nhds
  have hEq : ∀ᶠ s : ℝ in 𝓝[≠] 0,
      parabolicSchurScaledEntry S θ none none m s * parabolicSchurScaledEntry S θ (some i) (some j) n s =
      parabolicSchurScaledEntry S θ (some i) none r s * conj (parabolicSchurScaledEntry S θ (some j) none t s) := by
    filter_upwards [hp.eventually hS] with s hs
    have hMinor := (rankOneSchur_pivot (S (p s)) hs.1 hs.2).1 i j
    simp only [parabolicSchurScaledEntry,parabolicSchurEntry,map_div₀,map_pow,Complex.conj_ofReal,
      div_mul_div_comm,← pow_add,hOrders]
    rw [show (s,θ*s^2) = p s from rfl,hMinor]
  exact tendsto_nhds_unique (ha.mul hv)
    ((hu.mul (Complex.continuous_conj.continuousAt.tendsto.comp hw)).congr'
      (hEq.mono (fun _ h => h.symm)))

/-- Through cubic order the entries supply these coefficients along the
parabolic probes. The cubic column may depend on the chosen parabola. -/
structure SchurParabolicCubicJet (S : ℝ × ℝ → Matrix (Option ι) (Option ι) ℂ) where
  a₂ : ℂ
  aη : ℂ
  u₂ : ι → ℂ
  v₂ : ι → ι → ℂ
  u₃ : ℝ → ι → ℂ
  v₃ : ι → ι → ℂ
  pivot : ∀ θ : ℝ,
    Tendsto (parabolicSchurScaledEntry S θ none none 2) (𝓝[≠] 0) (𝓝 (a₂+θ*aη))
  column₂ : ∀ θ i,
    Tendsto (parabolicSchurScaledEntry S θ (some i) none 2) (𝓝[≠] 0) (𝓝 (u₂ i))
  block₂ : ∀ θ i j,
    Tendsto (parabolicSchurScaledEntry S θ (some i) (some j) 2) (𝓝[≠] 0) (𝓝 (v₂ i j))
  column₃ : ∀ θ i,
    Tendsto (fun s => (parabolicSchurEntry S θ (some i) none s - (s:ℂ)^2*u₂ i)/(s:ℂ)^3)
      (𝓝[≠] 0) (𝓝 (u₃ θ i))
  block₃ : ∀ θ i j,
    Tendsto (fun s => (parabolicSchurEntry S θ (some i) (some j) s - (s:ℂ)^2*v₂ i j)/(s:ℂ)^3)
      (𝓝[≠] 0) (𝓝 (v₃ i j))

private theorem eq_zero_of_mul_conj_eq_zero {z : ℂ} (h : z*conj z = 0) : z = 0 := by
  rcases mul_eq_zero.mp h with h | h
  · exact h
  · simpa only [Complex.conj_conj,map_zero] using congrArg (starRingEnd ℂ) h

/-- Under local rank-one persistence, the transverse derivative of the
pivot forces the quadratic column and both the quadratic and cubic block
coefficients to vanish. -/
theorem SchurParabolicCubicJet.vanish_of_rankOne
    {S : ℝ × ℝ → Matrix (Option ι) (Option ι) ℂ}
    (J : SchurParabolicCubicJet S) (hη : J.aη ≠ 0)
    (hS : ∀ᶠ x : ℝ × ℝ in 𝓝 (0,0), (S x).IsHermitian ∧ (S x).rank ≤ 1) :
    (∀ i, J.u₂ i = 0) ∧ (∀ i j, J.v₂ i j = 0) ∧ (∀ i j, J.v₃ i j = 0) := by
  have hM₂ (θ : ℝ) (i j : ι) :
      (J.a₂+θ*J.aη)*J.v₂ i j = J.u₂ i*conj (J.u₂ j) :=
    parabolicSchur_pivot_limit hS θ i j rfl (J.pivot θ) (J.block₂ θ i j)
      (J.column₂ θ i) (J.column₂ θ j)
  have hV₂ (i j : ι) : J.v₂ i j = 0 := by
    have h0 := hM₂ 0 i j
    have h1 := hM₂ 1 i j
    simp only [Complex.ofReal_zero,zero_mul,add_zero] at h0
    simp only [Complex.ofReal_one,one_mul] at h1
    have h := show J.aη*J.v₂ i j = 0 by linear_combination h1 - h0
    exact (mul_eq_zero.mp h).resolve_left hη
  have hU₂ (i : ι) : J.u₂ i = 0 :=
    eq_zero_of_mul_conj_eq_zero (by simpa only [hV₂,mul_zero] using (hM₂ 0 i i).symm)
  have hU₃ (θ : ℝ) (i : ι) :
      Tendsto (parabolicSchurScaledEntry S θ (some i) none 3) (𝓝[≠] 0) (𝓝 (J.u₃ θ i)) := by
    change Tendsto (fun s => parabolicSchurEntry S θ (some i) none s / (s:ℂ)^3) _ _
    simpa only [hU₂,mul_zero,sub_zero] using J.column₃ θ i
  have hV₃Limit (θ : ℝ) (i j : ι) :
      Tendsto (parabolicSchurScaledEntry S θ (some i) (some j) 3) (𝓝[≠] 0) (𝓝 (J.v₃ i j)) := by
    change Tendsto (fun s => parabolicSchurEntry S θ (some i) (some j) s / (s:ℂ)^3) _ _
    simpa only [hV₂,mul_zero,sub_zero] using J.block₃ θ i j
  refine ⟨hU₂,hV₂,fun i j => ?_⟩
  have hM₃ (θ : ℝ) : (J.a₂+θ*J.aη)*J.v₃ i j = 0 := by
    simpa only [hU₂,zero_mul] using
      parabolicSchur_pivot_limit hS θ i j rfl (J.pivot θ) (hV₃Limit θ i j)
        (J.column₂ θ i) (hU₃ θ j)
  have h0 := hM₃ 0
  have h1 := hM₃ 1
  simp only [Complex.ofReal_zero,zero_mul,add_zero] at h0
  simp only [Complex.ofReal_one,one_mul] at h1
  have h := show J.aη*J.v₃ i j = 0 by linear_combination h1 - h0
  exact (mul_eq_zero.mp h).resolve_left hη

/-- The quartic identity on the axial line follows from the balanced
order-six minor. When the quadratic pivot vanishes, the identities on
two additional parabolas force the axial quartic block to vanish as well. -/
theorem SchurParabolicCubicJet.quartic_of_rankOne
    {S : ℝ × ℝ → Matrix (Option ι) (Option ι) ℂ}
    (J : SchurParabolicCubicJet S) (hη : J.aη ≠ 0)
    (hS : ∀ᶠ x : ℝ × ℝ in 𝓝 (0,0), (S x).IsHermitian ∧ (S x).rank ≤ 1)
    (u₁₁ : ι → ℂ) (v₄ v₂₁ : ι → ι → ℂ)
    (hU₃ : ∀ θ i, J.u₃ θ i = J.u₃ 0 i+θ*u₁₁ i)
    (hV₄ : ∀ θ i j, Tendsto
      (fun s => (parabolicSchurEntry S θ (some i) (some j) s -
        (s:ℂ)^2*J.v₂ i j - (s:ℂ)^3*J.v₃ i j)/(s:ℂ)^4)
      (𝓝[≠] 0) (𝓝 (v₄ i j+θ*v₂₁ i j))) :
    (∀ i j, J.a₂*v₄ i j = J.u₃ 0 i*conj (J.u₃ 0 j)) ∧
      (J.a₂ = 0 → (∀ i, J.u₃ 0 i = 0) ∧ (∀ i j, v₄ i j = 0)) := by
  obtain ⟨hU₂,hV₂,hV₃⟩ := J.vanish_of_rankOne hη hS
  have hULimit (θ : ℝ) (i : ι) :
      Tendsto (parabolicSchurScaledEntry S θ (some i) none 3) (𝓝[≠] 0)
        (𝓝 (J.u₃ 0 i+θ*u₁₁ i)) := by
    change Tendsto (fun s => parabolicSchurEntry S θ (some i) none s / (s:ℂ)^3) _ _
    simpa only [hU₂,mul_zero,sub_zero,hU₃ θ i] using J.column₃ θ i
  have hVLimit (θ : ℝ) (i j : ι) :
      Tendsto (parabolicSchurScaledEntry S θ (some i) (some j) 4) (𝓝[≠] 0)
        (𝓝 (v₄ i j+θ*v₂₁ i j)) := by
    change Tendsto (fun s => parabolicSchurEntry S θ (some i) (some j) s / (s:ℂ)^4) _ _
    simpa only [hV₂,hV₃,mul_zero,sub_zero] using hV₄ θ i j
  have hM (θ : ℝ) (i j : ι) :
      (J.a₂+θ*J.aη)*(v₄ i j+θ*v₂₁ i j) =
        (J.u₃ 0 i+θ*u₁₁ i)*conj (J.u₃ 0 j+θ*u₁₁ j) :=
    parabolicSchur_pivot_limit hS θ i j (m := 2) (n := 4) (r := 3) (t := 3) rfl
      (J.pivot θ) (hVLimit θ i j) (hULimit θ i) (hULimit θ j)
  have hM₀ (i j : ι) : J.a₂*v₄ i j = J.u₃ 0 i*conj (J.u₃ 0 j) := by
    simpa only [Complex.ofReal_zero,zero_mul,add_zero] using hM 0 i j
  refine ⟨hM₀,fun ha => ?_⟩
  have hU₀ (i : ι) : J.u₃ 0 i = 0 :=
    eq_zero_of_mul_conj_eq_zero (by simpa only [ha,zero_mul] using (hM₀ i i).symm)
  refine ⟨hU₀,fun i j => ?_⟩
  have h1 := hM 1 i j
  have h2 := hM 2 i j
  simp only [ha,hU₀,zero_add,Complex.ofReal_one,one_mul] at h1
  simp only [ha,hU₀,zero_add,Complex.ofReal_ofNat,map_mul,map_ofNat] at h2
  have he : 2*(J.aη*v₄ i j) = 0 := by linear_combination 4*h1 - h2
  exact (mul_eq_zero.mp ((mul_eq_zero.mp he).resolve_left (by norm_num))).resolve_left hη

private theorem rank_le_one_of_det_zero (M : Matrix (Option Unit) (Option Unit) ℂ)
    (h : M.det = 0) : M.rank ≤ 1 := by
  have hNot : ¬ Function.Injective M.mulVecLin := by
    intro hInject
    have hM := Matrix.mulVec_injective_iff_isUnit.mp hInject
    exact (isUnit_iff_ne_zero.mp (M.isUnit_iff_isUnit_det.mp hM)) h
  have hKer : 0 < Module.finrank ℂ M.mulVecLin.ker := by
    apply Nat.pos_of_ne_zero
    intro h₀
    exact hNot ((LinearMap.ker_eq_bot).mp (Submodule.finrank_eq_zero.mp h₀))
  have hDim := M.mulVecLin.finrank_range_add_finrank_ker
  change M.rank + Module.finrank ℂ M.mulVecLin.ker = Module.finrank ℂ (Option Unit → ℂ) at hDim
  simp only [Module.finrank_fintype_fun_eq_card,Fintype.card_option,Fintype.card_unit] at hDim
  omega

/-- For a one-dimensional mean-zero kernel, any nonzero quadratic column
or quadratic or cubic block coefficient gives nonzero determinants
arbitrarily close to the crossing in the real two-phase chart. -/
theorem SchurParabolicCubicJet.frequently_det_ne_zero
    {S : ℝ × ℝ → Matrix (Option Unit) (Option Unit) ℂ}
    (J : SchurParabolicCubicJet S) (hη : J.aη ≠ 0)
    (hH : ∀ᶠ x : ℝ × ℝ in 𝓝 (0,0), (S x).IsHermitian)
    (hTest : J.u₂ () ≠ 0 ∨ J.v₂ () () ≠ 0 ∨ J.v₃ () () ≠ 0) :
    ∃ᶠ x : ℝ × ℝ in 𝓝 (0,0), (S x).det ≠ 0 := by
  intro hZero
  have hS : ∀ᶠ x : ℝ × ℝ in 𝓝 (0,0), (S x).IsHermitian ∧ (S x).rank ≤ 1 := by
    filter_upwards [hH,hZero] with x hx hz
    exact ⟨hx,rank_le_one_of_det_zero _ (not_ne_iff.mp hz)⟩
  obtain ⟨hu,hv,hw⟩ := J.vanish_of_rankOne hη hS
  rcases hTest with h | h | h
  · exact h (hu ())
  · exact h (hv () ())
  · exact h (hw () ())

end PeriodicAcoustic.Class47
