import PeriodicAcoustic.PeriodicRayleighGap
import PeriodicAcoustic.FourierCompactness
import PeriodicAcoustic.InertiaBracket
import PeriodicAcoustic.WeakModeTests
import Mathlib.Analysis.InnerProductSpace.Rayleigh

/-! Compactness at the first periodic Rayleigh threshold. -/

noncomputable section

open Set MeasureTheory UnitAddTorus Filter
open scoped InnerProductSpace Topology ComplexConjugate

namespace PeriodicAcoustic

attribute [local instance] circleHaarMeasureSpace

private abbrev V := formGraphValue 0

private def graphEnergy (A : Field) (hA : BoundedField A) (u : formGraph 0) : ℝ :=
  (inner ℂ u (formPencil A hA 0 0 u)).re

private theorem graphEnergy_eq (A : Field) (hA : BoundedField A) (u : formGraph 0) :
    graphEnergy A hA u = (weakForm A (formGraphEquiv 0 u) (formGraphEquiv 0 u)).re := by
  simp only [graphEnergy, inner_formPencil, weakForm_eq_fieldEntryCLM A hA, shiftedFormGrad,
    Pi.zero_apply, Complex.ofReal_zero, zero_smul, add_zero, zero_mul, sub_zero]
  rfl

private theorem graphEnergy_smul (A : Field) (hA : BoundedField A) (c : ℝ) (u : formGraph 0) :
    graphEnergy A hA ((c : ℂ) • u) = c^2 * graphEnergy A hA u := by
  unfold graphEnergy
  rw [map_smul, inner_smul_left u _ (c : ℂ), inner_smul_right u _ (c : ℂ), Complex.conj_ofReal]
  simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, sq, mul_assoc]

private theorem normalized_minimizingSequence {A : Field} {a : ℝ} (ha : 0 ≤ a)
    (hA : BoundedField A) (he : RealElliptic A a) :
    ∃ u : ℕ → formGraph 0, (∀ n, ‖V (u n)‖ = 1 ∧ mFourierCoeff (V (u n)) 0 = 0) ∧
      Antitone (fun n => graphEnergy A hA (u n)) ∧
      Tendsto (fun n => graphEnergy A hA (u n)) atTop (𝓝 (periodicRayleighThreshold A)) := by
  obtain ⟨w, hw, hwmono, hwt⟩ := periodicRayleigh_minimizingSequence ha hA he
  let g (n : ℕ) := (formGraphEquiv 0).symm (w n)
  let u (n : ℕ) := ((‖(w n).val‖⁻¹ : ℝ) : ℂ) • g n
  have hv (n : ℕ) : V (g n) = (w n).val := rfl
  have hwpos (n : ℕ) : 0 < ‖(w n).val‖ := norm_pos_iff.mpr (hw n).1
  have hq (n : ℕ) : graphEnergy A hA (u n) = (weakForm A (w n) (w n)).re / ‖(w n).val‖^2 := by
    dsimp only [u]
    rw [graphEnergy_smul, graphEnergy_eq, inv_pow, div_eq_inv_mul]
    rfl
  refine ⟨u, fun n => ⟨?_, ?_⟩, ?_, ?_⟩
  · simp [u, hv, norm_smul, (hwpos n).ne']
  · dsimp only [u]
    rw [map_smul, hv, ← coefficientCLM_apply, map_smul, coefficientCLM_apply, (hw n).2, smul_zero]
  · simpa only [hq] using hwmono
  · simpa only [hq] using hwt

private theorem graphEnergy_floor {A : Field} {a : ℝ} (hA : BoundedField A)
    (he : RealElliptic A a) (u : formGraph 0) :
    a * kinetic 0 (mFourierCoeff (V u)) ≤ graphEnergy A hA u := by
  rw [graphEnergy_eq]
  exact weakForm_floor hA he (formGraphEquiv 0 u)

private theorem subsequence_L2 {A : Field} {a : ℝ} (ha : 0 < a)
    (hA : BoundedField A) (he : RealElliptic A a) :
    ∃ (v : ℕ → formGraph 0) (f : CellL2), (∀ n, ‖V (v n)‖ = 1 ∧ mFourierCoeff (V (v n)) 0 = 0) ∧
      Tendsto (fun n => graphEnergy A hA (v n)) atTop (𝓝 (periodicRayleighThreshold A)) ∧
      Tendsto (fun n => V (v n)) atTop (𝓝 f) := by
  obtain ⟨u, hu, hm, ht⟩ := normalized_minimizingSequence ha.le hA he
  let B := graphEnergy A hA (u 0) / a
  have hmem (n : ℕ) : V (u n) ∈ periodicEnergyBall 1 B := by
    refine (mem_periodicEnergyBall_iff _ _ _).mpr ⟨?_, ?_, ?_⟩
    · rw [mass_eq_norm, (hu n).1, one_pow]
    · let w := formGraphEquiv 0 (u n)
      exact (gradient_parseval 0 w.val w.grad w.grad_coeff).summable
    · apply (le_div_iff₀ ha).mpr
      rw [mul_comm]
      exact (graphEnergy_floor hA he (u n)).trans (hm (Nat.zero_le n))
  obtain ⟨f, _, φ, hφ, hlim⟩ := (isCompact_periodicEnergyBall 1 B).tendsto_subseq hmem
  exact ⟨u ∘ φ, f, fun n => hu (φ n), ht.comp hφ.tendsto_atTop, hlim⟩

private theorem graphEnergy_rayleigh_bound {A : Field} {a : ℝ} (ha : 0 ≤ a)
    (hA : BoundedField A) (he : RealElliptic A a) (u : formGraph 0)
    (hm : mFourierCoeff (V u) 0 = 0) :
    periodicRayleighThreshold A * ‖V u‖^2 ≤ graphEnergy A hA u := by
  by_cases hz : V u = 0
  · have hu := formGraph_zero_of_value_zero 0 u hz
    simp [hu, graphEnergy]
  · rw [graphEnergy_eq]
    apply (le_div_iff₀ (sq_pos_of_pos (norm_pos_iff.mpr hz))).mp
    exact csInf_le ⟨_, periodicRayleigh_lowerBound ha hA he⟩ ⟨formGraphEquiv 0 u, hz, hm, rfl⟩

private theorem energy_parallelogram (A : Field) (hA : BoundedField A) (u v : formGraph 0) :
    graphEnergy A hA (u+v) + graphEnergy A hA (u-v) = 2*graphEnergy A hA u + 2*graphEnergy A hA v := by
  simp only [graphEnergy, map_add, map_sub, inner_add_left, inner_add_right,
    inner_sub_left, inner_sub_right, Complex.add_re, Complex.sub_re]
  ring

private theorem graphNorm_bound {A : Field} {a : ℝ} (hA : BoundedField A)
    (he : RealElliptic A a) (u : formGraph 0) :
    a * ‖u‖^2 ≤ a * ‖V u‖^2 + graphEnergy A hA u := by
  let w := formGraphEquiv 0 u
  have hk := (gradient_parseval 0 w.val w.grad w.grad_coeff).tsum_eq
  have hv : kinetic 0 (mFourierCoeff w.val) = ∑ j, ‖w.grad j‖^2 := by
    refine hk.trans (Finset.sum_congr rfl fun j _ => ?_)
    exact (mass_fourierCoeff _).symm.trans (mass_eq_norm _)
  have hn := formGraph_norm_sq 0 u
  change ‖u‖^2 = ‖V u‖^2 + ∑ j, ‖w.grad j‖^2 at hn
  rw [hn, ← hv, mul_add]
  exact add_le_add_right (graphEnergy_floor hA he u) _

private theorem normalized_sequence_cauchy {A : Field} {a : ℝ} (ha : 0 < a)
    (hA : BoundedField A) (he : RealElliptic A a) (u : ℕ → formGraph 0) (f : CellL2)
    (hn : ∀ m, ‖V (u m)‖ = 1 ∧ mFourierCoeff (V (u m)) 0 = 0)
    (hq : Tendsto (fun n => graphEnergy A hA (u n)) atTop (𝓝 (periodicRayleighThreshold A)))
    (hv : Tendsto (fun n => V (u n)) atTop (𝓝 f)) : CauchySeq u := by
  let e := periodicRayleighThreshold A
  let Q := graphEnergy A hA
  have hf : ‖f‖ = 1 := tendsto_nhds_unique hv.norm (by simpa only [fun n => (hn n).1] using
    (tendsto_const_nhds : Tendsto (fun _ : ℕ => (1 : ℝ)) atTop (𝓝 1)))
  have hf2 : ‖f + f‖ = 2 := by
    rw [← two_smul ℝ f, norm_smul, hf, mul_one]
    norm_num
  let b (p : ℕ × ℕ) := (a * ‖V (u p.1) - V (u p.2)‖^2 +
    (2 * Q (u p.1) + 2 * Q (u p.2) - e * ‖V (u p.1) + V (u p.2)‖^2)) / a
  have hfst : Tendsto (Prod.fst : ℕ × ℕ → ℕ) atTop atTop :=
    tendsto_atTop_atTop.mpr fun n => ⟨(n,n), fun _ h => h.1⟩
  have hsnd : Tendsto (Prod.snd : ℕ × ℕ → ℕ) atTop atTop :=
    tendsto_atTop_atTop.mpr fun n => ⟨(n,n), fun _ h => h.2⟩
  have ht₁ : Tendsto (fun p : ℕ × ℕ => V (u p.1)) atTop (𝓝 f) := hv.comp hfst
  have ht₂ : Tendsto (fun p : ℕ × ℕ => V (u p.2)) atTop (𝓝 f) := hv.comp hsnd
  have hq₁ : Tendsto (fun p : ℕ × ℕ => Q (u p.1)) atTop (𝓝 e) := hq.comp hfst
  have hq₂ : Tendsto (fun p : ℕ × ℕ => Q (u p.2)) atTop (𝓝 e) := hq.comp hsnd
  have ht : Tendsto b atTop (𝓝 0) := by
    have h := (((ht₁.sub ht₂).norm.pow 2).const_mul a).add
      (((hq₁.const_mul 2).add (hq₂.const_mul 2)).sub (((ht₁.add ht₂).norm.pow 2).const_mul e))
    convert (h.div_const a) using 1
    simp [hf2]
    ring
  have hbound (p : ℕ × ℕ) : ‖u p.1 - u p.2‖^2 ≤ b p := by
    have hm : mFourierCoeff (V (u p.1 + u p.2)) 0 = 0 := by
      rw [map_add, ← coefficientCLM_apply, map_add, coefficientCLM_apply, coefficientCLM_apply,
        (hn _).2, (hn _).2, add_zero]
    have hs := graphEnergy_rayleigh_bound ha.le hA he _ hm
    rw [map_add] at hs
    have hg := graphNorm_bound hA he (u p.1-u p.2)
    rw [map_sub] at hg
    apply (le_div_iff₀ ha).mpr
    dsimp only [b, Q, e]
    linarith only [hg, hs, energy_parallelogram A hA (u p.1) (u p.2)]
  have ht' : Tendsto (fun p : ℕ × ℕ => ‖u p.1-u p.2‖^2) atTop (𝓝 0) :=
    squeeze_zero (fun _ => sq_nonneg _) hbound ht
  rw [cauchySeq_iff_tendsto_dist_atTop_0]
  simpa only [Real.sqrt_sq (norm_nonneg _), Real.sqrt_zero, dist_eq_norm] using ht'.sqrt

/-- A nonzero mean-zero periodic vector attains the Rayleigh infimum.
Strong compactness in L² and the energy parallelogram identity turn the
normalized minimizing sequence into a Cauchy sequence in the form graph. -/
theorem periodicRayleighThreshold_attained (A : Field) (a : ℝ) (ha : 0 < a)
    (hA : BoundedField A) (he : RealElliptic A a) :
    periodicRayleighThreshold A ∈ periodicRayleighSet A := by
  obtain ⟨u, f, hu, hq, hv⟩ := subsequence_L2 ha hA he
  obtain ⟨g, hg⟩ := cauchySeq_tendsto_of_complete (normalized_sequence_cauchy ha hA he u f hu hq hv)
  have hv' := (V.continuous.tendsto g).comp hg
  have hn : ‖V g‖ = 1 := tendsto_nhds_unique hv'.norm (by
    simpa only [Function.comp_apply, fun n => (hu n).1] using
      (tendsto_const_nhds : Tendsto (fun _ : ℕ => (1 : ℝ)) atTop (𝓝 1)))
  have hm := ((coefficientCLM 0).continuous.tendsto _).comp hv'
  have hc : coefficientCLM 0 (V g) = 0 := tendsto_nhds_unique hm (by
    change Tendsto (fun n => coefficientCLM 0 (V (u n))) atTop (𝓝 0)
    simpa only [coefficientCLM_apply, fun n => (hu n).2] using
      (tendsto_const_nhds : Tendsto (fun _ : ℕ => (0 : ℂ)) atTop (𝓝 0)))
  have hQc : Continuous (graphEnergy A hA) := by unfold graphEnergy; fun_prop
  have heq := tendsto_nhds_unique ((hQc.tendsto g).comp hg) hq
  refine ⟨formGraphEquiv 0 g, (norm_ne_zero_iff.mp (hn.trans_ne one_ne_zero)), ?_, ?_⟩
  · change mFourierCoeff (V g) 0 = 0
    rwa [coefficientCLM_apply] at hc
  · change _ / ‖V g‖^2 = _
    rw [← graphEnergy_eq, hn, one_pow, div_one]
    exact heq

private theorem periodic_pencil_inner (A : Field) (hA : BoundedField A) (E : ℝ)
    (u v : formGraph 0) : inner ℂ v (formPencil A hA E 0 u) =
      weakForm A (formGraphEquiv 0 v) (formGraphEquiv 0 u) - (E : ℂ) * inner ℂ (V v) (V u) := by
  simp only [inner_formPencil, weakForm_eq_fieldEntryCLM A hA, shiftedFormGrad,
    Pi.zero_apply, Complex.ofReal_zero, zero_smul, add_zero]
  rfl

private abbrev meanZero := exteriorGraph 0 ({0} : Finset Index)

private theorem meanZero_iff (u : formGraph 0) :
    u ∈ meanZero ↔ mFourierCoeff (V u) 0 = 0 := by
  rw [mem_exteriorGraph]
  simp only [Finset.mem_singleton, forall_eq]
  rfl

private theorem zero_of_quadratic_min {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (T : H →L[ℂ] H)
    (hs : ∀ v u : H, inner ℂ (T v) u = inner ℂ v (T u))
    (hpos : ∀ u : H, 0 ≤ (inner ℂ u (T u)).re) (v : H) (hv : (inner ℂ v (T v)).re = 0) :
    T v = 0 := by
  have hT : IsSelfAdjoint T := ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mpr hs
  have hq (u : H) : T.reApplyInnerSelf u = (inner ℂ u (T u)).re := congrArg Complex.re (hs u u)
  have hx := (hq v).trans hv
  have hmin : IsMinOn T.reApplyInnerSelf (Metric.sphere 0 ‖v‖) v :=
    isMinOn_iff.mpr fun z _ => by rw [hx, hq]; exact hpos z
  have h := hT.eq_smul_self_of_isLocalExtrOn (Or.inl hmin.localize)
  simpa [ContinuousLinearMap.rayleighQuotient, hx] using h

private theorem zero_pairing_on_submodule {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (S : Submodule ℂ H) [CompleteSpace S] (P : H →L[ℂ] H)
    (hs : ∀ u v, inner ℂ (P u) v = inner ℂ u (P v))
    (hpos : ∀ u ∈ S, 0 ≤ (inner ℂ u (P u)).re) (u : H) (hu : u ∈ S)
    (hzero : (inner ℂ u (P u)).re = 0) (v : H) (hv : v ∈ S) : inner ℂ v (P u) = 0 := by
  let T : S →L[ℂ] S := S.orthogonalProjectionOnto.comp (P.comp S.subtypeL)
  have hright (x y : S) : inner ℂ x (T y) = inner ℂ x.1 (P y.1) :=
    S.inner_orthogonalProjectionOnto_eq_of_mem_left x _
  have hleft (x y : S) : inner ℂ (T x) y = inner ℂ (P x.1) y.1 :=
    S.inner_orthogonalProjectionOnto_eq_of_mem_right y _
  have hsT (x y : S) : inner ℂ (T x) y = inner ℂ x (T y) := by rw [hleft, hright, hs]
  let x : S := ⟨u, hu⟩
  have hker : T x = 0 := zero_of_quadratic_min T hsT
    (fun z => by rw [hright]; exact hpos z.1 z.2) x (by rw [hright]; exact hzero)
  have h := hright (⟨v, hv⟩ : S) x
  rw [hker, inner_zero_right] at h
  exact h.symm

private theorem pencil_re (A : Field) (hA : BoundedField A) (E : ℝ) (z : formGraph 0) :
    (inner ℂ z (formPencil A hA E 0 z)).re = graphEnergy A hA z - E * ‖V z‖^2 := by
  have hnorm : (inner ℂ (V z) (V z)).re = ‖V z‖^2 := (norm_sq_eq_re_inner (𝕜 := ℂ) _).symm
  rw [periodic_pencil_inner, graphEnergy_eq, Complex.sub_re, Complex.mul_re, Complex.ofReal_re,
    Complex.ofReal_im, zero_mul, sub_zero, hnorm]

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1600000 in
/-- For symmetric conductivities, a minimizer solves the full periodic weak
equation. Stationarity on the mean-zero graph gives each nonzero Fourier test,
and the omitted constant test follows from the zero mean. -/
theorem periodicRayleighThreshold_present (A : Field) (a : ℝ) (ha : 0 < a)
    (hA : BoundedField A) (he : RealElliptic A a) (hs : ∀ x i j, A x i j = A x j i) :
    Present A 0 (periodicRayleighThreshold A) := by
  obtain ⟨w, hw, hm, hq⟩ := periodicRayleighThreshold_attained A a ha hA he
  let e := periodicRayleighThreshold A
  let P := formPencil A hA e 0
  let g := (formGraphEquiv 0).symm w
  have hpos (z : formGraph 0) (hz : z ∈ meanZero) : 0 ≤ (inner ℂ z (P z)).re := by
    rw [show P = formPencil A hA e 0 from rfl, pencil_re, sub_nonneg]
    exact graphEnergy_rayleigh_bound ha.le hA he z ((meanZero_iff z).mp hz)
  have hx : (inner ℂ g (P g)).re = 0 := by
    rw [show P = formPencil A hA e 0 from rfl, pencil_re, sub_eq_zero, graphEnergy_eq]
    change (weakForm A w w).re = e * ‖w.val‖^2
    exact (div_eq_iff (pow_ne_zero 2 (norm_ne_zero_iff.mpr hw))).mp hq
  have hker (y : formGraph 0) (hy : y ∈ meanZero) : inner ℂ y (P g) = 0 :=
    zero_pairing_on_submodule meanZero P (Inertia.formPencil_symmetric A hA hs e 0)
      hpos g ((meanZero_iff g).mpr hm) hx y hy
  refine ⟨w, hw, weak_equation_of_mode_tests hA e w (fun n => ?_)⟩
  by_cases hn : n = 0
  · subst n
    rw [weakForm_constant_mode_left]
    change 0 = _ * inner ℂ (mFourierBasis (d := Fin 3) 0) w.val
    rw [← HilbertBasis.repr_apply_apply, mFourierBasis_repr, hm, mul_zero]
  · let v := (formGraphEquiv 0).symm (modeVector 0 n)
    have hv : v ∈ meanZero := by
      apply (meanZero_iff v).mpr
      change mFourierCoeff (mFourierBasis (d := Fin 3) n) 0 = 0
      rw [← mFourierBasis_repr, HilbertBasis.repr_self]
      simp [lp.single_apply, Pi.single_eq_of_ne (Ne.symm hn)]
    have h := hker v hv
    rw [show P = formPencil A hA e 0 from rfl, periodic_pencil_inner] at h
    exact sub_eq_zero.mp h

/-- The threshold is the least strictly positive eigenvalue of the periodic fibre. -/
theorem periodicRayleighThreshold_isLeast (A : Field) (a : ℝ) (ha : 0 < a)
    (hA : BoundedField A) (he : RealElliptic A a) (hs : ∀ x i j, A x i j = A x j i) :
    IsLeast {E : ℝ | 0 < E ∧ Present A 0 E} (periodicRayleighThreshold A) := by
  refine ⟨⟨lt_of_lt_of_le (by positivity) (periodicRayleighThreshold_floor ha.le hA he),
    periodicRayleighThreshold_present A a ha hA he hs⟩, ?_⟩
  rintro E ⟨hE, hp⟩
  exact csInf_le ⟨_, periodicRayleigh_lowerBound ha.le hA he⟩ (periodic_present_mem_rayleighSet hE.ne' hp)

end PeriodicAcoustic
