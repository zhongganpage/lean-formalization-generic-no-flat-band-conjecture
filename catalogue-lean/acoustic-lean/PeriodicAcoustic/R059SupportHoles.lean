import PeriodicAcoustic.DirectionProjection
import PeriodicAcoustic.SectorPencil
import PeriodicAcoustic.PotentialAlmostEveryPhase
import PeriodicAcoustic.AxialWeight
import PeriodicAcoustic.FibreResolvent

/-! Compressing to any set of Fourier labels preserves the form graph.
An open patch with supported kernel forces the sharp momentum-ball bound
for that set of labels at every real phase. -/

noncomputable section

open Set Filter MeasureTheory UnitAddTorus
open scoped BigOperators InnerProductSpace ComplexConjugate

namespace PeriodicAcoustic

attribute [local instance] circleHaarMeasureSpace

open Classical in
/-- Only the labels in `S` are retained. -/
def supportFourierL2Projection (S : Set Index) : CellL2 →L[ℂ] CellL2 :=
  labelL2Projection (fun n => if n ∈ S then 0 else 1) 0

open Classical in
theorem supportFourierL2Projection_coeff (S : Set Index) (u : CellL2) (n : Index) :
    mFourierCoeff (supportFourierL2Projection S u) n =
      if n ∈ S then mFourierCoeff u n else 0 := by
  rw [supportFourierL2Projection, labelL2Projection_coeff]
  by_cases hn : n ∈ S <;> simp [hn]

private theorem supportL2_ext {u v : CellL2} (h : ∀ n, mFourierCoeff u n = mFourierCoeff v n) : u = v := by
  apply mFourierBasis.repr.injective
  apply lp.ext
  funext n
  simpa only [mFourierBasis_repr] using h n

theorem supportFourierL2Projection_idempotent (S : Set Index) (u : CellL2) :
    supportFourierL2Projection S (supportFourierL2Projection S u) = supportFourierL2Projection S u := by
  apply supportL2_ext
  intro n
  by_cases hn : n ∈ S <;> simp [supportFourierL2Projection_coeff, hn]

theorem supportFourierL2Projection_inner (S : Set Index) (u v : CellL2) :
    inner ℂ (supportFourierL2Projection S u) v = inner ℂ u (supportFourierL2Projection S v) := by
  simp only [MeasureTheory.L2.inner_def, RCLike.inner_apply']
  rw [← (hasSum_prod_mFourierCoeff (supportFourierL2Projection S u) v).tsum_eq,
    ← (hasSum_prod_mFourierCoeff u (supportFourierL2Projection S v)).tsum_eq]
  apply tsum_congr
  intro n
  by_cases hn : n ∈ S <;> simp [supportFourierL2Projection_coeff, hn]

private def supportGraphAmbient (S : Set Index) (k : Phase) : formGraph k →L[ℂ] FormAmbient :=
  (PiLp.continuousLinearEquiv 2 ℂ (fun _ : Option (Fin 3) => CellL2)).symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.pi (fun t : Option (Fin 3) =>
      (supportFourierL2Projection S).comp ((PiLp.proj 2 _ t).comp (formGraph k).subtypeL)))

private theorem supportGraphAmbient_apply (S : Set Index) (k : Phase) (u : formGraph k)
    (t : Option (Fin 3)) : supportGraphAmbient S k u t = supportFourierL2Projection S (u.1 t) := rfl

/-- The same Fourier mask on the value and on each covariant derivative
is an orthogonal projection on the weak form graph. -/
def supportFourierProjection (S : Set Index) (k : Phase) : formGraph k →L[ℂ] formGraph k :=
  (supportGraphAmbient S k).codRestrict (formGraph k) (fun u => (mem_formGraph k _).mpr (by
    intro i n
    simp only [supportGraphAmbient_apply, supportFourierL2Projection_coeff]
    by_cases hn : n ∈ S <;> simp [hn, (mem_formGraph k _).mp u.property i n]))

private theorem supportFourierProjection_coord (S : Set Index) (k : Phase) (u : formGraph k)
    (t : Option (Fin 3)) : (supportFourierProjection S k u).1 t = supportFourierL2Projection S (u.1 t) :=
  supportGraphAmbient_apply S k u t

open Classical in
theorem supportFourierProjection_value_coeff (S : Set Index) (k : Phase) (u : formGraph k) (n : Index) :
    mFourierCoeff (formGraphValue k (supportFourierProjection S k u)) n =
      if n ∈ S then mFourierCoeff (formGraphValue k u) n else 0 :=
  supportFourierL2Projection_coeff S (formGraphValue k u) n

theorem supportFourierProjection_idempotent (S : Set Index) (k : Phase) (u : formGraph k) :
    supportFourierProjection S k (supportFourierProjection S k u) = supportFourierProjection S k u := by
  apply Subtype.ext
  ext1 t
  rw [supportFourierProjection_coord, supportFourierProjection_coord, supportFourierL2Projection_idempotent]

theorem supportFourierProjection_inner (S : Set Index) (k : Phase) (u v : formGraph k) :
    inner ℂ (supportFourierProjection S k u) v = inner ℂ u (supportFourierProjection S k v) := by
  change inner ℂ (supportFourierProjection S k u).1 v.1 = inner ℂ u.1 (supportFourierProjection S k v).1
  rw [PiLp.inner_apply, PiLp.inner_apply]
  exact Finset.sum_congr rfl fun t _ => by rw [supportFourierProjection_coord,
    supportFourierProjection_coord, supportFourierL2Projection_inner]

theorem supportFourierProjection_preserves_exterior (S : Set Index) (k : Phase) (G : Finset Index)
    (u : exteriorGraph k G) : supportFourierProjection S k u.1 ∈ exteriorGraph k G := by
  apply (mem_exteriorGraph k G _).mpr
  intro n hn
  change mFourierCoeff (formGraphValue k (supportFourierProjection S k u.1)) n = 0
  have hz : mFourierCoeff (formGraphValue k u.1) n = 0 := (mem_exteriorGraph k G _).mp u.2 n hn
  rw [supportFourierProjection_value_coeff, hz]
  simp

/-- The exact analytic compression, including an arbitrary bounded physical potential. -/
def supportedPotentialPencil (A : Field) (hA : BoundedField A) (E : ℝ)
    (W : CellL2 →L[ℂ] CellL2) (S : Set Index) (z : Fin 3 → ℂ) : formGraph 0 →L[ℂ] formGraph 0 :=
  projectedOperator (supportFourierProjection S 0) (complexPencilWithPotential A hA E W z)

set_option maxHeartbeats 1000000 in
private theorem supportedPotentialPencil_isUnit_exterior (A : Field) (hA : BoundedField A)
    (a : ℝ) (ha : 0 < a) (hell : RealElliptic A a) (E : ℝ) (W : CellL2 →L[ℂ] CellL2)
    (S : Set Index) (z : Fin 3 → ℂ) :
    ∃ G : Finset Index, IsUnit ((exteriorGraph 0 G).orthogonalProjectionOnto.comp
      ((supportedPotentialPencil A hA E W S z).comp (exteriorGraph 0 G).subtypeL)) := by
  let R := ∑ i, ‖z i‖
  obtain ⟨K, hK⟩ := exists_uniform_complex_exterior_cube A hA a ha hell (E+‖W‖) R
  have hR (i : Fin 3) : ‖z i‖ ≤ R := Finset.single_le_sum (fun j _ => norm_nonneg (z j)) (Finset.mem_univ i)
  let G := modeCube K
  let Q := supportFourierProjection S 0
  let T (z : Fin 3 → ℂ) := complexPencilWithPotential A hA E W z
  let P (z : Fin 3 → ℂ) := supportedPotentialPencil A hA E W S z
  let D := (exteriorGraph 0 G).orthogonalProjectionOnto.comp ((P z).comp (exteriorGraph 0 G).subtypeL)
  let c := min (a/4) 1
  have hc : 0 < c := lt_min (by positivity) zero_lt_one
  have hco : ComplexCoercive (H := exteriorGraph 0 G) D c := by
    intro u
    let v : exteriorGraph 0 G := ⟨Q u.1, supportFourierProjection_preserves_exterior S 0 G u⟩
    have h1 := (hK z hR (E+‖W‖) le_rfl v).trans
      (realForm_le_withPotential A hA E W z v.1)
    change _ ≤ (inner ℂ u ((exteriorGraph 0 G).orthogonalProjectionOnto (P z u.1))).re
    rw [(exteriorGraph 0 G).inner_orthogonalProjectionOnto_eq_of_mem_left]
    change c * ‖u.1‖^2 ≤ (inner ℂ u.1 (projectedOperator Q (T z) u.1)).re
    have hQ := supportFourierProjection_inner S 0
    have hi := supportFourierProjection_idempotent S 0
    have horth : inner ℂ (Q u.1) (u.1-Q u.1) = 0 := by
      rw [hQ, map_sub, hi, sub_self, inner_zero_right]
    have hnorm : ‖u.1‖^2 = ‖Q u.1‖^2 + ‖u.1-Q u.1‖^2 := by
      have h := norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero _ _ horth
      rw [show Q u.1 + (u.1-Q u.1) = u.1 by abel] at h
      simpa only [sq] using h
    rw [projectedOperator_pairing Q _ hQ hi, hnorm, mul_add]
    exact add_le_add ((mul_le_mul_of_nonneg_right (min_le_left (a/4) 1) (sq_nonneg _)).trans h1)
      (mul_le_of_le_one_left (sq_nonneg _) (min_le_right (a/4) 1))
  exact ⟨G, ⟨(hco.equiv hc).toUnit, rfl⟩⟩

theorem supportedPotentialPencil_hasLocalHolomorphicTests (A : Field) (hA : BoundedField A)
    (a : ℝ) (ha : 0 < a) (hell : RealElliptic A a) (E : ℝ) (W : CellL2 →L[ℂ] CellL2)
    (S : Set Index) : HasLocalHolomorphicTests {z | ∃ u : formGraph 0,
      u ≠ 0 ∧ supportedPotentialPencil A hA E W S z u = 0} := by
  intro z
  obtain ⟨G, hG⟩ := supportedPotentialPencil_isUnit_exterior A hA a ha hell E W S z
  let P := supportedPotentialPencil A hA E W S
  have hp (z : Fin 3 → ℂ) : AnalyticAt ℂ P z := by
    change AnalyticAt ℂ (fun z => projectedOperator (supportFourierProjection S 0)
      (complexPencilWithPotential A hA E W z)) z
    unfold projectedOperator
    exact (Schur.analyticAt_comp_complex analyticAt_const
      (Schur.analyticAt_comp_complex (analyticAt_complexPencilWithPotential A hA E W z) analyticAt_const)).fun_add
      analyticAt_const
  exact local_holomorphic_det_of_analytic_pencil P hp z G hG

/-- A nonempty open phase patch carrying supported solutions makes the
same compressed pencil singular at every real phase. -/
theorem supportedPotentialPencil_present_of_open_patch (A : Field) (hA : BoundedField A)
    (a : ℝ) (ha : 0 < a) (hell : RealElliptic A a) (E : ℝ) (W : CellL2 →L[ℂ] CellL2)
    (S : Set Index) (U : Set Phase) (hU : IsOpen U) (hnU : U.Nonempty)
    (hpatch : ∀ k ∈ U, ∃ u : formGraph 0, u ≠ 0 ∧ supportFourierProjection S 0 u = u ∧
      complexPencilWithPotential A hA E W (fun j => (k j : ℂ)) u = 0) :
    ∀ k : Phase, ∃ u : formGraph 0, u ≠ 0 ∧
      supportedPotentialPencil A hA E W S (fun j => (k j : ℂ)) u = 0 := by
  intro k
  by_contra hk
  let P := {z : Fin 3 → ℂ | ∃ u : formGraph 0,
    u ≠ 0 ∧ supportedPotentialPencil A hA E W S z u = 0}
  have htest := supportedPotentialPencil_hasLocalHolomorphicTests A hA a ha hell E W S
  have hae : ∀ᵐ q : Phase ∂volume, (fun j => (q j : ℂ)) ∉ P := htest.ae_real_omitted k hk
  have hsub : U ⊆ {q : Phase | (fun j => (q j : ℂ)) ∈ P} := by
    intro q hq
    obtain ⟨u, hu, hProj, hku⟩ := hpatch q hq
    exact ⟨u, hu, projectedOperator_of_kernel _ _ u hProj hku⟩
  rw [ae_iff] at hae
  exact (hU.measure_pos (μ := (volume : Measure Phase)) hnU).not_ge
    ((measure_mono (show U ⊆ {q : Phase | ¬ ((fun j => (q j : ℂ)) ∉ P)} from
      fun q hq => not_not_intro (hsub hq))).trans hae.le)

set_option maxHeartbeats 1000000 in
/-- Every supported zero vector has a Fourier mode with squared momentum
at most `(E + Vminus)/a`. The inequality uses the physical real phase. -/
theorem exists_low_momentum_of_supportedPotentialPencil_kernel (A : Field) (hA : BoundedField A)
    (a : ℝ) (hell : RealElliptic A a) (E : ℝ) (W : CellL2 →L[ℂ] CellL2)
    (Vminus : ℝ) (hW : ∀ v : CellL2, -(Vminus * ‖v‖^2) ≤ (inner ℂ v (W v)).re)
    (S : Set Index) (k : Phase) (u : formGraph 0) (hu : u ≠ 0)
    (hker : supportedPotentialPencil A hA E W S (fun j => (k j : ℂ)) u = 0) :
    ∃ n ∈ S, a * modeWeight k n ≤ E + Vminus := by
  let Q := supportFourierProjection S 0
  let z (j : Fin 3) : ℂ := k j
  let T := complexPencilWithPotential A hA E W z
  have hQu : Q u = u := projection_eq_self_of_projectedOperator_kernel Q T u
    (supportFourierProjection_idempotent S 0) hker
  let f := formGraphEquiv k (formGraphShift 0 k u)
  have hval : f.val = formGraphValue 0 u := formGraphValue_shift 0 k u
  have hmode (n : Index) (hn : n ∉ S) : mFourierCoeff f.val n = 0 := by
    change supportFourierProjection S 0 u = u at hQu
    simpa [hQu, hn, ← hval] using
      supportFourierProjection_value_coeff S 0 u n
  have hform := projectedOperator_pairing Q T (supportFourierProjection_inner S 0)
    (supportFourierProjection_idempotent S 0) u
  change (inner ℂ u (supportedPotentialPencil A hA E W S z u)).re = _ at hform
  rw [hker, inner_zero_right, hQu, sub_self, norm_zero, zero_pow (by decide : (2 : ℕ) ≠ 0), add_zero] at hform
  change Complex.re 0 = (inner ℂ u (complexPencilWithPotential A hA E W (fun j => (k j : ℂ)) u)).re at hform
  have hmass : (inner ℂ f.val f.val).re = ‖f.val‖ ^ 2 :=
    (norm_sq_eq_re_inner (𝕜 := ℂ) f.val).symm
  rw [Complex.zero_re, inner_complexPencilWithPotential, Complex.add_re,
    ← formPencil_eq_complexFormPencil, inner_formPencil_physical,
    Complex.sub_re, Complex.re_ofReal_mul, ← hval, hmass] at hform
  change 0 = (weakForm A f f).re - E * ‖f.val‖ ^ 2 + (inner ℂ f.val (W f.val)).re at hform
  have hfloor := weakForm_floor hA hell f
  have henergy : a * kinetic k (mFourierCoeff f.val) ≤ (E+Vminus) * ‖f.val‖^2 := by
    linarith only [hform, hfloor, hW f.val]
  have hval0 : f.val ≠ 0 := fun h => hu (formGraph_zero_of_value_zero 0 u (hval.symm.trans h))
  have hex : ∃ n, mFourierCoeff f.val n ≠ 0 := by
    by_contra! hzero
    apply hval0
    apply supportL2_ext
    intro n
    rw [hzero, ← coefficientCLM_apply, map_zero]
  obtain ⟨n, hn⟩ := hex
  have hnS : n ∈ S := by by_contra h; exact hn (hmode n h)
  by_contra! hbad
  let c (n : Index) := ‖mFourierCoeff f.val n‖^2
  have hs : Summable c := (hasSum_sq_mFourierCoeff f.val).summable
  have ht : Summable (fun n => modeWeight k n * c n) :=
    (gradient_parseval k f.val f.grad f.grad_coeff).summable
  have hp (m : Index) : (E+Vminus)*c m ≤ a*(modeWeight k m*c m) := by
    by_cases hm : m ∈ S
    · rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right (hbad m hm).le (sq_nonneg _)
    · simp [c, hmode m hm]
  have hstrict : (E+Vminus)*c n < a*(modeWeight k n*c n) := by
    rw [← mul_assoc]
    exact mul_lt_mul_of_pos_right (hbad n hnS) (sq_pos_of_pos (norm_pos_iff.mpr hn))
  have hsum := (hs.mul_left (E+Vminus)).tsum_lt_tsum hp hstrict (ht.mul_left a)
  rw [tsum_mul_left, tsum_mul_left] at hsum
  change (E+Vminus) * mass (mFourierCoeff f.val) < a * kinetic k (mFourierCoeff f.val) at hsum
  rw [mass_eq_norm] at hsum
  exact (not_lt_of_ge henergy) hsum

/-- The compressed support contains a label within the stated physical
momentum ball at every real phase. -/
theorem supportedPotentialPencil_hole_bound_of_open_patch (A : Field) (hA : BoundedField A)
    (a : ℝ) (ha : 0 < a) (hell : RealElliptic A a) (E : ℝ) (W : CellL2 →L[ℂ] CellL2)
    (Vminus : ℝ) (hW : ∀ v : CellL2, -(Vminus * ‖v‖^2) ≤ (inner ℂ v (W v)).re)
    (S : Set Index) (U : Set Phase) (hU : IsOpen U) (hnU : U.Nonempty)
    (hpatch : ∀ k ∈ U, ∃ u : formGraph 0, u ≠ 0 ∧ supportFourierProjection S 0 u = u ∧
      complexPencilWithPotential A hA E W (fun j => (k j : ℂ)) u = 0) :
    ∀ k : Phase, ∃ n ∈ S, a * modeWeight k n ≤ E + Vminus := by
  intro k
  obtain ⟨u, hu, hker⟩ := supportedPotentialPencil_present_of_open_patch A hA a ha hell E W S U hU hnU hpatch k
  exact exists_low_momentum_of_supportedPotentialPencil_kernel A hA a hell E W Vminus hW S k u hu hker

/-- Every essential lower bound on the real multiplier gives the same
lower bound on its quadratic form. -/
theorem potentialOperator_quadratic_floor (V : Cell → ℝ) (hV : BoundedPotential V)
    (vmin : ℝ) (hmin : ∀ᵐ x : Cell ∂volume, -vmin ≤ V x) (u : CellL2) :
    -(vmin * ‖u‖ ^ 2) ≤ (inner ℂ u (potentialOperator V hV u)).re := by
  let W := potentialOperator V hV
  rw [← neg_mul]
  change (-vmin) * ‖u‖ ^ 2 ≤ (inner ℂ u (W u)).re
  rw [AxialResistance.norm_sq_physical, ← integral_const_mul, L2.inner_def]
  change _ ≤ RCLike.re (∫ x, inner ℂ (u x) (W u x))
  rw [← integral_re (L2.integrable_inner u (W u))]
  apply integral_mono_ae (((Lp.memLp u).integrable_norm_pow (by decide : 2 ≠ 0)).const_mul (-vmin))
    (L2.integrable_inner u (W u)).re
  filter_upwards [potentialOperator_ae V hV u, hmin] with x hx hxm
  change _ ≤ (inner ℂ (u x) (potentialOperator V hV u x)).re
  rw [hx]
  change _ ≤ (inner ℂ (u x) ((V x : ℂ) • u x)).re
  rw [inner_smul_right, inner_self_eq_norm_sq_to_K]
  simpa [Complex.mul_re, ← Complex.ofReal_pow] using
    mul_le_mul_of_nonneg_right hxm (sq_nonneg ‖u x‖)

/-- The value map on the compressed graph inherits the compact embedding
of the full physical form domain. -/
theorem isCompactOperator_supportFourierValue (S : Set Index) :
    IsCompactOperator ((formGraphValue 0).comp (supportFourierProjection S 0)) := by
  change IsCompactOperator ((formGraphValue 0) ∘ (supportFourierProjection S 0))
  exact isCompactOperator_formGraphValue.comp_clm (supportFourierProjection S 0)

theorem isUnit_supportedPotentialPencil_reference (A : Field) (hA : BoundedField A)
    (a : ℝ) (ha : 0 < a) (hell : RealElliptic A a) (W : CellL2 →L[ℂ] CellL2)
    (S : Set Index) (k : Phase) :
    IsUnit (supportedPotentialPencil A hA (-‖W‖ - 1) W S (fun j => (k j : ℂ))) := by
  let z (j : Fin 3) : ℂ := k j
  let E := -‖W‖ - 1
  let P := supportedPotentialPencil A hA E W S z
  obtain ⟨G, hG⟩ := supportedPotentialPencil_isUnit_exterior A hA a ha hell E W S z
  apply isUnit_graphPencil_of_injective P G hG
  change Function.Injective P.toLinearMap
  rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
  intro u hPu
  by_contra hu
  have hW (v : CellL2) : -(‖W‖ * ‖v‖ ^ 2) ≤ (inner ℂ v (W v)).re := by
    have hnorm := (norm_inner_le_norm (𝕜 := ℂ) v (W v)).trans
      (mul_le_mul_of_nonneg_left (W.le_opNorm v) (norm_nonneg v))
    have hre := (abs_le.mp ((Complex.abs_re_le_norm (inner ℂ v (W v))).trans hnorm)).1
    linarith only [hre, show ‖v‖ * (‖W‖ * ‖v‖) = ‖W‖ * ‖v‖ ^ 2 by ring]
  obtain ⟨n, _, hn⟩ := exists_low_momentum_of_supportedPotentialPencil_kernel A hA
    a hell E W ‖W‖ hW S k u hu hPu
  have hpos := mul_nonneg ha.le (modeWeight_nonneg k n)
  dsimp [E] at hn
  linarith only [hpos, hn]

/-- The physical value resolvent of the compressed form is compact at a
common negative reference energy. The inactive modes are projected out. -/
theorem supportedPotentialPencil_has_compact_reference_resolvent (A : Field) (hA : BoundedField A)
    (a : ℝ) (ha : 0 < a) (hell : RealElliptic A a) (W : CellL2 →L[ℂ] CellL2)
    (S : Set Index) (k : Phase) :
    let P := supportedPotentialPencil A hA (-‖W‖ - 1) W S (fun j => (k j : ℂ))
    let V := (formGraphValue 0).comp (supportFourierProjection S 0)
    IsUnit P ∧ IsCompactOperator (V.comp ((Ring.inverse P).comp V.adjoint)) := by
  dsimp only
  refine ⟨isUnit_supportedPotentialPencil_reference A hA a ha hell W S k, ?_⟩
  exact (isCompactOperator_supportFourierValue S).comp_clm _

/-- The Fourier support of a local physical flat section meets the closed
momentum ball at every real phase. The lower bound may be taken as the
essential supremum of the negative part of the real potential. -/
theorem physical_section_support_hole_bound (A : Field) (hA : BoundedField A)
    (a : ℝ) (ha : 0 < a) (hell : RealElliptic A a) (E : ℝ)
    (V : Cell → ℝ) (hV : BoundedPotential V) (vmin : ℝ)
    (hmin : ∀ᵐ x : Cell ∂volume, -vmin ≤ V x)
    (U : Set Phase) (hU : IsOpen U) (hnU : U.Nonempty) (u : (k : Phase) → FormVector k)
    (hu : ∀ k ∈ U, (u k).val ≠ 0 ∧ ∀ w : FormVector k,
      weakForm A w (u k) + inner ℂ w.val (potentialOperator V hV (u k).val) =
        (E : ℂ) * inner ℂ w.val (u k).val) :
    ∀ k : Phase, ∃ n : Index, (∃ q ∈ U, mFourierCoeff (u q).val n ≠ 0) ∧
      a * modeWeight k n ≤ E + vmin := by
  let S := {n : Index | ∃ q ∈ U, mFourierCoeff (u q).val n ≠ 0}
  let W := potentialOperator V hV
  apply supportedPotentialPencil_hole_bound_of_open_patch A hA a ha hell E W vmin
    (potentialOperator_quadratic_floor V hV vmin hmin) S U hU hnU
  intro k hk
  let f := (fibreChart k).symm (u k)
  have hfu : fibreChart k f = u k := Equiv.apply_symm_apply _ _
  have hv : formGraphValue 0 f = (u k).val := (chart_value k f).symm.trans (congrArg FormVector.val hfu)
  refine ⟨f, ?_, ?_, ?_⟩
  · intro hz
    exact (hu k hk).1 (by rw [← hv, hz, map_zero])
  · apply sub_eq_zero.mp
    apply formGraph_zero_of_value_zero 0
    rw [map_sub, sub_eq_zero]
    apply supportL2_ext
    intro n
    rw [supportFourierProjection_value_coeff]
    by_cases hn : n ∈ S
    · rw [ite_eq_left hn]
    · have hzero : mFourierCoeff (formGraphValue 0 f) n = 0 := by
        rw [hv]
        by_contra hne
        exact hn ⟨k, hk, hne⟩
      rw [hzero, ite_self]
  · apply ext_inner_left ℂ
    intro g
    rw [inner_zero_right, inner_complexPencilWithPotential, ← formPencil_eq_complexFormPencil,
      inner_formPencil_physical, ← chart_apply k f, ← chart_apply k g, hfu, hv, ← chart_value k g]
    have h := (hu k hk).2 (fibreChart k g)
    linear_combination h

end PeriodicAcoustic
