import PeriodicAcoustic.Class43CrossingRank
import PeriodicAcoustic.PotentialAlmostEveryPhase
import PeriodicAcoustic.RationalKernelPotentialGenericity

/-! A rank-correction at a minimizing phase detects minimum fibre
multiplicities simultaneously at countably many prescribed energies. -/

noncomputable section

open Set Filter MeasureTheory UnitAddTorus TopologicalSpace
open scoped BigOperators InnerProductSpace

namespace PeriodicAcoustic

attribute [local instance] circleHaarMeasureSpace

private theorem exists_positiveCorrection_isUnit_exterior
    (A : Field) (hA : BoundedField A) (a : ℝ) (ha : 0 < a) (hell : RealElliptic A a)
    (E : ℝ) (W : CellL2 →L[ℂ] CellL2) (Q : formGraph 0 →L[ℂ] formGraph 0)
    (hQ : ∀ u, 0 ≤ (inner ℂ u (Q u)).re) (z : Fin 3 → ℂ) :
    ∃ S : Finset Index, IsUnit ((exteriorGraph 0 S).orthogonalProjectionOnto.comp
      ((complexPencilWithPotential A hA E W z + Q).comp (exteriorGraph 0 S).subtypeL)) := by
  let R := ∑ i, ‖z i‖
  obtain ⟨K, hK⟩ := exists_uniform_complex_exterior_cube A hA a ha hell (E + ‖W‖) R
  have hz (i : Fin 3) : ‖z i‖ ≤ R :=
    Finset.single_le_sum (fun j _ => norm_nonneg (z j)) (Finset.mem_univ i)
  let S := modeCube K
  let P (w : Fin 3 → ℂ) := complexPencilWithPotential A hA E W w + Q
  let D := (exteriorGraph 0 S).orthogonalProjectionOnto.comp ((P z).comp (exteriorGraph 0 S).subtypeL)
  have hD : ComplexCoercive (H := exteriorGraph 0 S) D (a/4) := by
    intro u
    change _ ≤ (inner ℂ u ((exteriorGraph 0 S).orthogonalProjectionOnto (P z u.1))).re
    rw [(exteriorGraph 0 S).inner_orthogonalProjectionOnto_eq_of_mem_left]
    change _ ≤ (inner ℂ u.1 ((complexPencilWithPotential A hA E W z + Q) u.1)).re
    rw [add_apply, inner_add_right, Complex.add_re]
    exact ((hK z hz (E+‖W‖) le_rfl u).trans
      (realForm_le_withPotential A hA E W z u.1)).trans (le_add_of_nonneg_right (hQ u.1))
  exact ⟨S, ⟨(hD.equiv (by positivity)).toUnit, rfl⟩⟩

/-- Fixing a phase-independent positive graph correction preserves all
the analytic kernel tests. -/
theorem potential_kernel_locus_hasLocalHolomorphicTests_add_nonneg
    (A : Field) (hA : BoundedField A) (a : ℝ) (ha : 0 < a) (hell : RealElliptic A a)
    (E : ℝ) (W : CellL2 →L[ℂ] CellL2) (Q : formGraph 0 →L[ℂ] formGraph 0)
    (hQ : ∀ u, 0 ≤ (inner ℂ u (Q u)).re) :
    HasLocalHolomorphicTests {z : Fin 3 → ℂ | ∃ u : formGraph 0,
      u ≠ 0 ∧ (complexPencilWithPotential A hA E W z + Q) u = 0} := by
  intro z
  obtain ⟨S, hS⟩ := exists_positiveCorrection_isUnit_exterior A hA a ha hell E W Q hQ z
  exact local_holomorphic_det_of_analytic_pencil (fun w => complexPencilWithPotential A hA E W w + Q)
    (fun w => (analyticAt_complexPencilWithPotential A hA E W w).fun_add analyticAt_const)
    z S hS

theorem isUnit_positiveCorrection_of_injective
    (A : Field) (hA : BoundedField A) (a : ℝ) (ha : 0 < a) (hell : RealElliptic A a)
    (E : ℝ) (W : CellL2 →L[ℂ] CellL2) (Q : formGraph 0 →L[ℂ] formGraph 0)
    (hQ : ∀ u, 0 ≤ (inner ℂ u (Q u)).re) (z : Fin 3 → ℂ)
    (hz : Function.Injective (complexPencilWithPotential A hA E W z + Q)) :
    IsUnit (complexPencilWithPotential A hA E W z + Q) := by
  obtain ⟨S, hS⟩ := exists_positiveCorrection_isUnit_exterior A hA a ha hell E W Q hQ z
  exact isUnit_graphPencil_of_injective _ S hS hz

set_option maxHeartbeats 1200000 in
theorem complexPencilWithPotential_finiteDimensional_kernel
    (A : Field) (hA : BoundedField A) (a : ℝ) (ha : 0 < a) (hell : RealElliptic A a)
    (E : ℝ) (W : CellL2 →L[ℂ] CellL2) (z : Fin 3 → ℂ) :
    FiniteDimensional ℂ (complexPencilWithPotential A hA E W z).ker := by
  let R := ∑ i, ‖z i‖
  have hz (i : Fin 3) : ‖z i‖ ≤ R :=
    Finset.single_le_sum (fun j _ => norm_nonneg (z j)) (Finset.mem_univ i)
  obtain ⟨K, hK⟩ := exists_uniform_isUnit_potential_compression A hA a ha hell W E R
  let S := modeCube K
  let P := complexPencilWithPotential A hA E W z
  let L := (lowGraph 0 S).orthogonalProjectionOnto
  let D := (exteriorGraph 0 S).orthogonalProjectionOnto.comp (P.comp (exteriorGraph 0 S).subtypeL)
  have hDu : IsUnit D := hK z hz E le_rfl
  have hD : Function.Injective D := by
    intro v w hvw
    let U := hDu.unit
    let V : exteriorGraph 0 S →L[ℂ] exteriorGraph 0 S := ↑U⁻¹
    have hp : V * D = 1 := by
      rw [← hDu.unit_spec]
      exact U.inv_mul
    have h := congrArg V hvw
    change (V * D) v = (V * D) w at h
    simpa only [hp, one_apply_eq_self] using h
  let f : P.ker →ₗ[ℂ] lowGraph 0 S := L.toLinearMap.comp P.ker.subtype
  apply FiniteDimensional.of_injective f
  rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
  intro u hu
  have huL : L (u : formGraph 0) = 0 := hu
  let v := ((formGraphSplit 0 S).symm (u : formGraph 0)).2
  have hv : (u : formGraph 0) = (v : formGraph 0) := by
    have eq := (formGraphSplit 0 S).apply_symm_apply (u : formGraph 0)
    rw [formGraphSplit_apply, formGraphSplit_symm_fst, huL, Submodule.coe_zero, zero_add] at eq
    exact eq.symm
  have hPv : P (v : formGraph 0) = 0 := hv ▸ u.property
  have hDv : D v = 0 := by simp [D, hPv]
  exact Subtype.ext (hv.trans (congrArg Subtype.val (hD (hDv.trans (map_zero D).symm))))

private theorem real_pencilWithPotential_symmetric (A : Field) (hA : BoundedField A)
    (hs : ∀ x i j, A x i j = A x j i) (E : ℝ) (W : CellL2 →L[ℂ] CellL2)
    (hW : IsSelfAdjoint W) (k : Phase) :
    (complexPencilWithPotential A hA E W (fun j => (k j : ℂ))).toLinearMap.IsSymmetric := by
  let T := complexPencilWithPotential A hA E W (fun j => (k j : ℂ))
  intro u v
  change inner ℂ (T u) v = inner ℂ u (T v)
  rw [← inner_conj_symm (T u) v]
  simp only [T, inner_complexPencilWithPotential, ← formPencil_eq_complexFormPencil, map_add,
    inner_conj_symm]
  exact congrArg₂ (· + ·) (Inertia.formPencil_symmetric A hA hs E k u v) (hW.isSymmetric _ _)

private theorem injective_add_starProjection_ker {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] (T : H →L[ℂ] H)
    (hT : T.toLinearMap.IsSymmetric) :
    letI : CompleteSpace T.ker := T.isClosed_ker.completeSpace_coe
    Function.Injective (T + T.ker.starProjection) := by
  let : CompleteSpace T.ker := T.isClosed_ker.completeSpace_coe
  change Function.Injective (T + T.ker.starProjection).toLinearMap
  rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
  intro u hu
  let v := T.ker.orthogonalProjectionOnto u
  have hv : T (v : H) = 0 := v.property
  have hTv : inner ℂ (v : H) (T u) = 0 := by
    have h := hT (v : H) u
    change inner ℂ (T v) u = inner ℂ (v : H) (T u) at h
    rw [← h, hv, inner_zero_left]
  have h : T u + (v : H) = 0 := hu
  have hi := congrArg (inner ℂ (v : H)) h
  rw [inner_add_right, hTv, zero_add, inner_zero_right, inner_self_eq_zero] at hi
  have huT : T u = 0 := by simpa only [hi, add_zero] using h
  exact ((T.ker.starProjection_eq_self_iff.mpr huT).symm.trans hi)

/-- The real fibre nullity for a self-adjoint potential on the fixed graph. -/
def realPotentialFibreNullity (A : Field) (hA : BoundedField A)
    (W : CellL2 →L[ℂ] CellL2) (E : ℝ) (k : Phase) : ℕ :=
  Module.finrank ℂ (complexPencilWithPotential A hA E W (fun j => (k j : ℂ))).ker

/-- The minimum nullity over all real phases. -/
def minimumPotentialFibreNullity (A : Field) (hA : BoundedField A)
    (W : CellL2 →L[ℂ] CellL2) (E : ℝ) : ℕ :=
  sInf (range (realPotentialFibreNullity A hA W E))

/-- One generic real phase attains the minimum kernel dimension of a
fixed fibre problem. The assertion includes a prescribed flat energy. -/
theorem ae_realPotentialFibreNullity_eq_minimum (A : Field) (hA : BoundedField A)
    (hs : ∀ x i j, A x i j = A x j i) (a : ℝ) (ha : 0 < a) (hell : RealElliptic A a)
    (E : ℝ) (W : CellL2 →L[ℂ] CellL2) (hW : IsSelfAdjoint W) :
    ∀ᵐ k : Phase ∂volume,
      realPotentialFibreNullity A hA W E k = minimumPotentialFibreNullity A hA W E := by
  obtain ⟨k₀, hk₀⟩ := Nat.sInf_mem (range_nonempty (f := realPotentialFibreNullity A hA W E))
  change realPotentialFibreNullity A hA W E k₀ = minimumPotentialFibreNullity A hA W E at hk₀
  let T := complexPencilWithPotential A hA E W (fun j => (k₀ j : ℂ))
  let : CompleteSpace T.ker := T.isClosed_ker.completeSpace_coe
  let : FiniteDimensional ℂ T.ker := complexPencilWithPotential_finiteDimensional_kernel A hA a ha hell E W _
  let Q := T.ker.starProjection
  have hQ (u : formGraph 0) : 0 ≤ (inner ℂ u (Q u)).re := by
    rw [← inner_conj_symm u, Complex.conj_re]
    have hp := T.ker.re_inner_starProjection_eq_normSq u
    change (inner ℂ (Q u) u).re = ‖T.ker.orthogonalProjectionOnto u‖ ^ 2 at hp
    rw [hp]
    exact sq_nonneg _
  let P := {z : Fin 3 → ℂ | ∃ u : formGraph 0,
    u ≠ 0 ∧ (complexPencilWithPotential A hA E W z + Q) u = 0}
  have hP := potential_kernel_locus_hasLocalHolomorphicTests_add_nonneg A hA a ha hell E W Q hQ
  have hunit : IsUnit (T + Q) := isUnit_positiveCorrection_of_injective A hA a ha hell E W Q hQ _
    (injective_add_starProjection_ker T (real_pencilWithPotential_symmetric A hA hs E W hW k₀))
  have hmiss : (fun j => (k₀ j : ℂ)) ∉ P := by
    rintro ⟨u, hu, hk⟩
    exact hu ((ContinuousLinearMap.isUnit_iff_bijective.mp hunit).1 (hk.trans (map_zero _).symm))
  filter_upwards [hP.ae_real_omitted k₀ hmiss] with k hk
  let U := complexPencilWithPotential A hA E W (fun j => (k j : ℂ))
  let L : U.ker →ₗ[ℂ] T.ker := T.ker.orthogonalProjectionOnto.toLinearMap.comp U.ker.subtype
  have hL : Function.Injective L := by
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
    intro u hu
    change T.ker.orthogonalProjectionOnto (u : formGraph 0) = 0 at hu
    have huQ : Q (u : formGraph 0) = 0 := congrArg Subtype.val hu
    apply Subtype.ext
    by_contra h
    apply hk
    exact ⟨u, h, by rw [add_apply, show U (u : formGraph 0) = 0 from u.property, huQ, add_zero]⟩
  apply le_antisymm
  · rw [← hk₀]
    exact LinearMap.finrank_le_finrank_of_injective hL
  · exact Nat.sInf_le ⟨k, rfl⟩

/-- The same single generic phase works for every member of a countable
family of material scales and candidate energies. -/
theorem ae_realPotentialFibreNullity_eq_minimum_on_countable
    (F : ℝ → Field) (hF : ∀ s, BoundedField (F s))
    (hs : ∀ s x i j, F s x i j = F s x j i)
    (W : CellL2 →L[ℂ] CellL2) (hW : IsSelfAdjoint W) (D : Set (ℝ × ℝ)) (hD : D.Countable)
    (hEll : ∀ p ∈ D, ∃ a > 0, RealElliptic (F p.1) a) :
    ∀ᵐ k : Phase ∂volume, ∀ p ∈ D,
      realPotentialFibreNullity (F p.1) (hF p.1) W p.2 k =
        minimumPotentialFibreNullity (F p.1) (hF p.1) W p.2 := by
  have := hD.to_subtype
  have h : ∀ᵐ k : Phase ∂volume, ∀ p : D,
      realPotentialFibreNullity (F p.1.1) (hF p.1.1) W p.1.2 k =
        minimumPotentialFibreNullity (F p.1.1) (hF p.1.1) W p.1.2 := by
    rw [ae_all_iff]
    rintro ⟨⟨s,E⟩, hp⟩
    obtain ⟨a, ha, he⟩ := hEll _ hp
    exact ae_realPotentialFibreNullity_eq_minimum (F s) (hF s) (hs s) a ha he E W hW
  exact h.mono fun k hk p hp => hk ⟨p, hp⟩

private theorem cellValues_separable : SeparableSpace CellL2 := by
  let L := Submodule.span ℂ (Set.range (mFourierBasis : Index → CellL2))
  have hL : IsSeparable (L : Set CellL2) := (Set.countable_range _).isSeparable.span
  have hd : Dense (L : Set CellL2) :=
    Submodule.dense_iff_topologicalClosure_eq_top.mpr mFourierBasis.dense_span
  exact isSeparable_univ_iff.mp (hd.closure_eq ▸ hL.closure)

/-- For one phase, the potential fibre has at most countably many distinct
energies. Normalize the orthogonal eigenvectors and separate them by
disjoint balls in the separable physical value space. -/
theorem countable_presentWithPotential_energies (A : Field)
    (hs : ∀ x i j, A x i j = A x j i) (W : CellL2 →L[ℂ] CellL2)
    (hW : IsSelfAdjoint W) (k : Phase) :
    {E : ℝ | PresentWithPotential A W k E}.Countable := by
  classical
  let P := {E : ℝ | PresentWithPotential A W k E}
  have hpre (e : P) := e.2
  choose u hu heq using hpre
  let c (e : P) : ℂ := (‖(u e).val‖ : ℂ)⁻¹
  let v (e : P) := c e • (u e).val
  have hunit (e : P) : ‖v e‖ = 1 := by
    change ‖((‖(u e).val‖ : ℝ) : ℂ)⁻¹ • (u e).val‖ = 1
    rw [norm_smul, norm_inv, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg _)]
    exact inv_mul_cancel₀ (norm_ne_zero_iff.mpr (hu e))
  have hdist (e f : P) (hef : e ≠ f) : 1 ≤ dist (v e) (v f) := by
    have horth : inner ℂ (u e).val (u f).val = 0 := by
      have h := Inertia.weakForm_conjugate hs (u e) (u f)
      have hpot : starRingEnd ℂ (inner ℂ (u f).val (W (u e).val)) = inner ℂ (u e).val (W (u f).val) := by
        rw [inner_conj_symm]
        exact hW.isSymmetric _ _
      have he := congrArg (starRingEnd ℂ) (heq e (u f))
      rw [map_add, h, hpot, map_mul, Complex.conj_ofReal, inner_conj_symm] at he
      rw [heq f (u e)] at he
      have hmul : ((e : ℝ) : ℂ) ≠ ((f : ℝ) : ℂ) :=
        fun eq => hef (Subtype.ext (Complex.ofReal_injective eq))
      exact (mul_eq_zero.mp (show (((e : ℝ) : ℂ) - ((f : ℝ) : ℂ)) * _ = 0 by
        rw [sub_mul, ← he, sub_self])).resolve_left (sub_ne_zero.mpr hmul)
    have hd : (dist (v e) (v f)) ^ 2 = 2 := by
      rw [dist_eq_norm, norm_sub_sq (𝕜 := ℂ), hunit, hunit]
      norm_num [v, inner_smul_left, inner_smul_right, horth]
    apply (sq_le_sq₀ zero_le_one dist_nonneg).mp
    rw [hd]
    norm_num
  let : SeparableSpace CellL2 := cellValues_separable
  obtain ⟨T, hTc, hTd⟩ := TopologicalSpace.exists_countable_dense CellL2
  have hnear (e : P) : ∃ t : T, dist (t : CellL2) (v e) < 1 / 2 := by
    obtain ⟨t, htB, htT⟩ := dense_iff_inter_open.mp hTd (Metric.ball (v e) (1/2))
      Metric.isOpen_ball ⟨v e, Metric.mem_ball_self (by norm_num)⟩
    exact ⟨⟨t, htT⟩, htB⟩
  choose t ht using hnear
  have hti : Function.Injective t := by
    intro e f hef
    by_contra hne
    have he := ht e
    rw [hef, dist_comm] at he
    linarith only [hdist e f hne, he, ht f, dist_triangle (v e) (t f : CellL2) (v f)]
  let : Countable T := hTc.to_subtype
  exact Set.countable_coe_iff.mp hti.countable

/-- The actual axial collision pairs form a countable index set. Hence one
additional generic phase detects all their minimum kernel dimensions. -/
theorem axialPotential_collisionPairs_countable_and_ae_minimum
    (A : Field) (hA : BoundedField A) (hAs : ∀ x i l, A x i l = A x l i)
    (W : CellL2 →L[ℂ] CellL2) (hWs : IsSelfAdjoint W) (j : Fin 3) :
    let F (s : ℝ) := affineField A (axialStiffnessField j) s
    let hF (s : ℝ) := affineField_bounded A (axialStiffnessField j) hA
      (axialStiffnessField_bounded j) s
    let C : Set (ℝ × ℝ) := {p | p.1 ∈ axialAdjustmentDomain A j ∧
      PresentWithPotential (F p.1) W 0 p.2 ∧
      PresentWithPotential (F p.1) W (axialComparisonPhase j) p.2}
    C.Countable ∧ (∀ᵐ k : Phase ∂volume, ∀ p ∈ C,
      realPotentialFibreNullity (F p.1) (hF p.1) W p.2 k =
        minimumPotentialFibreNullity (F p.1) (hF p.1) W p.2) := by
  dsimp only
  let F (s : ℝ) := affineField A (axialStiffnessField j) s
  let hF (s : ℝ) := affineField_bounded A (axialStiffnessField j) hA
    (axialStiffnessField_bounded j) s
  let D := axialAdjustmentDomain A j
  let P (s E : ℝ) := PresentWithPotential (F s) W 0 E ∧
    PresentWithPotential (F s) W (axialComparisonPhase j) E
  let C := {p : ℝ × ℝ | p.1 ∈ D ∧ P p.1 p.2}
  let S := {s ∈ D | ∃ E, P s E}
  have hS : S.Countable := (axialPotential_collisions_countable_and_finite A hA hAs W hWs j).1
  have hsF (s : ℝ) (x : Cell) (i l : Fin 3) : F s x i l = F s x l i := by
    simp only [F, affineField, hAs x i l, axialStiffnessField_symmetric j x i l]
  have hC : C.Countable := by
    let : Countable S := hS.to_subtype
    have hc : (⋃ s : S, ({s.1} : Set ℝ) ×ˢ {E | PresentWithPotential (F s) W 0 E}).Countable :=
      Set.countable_iUnion fun s => (Set.countable_singleton s.1).prod
        (countable_presentWithPotential_energies (F s) (hsF s) W hWs 0)
    apply hc.mono
    rintro ⟨s, E⟩ ⟨hs, hE⟩
    exact mem_iUnion.mpr ⟨⟨s, hs, E, hE⟩, rfl, hE.1⟩
  exact ⟨hC, ae_realPotentialFibreNullity_eq_minimum_on_countable F hF hsF W hWs C hC
    (fun p hp => hp.1)⟩

theorem realPotentialFibreNullity_pos_iff_present (A : Field) (hA : BoundedField A)
    (a : ℝ) (ha : 0 < a) (hell : RealElliptic A a) (W : CellL2 →L[ℂ] CellL2) (E : ℝ)
    (k : Phase) : 0 < realPotentialFibreNullity A hA W E k ↔ PresentWithPotential A W k E := by
  let T := complexPencilWithPotential A hA E W (fun j => (k j : ℂ))
  let : FiniteDimensional ℂ T.ker := complexPencilWithPotential_finiteDimensional_kernel A hA a ha hell E W _
  change 0 < Module.finrank ℂ T.ker ↔ _
  rw [Module.finrank_pos_iff_exists_ne_zero, presentWithPotential_iff_real_pencil A hA W E k]
  constructor
  · rintro ⟨u, hu⟩
    exact ⟨u, fun h => hu (Subtype.ext h), u.property⟩
  · rintro ⟨u, hu, hk⟩
    exact ⟨⟨u, hk⟩, fun h => hu (congrArg Subtype.val h)⟩

/-- Adding one generic phase to the two fixed comparison phases produces a
three-phase test whose minimum nullity is exact at every scale and energy. -/
theorem axialPotential_threePhase_minimum
    (A : Field) (hA : BoundedField A) (hAs : ∀ x i l, A x i l = A x l i)
    (W : CellL2 →L[ℂ] CellL2) (hWs : IsSelfAdjoint W) (j : Fin 3) :
    let F (s : ℝ) := affineField A (axialStiffnessField j) s
    let hF (s : ℝ) := affineField_bounded A (axialStiffnessField j) hA
      (axialStiffnessField_bounded j) s
    ∀ᵐ k : Phase ∂volume, ∀ s ∈ axialAdjustmentDomain A j, ∀ E : ℝ,
      let d := realPotentialFibreNullity (F s) (hF s) W E
      min (min (d 0) (d (axialComparisonPhase j))) (d k) = minimumPotentialFibreNullity (F s) (hF s) W E := by
  dsimp only
  filter_upwards [(axialPotential_collisionPairs_countable_and_ae_minimum A hA hAs W hWs j).2] with k hk
  intro s hs E
  let F := affineField A (axialStiffnessField j) s
  let hF := affineField_bounded A (axialStiffnessField j) hA (axialStiffnessField_bounded j) s
  let d := realPotentialFibreNullity F hF W E
  let M := minimumPotentialFibreNullity F hF W E
  have hM (q : Phase) : M ≤ d q := Nat.sInf_le ⟨q, rfl⟩
  change min (min (d 0) (d (axialComparisonPhase j))) (d k) = M
  refine le_antisymm ?_ (le_min (le_min (hM 0) (hM _)) (hM k))
  obtain ⟨a, ha, hEll⟩ := hs
  have homit (q : Phase) (h : ¬ PresentWithPotential F W q E) : d q = 0 :=
    Nat.eq_zero_of_not_pos (fun hp => h ((realPotentialFibreNullity_pos_iff_present F hF a ha hEll W E q).mp hp))
  by_cases h0 : PresentWithPotential F W 0 E
  · by_cases h1 : PresentWithPotential F W (axialComparisonPhase j) E
    · exact (min_le_right _ _).trans_eq (hk (s,E) ⟨⟨a,ha,hEll⟩, h0, h1⟩)
    · rw [homit _ h1, min_zero, zero_min]
      exact Nat.zero_le _
  · rw [homit _ h0, zero_min, zero_min]
    exact Nat.zero_le _

/-- The three comparison fibres detect exactly the flat energies. -/
theorem axialPotential_threePhase_flat_iff
    (A : Field) (hA : BoundedField A) (hAs : ∀ x i l, A x i l = A x l i)
    (W : CellL2 →L[ℂ] CellL2) (hWs : IsSelfAdjoint W) (j : Fin 3) :
    let F (s : ℝ) := affineField A (axialStiffnessField j) s
    ∀ᵐ k : Phase ∂volume, ∀ s ∈ axialAdjustmentDomain A j, ∀ E : ℝ,
      (PresentWithPotential (F s) W 0 E ∧ PresentWithPotential (F s) W (axialComparisonPhase j) E ∧
        PresentWithPotential (F s) W k E) ↔ ∀ q : Phase, PresentWithPotential (F s) W q E := by
  dsimp only
  filter_upwards [axialPotential_threePhase_minimum A hA hAs W hWs j] with k hk
  intro s hs E
  let F := affineField A (axialStiffnessField j) s
  let hF := affineField_bounded A (axialStiffnessField j) hA (axialStiffnessField_bounded j) s
  let d := realPotentialFibreNullity F hF W E
  let M := minimumPotentialFibreNullity F hF W E
  have hk' : min (min (d 0) (d (axialComparisonPhase j))) (d k) = M := hk s hs E
  obtain ⟨a, ha, hEll⟩ := hs
  have hp (q : Phase) : 0 < d q ↔ PresentWithPotential F W q E :=
    realPotentialFibreNullity_pos_iff_present F hF a ha hEll W E q
  constructor
  · rintro ⟨h0, h1, h2⟩ q
    have hm : 0 < M := by
      rw [← hk']
      exact lt_min (lt_min ((hp 0).mpr h0) ((hp _).mpr h1)) ((hp k).mpr h2)
    exact (hp q).mp (hm.trans_le (Nat.sInf_le ⟨q, rfl⟩))
  · intro h
    exact ⟨h 0, h (axialComparisonPhase j), h k⟩

end PeriodicAcoustic
