import PeriodicAcoustic.EtaBalancedRayModes
import PeriodicAcoustic.FibreResolventField
import PeriodicAcoustic.PhysicalAffineCluster

/-! The known exact plane waves can be removed before the compact candidate
test on either balanced ray. The complement is fixed in the periodic gauge. -/

noncomputable section

open Set UnitAddTorus Filter
open scoped InnerProductSpace Topology

namespace PeriodicAcoustic.Inertia.R159

def etaBalancedPlaneSpace (negative : Bool) : Submodule ℂ CellL2 :=
  Submodule.span ℂ (Set.range (fun n : ℤ => mFourierBasis (etaBalancedMode negative n)))

private abbrev etaFloor (η : ℝ) : ℝ := min (1/50) (1-|η|)

private theorem etaFloor_pos {η : ℝ} (hη : |η| < 1) : 0 < etaFloor η :=
  lt_min (by norm_num) (sub_pos.mpr hη)

private abbrev etaRayResolvent (η : ℝ) (hη : |η| < 1) (negative : Bool) (b : ℝ) :=
  fibreResolvent (etaField η) (etaField_bounded η) (etaFloor η) (etaFloor_pos hη)
    (etaField_elliptic η) (etaBalancedPhase negative b)

private theorem fibreResolvent_apply_of_weakEquation (A : Field) (hA : BoundedField A)
    (a : ℝ) (ha : 0 < a) (hell : RealElliptic A a) (k : Phase) (E : ℝ)
    (hE : (E : ℂ) + 1 ≠ 0) (u : FormVector k)
    (hu : ∀ v, weakForm A v u = (E : ℂ) * inner ℂ v.val u.val) :
    fibreResolvent A hA a ha hell k u.val = ((E : ℂ) + 1)⁻¹ • u.val := by
  have hg := (realFibreOperator_mem_graph_iff_weak A hA a ha hell k u.val
    ((E : ℂ) • u.val)).mpr ⟨u,rfl, by simpa only [inner_smul_right] using hu⟩
  let R := fibreResolvent A hA a ha hell k
  change (u.val, (E : ℂ) • u.val) ∈ (realFibreOperator A hA a ha hell k).graph at hg
  obtain ⟨f,hf,hf'⟩ := (mem_shiftedInversePMap_graph R _ _ _).mp hg
  have hfx : f = ((E : ℂ) + 1) • u.val := by
    rw [add_smul, one_smul, ← hf']
    abel
  rw [hfx, map_smul] at hf
  change R u.val = _
  exact (inv_smul_smul₀ hE (R u.val)).symm.trans
    (congrArg (fun x : CellL2 => ((E : ℂ) + 1)⁻¹ • x) hf)

private theorem etaEnergy_add_one_ne (b : ℝ) (n : ℤ) :
    (etaBalancedEnergy b n : ℂ) + 1 ≠ 0 := by
  have hn : 0 ≤ etaBalancedEnergy b n := by unfold etaBalancedEnergy; positivity
  have hp : 0 < etaBalancedEnergy b n + 1 := by linarith
  exact_mod_cast hp.ne'

/-- The entire span of known modes is invariant under the reference inverse. -/
theorem etaRayResolvent_mem_planeSpace {η : ℝ} (hη : |η| < 1) (negative : Bool) (b : ℝ)
    {x : CellL2} (hx : x ∈ etaBalancedPlaneSpace negative) :
    etaRayResolvent η hη negative b x ∈ etaBalancedPlaneSpace negative := by
  let W := etaBalancedPlaneSpace negative
  let R := etaRayResolvent η hη negative b
  have hW : W ≤ W.comap R.toLinearMap := by
    apply Submodule.span_le.mpr
    rintro _ ⟨n,rfl⟩
    have h := fibreResolvent_apply_of_weakEquation (etaField η) (etaField_bounded η)
      (etaFloor η) (etaFloor_pos hη) (etaField_elliptic η) (etaBalancedPhase negative b)
      (etaBalancedEnergy b n) (etaEnergy_add_one_ne b n) _ (etaBalanced_weakEquation η b negative n)
    change R (mFourierBasis (etaBalancedMode negative n)) ∈ W
    rw [show R (mFourierBasis (etaBalancedMode negative n)) = _ from h]
    exact W.smul_mem _ (Submodule.subset_span ⟨n,rfl⟩)
  exact hW hx

/-- The orthogonal complement of all known modes is also invariant. -/
theorem etaRayResolvent_mem_planeComplement {η : ℝ} (hη : |η| < 1) (negative : Bool) (b : ℝ)
    {x : CellL2} (hx : x ∈ (etaBalancedPlaneSpace negative)ᗮ) :
    etaRayResolvent η hη negative b x ∈ (etaBalancedPlaneSpace negative)ᗮ := by
  let W := etaBalancedPlaneSpace negative
  refine W.mem_orthogonal _ |>.mpr fun y hy => ?_
  have hR := (ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp
    (fibreResolvent_isSelfAdjoint (etaField η) (etaField_bounded η) (etaField_symmetric η)
      (etaFloor η) (etaFloor_pos hη) (etaField_elliptic η) (etaBalancedPhase negative b))) y x
  exact hR.symm.trans ((W.mem_orthogonal _).mp hx _ (etaRayResolvent_mem_planeSpace hη negative b hy))

/-- The closed known-mode span and its complement both reduce the compact
reference inverse, hence the same real physical fibre. -/
theorem etaRayResolvent_mem_closedPlaneSpace {η : ℝ} (hη : |η| < 1) (negative : Bool) (b : ℝ)
    {x : CellL2} (hx : x ∈ (etaBalancedPlaneSpace negative).topologicalClosure) :
    etaRayResolvent η hη negative b x ∈ (etaBalancedPlaneSpace negative).topologicalClosure := by
  let D := (etaBalancedPlaneSpace negative)ᗮ
  rw [← Submodule.orthogonal_orthogonal_eq_closure] at hx ⊢
  refine (D.mem_orthogonal _).mpr fun y hy => ?_
  have hR := (ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp
    (fibreResolvent_isSelfAdjoint (etaField η) (etaField_bounded η) (etaField_symmetric η)
      (etaFloor η) (etaFloor_pos hη) (etaField_elliptic η) (etaBalancedPhase negative b))) y x
  exact hR.symm.trans ((D.mem_orthogonal _).mp hx _ (etaRayResolvent_mem_planeComplement hη negative b hy))

private theorem etaBalanced_branchHit_eq {E b : ℝ} {n : ℤ}
    (hn : etaBalancedEnergy b n = E) :
    b = Real.sqrt (E/2) - 2*Real.pi*(n : ℝ) ∨
      b = -Real.sqrt (E/2) - 2*Real.pi*(n : ℝ) := by
  have hnon : 0 ≤ E/2 := by
    rw [← hn]
    unfold etaBalancedEnergy
    positivity
  have hsq := Real.sq_sqrt hnon
  have hprod : (2*Real.pi*(n : ℝ)+b-Real.sqrt (E/2)) *
      (2*Real.pi*(n : ℝ)+b+Real.sqrt (E/2)) = 0 := by
    unfold etaBalancedEnergy at hn
    nlinarith only [hn, hsq]
  rcases mul_eq_zero.mp hprod with h | h
  · exact Or.inl (by linarith)
  · exact Or.inr (by linarith)

theorem etaBalanced_branchHits_countable (E : ℝ) :
    Set.Countable {b : ℝ | ∃ n : ℤ, etaBalancedEnergy b n = E} := by
  refine ((Set.countable_range (fun n : ℤ => Real.sqrt (E/2) - 2*Real.pi*(n : ℝ))).union
    (Set.countable_range (fun n : ℤ => -Real.sqrt (E/2) - 2*Real.pi*(n : ℝ)))).mono ?_
  rintro b ⟨n,hn⟩
  rcases etaBalanced_branchHit_eq hn with h | h
  · exact Or.inl ⟨n,h.symm⟩
  · exact Or.inr ⟨n,h.symm⟩

private theorem shiftedLattice_inter_Icc_finite (z a b : ℝ) :
    ((Set.range (fun n : ℤ => z - 2*Real.pi*(n : ℝ))) ∩ Set.Icc a b).Finite := by
  let lo : ℤ := ⌈(z-b)/(2*Real.pi)⌉
  let hi : ℤ := ⌊(z-a)/(2*Real.pi)⌋
  refine ((Set.finite_Icc lo hi).image (fun n : ℤ => z - 2*Real.pi*(n : ℝ))).subset ?_
  rintro _ ⟨⟨n,rfl⟩,hn⟩
  have hp : 0 < 2*Real.pi := by positivity
  refine ⟨n,⟨?_,?_⟩,rfl⟩
  · exact Int.ceil_le.mpr ((div_le_iff₀ hp).mpr (by linarith only [hn.2]))
  · exact Int.le_floor.mpr ((le_div_iff₀ hp).mpr (by linarith only [hn.1]))

theorem etaBalanced_branchHits_finite (E a b : ℝ) :
    ({t : ℝ | ∃ n : ℤ, etaBalancedEnergy t n = E} ∩ Set.Icc a b).Finite := by
  refine ((shiftedLattice_inter_Icc_finite (Real.sqrt (E/2)) a b).union
    (shiftedLattice_inter_Icc_finite (-Real.sqrt (E/2)) a b)).subset ?_
  rintro t ⟨⟨n,hn⟩,ht⟩
  rcases etaBalanced_branchHit_eq hn with h | h
  · exact Or.inl ⟨⟨n,h.symm⟩,ht⟩
  · exact Or.inr ⟨⟨n,h.symm⟩,ht⟩

/-- Away from the discrete plane-wave branch crossings, any eigenspace at
the test energy is already entirely in the fixed complement. -/
theorem etaBalanced_mem_planeComplement_of_weakEquation (η b E : ℝ) (negative : Bool)
    (hE : ∀ n : ℤ, etaBalancedEnergy b n ≠ E) (u : FormVector (etaBalancedPhase negative b))
    (hu : ∀ v, weakForm (etaField η) v u = (E : ℂ) * inner ℂ v.val u.val) :
    u.val ∈ (etaBalancedPlaneSpace negative)ᗮ := by
  let W := etaBalancedPlaneSpace negative
  refine (W.mem_orthogonal _).mpr fun y hy => ?_
  change y ∈ Submodule.span ℂ _ at hy
  induction hy using Submodule.span_induction with
  | mem y hy =>
      obtain ⟨n,rfl⟩ := hy
      let v := modeVector (etaBalancedPhase negative b) (etaBalancedMode negative n)
      have hmode := congrArg (starRingEnd ℂ) (etaBalanced_weakEquation η b negative n u)
      simp only [weakForm_conjugate (etaField_symmetric η), map_mul, Complex.conj_ofReal,
        inner_conj_symm] at hmode
      have hs : (E : ℂ) * inner ℂ v.val u.val = (etaBalancedEnergy b n : ℂ) * inner ℂ v.val u.val :=
        (hu v).symm.trans hmode
      change inner ℂ v.val u.val = 0
      by_contra hn
      exact hE n (Complex.ofReal_injective (mul_right_cancel₀ hn hs).symm)
  | zero => exact inner_zero_left _
  | add _ _ _ _ hx hy => simp only [inner_add_left, hx, hy, zero_add]
  | smul _ _ _ hx => simp only [inner_smul_left, hx, mul_zero]

/-- Presence on the balanced ray with every known plane wave removed. -/
def EtaBalancedComplementPresent (η E : ℝ) (negative : Bool) (b : ℝ) : Prop :=
  ∃ u : FormVector (etaBalancedPhase negative b), u.val ≠ 0 ∧
    u.val ∈ (etaBalancedPlaneSpace negative)ᗮ ∧
    ∀ v, weakForm (etaField η) v u = (E : ℂ) * inner ℂ v.val u.val

private abbrev etaRayComplementOperator (η : ℝ) (hη : |η| < 1) (negative : Bool) (b : ℝ) :=
  ((etaBalancedPlaneSpace negative)ᗮ).starProjection.comp (etaRayResolvent η hη negative b)

private theorem etaRayComplementPresent_iff_spectrum {η E : ℝ} (hη : |η| < 1) (hE : 0 ≤ E)
    (negative : Bool) (b : ℝ) :
    EtaBalancedComplementPresent η E negative b ↔
      (((E : ℂ) + 1)⁻¹) ∈ spectrum ℂ (etaRayComplementOperator η hη negative b) := by
  let D := (etaBalancedPlaneSpace negative)ᗮ
  let R := etaRayResolvent η hη negative b
  let T := etaRayComplementOperator η hη negative b
  let e : ℂ := (E : ℂ) + 1
  have he : e ≠ 0 := by
    have hp : 0 < E + 1 := by linarith
    change (E : ℂ) + 1 ≠ 0
    exact_mod_cast hp.ne'
  have hc : IsCompactOperator T :=
    (isCompactOperator_fibreResolvent (etaField η) (etaField_bounded η) (etaFloor η)
      (etaFloor_pos hη) (etaField_elliptic η) (etaBalancedPhase negative b)).clm_comp D.starProjection
  rw [← hc.hasEigenvalue_iff_mem_spectrum (inv_ne_zero he)]
  constructor
  · rintro ⟨u,hu,hD,h⟩
    refine Module.End.hasEigenvalue_of_hasEigenvector ⟨Module.End.mem_eigenspace_iff.mpr ?_,hu⟩
    have hR : R u.val = e⁻¹ • u.val :=
      fibreResolvent_apply_of_weakEquation (etaField η) (etaField_bounded η) (etaFloor η)
        (etaFloor_pos hη) (etaField_elliptic η) (etaBalancedPhase negative b) E he u h
    change D.starProjection (R u.val) = _
    rw [hR, map_smul, Submodule.starProjection_eq_self_iff.mpr hD]
  · intro hT
    obtain ⟨x,hTx,hx⟩ := hT.exists_hasEigenvector
    have hTx := Module.End.mem_eigenspace_iff.mp hTx
    change D.starProjection (R x) = e⁻¹ • x at hTx
    have hD : x ∈ D := by
      have hproj : e⁻¹ • x ∈ D := hTx ▸ D.starProjection_apply_mem (R x)
      simpa only [smul_inv_smul₀ he] using D.smul_mem e hproj
    have hR : R x = e⁻¹ • x := by
      rw [Submodule.starProjection_eq_self_iff.mpr (etaRayResolvent_mem_planeComplement hη negative b hD)] at hTx
      exact hTx
    obtain ⟨u,hu,hweak⟩ := fibreResolvent_weak_equation (etaField η) (etaField_bounded η)
      (etaFloor η) (etaFloor_pos hη) (etaField_elliptic η) (etaBalancedPhase negative b) (e • x)
    change u.val = R (e • x) at hu
    rw [map_smul, hR, smul_inv_smul₀ he] at hu
    refine ⟨u, hu ▸ hx, hu ▸ hD, fun v => ?_⟩
    have ht := hweak v
    rw [hu, inner_smul_right] at ht
    change weakForm (etaField η) v u + inner ℂ v.val x = ((E : ℂ) + 1) * inner ℂ v.val x at ht
    rw [hu]
    linear_combination ht

/-- The complement eigenset is closed in the ray parameter, using the
continuous compact reference resolvent on the common periodic space. -/
theorem isClosed_etaBalancedComplementPresent {η E : ℝ} (hη : |η| < 1) (hE : 0 ≤ E)
    (negative : Bool) : IsClosed {b : ℝ | EtaBalancedComplementPresent η E negative b} := by
  let T := etaRayComplementOperator η hη negative
  let e : ℂ := ((E : ℂ) + 1)⁻¹
  have hk : Continuous (etaBalancedPhase negative) := by
    apply continuous_pi
    intro i
    fin_cases i <;> cases negative <;> simp [etaBalancedPhase] <;> fun_prop
  have hT : Continuous T := continuous_const.clm_comp
    ((continuous_fibreResolvent (etaField η) (etaField_bounded η) (etaFloor η)
      (etaFloor_pos hη) (etaField_elliptic η)).comp hk)
  have h : IsClosed ((fun b => algebraMap ℂ (CellL2 →L[ℂ] CellL2) e - T b) ⁻¹'
      {B | IsUnit B}ᶜ) := (Units.isOpen (R := CellL2 →L[ℂ] CellL2)).isClosed_compl.preimage
        (continuous_const.sub hT)
  convert h using 1
  ext b
  exact (etaRayComplementPresent_iff_spectrum hη hE negative b).trans spectrum.mem_iff

/-- A flat energy persists in the fixed complement on both balanced rays,
including at a crossing with a known branch. -/
theorem etaBalancedComplementPresent_of_flat {η E : ℝ} (hη : |η| < 1)
    (hflat : Flat (etaField η) E) (negative : Bool) (b : ℝ) :
    EtaBalancedComplementPresent η E negative b := by
  have hE := present_nonneg (etaFloor_pos hη).le (etaField_bounded η) (etaField_elliptic η) (hflat 0)
  let B : Set ℝ := {b : ℝ | ∃ n : ℤ, etaBalancedEnergy b n = E}
  have hB : Dense Bᶜ := (etaBalanced_branchHits_countable E).dense_compl ℝ
  have hSub : Bᶜ ⊆ {b | EtaBalancedComplementPresent η E negative b} := by
    intro b hb
    obtain ⟨u,hu,hEq⟩ := hflat (etaBalancedPhase negative b)
    exact ⟨u,hu,etaBalanced_mem_planeComplement_of_weakEquation η b E negative
      (fun n hn => hb ⟨n,hn⟩) u hEq,hEq⟩
  have hAll := closure_minimal hSub (isClosed_etaBalancedComplementPresent hη hE negative)
  rw [hB.closure_eq] at hAll
  exact hAll (Set.mem_univ b)

#print axioms etaBalancedComplementPresent_of_flat

end PeriodicAcoustic.Inertia.R159
