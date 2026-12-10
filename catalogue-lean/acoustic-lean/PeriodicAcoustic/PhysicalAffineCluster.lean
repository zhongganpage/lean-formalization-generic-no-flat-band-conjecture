import PeriodicAcoustic.AnalyticInvariantGraph
import PeriodicAcoustic.ClusterOverlap
import PeriodicAcoustic.AffineRellichInputs
import PeriodicAcoustic.SelfAdjointFibre
import Mathlib.Analysis.InnerProductSpace.Spectrum
import Mathlib.Analysis.Normed.Operator.Compact.FredholmAlternative
import Mathlib.LinearAlgebra.Eigenspace.Charpoly

/-! Finite analytic spectral clusters for the compact physical fibre resolvent. -/

noncomputable section

open Filter Set Module
open scoped Topology InnerProductSpace

namespace PeriodicAcoustic

private theorem eigenvalue_iff_nonzero_vector {H : Type*} [NormedAddCommGroup H] [NormedSpace ℂ H]
    (T : H →L[ℂ] H) (e : ℂ) :
    End.HasEigenvalue T.toLinearMap e ↔ ∃ u ≠ 0, T u = e • u := by
  constructor
  · intro h
    obtain ⟨u, hu, hn⟩ := h.exists_hasEigenvector
    exact ⟨u, hn, End.mem_eigenspace_iff.mp hu⟩
  · rintro ⟨u, hn, hu⟩
    exact End.hasEigenvalue_of_hasEigenvector ⟨End.mem_eigenspace_iff.mpr hu, hn⟩

/-- At a nonzero spectral value of a compact self-adjoint centre, all nearby
eigenvalues of an analytic operator family are the roots of a finite characteristic
polynomial. Only the centre needs to be compact and self-adjoint. -/
theorem exists_matrix_cluster_with_close_eigenvectors
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (T : ℂ → H →L[ℂ] H) (s μ : ℂ) (hμ : μ ≠ 0) (ht : AnalyticAt ℂ T s)
    (hcpt : IsCompactOperator (T s)) (hsym : IsSelfAdjoint (T s)) :
    ∃ (d : ℕ) (M : ℂ → Matrix (Fin d) (Fin d) ℂ),
      M s = μ • 1 ∧ (∀ i j, AnalyticAt ℂ (fun z => M z i j) s) ∧
      (∀ᶠ p : ℂ × ℂ in 𝓝 (s,μ), End.HasEigenvalue (T p.1).toLinearMap p.2 ↔ (M p.1).charpoly.IsRoot p.2) ∧
      (∀ᶠ p : ℂ × ℂ in 𝓝 (s,μ), ∀ u : H, ‖u‖ = 1 → T p.1 u = p.2 • u →
        ∃ v : H, ‖v‖ = 1 ∧ T s v = μ • v ∧ 1/2 ≤ ‖inner ℂ v u‖) ∧
      ∀ ε > 0, ∀ᶠ p : ℂ × ℂ in 𝓝 (s,μ), ∀ u : H, ‖u‖ = 1 → T p.1 u = p.2 • u →
        ∃ v : H, ‖v‖ = 1 ∧ T s v = μ • v ∧ ‖u-v‖ < ε := by
  let X : Submodule ℂ H := End.eigenspace (T s).toLinearMap μ
  let : FiniteDimensional ℂ X := ContinuousLinearMap.finite_dimensional_eigenspace hcpt μ hμ
  let Y := Xᗮ
  have hv (y : H) (hy : y ∈ Y) : T s y ∈ Y := by
    intro x hx
    change inner ℂ x (T s y) = 0
    have hi : inner ℂ (T s x) y = inner ℂ x (T s y) :=
      ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp hsym x y
    have he : T s x = μ • x := End.mem_eigenspace_iff.mp hx
    rw [← hi, he, inner_smul_left, hy x hx, mul_zero]
  let R := (T s).restrict hv
  have hcR : IsCompactOperator R := hcpt.restrict hv (Submodule.isClosed_orthogonal X)
  have hno : ¬ End.HasEigenvalue R.toLinearMap μ := by
    intro h
    obtain ⟨y, hn, hy⟩ := (eigenvalue_iff_nonzero_vector R μ).mp h
    have hx : y.1 ∈ X := End.mem_eigenspace_iff.mpr (congrArg Subtype.val hy)
    exact hn (Subtype.ext (inner_self_eq_zero.mp (y.property _ hx)))
  have hu : IsUnit (R - μ • ContinuousLinearMap.id ℂ Y) := by
    have hr := (hcR.hasEigenvalue_or_mem_resolventSet hμ).resolve_left hno
    rw [spectrum.mem_resolventSet_iff, Algebra.algebraMap_eq_smul_one] at hr
    have hneg : IsUnit (R - μ • (1 : Y →L[ℂ] Y)) := by rw [← neg_sub]; exact hr.neg
    exact hneg
  let e : (X × Y) ≃L[ℂ] H := X.prodEquivOfIsTopCompl Y X.isTopCompl_orthogonal
  let P := (ContinuousLinearMap.fst ℂ X Y).comp e.symm.toContinuousLinearMap
  let Q := (ContinuousLinearMap.snd ℂ X Y).comp e.symm.toContinuousLinearMap
  let A (z : ℂ) := P.comp ((T z).comp X.subtypeL)
  let B (z : ℂ) := P.comp ((T z).comp Y.subtypeL)
  let C (z : ℂ) := Q.comp ((T z).comp X.subtypeL)
  let D (z : ℂ) := Q.comp ((T z).comp Y.subtypeL)
  have hx (x : X) : e.symm (T s x.1) = (μ • x, 0) := by
    apply e.injective
    rw [e.apply_symm_apply]
    change T s x.1 = μ • x.1 + 0
    rw [add_zero]
    exact End.mem_eigenspace_iff.mp x.property
  have hy (y : Y) : e.symm (T s y.1) = (0, R y) := by
    apply e.injective
    rw [e.apply_symm_apply]
    change T s y.1 = 0 + T s y.1
    simp
  have aa : A s = μ • ContinuousLinearMap.id ℂ X := ContinuousLinearMap.ext fun x => congrArg Prod.fst (hx x)
  have bb : B s = 0 := ContinuousLinearMap.ext fun y => congrArg Prod.fst (hy y)
  have cc : C s = 0 := ContinuousLinearMap.ext fun x => congrArg Prod.snd (hx x)
  have dd : D s = R := ContinuousLinearMap.ext fun y => congrArg Prod.snd (hy y)
  have spl (z : ℂ) (x : X) (y : Y) :
      e.symm (T z (e (x,y))) = (A z x + B z y, C z x + D z y) := by
    change e.symm (T z (x.1 + y.1)) = _
    rw [map_add, map_add]
    rfl
  obtain ⟨L, hLs, hL, hmatch⟩ := exists_analytic_compressed_cluster A B C D s μ
    (Schur.analyticAt_comp_complex analyticAt_const (Schur.analyticAt_comp_complex ht analyticAt_const))
    (Schur.analyticAt_comp_complex analyticAt_const (Schur.analyticAt_comp_complex ht analyticAt_const))
    (Schur.analyticAt_comp_complex analyticAt_const (Schur.analyticAt_comp_complex ht analyticAt_const))
    (Schur.analyticAt_comp_complex analyticAt_const (Schur.analyticAt_comp_complex ht analyticAt_const))
    aa bb cc (dd ▸ hu)
  let b := Module.finBasis ℂ X
  let M (z : ℂ) := LinearMap.toMatrix b b (L z).toLinearMap
  refine ⟨Module.finrank ℂ X, M, ?_, ?_, ?_, ?_, ?_⟩
  · unfold M
    rw [hLs, aa]
    change LinearMap.toMatrix b b (μ • LinearMap.id) = _
    simp
  · intro i j
    let fi := (b.coord i).toContinuousLinearMap
    let ev := ContinuousLinearMap.apply ℂ X (b j)
    convert (fi.analyticAt _).comp ((ev.analyticAt _).comp hL) using 1
    ext z
    simp [M, LinearMap.toMatrix_apply, fi, ev, Module.Basis.coord_apply]
  · filter_upwards [hmatch] with p hp
    change _ ↔ ((LinearMap.toMatrix b b (L p.1).toLinearMap).charpoly).IsRoot p.2
    rw [LinearMap.charpoly_toMatrix, ← End.hasEigenvalue_iff_isRoot_charpoly,
      eigenvalue_iff_nonzero_vector (L p.1), ← hp, eigenvalue_iff_nonzero_vector (T p.1)]
    constructor
    · rintro ⟨w, hw, he⟩
      obtain ⟨⟨x,y⟩, rfl⟩ := e.surjective w
      have hh := congrArg e.symm he
      rw [spl, map_smul, e.symm_apply_apply] at hh
      exact ⟨x, y, fun h => hw (by rw [h]; exact e.map_zero), congrArg Prod.fst hh, congrArg Prod.snd hh⟩
    · rintro ⟨x,y,hxy,hx',hy'⟩
      refine ⟨e (x,y), fun h => hxy (e.injective (h.trans e.map_zero.symm)), e.symm.injective ?_⟩
      rw [spl, map_smul, e.symm_apply_apply]
      exact Prod.ext hx' hy'
  · have hsmall := eventually_norm_exterior_le_interior C D s μ
      (Schur.analyticAt_comp_complex analyticAt_const (Schur.analyticAt_comp_complex ht analyticAt_const))
      (Schur.analyticAt_comp_complex analyticAt_const (Schur.analyticAt_comp_complex ht analyticAt_const))
      cc (dd ▸ hu)
    filter_upwards [hsmall] with p hp
    intro u hnorm hvec
    obtain ⟨⟨x,y⟩,rfl⟩ := e.surjective u
    have hh := congrArg e.symm hvec
    rw [spl, map_smul, e.symm_apply_apply] at hh
    obtain ⟨v,h₁,h₂⟩ := exists_normalized_overlap X x y hnorm (hp x y (congrArg Prod.snd hh))
    exact ⟨v.1, h₁, End.mem_eigenspace_iff.mp v.property, h₂⟩
  · intro ε hε
    have hsmall := eventually_norm_exterior_le_multiple C D s μ
      (Schur.analyticAt_comp_complex analyticAt_const (Schur.analyticAt_comp_complex ht analyticAt_const))
      (Schur.analyticAt_comp_complex analyticAt_const (Schur.analyticAt_comp_complex ht analyticAt_const))
      cc (dd ▸ hu) (ε/4) (by positivity)
    filter_upwards [hsmall] with p hp
    intro u hnorm hvec
    obtain ⟨⟨x,y⟩,rfl⟩ := e.surjective u
    have hh := congrArg e.symm hvec
    rw [spl, map_smul, e.symm_apply_apply] at hh
    obtain ⟨v,h₁,h₂⟩ := exists_normalized_close X x y hnorm (by positivity : 0 < ε/4)
      (hp x y (congrArg Prod.snd hh))
    exact ⟨v.1, h₁, End.mem_eigenspace_iff.mp v.property, h₂.trans_lt (by linarith)⟩

theorem exists_matrix_cluster_and_overlap
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (T : ℂ → H →L[ℂ] H) (s μ : ℂ) (hμ : μ ≠ 0) (ht : AnalyticAt ℂ T s)
    (hcpt : IsCompactOperator (T s)) (hsym : IsSelfAdjoint (T s)) :
    ∃ (d : ℕ) (M : ℂ → Matrix (Fin d) (Fin d) ℂ),
      M s = μ • 1 ∧ (∀ i j, AnalyticAt ℂ (fun z => M z i j) s) ∧
      (∀ᶠ p : ℂ × ℂ in 𝓝 (s,μ), End.HasEigenvalue (T p.1).toLinearMap p.2 ↔ (M p.1).charpoly.IsRoot p.2) ∧
      ∀ᶠ p : ℂ × ℂ in 𝓝 (s,μ), ∀ u : H, ‖u‖ = 1 → T p.1 u = p.2 • u →
        ∃ v : H, ‖v‖ = 1 ∧ T s v = μ • v ∧ 1/2 ≤ ‖inner ℂ v u‖ := by
  obtain ⟨d,M,h0,ha,hc,ho,_⟩ := exists_matrix_cluster_with_close_eigenvectors T s μ hμ ht hcpt hsym
  exact ⟨d,M,h0,ha,hc,ho⟩

theorem exists_matrix_cluster_of_compact_symmetric
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (T : ℂ → H →L[ℂ] H) (s μ : ℂ) (hμ : μ ≠ 0) (ht : AnalyticAt ℂ T s)
    (hcpt : IsCompactOperator (T s)) (hsym : IsSelfAdjoint (T s)) :
    ∃ (d : ℕ) (M : ℂ → Matrix (Fin d) (Fin d) ℂ),
      M s = μ • 1 ∧ (∀ i j, AnalyticAt ℂ (fun z => M z i j) s) ∧
      ∀ᶠ p : ℂ × ℂ in 𝓝 (s,μ), End.HasEigenvalue (T p.1).toLinearMap p.2 ↔ (M p.1).charpoly.IsRoot p.2 := by
  obtain ⟨d,M,h0,ha,hc,_⟩ := exists_matrix_cluster_and_overlap T s μ hμ ht hcpt hsym
  exact ⟨d,M,h0,ha,hc⟩

/-- The weak energy E is present exactly when 1/(1+E) is an eigenvalue
of the actual compact solution operator. -/
theorem present_iff_fibreResolvent_eigenvalue (A : Field) (hA : BoundedField A)
    (a : ℝ) (ha : 0 < a) (hell : RealElliptic A a) (k : Phase) (E : ℝ)
    (hE : (E : ℂ) + 1 ≠ 0) :
    Present A k E ↔ End.HasEigenvalue (fibreResolvent A hA a ha hell k).toLinearMap ((E : ℂ)+1)⁻¹ := by
  rw [realFibreOperator_present_iff A hA a ha hell k E, eigenvalue_iff_nonzero_vector]
  let R := fibreResolvent A hA a ha hell k
  constructor
  · rintro ⟨x, hx, hg⟩
    obtain ⟨f, hf, hf'⟩ := (mem_shiftedInversePMap_graph R _ _ _).mp hg
    have hfx : f = ((E : ℂ)+1) • x := by rw [add_smul, one_smul, ← hf']; abel
    rw [hfx, map_smul] at hf
    refine ⟨x, hx, ?_⟩
    change R x = _
    exact (inv_smul_smul₀ hE (R x)).symm.trans (congrArg (fun z : CellL2 => ((E : ℂ)+1)⁻¹ • z) hf)
  · rintro ⟨x, hx, he⟩
    refine ⟨x, hx, (mem_shiftedInversePMap_graph R _ _ _).mpr ⟨((E : ℂ)+1) • x, ?_, ?_⟩⟩
    · rw [map_smul, show R x = _ from he, smul_inv_smul₀ hE]
    · rw [add_smul, one_smul, add_sub_cancel_right]

/-- At a positive or zero centre energy, the actual weak fibres in any admissible
real affine coefficient path are locally encoded by a single analytic matrix at fixed phase.
The parameter and energy conclusions hold throughout one joint neighborhood. -/
theorem affine_present_local_charpoly (A B : Field) (hA : BoundedField A) (hB : BoundedField B)
    (k : Phase) (s E : ℝ) (hE : 0 ≤ E) {a : ℝ} (ha : 0 < a)
    (hell : RealElliptic (affineField A B s) a) (hs : ∀ x i j, affineField A B s x i j = affineField A B s x j i) :
    ∃ (d : ℕ) (M : ℂ → Matrix (Fin d) (Fin d) ℂ),
      M (s : ℂ) = ((E : ℂ)+1)⁻¹ • 1 ∧ (∀ i j, AnalyticAt ℂ (fun z => M z i j) (s : ℂ)) ∧
      ∀ᶠ p : ℝ × ℝ in 𝓝 (s,E), ∀ b > 0, RealElliptic (affineField A B p.1) b →
        (Present (affineField A B p.1) k p.2 ↔ (M (p.1 : ℂ)).charpoly.IsRoot ((p.2 : ℂ)+1)⁻¹) := by
  let T := complexAffineResolvent A B hA hB k
  have hE' : (E : ℂ) + 1 ≠ 0 := by exact_mod_cast (show E + 1 ≠ 0 by linarith)
  have hphys := complexAffineResolvent_real A B hA hB k s ha hell
  have hc : IsCompactOperator (T (s : ℂ)) := by
    change IsCompactOperator (complexAffineResolvent A B hA hB k (s : ℂ))
    rw [hphys]; exact isCompactOperator_fibreResolvent _ _ _ _ _ _
  have hsym : IsSelfAdjoint (T (s : ℂ)) := by
    change IsSelfAdjoint (complexAffineResolvent A B hA hB k (s : ℂ))
    rw [hphys]; exact fibreResolvent_isSelfAdjoint _ _ hs _ _ _ _
  obtain ⟨d,M,hm0,hm,hp⟩ := exists_matrix_cluster_of_compact_symmetric T (s : ℂ) ((E : ℂ)+1)⁻¹
    (inv_ne_zero hE') (analyticAt_complexAffineResolvent A B hA hB k s ha hell) hc hsym
  refine ⟨d,M,hm0,hm,?_⟩
  let f (p : ℝ × ℝ) : ℂ × ℂ := ((p.1 : ℂ), ((p.2 : ℂ)+1)⁻¹)
  have hf : ContinuousAt f (s,E) := (Complex.continuous_ofReal.continuousAt.comp continuousAt_fst).prodMk
    (((Complex.continuous_ofReal.continuousAt.comp continuousAt_snd).add continuousAt_const).inv₀ hE')
  have hnear := hf.tendsto.eventually hp
  have hpos : ∀ᶠ p : ℝ × ℝ in 𝓝 (s,E), -1 < p.2 := continuousAt_snd.tendsto.eventually
    (lt_mem_nhds (show (-1 : ℝ) < E by linarith))
  filter_upwards [hnear, hpos] with p hpt hgt
  intro b hb hb'
  have he' : (p.2 : ℂ) + 1 ≠ 0 := by exact_mod_cast (show p.2 + 1 ≠ 0 by linarith)
  rw [present_iff_fibreResolvent_eigenvalue _ (affineField_bounded _ _ hA hB _) b hb hb' k _ he',
    ← complexAffineResolvent_real A B hA hB k p.1 hb hb']
  exact hpt

end PeriodicAcoustic
