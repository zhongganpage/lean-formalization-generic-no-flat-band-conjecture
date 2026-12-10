import PeriodicAcoustic.PhysicalAffineCluster

/-! Analytic spectral clusters with a complex Banach parameter. This permits
ambient coefficient perturbations and the adjustment to vary jointly. -/

noncomputable section

open Filter Set Module
open scoped Topology InnerProductSpace

namespace PeriodicAcoustic

private theorem analytic_compression_with_parameter
    {Z X Y : Type*} [NormedAddCommGroup Z] [NormedSpace ℂ Z] [CompleteSpace Z]
    [NormedAddCommGroup X] [NormedSpace ℂ X]
    [NormedAddCommGroup Y] [NormedSpace ℂ Y] [CompleteSpace Y]
    (A : Z → X →L[ℂ] X) (B : Z → Y →L[ℂ] X) (C : Z → X →L[ℂ] Y) (D : Z → Y →L[ℂ] Y)
    (s : Z) (μ : ℂ) (hA : AnalyticAt ℂ A s) (hB : AnalyticAt ℂ B s)
    (hC : AnalyticAt ℂ C s) (hD : AnalyticAt ℂ D s)
    (ha : A s = μ • ContinuousLinearMap.id ℂ X) (hb : B s = 0) (hc : C s = 0)
    (hu : IsUnit (D s - μ • ContinuousLinearMap.id ℂ Y)) :
    ∃ M : Z → X →L[ℂ] X, M s = A s ∧ AnalyticAt ℂ M s ∧
      ∀ᶠ p : Z × ℂ in 𝓝 (s,μ),
        (∃ x y, (x,y) ≠ (0,0) ∧ A p.1 x + B p.1 y = p.2 • x ∧ C p.1 x + D p.1 y = p.2 • y) ↔
        ∃ x ≠ 0, M p.1 x = p.2 • x := by
  let F (p : Z × (X →L[ℂ] Y)) := C p.1 + (D p.1).comp p.2 - p.2.comp (A p.1 + (B p.1).comp p.2)
  let a : Z × (X →L[ℂ] Y) := (s,0)
  have hfst := (ContinuousLinearMap.fst ℂ Z (X →L[ℂ] Y)).analyticAt a
  have hsnd := (ContinuousLinearMap.snd ℂ Z (X →L[ℂ] Y)).analyticAt a
  have hF : AnalyticAt ℂ F a := ((hC.comp hfst).add (Schur.analyticAt_comp_complex
    (hD.comp hfst) hsnd)).sub (Schur.analyticAt_comp_complex hsnd
      ((hA.comp hfst).add (Schur.analyticAt_comp_complex (hB.comp hfst) hsnd)))
  let e : Y ≃L[ℂ] Y := ContinuousLinearEquiv.ofUnit hu.unit
  have he : e.toContinuousLinearMap = D s - μ • ContinuousLinearMap.id ℂ Y := hu.unit_spec
  let E := (ContinuousLinearEquiv.refl ℂ X).arrowCongr e
  have hFy : (fun H : X →L[ℂ] Y => F (s,H)) = E := by
    funext H
    apply ContinuousLinearMap.ext
    intro x
    change (C s x + D s (H x) - H (A s x + B s (H x))) = e (H x)
    rw [ha,hb,hc]
    change _ = e.toContinuousLinearMap (H x)
    rw [he]
    simp
  obtain ⟨H,hs,hH,hsolve,_⟩ := exists_analytic_implicit_of_slice F s 0 hF E
    (by rw [hFy]; exact E.toContinuousLinearMap.hasFDerivAt)
  let M (z : Z) := A z + (B z).comp (H z)
  refine ⟨M,by simp [M,hs],hA.add (Schur.analyticAt_comp_complex hB hH),?_⟩
  let K (p : Z × ℂ) := D p.1 - (H p.1).comp (B p.1) - p.2 • ContinuousLinearMap.id ℂ Y
  have hK : ContinuousAt K (s,μ) := by
    apply ContinuousAt.sub _ (continuousAt_snd.smul continuousAt_const)
    exact (hD.continuousAt.comp continuousAt_fst).sub
      ((hH.continuousAt.comp continuousAt_fst).clm_comp (hB.continuousAt.comp continuousAt_fst))
  have hKu : IsUnit (K (s,μ)) := by simpa [K,hs] using hu
  have hKnear : ∀ᶠ p in 𝓝 (s,μ), IsUnit (K p) := hK.tendsto (Units.isOpen.mem_nhds hKu)
  have hS : ∀ᶠ p : Z × ℂ in 𝓝 (s,μ), F (p.1,H p.1) = F (s,0) :=
    (continuous_fst.tendsto (s,μ)).eventually (p := fun z => F (z,H z) = F (s,0)) hsolve
  filter_upwards [hKnear,hS] with p hp hsp
  have hi (x : X) : C p.1 x + D p.1 (H p.1 x) = H p.1 (A p.1 x + B p.1 (H p.1 x)) := by
    have hx := DFunLike.congr_fun hsp x
    change C p.1 x + D p.1 (H p.1 x) - H p.1 (A p.1 x + B p.1 (H p.1 x)) = _ at hx
    apply sub_eq_zero.mp
    simpa [F,hc] using hx
  have hout (y : Y) (hy : D p.1 y - H p.1 (B p.1 y) = p.2 • y) : y = 0 := by
    apply (ContinuousLinearMap.isUnit_iff_bijective.mp hp).injective
    rw [map_zero]
    exact sub_eq_zero.mpr hy
  exact invariantGraph_exists_eigenvector_iff (A p.1).toLinearMap (B p.1).toLinearMap (C p.1).toLinearMap
    (D p.1).toLinearMap (H p.1).toLinearMap hi p.2 hout

private theorem hasEigenvalue_iff_vector {H : Type*} [NormedAddCommGroup H] [NormedSpace ℂ H]
    (T : H →L[ℂ] H) (e : ℂ) : End.HasEigenvalue T.toLinearMap e ↔ ∃ u ≠ 0, T u = e • u := by
  constructor
  · intro h
    obtain ⟨u,hu,hn⟩ := h.exists_hasEigenvector
    exact ⟨u,hn,End.mem_eigenspace_iff.mp hu⟩
  · rintro ⟨u,hn,hu⟩
    exact End.hasEigenvalue_of_hasEigenvector ⟨End.mem_eigenspace_iff.mpr hu,hn⟩

/-- At a nonzero eigenvalue of a compact self-adjoint operator, one finite
characteristic polynomial describes the nearby spectrum jointly in a
complex Banach parameter and the scalar spectral variable. -/
theorem exists_parametric_matrix_cluster
    {Z H : Type*} [NormedAddCommGroup Z] [NormedSpace ℂ Z] [CompleteSpace Z]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (T : Z → H →L[ℂ] H) (s : Z) (μ : ℂ) (hμ : μ ≠ 0) (ht : AnalyticAt ℂ T s)
    (hcpt : IsCompactOperator (T s)) (hsym : IsSelfAdjoint (T s)) :
    ∃ (d : ℕ) (M : Z → Matrix (Fin d) (Fin d) ℂ),
      M s = μ • 1 ∧ (∀ i j, AnalyticAt ℂ (fun z => M z i j) s) ∧
      ∀ᶠ p : Z × ℂ in 𝓝 (s,μ), End.HasEigenvalue (T p.1).toLinearMap p.2 ↔ (M p.1).charpoly.IsRoot p.2 := by
  let X : Submodule ℂ H := End.eigenspace (T s).toLinearMap μ
  let : FiniteDimensional ℂ X := ContinuousLinearMap.finite_dimensional_eigenspace hcpt μ hμ
  let Y := Xᗮ
  have hv (y : H) (hy : y ∈ Y) : T s y ∈ Y := by
    intro x hx
    change inner ℂ x (T s y) = 0
    have hi : inner ℂ (T s x) y = inner ℂ x (T s y) :=
      ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp hsym x y
    have he : T s x = μ • x := End.mem_eigenspace_iff.mp hx
    rw [← hi,he,inner_smul_left,hy x hx,mul_zero]
  let R := (T s).restrict hv
  have hcR : IsCompactOperator R := hcpt.restrict hv (Submodule.isClosed_orthogonal X)
  have hno : ¬ End.HasEigenvalue R.toLinearMap μ := by
    intro h
    obtain ⟨y,hn,hy⟩ := (hasEigenvalue_iff_vector R μ).mp h
    have hx : y.1 ∈ X := End.mem_eigenspace_iff.mpr (congrArg Subtype.val hy)
    exact hn (Subtype.ext (inner_self_eq_zero.mp (y.property _ hx)))
  have hu : IsUnit (R - μ • ContinuousLinearMap.id ℂ Y) := by
    have hr := (hcR.hasEigenvalue_or_mem_resolventSet hμ).resolve_left hno
    rw [spectrum.mem_resolventSet_iff,Algebra.algebraMap_eq_smul_one] at hr
    have hneg : IsUnit (R - μ • (1 : Y →L[ℂ] Y)) := by rw [← neg_sub]; exact hr.neg
    exact hneg
  let e : (X × Y) ≃L[ℂ] H := X.prodEquivOfIsTopCompl Y X.isTopCompl_orthogonal
  let P := (ContinuousLinearMap.fst ℂ X Y).comp e.symm.toContinuousLinearMap
  let Q := (ContinuousLinearMap.snd ℂ X Y).comp e.symm.toContinuousLinearMap
  let A (z : Z) := P.comp ((T z).comp X.subtypeL)
  let B (z : Z) := P.comp ((T z).comp Y.subtypeL)
  let C (z : Z) := Q.comp ((T z).comp X.subtypeL)
  let D (z : Z) := Q.comp ((T z).comp Y.subtypeL)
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
  have spl (z : Z) (x : X) (y : Y) :
      e.symm (T z (e (x,y))) = (A z x + B z y, C z x + D z y) := by
    change e.symm (T z (x.1 + y.1)) = _
    rw [map_add,map_add]
    rfl
  obtain ⟨L,hLs,hL,hmatch⟩ := analytic_compression_with_parameter A B C D s μ
    (Schur.analyticAt_comp_complex analyticAt_const (Schur.analyticAt_comp_complex ht analyticAt_const))
    (Schur.analyticAt_comp_complex analyticAt_const (Schur.analyticAt_comp_complex ht analyticAt_const))
    (Schur.analyticAt_comp_complex analyticAt_const (Schur.analyticAt_comp_complex ht analyticAt_const))
    (Schur.analyticAt_comp_complex analyticAt_const (Schur.analyticAt_comp_complex ht analyticAt_const))
    aa bb cc (dd ▸ hu)
  let b := Module.finBasis ℂ X
  let M (z : Z) := LinearMap.toMatrix b b (L z).toLinearMap
  refine ⟨Module.finrank ℂ X,M,?_,?_,?_⟩
  · unfold M
    rw [hLs,aa]
    change LinearMap.toMatrix b b (μ • LinearMap.id) = _
    simp
  · intro i j
    let fi := (b.coord i).toContinuousLinearMap
    let ev := ContinuousLinearMap.apply ℂ X (b j)
    convert (fi.analyticAt _).comp ((ev.analyticAt _).comp hL) using 1
    ext z
    simp [M,LinearMap.toMatrix_apply,fi,ev,Module.Basis.coord_apply]
  · filter_upwards [hmatch] with p hp
    change _ ↔ ((LinearMap.toMatrix b b (L p.1).toLinearMap).charpoly).IsRoot p.2
    rw [LinearMap.charpoly_toMatrix,← End.hasEigenvalue_iff_isRoot_charpoly,
      hasEigenvalue_iff_vector (L p.1),← hp,hasEigenvalue_iff_vector (T p.1)]
    constructor
    · rintro ⟨w,hw,he⟩
      obtain ⟨⟨x,y⟩,rfl⟩ := e.surjective w
      have hh := congrArg e.symm he
      rw [spl,map_smul,e.symm_apply_apply] at hh
      exact ⟨x,y,fun h => hw (by rw [h]; exact e.map_zero),congrArg Prod.fst hh,congrArg Prod.snd hh⟩
    · rintro ⟨x,y,hxy,hx',hy'⟩
      refine ⟨e (x,y),fun h => hxy (e.injective (h.trans e.map_zero.symm)),e.symm.injective ?_⟩
      rw [spl,map_smul,e.symm_apply_apply]
      exact Prod.ext hx' hy'

end PeriodicAcoustic
