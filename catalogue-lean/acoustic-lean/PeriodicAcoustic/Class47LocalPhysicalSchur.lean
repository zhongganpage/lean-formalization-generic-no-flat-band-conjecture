import PeriodicAcoustic.Class47SchurPhysicalOmission
import Mathlib.Analysis.InnerProductSpace.Adjoint

/-! The exact local Schur matrix on the central kernel of the physical
weak pencil, with the full complementary block retained. -/

noncomputable section

open Filter Set
open scoped InnerProductSpace Topology

namespace PeriodicAcoustic.Class47

open Class43

/-- Exact orthogonal Schur compression onto the kernel at the central
parameter. Its complementary inverse is the inverse of the full
operator on the orthogonal complement. -/
def centralSchurCompression
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (P : ℝ × ℝ → H →L[ℂ] H) (z : ℝ × ℝ) :
    (P (0,0)).ker →L[ℂ] (P (0,0)).ker :=
  let K := (P (0,0)).ker
  let : CompleteSpace K := (P (0,0)).isClosed_ker.completeSpace_coe
  let : CompleteSpace Kᗮ := K.isClosed_orthogonal.completeSpace_coe
  let L := K.orthogonalProjectionOnto
  let R := Kᗮ.orthogonalProjectionOnto
  let U := L.comp ((P z).comp K.subtypeL)
  let B := L.comp ((P z).comp Kᗮ.subtypeL)
  let C := R.comp ((P z).comp K.subtypeL)
  let D := R.comp ((P z).comp Kᗮ.subtypeL)
  U-B.comp ((Ring.inverse D).comp C)

set_option maxRecDepth 1500 in
set_option maxHeartbeats 3500000 in
/-- On the actual central kernel of a real analytic self-adjoint
operator pencil with closed range at the centre, the exact Schur matrix
is locally analytic and Hermitian in any chosen orthonormal basis. -/
theorem exists_localSchur_on_kernel_with_formula
    {ι H : Type*} [Fintype ι] [DecidableEq ι]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (P : ℝ × ℝ → H →L[ℂ] H) (hP : AnalyticAt ℝ P (0,0))
    (hSym : ∀ z, (P z).toLinearMap.IsSymmetric)
    (hclosed : IsClosed ((P (0,0)).range : Set H))
    (b : OrthonormalBasis (Option ι) ℂ (P (0,0)).ker) :
    ∃ S : ℝ × ℝ → Matrix (Option ι) (Option ι) ℂ,
      (∀ z, S z = LinearMap.toMatrix b.toBasis b.toBasis (centralSchurCompression P z).toLinearMap) ∧
      S (0,0) = 0 ∧ (∀ i j, AnalyticAt ℝ (fun z => S z i j) (0,0)) ∧
      ∀ᶠ z : ℝ × ℝ in 𝓝 (0,0), (S z).IsHermitian ∧
        Nonempty ((P z).ker ≃ₗ[ℂ] (S z).mulVecLin.ker) := by
  let o : ℝ × ℝ := (0,0)
  let T := P o
  let K := T.ker
  change OrthonormalBasis (Option ι) ℂ K at b
  let : FiniteDimensional ℂ K := Module.Finite.of_basis b.toBasis
  have hP₀ : P o = T := rfl
  let : CompleteSpace K := T.isClosed_ker.completeSpace_coe
  let : CompleteSpace Kᗮ := K.isClosed_orthogonal.completeSpace_coe
  let J := K.prodEquivOfIsTopCompl Kᗮ K.isTopCompl_orthogonal
  let L := K.orthogonalProjectionOnto
  let R := Kᗮ.orthogonalProjectionOnto
  let U (z : ℝ × ℝ) := L.comp ((P z).comp K.subtypeL)
  let B (z : ℝ × ℝ) := L.comp ((P z).comp Kᗮ.subtypeL)
  let C (z : ℝ × ℝ) := R.comp ((P z).comp K.subtypeL)
  let D (z : ℝ × ℝ) := R.comp ((P z).comp Kᗮ.subtypeL)
  have hsa : IsSelfAdjoint T := ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mpr (hSym o)
  have hinv (v : H) : J.symm v = (L v,R v) := by
    obtain ⟨p,rfl⟩ := J.surjective v
    rw [J.symm_apply_apply]
    have hL : L (p.2 : H) = 0 :=
      K.orthogonalProjectionOnto_apply_of_mem_orthogonal p.2.property
    have hR : R (p.1 : H) = 0 :=
      Kᗮ.orthogonalProjectionOnto_apply_of_mem_orthogonal (K.le_orthogonal_orthogonal p.1.property)
    change p = (L ((p.1 : H)+(p.2 : H)),R ((p.1 : H)+(p.2 : H)))
    rw [map_add,map_add,hL,hR,add_zero,zero_add]
    exact Prod.ext (K.orthogonalProjectionOnto_mem_subspace_eq_self p.1).symm
      (Kᗮ.orthogonalProjectionOnto_mem_subspace_eq_self p.2).symm
  have hBlock (z : ℝ × ℝ) (p : K × Kᗮ) : J.symm (P z (J p)) =
      (U z p.1+B z p.2,C z p.1+D z p.2) := by
    rw [hinv]
    change (L (P z ((p.1 : H)+(p.2 : H))),
      R (P z ((p.1 : H)+(p.2 : H)))) = _
    simp only [map_add,U,B,C,D,ContinuousLinearMap.comp_apply,Submodule.subtypeL_apply]
  have hrange : T.range = Kᗮ := by
    have h := T.orthogonal_ker
    rw [← ContinuousLinearMap.star_eq_adjoint,hsa.star_eq] at h
    rw [hclosed.submodule_topologicalClosure_eq] at h
    exact h.symm
  have hK (x : K) : T (x : H) = 0 := x.property
  have hR (x : H) : T x ∈ Kᗮ := hrange ▸ (LinearMap.mem_range_self T.toLinearMap x)
  have hRC (x : Kᗮ) : (D o x : H) = T (x : H) := by
    change (R (P o (x : H)) : H) = _
    rw [hP₀]
    exact congrArg Subtype.val (Kᗮ.orthogonalProjectionOnto_mem_subspace_eq_self ⟨_,hR x⟩)
  have hD₀ : IsUnit (D o) := by
    apply ContinuousLinearMap.isUnit_iff_bijective.mpr
    constructor
    · apply LinearMap.ker_eq_bot.mp
      apply (Submodule.eq_bot_iff _).mpr
      intro x hx
      apply Subtype.ext
      have hz : T (x : H) = 0 := by
        rw [← hRC x,show D o x = 0 from hx]
        rfl
      exact (Submodule.disjoint_def.mp K.orthogonal_disjoint) _ hz x.property
    · intro y
      have hy : (y : H) ∈ T.range := hrange.ge y.property
      obtain ⟨v,hv⟩ := hy
      obtain ⟨p,rfl⟩ := J.surjective v
      refine ⟨p.2,Subtype.ext ?_⟩
      rw [hRC]
      change T ((p.1 : H)+(p.2 : H)) = (y : H) at hv
      rwa [map_add,hK,zero_add] at hv
  have hU := Schur.analyticAt_comp (analyticAt_const (v := L))
    (Schur.analyticAt_comp hP (analyticAt_const (v := K.subtypeL)))
  have hB := Schur.analyticAt_comp (analyticAt_const (v := L))
    (Schur.analyticAt_comp hP (analyticAt_const (v := Kᗮ.subtypeL)))
  have hC := Schur.analyticAt_comp (analyticAt_const (v := R))
    (Schur.analyticAt_comp hP (analyticAt_const (v := K.subtypeL)))
  have hD : AnalyticAt ℝ D o := Schur.analyticAt_comp (analyticAt_const (v := R))
    (Schur.analyticAt_comp hP (analyticAt_const (v := Kᗮ.subtypeL)))
  have hInv : AnalyticAt ℝ (fun z => Ring.inverse (D z)) o :=
    ((analyticOnNhd_inverse (𝕜 := ℝ) (A := Kᗮ →L[ℂ] Kᗮ)) _ hD₀).comp hD
  let F (z : ℝ × ℝ) := U z-(B z).comp ((Ring.inverse (D z)).comp (C z))
  let S (z : ℝ × ℝ) := LinearMap.toMatrix b.toBasis b.toBasis (F z).toLinearMap
  have hF : AnalyticAt ℝ F o :=
    hU.sub (Schur.analyticAt_comp hB (Schur.analyticAt_comp hInv hC))
  have hZ : F o = 0 := by
    have hU₀ : U o = 0 := ContinuousLinearMap.ext (fun x => by simp [U,hP₀,hK])
    have hC₀ : C o = 0 := ContinuousLinearMap.ext (fun x => by simp [C,hP₀,hK])
    simp only [F,hU₀,hC₀,ContinuousLinearMap.comp_zero,sub_zero]
  refine ⟨S,fun _ => rfl,?_,?_,?_⟩
  · change S o = 0
    unfold S
    rw [hZ]
    exact map_zero _
  · intro i j
    let fi := ((b.toBasis.coord i).toContinuousLinearMap).restrictScalars ℝ
    let ev := (ContinuousLinearMap.apply ℂ K (b j)).restrictScalars ℝ
    convert (fi.analyticAt _).comp ((ev.analyticAt _).comp hF) using 1
    ext z
    simp [S,LinearMap.toMatrix_apply,fi,ev,Module.Basis.coord_apply]
  · have hAt : ∀ᶠ d₀ : Kᗮ →L[ℂ] Kᗮ in 𝓝 (D o), IsUnit d₀ := by
      change {d₀ : Kᗮ →L[ℂ] Kᗮ | IsUnit d₀} ∈ 𝓝 (D o)
      have hOpen := @Units.isOpen (Kᗮ →L[ℂ] Kᗮ) inferInstance inferInstance
      exact hOpen.mem_nhds (show D o ∈ {d₀ : Kᗮ →L[ℂ] Kᗮ | IsUnit d₀} from hD₀)
    have hUnit : ∀ᶠ z in 𝓝 o, IsUnit (D z) :=
      (show Tendsto D (𝓝 o) (𝓝 (D o)) from hD.continuousAt).eventually hAt
    filter_upwards [hUnit] with z hz
    let d := ContinuousLinearEquiv.ofUnit hz.unit
    have hd : d.toContinuousLinearMap = D z := hz.unit_spec
    have hInv' : d.symm.toContinuousLinearMap = Ring.inverse (D z) := by
      rw [← hz.unit_spec,Ring.inverse_unit]
      rfl
    have hF' : (F z).toLinearMap = Schur.complement (U z).toLinearMap
        (B z).toLinearMap (C z).toLinearMap d.toLinearEquiv := by
      unfold F Schur.complement
      rw [← hInv']
      rfl
    refine ⟨?_,⟨?_⟩⟩
    · let lift (u : K) := J (u,-d.symm (C z u))
      have hLift (u : K) : P z (lift u) = (F z u : H) := by
        apply J.symm.injective
        have he : (F z u : H) = J (F z u,0) := by simp [J]
        rw [he,J.symm_apply_apply,show lift u = J (u,-d.symm (C z u)) from rfl,hBlock]
        apply Prod.ext
        · change U z u+B z (-d.symm (C z u)) = F z u
          rw [map_neg,← sub_eq_add_neg]
          simp only [F,sub_apply,ContinuousLinearMap.comp_apply,← hInv']
          rfl
        · change C z u+D z (-d.symm (C z u)) = 0
          rw [map_neg,← hd]
          simp
      have hInner (u v : K) : inner ℂ (u : H) (lift v) = inner ℂ u v := by
        change inner ℂ (u : H) ((v : H)+((-d.symm (C z v) : Kᗮ) : H)) = _
        rw [inner_add_right,show inner ℂ (u : H)
          ((-d.symm (C z v) : Kᗮ) : H) = 0 from
            K.inner_right_of_mem_orthogonal u.property (-d.symm (C z v) : Kᗮ).property,add_zero]
        rfl
      have hfSym : (F z).toLinearMap.IsSymmetric := by
        intro u v
        have hs := hSym z (lift u) (lift v)
        rw [show (P z).toLinearMap (lift u) = _ from hLift u,
          show (P z).toLinearMap (lift v) = _ from hLift v,hInner] at hs
        change inner ℂ (F z u) v = inner ℂ u (F z v)
        rw [← inner_conj_symm u (F z v)]
        rw [← inner_conj_symm (lift u) (F z v : H),hInner] at hs
        exact hs
      have hfa := ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mpr hfSym
      change (S z).conjTranspose = S z
      unfold S
      rw [← LinearMap.toMatrix_adjoint b b,ContinuousLinearMap.adjoint_toLinearMap]
      rw [← ContinuousLinearMap.star_eq_adjoint,hfa.star_eq]
    · rw [show S z = _ from congrArg (LinearMap.toMatrix b.toBasis b.toBasis) hF']
      apply schurKernelEquiv_of_block (P z).toLinearMap J.symm.toLinearEquiv
      intro u
      have h := hBlock z (J.symm u)
      rw [J.apply_symm_apply] at h
      simpa [Schur.block,← hd] using h

/-- The local analytic Schur matrix detects the physical kernel. -/
theorem exists_localSchur_on_kernel
    {ι H : Type*} [Fintype ι] [DecidableEq ι]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (P : ℝ × ℝ → H →L[ℂ] H) (hP : AnalyticAt ℝ P (0,0))
    (hSym : ∀ z, (P z).toLinearMap.IsSymmetric)
    (hclosed : IsClosed ((P (0,0)).range : Set H))
    (b : OrthonormalBasis (Option ι) ℂ (P (0,0)).ker) :
    ∃ S : ℝ × ℝ → Matrix (Option ι) (Option ι) ℂ,
      S (0,0) = 0 ∧ (∀ i j, AnalyticAt ℝ (fun z => S z i j) (0,0)) ∧
      ∀ᶠ z : ℝ × ℝ in 𝓝 (0,0), (S z).IsHermitian ∧
        Nonempty ((P z).ker ≃ₗ[ℂ] (S z).mulVecLin.ker) := by
  obtain ⟨S,_hForm,h⟩ := exists_localSchur_on_kernel_with_formula P hP hSym hclosed b
  exact ⟨S,h⟩

set_option maxHeartbeats 3500000 in
/-- The analytic two-direction chart of the physical weak pencil
has an exact local Schur matrix on its central kernel. -/
theorem exists_localPhysicalSchur
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Field) (hA : BoundedField A) (hsym : ∀ x i j, A x i j = A x j i)
    {a : ℝ} (ha : 0 < a) (hell : RealElliptic A a)
    (E : ℝ) (k₀ e₁ e₂ : Phase)
    (b : OrthonormalBasis (Option ι) ℂ (formPencil A hA E k₀).ker) :
    let k (z : ℝ × ℝ) : Phase := k₀+z.1 • e₁+z.2 • e₂
    ∃ S : ℝ × ℝ → Matrix (Option ι) (Option ι) ℂ,
      S (0,0) = 0 ∧ (∀ i j, AnalyticAt ℝ (fun z => S z i j) (0,0)) ∧
      ∀ᶠ z : ℝ × ℝ in 𝓝 (0,0), (S z).IsHermitian ∧
        Nonempty ((formPencil A hA E (k z)).ker ≃ₗ[ℂ] (S z).mulVecLin.ker) := by
  let k (z : ℝ × ℝ) : Phase := k₀+z.1 • e₁+z.2 • e₂
  have hk : k (0,0) = k₀ := by simp [k]
  have hkA : AnalyticAt ℝ k (0,0) :=
    (analyticAt_const.add (analyticAt_fst.smul analyticAt_const)).add (analyticAt_snd.smul analyticAt_const)
  have hP := (analyticAt_formPencil A hA E (k (0,0))).comp hkA
  have hS (z : ℝ × ℝ) := Inertia.formPencil_symmetric A hA hsym E (k z)
  have hclosed := (formPencil_finite_ker_closed_range A hA a ha hell E (k (0,0))).2
  have hB : OrthonormalBasis (Option ι) ℂ (formPencil A hA E (k (0,0))).ker := by
    rw [hk]
    exact b
  exact exists_localSchur_on_kernel (fun z => formPencil A hA E (k z)) hP hS hclosed hB

end PeriodicAcoustic.Class47
