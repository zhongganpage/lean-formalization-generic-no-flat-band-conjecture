import PeriodicAcoustic.InertiaBracket
import PeriodicAcoustic.PhysicalAnalyticPersistence
import PeriodicAcoustic.FixedExteriorCoercivity
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-! Rank bounds at persistent real crossings of a weak fibre pencil. -/

noncomputable section

open Filter Function
open scoped InnerProductSpace Topology

namespace PeriodicAcoustic.Class43

section BlockRank

variable {𝕜 X Y : Type*} [_root_.Field 𝕜]
    [AddCommGroup X] [Module 𝕜 X] [AddCommGroup Y] [Module 𝕜 Y]

/-- A two-sector map with a zero upper diagonal block. -/
def crossingBlock (B : X →ₗ[𝕜] Y) (C : Y →ₗ[𝕜] X) (D : Y →ₗ[𝕜] Y) :
    (X × Y) →ₗ[𝕜] (X × Y) :=
  (C.comp (LinearMap.snd 𝕜 X Y)).prod (B.coprod D)

@[simp]
theorem crossingBlock_apply (B : X →ₗ[𝕜] Y) (C : Y →ₗ[𝕜] X) (D : Y →ₗ[𝕜] Y)
    (x : X) (y : Y) : crossingBlock B C D (x,y) = (C y,B x+D y) := rfl

variable [FiniteDimensional 𝕜 X] [FiniteDimensional 𝕜 Y]

/-- The two off-diagonal ranks provide separate contributions to the full
range dimension. -/
theorem crossingBlock_finrank_range_ge (B : X →ₗ[𝕜] Y) (C : Y →ₗ[𝕜] X) (D : Y →ₗ[𝕜] Y) :
    Module.finrank 𝕜 B.range + Module.finrank 𝕜 C.range ≤
      Module.finrank 𝕜 (crossingBlock B C D).range := by
  let T := crossingBlock B C D
  let P : T.range →ₗ[𝕜] X := (LinearMap.fst 𝕜 X Y).comp T.range.subtype
  have hP : P.range = C.range := by
    ext x
    constructor
    · rintro ⟨⟨v,⟨w,rfl⟩⟩,rfl⟩
      exact ⟨w.2,rfl⟩
    · rintro ⟨y,rfl⟩
      exact ⟨⟨T (0,y),⟨(0,y),rfl⟩⟩,rfl⟩
  let J : B.range →ₗ[𝕜] X × Y := (LinearMap.inr 𝕜 X Y).comp B.range.subtype
  have hJ (z : B.range) : J z ∈ T.range := by
    obtain ⟨x,hx⟩ := z.property
    exact ⟨(x,0),by simp [T,J,hx]⟩
  let I : B.range →ₗ[𝕜] P.ker :=
    (J.codRestrict T.range hJ).codRestrict P.ker (fun _ => rfl)
  have hI : Injective I := by
    intro x y h
    apply Subtype.ext
    exact congrArg (fun w : P.ker => w.1.1.2) h
  have hker := LinearMap.finrank_le_finrank_of_injective (f := I) hI
  have hdim := P.finrank_range_add_finrank_ker
  rw [hP] at hdim
  change _ ≤ Module.finrank 𝕜 T.range
  omega

end BlockRank

theorem hermitian_crossingBlock_finrank_range_ge
    {X Y : Type*} [NormedAddCommGroup X] [InnerProductSpace ℂ X] [FiniteDimensional ℂ X]
    [NormedAddCommGroup Y] [InnerProductSpace ℂ Y] [FiniteDimensional ℂ Y]
    (B : X →ₗ[ℂ] Y) (D : Y →ₗ[ℂ] Y) :
    2 * Module.finrank ℂ B.range ≤ Module.finrank ℂ (crossingBlock B B.adjoint D).range := by
  simpa only [LinearMap.finrank_range_adjoint,two_mul] using
    crossingBlock_finrank_range_ge B B.adjoint D

section FirstDerivative

variable {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X] [FiniteDimensional ℂ X]
    [NormedAddCommGroup Y] [NormedSpace ℂ Y]

/-- Rank cannot increase at a norm limit of operators from a finite-dimensional
domain. This formulation only needs a filter carrying an actual limit. -/
theorem eventually_finrank_range_ge_of_tendsto {ι : Type*} {l : Filter ι}
    {F : ι → (X →L[ℂ] Y)} {D : X →L[ℂ] Y} (hF : Tendsto F l (𝓝 D)) :
    ∀ᶠ i in l, Module.finrank ℂ D.range ≤ Module.finrank ℂ (F i).range := by
  obtain ⟨U,hU⟩ := Submodule.exists_isCompl D.ker
  let restrict : (X →L[ℂ] Y) →L[ℂ] (U →L[ℂ] Y) :=
    (ContinuousLinearMap.compL ℂ U X Y).flip U.subtypeL
  have hd : Injective (restrict D) := by
    apply (LinearMap.ker_eq_bot).mp
    apply (Submodule.eq_bot_iff _).mpr
    intro x hx
    apply Subtype.ext
    exact (Submodule.disjoint_def.mp hU.disjoint) x.1 hx x.property
  have he := (restrict.continuous.continuousAt.tendsto.comp hF).eventually
    (ContinuousLinearMap.isOpen_injective.mem_nhds
      (show restrict D ∈ {L : U →L[ℂ] Y | Injective L} from hd))
  have hr : (restrict D).range = D.range := by
    apply le_antisymm
    · rintro _ ⟨x,rfl⟩
      exact ⟨x.1,rfl⟩
    · rintro _ ⟨x,rfl⟩
      obtain ⟨v,hv,w,hw,heq⟩ := Submodule.mem_sup.mp (show x ∈ D.ker ⊔ U from
        hU.sup_eq_top.symm ▸ Submodule.mem_top)
      refine ⟨⟨w,hw⟩,?_⟩
      change D w = D x
      rw [← heq,map_add,show D v = 0 from hv,zero_add]
  filter_upwards [he] with i hi
  have hr' : (restrict (F i)).range ≤ (F i).range := by
    rintro _ ⟨x,rfl⟩
    exact ⟨x.1,rfl⟩
  have h₀ := LinearMap.finrank_range_of_inj (f := (restrict D).toLinearMap) hd
  have h₁ := LinearMap.finrank_range_of_inj (f := (restrict (F i)).toLinearMap) hi
  rw [← hr]
  exact h₀.trans_le (h₁.symm.trans_le (Submodule.finrank_mono hr'))

/-- Near the vanishing centre, the rank of the first derivative bounds
the drop in nullity of a finite-dimensional pencil. -/
theorem eventually_finrank_derivative_add_kernel_le
    (F : ℝ → X →L[ℂ] Y) (D : X →L[ℂ] Y)
    (hzero : F 0 = 0) (hD : HasDerivAt F D 0) :
    ∀ᶠ s : ℝ in 𝓝[≠] 0,
      Module.finrank ℂ D.range + Module.finrank ℂ (F s).ker ≤ Module.finrank ℂ X := by
  have hd : Tendsto (fun s : ℝ => s⁻¹ • F s) (𝓝[≠] 0) (𝓝 D) := by
    have hs : slope F 0 = fun s => s⁻¹ • F s := by
      funext s
      rw [slope_def_module,hzero,sub_zero,sub_zero]
    simpa only [hs] using hD.tendsto_slope
  have hn : ∀ᶠ s : ℝ in 𝓝[≠] 0, s ≠ 0 := self_mem_nhdsWithin
  have he := eventually_finrank_range_ge_of_tendsto hd
  filter_upwards [he,hn] with s hs hsne
  have hker : (s⁻¹ • F s).ker = (F s).ker := by
    ext u
    change s⁻¹ • F s u = 0 ↔ F s u = 0
    simp [smul_eq_zero,hsne]
  have ha := (s⁻¹ • F s).toLinearMap.finrank_range_add_finrank_ker
  rw [hker] at ha
  exact (Nat.add_le_add_right hs (Module.finrank ℂ (F s).ker)).trans_eq ha

/-- If a finite Schur matrix vanishes at the centre, persistent nullity
bounds the rank of its first derivative. -/
theorem finrank_derivative_le_of_persistent_kernel
    (F : ℝ → X →L[ℂ] Y) (D : X →L[ℂ] Y) (r : ℕ)
    (hzero : F 0 = 0) (hD : HasDerivAt F D 0)
    (hr : ∀ᶠ s : ℝ in 𝓝[≠] 0, r ≤ Module.finrank ℂ (F s).ker) :
    Module.finrank ℂ D.range + r ≤ Module.finrank ℂ X := by
  apply (eventually_const (f := 𝓝[≠] (0 : ℝ))).mp
  filter_upwards [eventually_finrank_derivative_add_kernel_le F D hzero hD, hr] with s hs hsr
  exact (Nat.add_le_add_left hsr _).trans hs

end FirstDerivative

section SchurDerivative

variable {X Y Z : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    [NormedAddCommGroup Y] [NormedSpace ℂ Y] [NormedAddCommGroup Z] [NormedSpace ℂ Z]

private theorem hasDerivAt_complexCLM_comp
    {f : ℝ → Y →L[ℂ] Z} {g : ℝ → X →L[ℂ] Y}
    {f' : Y →L[ℂ] Z} {g' : X →L[ℂ] Y} {s : ℝ}
    (hf : HasDerivAt f f' s) (hg : HasDerivAt g g' s) :
    HasDerivAt (fun t => (f t).comp (g t)) (f'.comp (g s) + (f s).comp g') s := by
  let B := (ContinuousLinearMap.compL ℂ X Y Z).bilinearRestrictScalars ℝ
  have h := B.hasDerivAt_of_bilinear (fun _ => hf) (fun _ => hg)
  change HasDerivAt (fun t => (f t).comp (g t)) ((f s).comp g' + f'.comp (g s)) s at h
  rwa [add_comm] at h

/-- Differentiation at a reducing centre eliminates the Schur correction
from the first derivative. -/
theorem hasDerivAt_crossingSchur [CompleteSpace Y]
    (A : ℝ → X →L[ℂ] X) (B : ℝ → Y →L[ℂ] X)
    (C : ℝ → X →L[ℂ] Y) (D : ℝ → Y →L[ℂ] Y) (A' : X →L[ℂ] X)
    (hA : HasDerivAt A A' 0) (hB : DifferentiableAt ℝ B 0)
    (hC : DifferentiableAt ℝ C 0) (hD : AnalyticAt ℝ D 0)
    (hB₀ : B 0 = 0) (hC₀ : C 0 = 0) (hunit : IsUnit (D 0)) :
    HasDerivAt (fun s => A s - (B s).comp ((Ring.inverse (D s)).comp (C s))) A' 0 := by
  have hinv : AnalyticAt ℝ (fun s => Ring.inverse (D s)) 0 :=
    ((analyticOnNhd_inverse (𝕜 := ℝ) (A := Y →L[ℂ] Y)) _ hunit).comp hD
  have hi := hasDerivAt_complexCLM_comp hinv.differentiableAt.hasDerivAt hC.hasDerivAt
  have hp := hasDerivAt_complexCLM_comp hB.hasDerivAt hi
  have hs := hA.sub hp
  change HasDerivAt (fun s => A s - (B s).comp ((Ring.inverse (D s)).comp (C s))) _ 0 at hs
  simpa only [hB₀,hC₀,ContinuousLinearMap.comp_zero,ContinuousLinearMap.zero_comp,add_zero,
    sub_zero] using hs

/-- Taking the Schur complement through an invertible high block
preserves the full kernel dimension. -/
theorem finrank_crossingSchur_ker_eq
    (A : X →L[ℂ] X) (B : Y →L[ℂ] X) (C : X →L[ℂ] Y) (D : Y →L[ℂ] Y)
    (hD : IsUnit D) :
    Module.finrank ℂ (((A.toLinearMap.coprod B.toLinearMap).prod
      (C.toLinearMap.coprod D.toLinearMap))).ker =
      Module.finrank ℂ (A - B.comp ((Ring.inverse D).comp C)).ker := by
  let d := ContinuousLinearEquiv.ofUnit hD.unit
  have he : d.toContinuousLinearMap = D := hD.unit_spec
  have hinv : d.symm.toContinuousLinearMap = Ring.inverse D := by
    rw [← hD.unit_spec,Ring.inverse_unit]
    rfl
  have hb : Schur.block A.toLinearMap B.toLinearMap C.toLinearMap d.toLinearEquiv =
      (A.toLinearMap.coprod B.toLinearMap).prod (C.toLinearMap.coprod D.toLinearMap) := by
    unfold Schur.block
    rw [← he]
    rfl
  have hc : Schur.complement A.toLinearMap B.toLinearMap C.toLinearMap d.toLinearEquiv =
      (A - B.comp ((Ring.inverse D).comp C)).toLinearMap := by
    unfold Schur.complement
    rw [← hinv]
    rfl
  rw [← hb]
  change _ = Module.finrank ℂ (A - B.comp ((Ring.inverse D).comp C)).toLinearMap.ker
  rw [← hc]
  exact Schur.kernel_finrank_eq A.toLinearMap B.toLinearMap C.toLinearMap d.toLinearEquiv

variable [FiniteDimensional ℂ X] [CompleteSpace Y]

/-- After reduction through the complementary block, the first derivative
controls the nullity of the full nearby block pencil. -/
theorem eventually_finrank_derivative_add_block_kernel_le
    (A : ℝ → X →L[ℂ] X) (B : ℝ → Y →L[ℂ] X)
    (C : ℝ → X →L[ℂ] Y) (D : ℝ → Y →L[ℂ] Y) (A' : X →L[ℂ] X)
    (hA : HasDerivAt A A' 0) (hB : DifferentiableAt ℝ B 0)
    (hC : DifferentiableAt ℝ C 0) (hD : AnalyticAt ℝ D 0)
    (hA₀ : A 0 = 0) (hB₀ : B 0 = 0) (hC₀ : C 0 = 0) (hunit : IsUnit (D 0)) :
    ∀ᶠ s : ℝ in 𝓝[≠] 0, Module.finrank ℂ A'.range + Module.finrank ℂ
      (((A s).toLinearMap.coprod (B s).toLinearMap).prod
        ((C s).toLinearMap.coprod (D s).toLinearMap)).ker ≤ Module.finrank ℂ X := by
  let F (s : ℝ) := A s - (B s).comp ((Ring.inverse (D s)).comp (C s))
  have hz : F 0 = 0 := by simp [F,hA₀,hB₀]
  have hder : HasDerivAt F A' 0 :=
    hasDerivAt_crossingSchur A B C D A' hA hB hC hD hB₀ hC₀ hunit
  have hu := hD.continuousAt.tendsto.eventually (Units.isOpen.mem_nhds hunit)
  filter_upwards [eventually_finrank_derivative_add_kernel_le F A' hz hder,
    hu.filter_mono nhdsWithin_le_nhds] with s hs hsu
  rwa [finrank_crossingSchur_ker_eq (A s) (B s) (C s) (D s) hsu]

/-- A persisting nullity for a block pencil bounds the derivative rank. -/
theorem finrank_derivative_le_of_persistent_block_kernel
    (A : ℝ → X →L[ℂ] X) (B : ℝ → Y →L[ℂ] X)
    (C : ℝ → X →L[ℂ] Y) (D : ℝ → Y →L[ℂ] Y) (A' : X →L[ℂ] X) (r : ℕ)
    (hA : HasDerivAt A A' 0) (hB : DifferentiableAt ℝ B 0)
    (hC : DifferentiableAt ℝ C 0) (hD : AnalyticAt ℝ D 0)
    (hA₀ : A 0 = 0) (hB₀ : B 0 = 0) (hC₀ : C 0 = 0) (hunit : IsUnit (D 0))
    (hr : ∀ᶠ s : ℝ in 𝓝[≠] 0, r ≤ Module.finrank ℂ
      ((((A s).toLinearMap.coprod (B s).toLinearMap).prod
        ((C s).toLinearMap.coprod (D s).toLinearMap))).ker) :
    Module.finrank ℂ A'.range + r ≤ Module.finrank ℂ X := by
  apply (eventually_const (f := 𝓝[≠] (0 : ℝ))).mp
  filter_upwards [eventually_finrank_derivative_add_block_kernel_le
    A B C D A' hA hB hC hD hA₀ hB₀ hC₀ hunit, hr] with s hs hsr
  exact (Nat.add_le_add_left hsr _).trans hs

end SchurDerivative

section ClosedRange

variable {X Y H : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X] [FiniteDimensional ℂ X]
    [NormedAddCommGroup Y] [NormedSpace ℂ Y]
    [NormedAddCommGroup H] [NormedSpace ℂ H]

private theorem isClosed_range_schurBlock (A : X →L[ℂ] X) (B : Y →L[ℂ] X)
    (C : X →L[ℂ] Y) (D : Y ≃L[ℂ] Y) :
    IsClosed ((Schur.block A.toLinearMap B.toLinearMap C.toLinearMap D.toLinearEquiv).range :
      Set (X × Y)) := by
  let S := Schur.complement A.toLinearMap B.toLinearMap C.toLinearMap D.toLinearEquiv
  let L : X × Y →L[ℂ] X := ContinuousLinearMap.fst ℂ X Y -
    B.comp (D.symm.toContinuousLinearMap.comp (ContinuousLinearMap.snd ℂ X Y))
  have h : ((Schur.block A.toLinearMap B.toLinearMap C.toLinearMap D.toLinearEquiv).range :
      Set (X × Y)) = L ⁻¹' (S.range : Set X) := by
    ext z
    constructor
    · rintro ⟨p,rfl⟩
      refine ⟨p.1,?_⟩
      change A p.1 - B (D.symm (C p.1)) = A p.1 + B p.2 -
        B (D.symm (C p.1 + D p.2))
      rw [map_add,D.symm_apply_apply,map_add]
      abel
    · rintro ⟨x,hx⟩
      change A x - B (D.symm (C x)) = z.1 - B (D.symm z.2) at hx
      refine ⟨(x,D.symm (z.2 - C x)),Prod.ext ?_ ?_⟩
      · change A x + B (D.symm (z.2 - C x)) = z.1
        rw [map_sub,map_sub,← add_sub_assoc,add_comm (A x),add_sub_assoc,hx]
        abel
      · change C x + D (D.symm (z.2 - C x)) = z.2
        rw [D.apply_symm_apply]
        abel
  rw [h]
  exact S.range.closed_of_finiteDimensional.preimage L.continuous

/-- A finite low block and invertible exterior block ensure finite
nullity and closed range in the original Hilbert coordinates. -/
private theorem finite_ker_closed_range_of_schurBlock
    (P : H →L[ℂ] H) (J : (X × Y) ≃L[ℂ] H)
    (A : X →L[ℂ] X) (B : Y →L[ℂ] X) (C : X →L[ℂ] Y) (D : Y ≃L[ℂ] Y)
    (h : ∀ p, J.symm (P (J p)) =
      Schur.block A.toLinearMap B.toLinearMap C.toLinearMap D.toLinearEquiv p) :
    FiniteDimensional ℂ P.ker ∧ IsClosed (P.range : Set H) := by
  let Q := Schur.block A.toLinearMap B.toLinearMap C.toLinearMap D.toLinearEquiv
  constructor
  · let p : P.ker →ₗ[ℂ] Q.ker :=
      (J.symm.toLinearEquiv.toLinearMap.comp P.ker.subtype).codRestrict Q.ker (by
        intro x
        change Q (J.symm x) = 0
        rw [← h,J.apply_symm_apply,show P x = 0 from x.property,map_zero])
    have hp : Injective p := by
      intro x y he
      apply Subtype.ext
      exact J.symm.injective (congrArg (fun z : Q.ker => z.1) he)
    let e := Schur.kernelEquiv A.toLinearMap B.toLinearMap C.toLinearMap D.toLinearEquiv
    exact FiniteDimensional.of_injective (e.toLinearMap.comp p) (e.injective.comp hp)
  · have he : (P.range : Set H) = J.symm ⁻¹' (Q.range : Set (X × Y)) := by
      ext z
      constructor
      · rintro ⟨v,rfl⟩
        refine ⟨J.symm v,?_⟩
        rw [← h,J.apply_symm_apply]
        rfl
      · rintro ⟨v,hv⟩
        exact ⟨J v,J.symm.injective ((h v).trans hv)⟩
    rw [he]
    exact (isClosed_range_schurBlock A B C D).preimage J.symm.continuous

end ClosedRange

section HilbertPencil

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- Compress a perturbation to the kernel of the central operator,
using the Hilbert space of the form graph. -/
def kernelCompression (T P : H →L[ℂ] H) : T.ker →L[ℂ] T.ker :=
  letI : CompleteSpace T.ker := T.isClosed_ker.completeSpace_coe
  T.ker.orthogonalProjectionOnto.comp (P.comp T.ker.subtypeL)

theorem inner_kernelCompression (T P : H →L[ℂ] H) (v u : T.ker) :
    inner ℂ v (kernelCompression T P u) = inner ℂ (v : H) (P (u : H)) := by
  let : CompleteSpace T.ker := T.isClosed_ker.completeSpace_coe
  exact T.ker.inner_orthogonalProjectionOnto_eq_of_mem_left v _

/-- At a self-adjoint closed-range crossing, the actual compressed
derivative bounds the nullity at all sufficiently close nonzero parameters. -/
theorem eventually_finrank_kernelCompression_add_kernel_le
    (P : ℝ → H →L[ℂ] H) (hP : AnalyticAt ℝ P 0)
    (hsa : IsSelfAdjoint (P 0)) (hfin : FiniteDimensional ℂ (P 0).ker)
    (hclosed : IsClosed ((P 0).range : Set H)) :
    ∀ᶠ s : ℝ in 𝓝[≠] 0, Module.finrank ℂ (kernelCompression (P 0) (deriv P 0)).range +
      Module.finrank ℂ (P s).ker ≤ Module.finrank ℂ (P 0).ker := by
  let K := (P 0).ker
  let : FiniteDimensional ℂ K := hfin
  let : CompleteSpace K := (P 0).isClosed_ker.completeSpace_coe
  let : CompleteSpace Kᗮ := K.isClosed_orthogonal.completeSpace_coe
  let J := K.prodEquivOfIsTopCompl Kᗮ K.isTopCompl_orthogonal
  let L := K.orthogonalProjectionOnto
  let R := Kᗮ.orthogonalProjectionOnto
  let A (s : ℝ) := L.comp ((P s).comp K.subtypeL)
  let B (s : ℝ) := L.comp ((P s).comp Kᗮ.subtypeL)
  let C (s : ℝ) := R.comp ((P s).comp K.subtypeL)
  let D (s : ℝ) := R.comp ((P s).comp Kᗮ.subtypeL)
  have hinv (v : H) : J.symm v = (L v,R v) := by
    obtain ⟨p,rfl⟩ := J.surjective v
    rw [J.symm_apply_apply]
    have hL : L (p.2 : H) = 0 := K.orthogonalProjectionOnto_apply_of_mem_orthogonal p.2.property
    have hR : R (p.1 : H) = 0 :=
      Kᗮ.orthogonalProjectionOnto_apply_of_mem_orthogonal (K.le_orthogonal_orthogonal p.1.property)
    change p = (L ((p.1 : H)+(p.2 : H)), R ((p.1 : H)+(p.2 : H)))
    rw [map_add,map_add,hL,hR,add_zero,zero_add]
    exact Prod.ext (K.orthogonalProjectionOnto_mem_subspace_eq_self p.1).symm
      (Kᗮ.orthogonalProjectionOnto_mem_subspace_eq_self p.2).symm
  have hblock (s : ℝ) (p : K × Kᗮ) : J.symm (P s (J p)) =
      (A s p.1 + B s p.2, C s p.1 + D s p.2) := by
    rw [hinv]
    change (L (P s ((p.1 : H)+(p.2 : H))), R (P s ((p.1 : H)+(p.2 : H)))) = _
    simp only [map_add,A,B,C,D,ContinuousLinearMap.comp_apply,Submodule.subtypeL_apply]
  have hrange : (P 0).range = Kᗮ := by
    have h := (P 0).orthogonal_ker
    rw [← ContinuousLinearMap.star_eq_adjoint,hsa.star_eq] at h
    rw [hclosed.submodule_topologicalClosure_eq] at h
    exact h.symm
  have hK (x : K) : P 0 (x : H) = 0 := x.property
  have hR (x : H) : P 0 x ∈ Kᗮ :=
    hrange ▸ (LinearMap.mem_range_self (P 0).toLinearMap x)
  have hRC (x : Kᗮ) : (D 0 x : H) = P 0 (x : H) := by
    change (R (P 0 (x : H)) : H) = P 0 (x : H)
    exact congrArg Subtype.val
      (Kᗮ.orthogonalProjectionOnto_mem_subspace_eq_self ⟨_,hR (x : H)⟩)
  have hu : IsUnit (D 0) := by
    apply ContinuousLinearMap.isUnit_iff_bijective.mpr
    constructor
    · apply LinearMap.ker_eq_bot.mp
      apply (Submodule.eq_bot_iff _).mpr
      intro x hx
      apply Subtype.ext
      have hz : P 0 (x : H) = 0 := by
        rw [← hRC x,show D 0 x = 0 from hx]
        rfl
      exact (Submodule.disjoint_def.mp K.orthogonal_disjoint) _ hz x.property
    · intro y
      have hy : (y : H) ∈ (P 0).range := hrange.ge y.property
      obtain ⟨v,hv⟩ := hy
      obtain ⟨p,rfl⟩ := J.surjective v
      refine ⟨p.2,Subtype.ext ?_⟩
      rw [hRC]
      change P 0 ((p.1 : H)+(p.2 : H)) = (y : H) at hv
      rwa [map_add,hK,zero_add] at hv
  have ha : A 0 = 0 := ContinuousLinearMap.ext (fun x => by simp [A,hK])
  have hb : B 0 = 0 := ContinuousLinearMap.ext (fun x =>
    K.orthogonalProjectionOnto_apply_of_mem_orthogonal (hR (x : H)))
  have hc : C 0 = 0 := ContinuousLinearMap.ext (fun x => by simp [C,hK])
  have hA := hasDerivAt_complexCLM_comp (hasDerivAt_const (0:ℝ) L)
    (hasDerivAt_complexCLM_comp hP.differentiableAt.hasDerivAt (hasDerivAt_const (0:ℝ) K.subtypeL))
  simp only [ContinuousLinearMap.zero_comp,ContinuousLinearMap.comp_zero,add_zero,zero_add] at hA
  have hB := Schur.analyticAt_comp (analyticAt_const (v := L))
    (Schur.analyticAt_comp hP (analyticAt_const (v := Kᗮ.subtypeL)))
  have hC := Schur.analyticAt_comp (analyticAt_const (v := R))
    (Schur.analyticAt_comp hP (analyticAt_const (v := K.subtypeL)))
  have hD := Schur.analyticAt_comp (analyticAt_const (v := R))
    (Schur.analyticAt_comp hP (analyticAt_const (v := Kᗮ.subtypeL)))
  have hsmall := eventually_finrank_derivative_add_block_kernel_le A B C D _
    hA hB.differentiableAt hC.differentiableAt hD ha hb hc hu
  filter_upwards [hsmall] with s hs
  let T := ((A s).toLinearMap.coprod (B s).toLinearMap).prod
    ((C s).toLinearMap.coprod (D s).toLinearMap)
  let I : (P s).ker →ₗ[ℂ] T.ker :=
    (J.symm.toLinearEquiv.toLinearMap.comp (P s).ker.subtype).codRestrict T.ker (by
      intro x
      let p := J.symm (x : H)
      change (A s p.1 + B s p.2, C s p.1 + D s p.2) = 0
      rw [← hblock s (J.symm (x : H)),J.apply_symm_apply,show P s x = 0 from x.property,map_zero])
  let G : T.ker →ₗ[ℂ] (P s).ker :=
    (J.toLinearEquiv.toLinearMap.comp T.ker.subtype).codRestrict (P s).ker (by
      intro x
      apply J.symm.injective
      change J.symm (P s (J (x : K × Kᗮ))) = J.symm 0
      rw [hblock,map_zero]
      exact x.property)
  let e : (P s).ker ≃ₗ[ℂ] T.ker :=
    { I with
      invFun := G
      left_inv := fun x => Subtype.ext (J.apply_symm_apply x)
      right_inv := fun x => Subtype.ext (J.symm_apply_apply x) }
  rw [e.finrank_eq]
  exact hs

/-- At a self-adjoint closed-range crossing, persistent nullity bounds
the rank of the derivative compressed to the actual central kernel. -/
theorem finrank_kernelCompression_derivative_le
    (P : ℝ → H →L[ℂ] H) (r : ℕ) (hP : AnalyticAt ℝ P 0)
    (hsa : IsSelfAdjoint (P 0)) (hfin : FiniteDimensional ℂ (P 0).ker)
    (hclosed : IsClosed ((P 0).range : Set H))
    (hr : ∀ᶠ s : ℝ in 𝓝[≠] 0, r ≤ Module.finrank ℂ (P s).ker) :
    Module.finrank ℂ (kernelCompression (P 0) (deriv P 0)).range + r ≤
      Module.finrank ℂ (P 0).ker := by
  apply (eventually_const (f := 𝓝[≠] (0 : ℝ))).mp
  filter_upwards [eventually_finrank_kernelCompression_add_kernel_le P hP hsa hfin hclosed, hr] with s hs hsr
  exact (Nat.add_le_add_left hsr _).trans hs

end HilbertPencil

section WeakFibre

set_option maxHeartbeats 1200000 in
/-- The fixed-domain weak fibre pencil has finite nullity and closed
range at every real phase and energy. -/
theorem formPencil_finite_ker_closed_range (A : Field) (hA : BoundedField A)
    (a : ℝ) (ha : 0 < a) (hell : RealElliptic A a) (E : ℝ) (k : Phase) :
    FiniteDimensional ℂ (formPencil A hA E k).ker ∧
      IsClosed ((formPencil A hA E k).range : Set (formGraph 0)) := by
  obtain ⟨N,hN⟩ := exists_isUnit_fixedExteriorCompression A hA a ha hell E k
  let S := modeCube N
  let nh : NormedSpace ℂ (formGraph 0) := (Submodule.innerProductSpace (formGraph 0)).toNormedSpace
  let nl : NormedSpace ℂ (lowGraph 0 S) := (Submodule.innerProductSpace (lowGraph 0 S)).toNormedSpace
  let ne : NormedSpace ℂ (exteriorGraph 0 S) :=
    (Submodule.innerProductSpace (exteriorGraph 0 S)).toNormedSpace
  let P := formPencil A hA E k
  let J := formGraphSplit 0 S
  let L := (lowGraph 0 S).orthogonalProjectionOnto
  let R := (exteriorGraph 0 S).orthogonalProjectionOnto
  let A₀ := L.comp (P.comp (lowGraph 0 S).subtypeL)
  let B₀ := L.comp (P.comp (exteriorGraph 0 S).subtypeL)
  let C₀ := R.comp (P.comp (lowGraph 0 S).subtypeL)
  let D := ContinuousLinearEquiv.ofUnit hN.unit
  have hD (x : exteriorGraph 0 S) :
      D x = R (P (x : formGraph 0)) :=
    DFunLike.congr_fun hN.unit_spec x
  refine @finite_ker_closed_range_of_schurBlock (lowGraph 0 S) (exteriorGraph 0 S)
    (formGraph 0) _ nl _ _ ne _ nh P J A₀ B₀ C₀ D ?_
  intro p
  rw [show J = formGraphSplit 0 S from rfl,formGraphSplit_symm_apply,formGraphSplit_apply]
  change (L (P ((p.1 : formGraph 0)+p.2)), R (P ((p.1 : formGraph 0)+p.2))) =
    (A₀ p.1 + B₀ p.2,C₀ p.1 + D p.2)
  rw [hD]
  simp only [map_add,A₀,B₀,C₀,ContinuousLinearMap.comp_apply,Submodule.subtypeL_apply]

/-- A real directional derivative of the fixed weak-fibre pencil,
compressed to the central weak kernel. -/
def formPencilCrossingDerivative (A : Field) (hA : BoundedField A) (E : ℝ)
    (k d : Phase) : (formPencil A hA E k).ker →L[ℂ] (formPencil A hA E k).ker :=
  kernelCompression (formPencil A hA E k)
    (deriv (fun s : ℝ => formPencil A hA E (k+s • d)) 0)

set_option maxHeartbeats 1200000 in
private theorem analyticAt_formPencil_along_line (A : Field) (hA : BoundedField A) (E : ℝ)
    (k d : Phase) : AnalyticAt ℝ (fun s : ℝ => formPencil A hA E (k+s • d)) 0 := by
  have hpath : AnalyticAt ℝ (fun s : ℝ => k+s • d) 0 :=
    analyticAt_const.add (analyticAt_id.smul analyticAt_const)
  exact (analyticAt_formPencil A hA E (k+(0:ℝ) • d)).comp
    (f := fun s : ℝ => k+s • d) hpath

set_option maxHeartbeats 1200000 in
/-- For the actual weak fibre, the compressed derivative controls all
nearby nullities on the marked phase line. -/
theorem eventually_finrank_crossing_add_kernel_le (A : Field) (hA : BoundedField A)
    (hsym : ∀ x i j, A x i j = A x j i) (a : ℝ) (ha : 0 < a)
    (hell : RealElliptic A a) (E : ℝ) (k d : Phase) :
    ∀ᶠ s : ℝ in 𝓝[≠] 0,
      Module.finrank ℂ (formPencilCrossingDerivative A hA E k d).range +
      Module.finrank ℂ (formPencil A hA E (k+s • d)).ker ≤
      Module.finrank ℂ (formPencil A hA E k).ker := by
  let P (s : ℝ) := formPencil A hA E (k+s • d)
  have hP : AnalyticAt ℝ P 0 := analyticAt_formPencil_along_line A hA E k d
  have h₀ : P 0 = formPencil A hA E k := by simp [P]
  obtain ⟨hfin,hclosed⟩ := formPencil_finite_ker_closed_range A hA a ha hell E k
  rw [← h₀] at hfin hclosed
  have hsa : IsSelfAdjoint (P 0) := by
    rw [h₀]
    exact ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mpr
      (Inertia.formPencil_symmetric A hA hsym E k)
  have h := @eventually_finrank_kernelCompression_add_kernel_le
    (formGraph 0) _ _ _ P hP hsa hfin hclosed
  have hrel (T : formGraph 0 →L[ℂ] formGraph 0) (hT : P 0 = T) :
      ∀ᶠ s : ℝ in 𝓝[≠] 0, Module.finrank ℂ (kernelCompression T (deriv P 0)).range +
      Module.finrank ℂ (P s).ker ≤
        Module.finrank ℂ T.ker := by
    subst T
    exact h
  unfold formPencilCrossingDerivative
  exact hrel _ h₀

set_option maxHeartbeats 1200000 in
/-- If all real weak-fibre kernels at `E` have dimension at least `r`,
the compressed directional derivative has rank at most `κ-r`. -/
theorem formPencilCrossingDerivative_finrank_le (A : Field) (hA : BoundedField A)
    (hsym : ∀ x i j, A x i j = A x j i) (a : ℝ) (ha : 0 < a)
    (hell : RealElliptic A a) (E : ℝ) (k d : Phase) (r : ℕ)
    (hr : ∀ q : Phase, r ≤ Module.finrank ℂ (formPencil A hA E q).ker) :
    Module.finrank ℂ (formPencilCrossingDerivative A hA E k d).range + r ≤
      Module.finrank ℂ (formPencil A hA E k).ker := by
  apply (eventually_const (f := 𝓝[≠] (0 : ℝ))).mp
  filter_upwards [eventually_finrank_crossing_add_kernel_le A hA hsym a ha hell E k d] with s hs
  exact (Nat.add_le_add_left (hr (k+s • d)) _).trans hs

set_option maxHeartbeats 1200000 in
/-- A full-rank crossing on the finite central kernel omits the energy
at every sufficiently close nonzero phase parameter. -/
theorem eventually_not_present_of_injective_crossingDerivative (A : Field) (hA : BoundedField A)
    (hsym : ∀ x i j, A x i j = A x j i) (a : ℝ) (ha : 0 < a)
    (hell : RealElliptic A a) (E : ℝ) (k d : Phase)
    (hinj : Injective (formPencilCrossingDerivative A hA E k d)) :
    ∀ᶠ s : ℝ in 𝓝[≠] 0, ¬ Present A (k+s • d) E := by
  let : FiniteDimensional ℂ (formPencil A hA E k).ker :=
    (formPencil_finite_ker_closed_range A hA a ha hell E k).1
  have hfull := LinearMap.finrank_range_of_inj
    (f := (formPencilCrossingDerivative A hA E k d).toLinearMap) hinj
  filter_upwards [eventually_finrank_crossing_add_kernel_le A hA hsym a ha hell E k d] with s hs
  rw [hfull] at hs
  let : FiniteDimensional ℂ (formPencil A hA E (k+s • d)).ker :=
    (formPencil_finite_ker_closed_range A hA a ha hell E (k+s • d)).1
  intro h
  obtain ⟨u, hune, hu⟩ := (present_iff_formPencil_kernel A hA E (k+s • d)).mp h
  have hp : 0 < Module.finrank ℂ (formPencil A hA E (k+s • d)).ker :=
    Module.finrank_pos_iff_exists_ne_zero.mpr ⟨⟨u, hu⟩, fun h => hune (congrArg Subtype.val h)⟩
  omega

set_option maxHeartbeats 1200000 in
/-- The compression has precisely the differentiated weak-form
pairings on the central kernel. The mass term is constant in phase. -/
theorem hasDerivAt_weakForm_crossing_pairing (A : Field) (hA : BoundedField A) (E : ℝ)
    (k d : Phase) (v u : (formPencil A hA E k).ker) :
    HasDerivAt (fun s : ℝ => weakForm A (fibreChart (k+s • d) v) (fibreChart (k+s • d) u))
      (inner ℂ v (formPencilCrossingDerivative A hA E k d u)) 0 := by
  let H := formGraph 0
  let P (s : ℝ) := formPencil A hA E (k+s • d)
  let F : (H →L[ℂ] H) →L[ℝ] ℂ :=
    ((innerSL ℂ (v : H)).comp (ContinuousLinearMap.apply ℂ H (u : H))).restrictScalars ℝ
  let c := (E : ℂ) * inner ℂ (formGraphValue 0 v) (formGraphValue 0 u)
  have hp := (analyticAt_formPencil_along_line A hA E k d).differentiableAt.hasDerivAt
  have hf := (F.hasFDerivAt.comp_hasDerivAt (0:ℝ) hp).add_const c
  have hfun : (fun s : ℝ => (F ∘ P) s + c) =
      fun s : ℝ => weakForm A (fibreChart (k+s • d) v) (fibreChart (k+s • d) u) := by
    funext s
    change inner ℂ (v : H) (P s (u : H)) + c = _
    rw [show P s = formPencil A hA E (k+s • d) from rfl,
      inner_formPencil_physical,← chart_apply,← chart_apply]
    exact sub_add_cancel _ _
  rw [hfun] at hf
  rw [formPencilCrossingDerivative,inner_kernelCompression]
  exact hf

/-- The minimum of the real weak-fibre kernel dimensions. -/
def minimumFibreMultiplicity (A : Field) (hA : BoundedField A) (E : ℝ) : ℕ :=
  sInf (Set.range fun k : Phase => Module.finrank ℂ (formPencil A hA E k).ker)

theorem minimumFibreMultiplicity_pos_of_flat (A : Field) (hA : BoundedField A)
    (a : ℝ) (ha : 0 < a) (hell : RealElliptic A a) (E : ℝ) (hflat : Flat A E) :
    0 < minimumFibreMultiplicity A hA E := by
  obtain ⟨k,hk⟩ := Nat.sInf_mem (Set.range_nonempty
    (f := fun k : Phase => Module.finrank ℂ (formPencil A hA E k).ker))
  change Module.finrank ℂ (formPencil A hA E k).ker = minimumFibreMultiplicity A hA E at hk
  rw [← hk]
  let : FiniteDimensional ℂ (formPencil A hA E k).ker :=
    (formPencil_finite_ker_closed_range A hA a ha hell E k).1
  obtain ⟨u,hune,hu⟩ := (present_iff_formPencil_kernel A hA E k).mp (hflat k)
  apply Module.finrank_pos_iff_exists_ne_zero.mpr
  exact ⟨⟨u,hu⟩,fun h => hune (congrArg Subtype.val h)⟩

set_option maxHeartbeats 1200000 in
theorem crossing_rank_bound_at_minimumMultiplicity (A : Field) (hA : BoundedField A)
    (hsym : ∀ x i j, A x i j = A x j i) (a : ℝ) (ha : 0 < a)
    (hell : RealElliptic A a) (E : ℝ) (k d : Phase) :
    Module.finrank ℂ (formPencilCrossingDerivative A hA E k d).range +
        minimumFibreMultiplicity A hA E ≤ Module.finrank ℂ (formPencil A hA E k).ker :=
  formPencilCrossingDerivative_finrank_le A hA hsym a ha hell E k d _
    (fun q => Nat.sInf_le ⟨q,rfl⟩)

set_option maxHeartbeats 1200000 in
/-- A two-sector representation of the compressed derivative gives the
two-rank necessary condition for persistence. -/
theorem crossing_two_sector_rank_bound (A : Field) (hA : BoundedField A)
    (hsym : ∀ x i j, A x i j = A x j i) (a : ℝ) (ha : 0 < a)
    (hell : RealElliptic A a) (E : ℝ) (k d : Phase)
    {X Y : Type*} [NormedAddCommGroup X] [InnerProductSpace ℂ X] [FiniteDimensional ℂ X]
    [NormedAddCommGroup Y] [InnerProductSpace ℂ Y] [FiniteDimensional ℂ Y]
    (B : X →ₗ[ℂ] Y) (D : Y →ₗ[ℂ] Y)
    (J : (X × Y) ≃ₗ[ℂ] (formPencil A hA E k).ker)
    (hJ : ∀ x, J (crossingBlock B B.adjoint D x) = formPencilCrossingDerivative A hA E k d (J x)) :
    2 * Module.finrank ℂ B.range + minimumFibreMultiplicity A hA E ≤
      Module.finrank ℂ (formPencil A hA E k).ker := by
  let T := crossingBlock B B.adjoint D
  let P := formPencilCrossingDerivative A hA E k d
  have hmap : T.range.map J.toLinearMap = P.range := by
    ext z
    constructor
    · rintro ⟨y,⟨x,rfl⟩,rfl⟩
      exact ⟨J x,(hJ x).symm⟩
    · rintro ⟨v,rfl⟩
      obtain ⟨x,rfl⟩ := J.surjective v
      exact ⟨T x,⟨x,rfl⟩,hJ x⟩
  have hdim := J.finrank_map_eq T.range
  rw [hmap] at hdim
  have h := hermitian_crossingBlock_finrank_range_ge B D
  change 2 * Module.finrank ℂ B.range ≤ Module.finrank ℂ T.range at h
  rw [← hdim] at h
  exact (add_le_add h le_rfl).trans (crossing_rank_bound_at_minimumMultiplicity
    A hA hsym a ha hell E k d)

end WeakFibre

end PeriodicAcoustic.Class43
