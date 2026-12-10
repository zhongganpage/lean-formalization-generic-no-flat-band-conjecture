import PeriodicAcoustic.Class47ParabolicSchurJets
import PeriodicAcoustic.Class47SchurPhysicalRank

/-! The finite Class 47 tests give omission in the real physical fibre
whenever the local Schur kernel is identified with the physical kernel. -/

noncomputable section

open Filter
open scoped Topology

namespace PeriodicAcoustic.Class47

open Class43

private def kernelEquivOfIntertwining {X Y : Type*}
    [AddCommGroup X] [Module ℂ X] [AddCommGroup Y] [Module ℂ Y]
    (e : X ≃ₗ[ℂ] Y) (P : X →ₗ[ℂ] X) (Q : Y →ₗ[ℂ] Y)
    (he : ∀ u, e (P u) = Q (e u)) : P.ker ≃ₗ[ℂ] Q.ker where
  toFun u := ⟨e u,by rw [LinearMap.mem_ker,← he,show P u = 0 from u.property,map_zero]⟩
  invFun v := ⟨e.symm v,by
    apply e.injective
    rw [he,e.apply_symm_apply,show Q v = 0 from v.property,map_zero]⟩
  left_inv u := Subtype.ext (e.symm_apply_apply u)
  right_inv v := Subtype.ext (e.apply_symm_apply v)
  map_add' u v := Subtype.ext (e.map_add u v)
  map_smul' c u := Subtype.ext (e.map_smul c u)

/-- An invertible exterior block identifies the operator kernel with the
kernel of its exact Schur matrix in any basis of the reduced space. -/
def schurKernelEquiv_of_block
    {ι H X Y : Type*} [Fintype ι] [DecidableEq ι]
    [AddCommGroup H] [Module ℂ H] [AddCommGroup X] [Module ℂ X] [AddCommGroup Y] [Module ℂ Y]
    (T : H →ₗ[ℂ] H) (e : H ≃ₗ[ℂ] X × Y) (b : Module.Basis (Option ι) ℂ X)
    (P : X →ₗ[ℂ] X) (B : Y →ₗ[ℂ] X) (C : X →ₗ[ℂ] Y) (D : Y ≃ₗ[ℂ] Y)
    (hBlock : ∀ u, e (T u) = Schur.block P B C D (e u)) :
    T.ker ≃ₗ[ℂ] (LinearMap.toMatrix b b (Schur.complement P B C D)).mulVecLin.ker :=
  ((kernelEquivOfIntertwining e T (Schur.block P B C D) hBlock).trans (Schur.kernelEquiv P B C D)).trans
    (kernelEquivOfIntertwining b.equivFun (Schur.complement P B C D) _
      (fun u => ((Schur.complement P B C D).toMatrix_mulVec_repr b b u).symm))

/-- An exact block decomposition with invertible exterior block identifies
the weak physical kernel with the kernel of the Schur matrix in any
chosen basis of the finite reduced space. -/
def formPencil_schurKernelEquiv_of_block
    {ι X Y : Type*} [Fintype ι] [DecidableEq ι]
    [AddCommGroup X] [Module ℂ X] [AddCommGroup Y] [Module ℂ Y]
    (A : Field) (hA : BoundedField A) (E : ℝ) (k : Phase)
    (e : formGraph 0 ≃ₗ[ℂ] X × Y) (b : Module.Basis (Option ι) ℂ X)
    (P : X →ₗ[ℂ] X) (B : Y →ₗ[ℂ] X) (C : X →ₗ[ℂ] Y) (D : Y ≃ₗ[ℂ] Y)
    (hBlock : ∀ u, e (formPencil A hA E k u) = Schur.block P B C D (e u)) :
    (formPencil A hA E k).ker ≃ₗ[ℂ]
      (LinearMap.toMatrix b b (Schur.complement P B C D)).mulVecLin.ker :=
  schurKernelEquiv_of_block (formPencil A hA E k).toLinearMap e b P B C D hBlock

/-- The exact Schur matrix detects physical presence at a fixed phase and
energy. This comparison uses the entire complementary kernel equation. -/
theorem present_iff_schur_det_eq_zero_of_kernelEquiv
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Field) (hA : BoundedField A) (E : ℝ) (k : Phase)
    (S : Matrix (Option ι) (Option ι) ℂ)
    (e : (formPencil A hA E k).ker ≃ₗ[ℂ] S.mulVecLin.ker) :
    Present A k E ↔ S.det = 0 := by
  calc
    Present A k E ↔ (formPencil A hA E k).ker ≠ ⊥ := by
      rw [present_iff_formPencil_kernel,Submodule.ne_bot_iff]
      simp only [LinearMap.mem_ker,and_comm]
      rfl
    _ ↔ S.mulVecLin.ker ≠ ⊥ := by
      rw [← Submodule.nontrivial_iff_ne_bot,← Submodule.nontrivial_iff_ne_bot]
      constructor <;> intro h
      · let := h
        exact e.injective.nontrivial
      · let := h
        exact e.symm.injective.nontrivial
    _ ↔ S.det = 0 := by
      have he : Matrix.toLin' S = S.mulVecLin :=
        LinearMap.ext (fun x => Matrix.toLin'_apply S x)
      rw [← LinearMap.det_toLin' S,he,LinearMap.det_eq_zero_iff_ker_ne_bot]

/-- The one-dimensional mean-zero Schur test gives actual omitted real
fibres arbitrarily close to the crossing in its real phase chart. -/
theorem SchurParabolicCubicJet.frequently_not_present
    {S : ℝ × ℝ → Matrix (Option Unit) (Option Unit) ℂ}
    (J : SchurParabolicCubicJet S) (hη : J.aη ≠ 0)
    (A : Field) (hA : BoundedField A) (E : ℝ) (k : ℝ × ℝ → Phase)
    (hH : ∀ᶠ x : ℝ × ℝ in 𝓝 (0,0), (S x).IsHermitian)
    (hEquiv : ∀ᶠ x : ℝ × ℝ in 𝓝 (0,0),
      Nonempty ((formPencil A hA E (k x)).ker ≃ₗ[ℂ] (S x).mulVecLin.ker))
    (hTest : J.u₂ () ≠ 0 ∨ J.v₂ () () ≠ 0 ∨ J.v₃ () () ≠ 0) :
    ∃ᶠ x : ℝ × ℝ in 𝓝 (0,0), ¬ Present A (k x) E := by
  exact ((J.frequently_det_ne_zero hη hH hTest).and_eventually hEquiv).mono
    (fun x ⟨hDet,⟨e⟩⟩ hP => hDet ((present_iff_schur_det_eq_zero_of_kernelEquiv A hA E (k x) (S x) e).mp hP))

/-- A nonzero coefficient in the one-dimensional Class 47 Schur test
excludes a full flat band at the tested energy. -/
theorem SchurParabolicCubicJet.not_flat
    {S : ℝ × ℝ → Matrix (Option Unit) (Option Unit) ℂ}
    (J : SchurParabolicCubicJet S) (hη : J.aη ≠ 0)
    (A : Field) (hA : BoundedField A) (E : ℝ) (k : ℝ × ℝ → Phase)
    (hH : ∀ᶠ x : ℝ × ℝ in 𝓝 (0,0), (S x).IsHermitian)
    (hEquiv : ∀ᶠ x : ℝ × ℝ in 𝓝 (0,0),
      Nonempty ((formPencil A hA E (k x)).ker ≃ₗ[ℂ] (S x).mulVecLin.ker))
    (hTest : J.u₂ () ≠ 0 ∨ J.v₂ () () ≠ 0 ∨ J.v₃ () () ≠ 0) :
    ¬ Flat A E := by
  obtain ⟨x,hx⟩ := (J.frequently_not_present hη A hA E k hH hEquiv hTest).exists
  exact fun h => hx (h (k x))

/-- With multiple mean-zero directions the quadratic and cubic tests
instead force the minimum multiplicity below the number of those
directions. -/
theorem SchurParabolicCubicJet.minimumFibreMultiplicity_lt
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    {S : ℝ × ℝ → Matrix (Option ι) (Option ι) ℂ}
    (J : SchurParabolicCubicJet S) (hη : J.aη ≠ 0)
    (A : Field) (hA : BoundedField A) (E : ℝ) (k : ℝ × ℝ → Phase)
    (hH : ∀ᶠ x : ℝ × ℝ in 𝓝 (0,0), (S x).IsHermitian)
    (hEquiv : ∀ᶠ x : ℝ × ℝ in 𝓝 (0,0),
      Nonempty ((formPencil A hA E (k x)).ker ≃ₗ[ℂ] (S x).mulVecLin.ker))
    (hTest : (∃ i, J.u₂ i ≠ 0) ∨ (∃ i j, J.v₂ i j ≠ 0) ∨ (∃ i j, J.v₃ i j ≠ 0)) :
    minimumFibreMultiplicity A hA E < Fintype.card ι := by
  by_contra! hMin
  have hRank := eventually_rankOne_of_schurKernelEquiv (𝓝 (0,0)) A hA E k S hEquiv hMin
  obtain ⟨hu,hv,hw⟩ := J.vanish_of_rankOne hη (hH.and hRank)
  rcases hTest with ⟨i,hi⟩ | ⟨i,j,hij⟩ | ⟨i,j,hij⟩
  · exact hi (hu i)
  · exact hij (hv i j)
  · exact hij (hw i j)

end PeriodicAcoustic.Class47
