import PeriodicAcoustic.Class38FiniteReferencePartition
import PeriodicAcoustic.Class38PhysicalHalfInverse
import PeriodicAcoustic.Class38HalfAdjoint

/-! A signed weak inverse on any member of the finite reference partition. -/

noncomputable section

open MeasureTheory Set UnitAddTorus
open scoped ComplexConjugate InnerProductSpace

namespace PeriodicAcoustic.Class38

open Class35 Class37 Class43

attribute [local instance] circleHaarMeasureSpace

def finiteBlockGraph (N : ℕ) (r : ℤ) : Submodule ℂ (formGraph 0) :=
  (finiteReferenceGraphProjection N r-1).ker

instance (N : ℕ) (r : ℤ) : CompleteSpace (finiteBlockGraph N r) :=
  (finiteReferenceGraphProjection N r-1).isClosed_ker.completeSpace_coe

theorem finiteBlockGraph_mem_iff (N : ℕ) (r : ℤ) (u : formGraph 0) :
    u ∈ finiteBlockGraph N r ↔ finiteReferenceGraphProjection N r u = u := by
  change finiteReferenceGraphProjection N r u-u = 0 ↔ finiteReferenceGraphProjection N r u = u
  exact sub_eq_zero

def finiteBlockValue (N : ℕ) (r : ℤ) : finiteBlockGraph N r →L[ℂ] CellL2 :=
  (formGraphValue 0).comp (finiteBlockGraph N r).subtypeL

theorem finiteBlockValue_apply (N : ℕ) (r : ℤ) (u : finiteBlockGraph N r) :
    finiteBlockValue N r u = formGraphValue 0 u.1 := rfl

theorem finiteBlockValue_support (N : ℕ) (r : ℤ) (u : finiteBlockGraph N r) :
    AxialL2SupportedOn {n : ℤ | finiteReferenceLabel N n = r} (finiteBlockValue N r u) := by
  intro n hn
  have hu := (finiteBlockGraph_mem_iff N r u.1).mp u.property
  change mFourierCoeff (formGraphValue 0 u.1) n = 0
  rw [← hu,finiteReferenceGraphProjection_coeff,
    ite_eq_right (show finiteReferenceLabel N (n 0) ≠ r from hn)]

theorem finiteBlockGraph_projection_self (N : ℕ) (r : ℤ) (u : finiteBlockGraph N r) :
    finiteReferenceGraphProjection N r u.1 = u.1 :=
  (finiteBlockGraph_mem_iff N r u.1).mp u.property

theorem finiteBlockGraph_projection_other (N : ℕ) {r m : ℤ} (h : r ≠ m) (u : finiteBlockGraph N m) :
    finiteReferenceGraphProjection N r u.1 = 0 := by
  rw [← finiteBlockGraph_projection_self N m u,finiteReferenceGraphProjection_orthogonal N h]

def finiteBlockCompression (N : ℕ) (r : ℤ) (T : formGraph 0 →L[ℂ] formGraph 0) :
    finiteBlockGraph N r →L[ℂ] finiteBlockGraph N r :=
  (finiteBlockGraph N r).orthogonalProjectionOnto.comp (T.comp (finiteBlockGraph N r).subtypeL)

theorem finiteBlockCompression_inner (N : ℕ) (r : ℤ) (T : formGraph 0 →L[ℂ] formGraph 0)
    (v u : finiteBlockGraph N r) :
    inner ℂ v (finiteBlockCompression N r T u) = inner ℂ v.1 (T u.1) :=
  (finiteBlockGraph N r).inner_orthogonalProjectionOnto_eq_of_mem_left v _

def IsFiniteBlockWeakInverse (N : ℕ) (r : ℤ) (T : formGraph 0 →L[ℂ] formGraph 0)
    (S : CellL2 →L[ℂ] finiteBlockGraph N r) : Prop :=
  ∀ (f : CellL2) (v : finiteBlockGraph N r), inner ℂ v.1 (T (S f).1) =
    inner ℂ (finiteBlockValue N r v) f

attribute [local irreducible] finiteBlockGraph finiteBlockValue finiteBlockCompression

theorem exists_finiteBlockWeakInverse_signed (N : ℕ) (r : ℤ)
    (T : formGraph 0 →L[ℂ] formGraph 0) {c B γ s : ℝ}
    (hc : 0 < c) (hB : 0 ≤ B) (hγ : 0 < γ) (hs : |s| = 1)
    (hRe : ∀ u : formGraph 0, c*‖u‖^2 ≤ (inner ℂ u (T u)).re+B*‖formGraphValue 0 u‖^2)
    (hIm : ∀ u : finiteBlockGraph N r, γ*‖finiteBlockValue N r u‖^2 ≤
      s*(inner ℂ u.1 (T u.1)).im) :
    ∃ S : CellL2 →L[ℂ] finiteBlockGraph N r,
      IsFiniteBlockWeakInverse N r T S ∧ ‖(finiteBlockValue N r).comp S‖ ≤ γ⁻¹ ∧
      ∀ f (u : finiteBlockGraph N r),
        (∀ v : finiteBlockGraph N r, inner ℂ v.1 (T u.1) = inner ℂ (finiteBlockValue N r v) f) →
        u = S f := by
  let P := finiteBlockCompression N r T
  let V := finiteBlockValue N r
  have hP (v u : finiteBlockGraph N r) : inner ℂ v (P u) = inner ℂ v.1 (T u.1) :=
    finiteBlockCompression_inner N r T v u
  have hReal (u : finiteBlockGraph N r) : c*‖u‖^2 ≤ (inner ℂ u (P u)).re+B*‖V u‖^2 := by
    rw [hP,show V u = formGraphValue 0 u.1 from finiteBlockValue_apply N r u]
    exact hRe u.1
  have hImag (u : finiteBlockGraph N r) : γ*‖V u‖^2 ≤ s*(inner ℂ u (P u)).im := by
    rw [hP]
    exact hIm u
  have hS :=
    @exists_weakInverse_of_signed (finiteBlockGraph N r) CellL2
      inferInstance (Submodule.innerProductSpace _) inferInstance inferInstance inferInstance inferInstance
      P V c B γ s hc hB hγ hs hReal hImag
  obtain ⟨S,hS,hNorm,hUnique⟩ := hS
  exact ⟨S,fun f v => (hP v (S f)).symm.trans (hS f v),hNorm,
    fun f u h => hUnique f u (fun v => (hP v u).trans (h v))⟩

theorem finiteBlockWeakInverse_value_adjoint_pairing
    (N : ℕ) (r : ℤ) (T U : formGraph 0 →L[ℂ] formGraph 0)
    (hAdj : ∀ v u, inner ℂ v (T u) = star (inner ℂ u (U v)))
    (S Q : CellL2 →L[ℂ] finiteBlockGraph N r)
    (hS : IsFiniteBlockWeakInverse N r T S) (hQ : IsFiniteBlockWeakInverse N r U Q)
    (g f : CellL2) :
    inner ℂ g (finiteBlockValue N r (S f)) = inner ℂ (finiteBlockValue N r (Q g)) f := by
  rw [← hS f (Q g),hAdj,hQ g (S f)]
  exact (inner_conj_symm g (finiteBlockValue N r (S f))).symm

end PeriodicAcoustic.Class38
