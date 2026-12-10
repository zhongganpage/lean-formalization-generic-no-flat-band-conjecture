import PeriodicAcoustic.ComplexAnalyticSchur
import PeriodicAcoustic.ComplexExteriorBounds
import PeriodicAcoustic.PhysicalAnalyticPersistence

/-! A single injective complex fibre excludes a flat real energy when the
exterior compressions of the holomorphic pencil are locally invertible. -/

noncomputable section

open Set
open scoped BigOperators

namespace PeriodicAcoustic

/-- Nonzero kernel of the physical holomorphic pencil on its fixed graph. -/
def ComplexPresent (A : Field) (hA : BoundedField A) (E : ℝ) (z : Fin 3 → ℂ) : Prop :=
  ∃ u : formGraph 0, u ≠ 0 ∧ complexFormPencil A hA E z u = 0

theorem complexPresent_real_iff (A : Field) (hA : BoundedField A) (E : ℝ) (k : Phase) :
    ComplexPresent A hA E (fun i => (k i : ℂ)) ↔ Present A k E := by
  rw [present_iff_formPencil_kernel A hA E k, formPencil_eq_complexFormPencil]
  rfl

private theorem holomorphic_sandwich {H X Y : Type*}
    [NormedAddCommGroup H] [NormedSpace ℂ H]
    [NormedAddCommGroup X] [NormedSpace ℂ X] [NormedAddCommGroup Y] [NormedSpace ℂ Y]
    {Z : Type*} [NormedAddCommGroup Z] [NormedSpace ℂ Z]
    (L : H →L[ℂ] X) (R : Y →L[ℂ] H) {P : Z → (H →L[ℂ] H)} {y : Z}
    (hp : AnalyticAt ℂ P y) : AnalyticAt ℂ (fun z => L.comp ((P z).comp R)) y :=
  Schur.analyticAt_comp_complex analyticAt_const (Schur.analyticAt_comp_complex hp analyticAt_const)

set_option maxHeartbeats 1600000 in
theorem local_holomorphic_det_of_analytic_pencil {Z : Type*} [NormedAddCommGroup Z] [NormedSpace ℂ Z]
    (P : Z → (formGraph 0 →L[ℂ] formGraph 0))
    (hP : ∀ z, AnalyticAt ℂ P z) (x : Z) (S : Finset Index)
    (hD : IsUnit ((exteriorGraph 0 S).orthogonalProjectionOnto.comp
      ((P x).comp (exteriorGraph 0 S).subtypeL))) :
    ∃ U : Set Z, x ∈ U ∧ IsOpen U ∧ IsPreconnected U ∧
      ∃ f : Z → ℂ, AnalyticOnNhd ℂ f U ∧
        ∀ y ∈ U, ((∃ u : formGraph 0, u ≠ 0 ∧ P y u = 0) ↔ f y = 0) := by
  let nh : NormedSpace ℂ (formGraph 0) := (Submodule.innerProductSpace (formGraph 0)).toNormedSpace
  let nl : NormedSpace ℂ (lowGraph 0 S) := (Submodule.innerProductSpace (lowGraph 0 S)).toNormedSpace
  let ne : NormedSpace ℂ (exteriorGraph 0 S) :=
    (Submodule.innerProductSpace (exteriorGraph 0 S)).toNormedSpace
  let lo := (lowGraph 0 S).orthogonalProjectionOnto
  let hi := (exteriorGraph 0 S).orthogonalProjectionOnto
  let il := (lowGraph 0 S).subtypeL
  let ih := (exteriorGraph 0 S).subtypeL
  let Al (y : Z) := lo.comp ((P y).comp il)
  let Bl (y : Z) := lo.comp ((P y).comp ih)
  let Cl (y : Z) := hi.comp ((P y).comp il)
  let Dl (y : Z) := hi.comp ((P y).comp ih)
  obtain ⟨U, hx, hOpen, hconn, f, hf, htest⟩ :=
    @Schur.exists_local_complex_det Z (lowGraph 0 S) (exteriorGraph 0 S) _ _ _ nl _ ne _ _
      Al Bl Cl Dl
      (fun y => @holomorphic_sandwich _ _ _ _ nh _ nl _ nl Z _ _ lo il _ y (hP y))
      (fun y => @holomorphic_sandwich _ _ _ _ nh _ nl _ ne Z _ _ lo ih _ y (hP y))
      (fun y => @holomorphic_sandwich _ _ _ _ nh _ ne _ nl Z _ _ hi il _ y (hP y))
      (fun y => @holomorphic_sandwich _ _ _ _ nh _ ne _ ne Z _ _ hi ih _ y (hP y)) x hD
  refine ⟨U, hx, hOpen, hconn, f, hf, fun y hy => ?_⟩
  rw [← htest y hy]
  let L := formGraphSplit 0 S
  have hL (v : lowGraph 0 S × exteriorGraph 0 S) :
      (L.symm (P y (L v))) = (Al y v.1 + Bl y v.2, Cl y v.1 + Dl y v.2) := by
    apply Prod.ext <;>
      simp only [L, Al, Bl, Cl, Dl, il, ih, lo, hi, formGraphSplit_symm_fst,
        formGraphSplit_symm_snd, formGraphSplit_apply, ContinuousLinearMap.comp_apply,
        Submodule.subtypeL_apply, map_add, Prod.fst_add, Prod.snd_add]
  constructor
  · rintro ⟨u, hu, huv⟩
    refine ⟨L.symm u, fun hz => hu (L.symm.map_eq_zero_iff.mp hz), ?_⟩
    rw [← hL, L.apply_symm_apply, huv, map_zero]
  · rintro ⟨v, hv, hvu⟩
    refine ⟨L v, fun hz => hv (L.map_eq_zero_iff.mp hz), ?_⟩
    apply L.symm.injective
    rw [hL, hvu, map_zero]

theorem local_holomorphic_det_of_unit_high (A : Field) (hA : BoundedField A)
    (E : ℝ) (x : Fin 3 → ℂ) (S : Finset Index)
    (hD : IsUnit ((exteriorGraph 0 S).orthogonalProjectionOnto.comp
      ((complexFormPencil A hA E x).comp (exteriorGraph 0 S).subtypeL))) :
    ∃ U : Set (Fin 3 → ℂ), x ∈ U ∧ IsOpen U ∧ IsPreconnected U ∧
      ∃ f : (Fin 3 → ℂ) → ℂ, AnalyticOnNhd ℂ f U ∧
        ∀ y ∈ U, (ComplexPresent A hA E y ↔ f y = 0) :=
  local_holomorphic_det_of_analytic_pencil _
    (analyticAt_complexFormPencil A hA E) x S hD

theorem flat_iff_complex_persistence_of_invertible_compression
    (A : Field) (hA : BoundedField A) (E : ℝ)
    (hinv : ∀ z : Fin 3 → ℂ, ∃ S : Finset Index,
      IsUnit ((exteriorGraph 0 S).orthogonalProjectionOnto.comp
        ((complexFormPencil A hA E z).comp (exteriorGraph 0 S).subtypeL))) :
    Flat A E ↔ ∀ z : Fin 3 → ℂ, ComplexPresent A hA E z := by
  constructor
  · intro hf
    let P : Set (Fin 3 → ℂ) := {z | ComplexPresent A hA E z}
    have hchart : HasLocalHolomorphicTests P := by
      intro z
      obtain ⟨S, hS⟩ := hinv z
      exact local_holomorphic_det_of_unit_high A hA E z S hS
    have hP := complex_phase_locus_eq_univ hchart
      (fun k : Phase => (complexPresent_real_iff A hA E k).mpr (hf k))
    intro z
    exact (show z ∈ P by rw [hP]; trivial)
  · intro hc k
    exact (complexPresent_real_iff A hA E k).mp (hc _)

/-- A bounded elliptic field has a flat real energy precisely when its
holomorphic form pencil has a nonzero kernel at every complex phase. -/
theorem flat_iff_complex_persistence (A : Field) (hA : BoundedField A) (a : ℝ)
    (ha : 0 < a) (hell : RealElliptic A a) (E : ℝ) :
    Flat A E ↔ ∀ z : Fin 3 → ℂ, ComplexPresent A hA E z := by
  apply flat_iff_complex_persistence_of_invertible_compression A hA E
  intro z
  let R := ∑ i, ‖z i‖
  obtain ⟨K, hK⟩ :=
    exists_uniform_isUnit_complexExteriorCompression A hA a ha hell E R
  refine ⟨modeCube K, hK z (fun i => ?_) E le_rfl⟩
  exact Finset.single_le_sum (fun j _ => norm_nonneg (z j)) (Finset.mem_univ i)

/-- Any single injective complex form pencil excludes the prescribed energy
from the set of real flat energies. -/
theorem not_flat_of_complex_injective (A : Field) (hA : BoundedField A) (a : ℝ)
    (ha : 0 < a) (hell : RealElliptic A a) (E : ℝ) (z : Fin 3 → ℂ)
    (hz : Function.Injective (complexFormPencil A hA E z)) : ¬ Flat A E := by
  intro hf
  obtain ⟨u, hu, hp⟩ := (flat_iff_complex_persistence A hA a ha hell E).mp hf z
  exact hu (hz (hp.trans (map_zero _).symm))

end PeriodicAcoustic
