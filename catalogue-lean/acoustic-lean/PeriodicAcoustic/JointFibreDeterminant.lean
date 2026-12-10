import PeriodicAcoustic.AlmostEveryPhase
import Mathlib.Topology.Algebra.Module.Cardinality

/-! Joint phase-energy determinants for the actual weak fibre, and a
nonzero axial germ at every incidence of a nonflat energy. -/

noncomputable section

open Filter Set
open scoped Topology BigOperators

namespace PeriodicAcoustic

abbrev ComplexPhase := Fin 3 → ℂ
abbrev ComplexPhaseEnergy := ComplexPhase × ℂ

/-- The weak graph pencil extended holomorphically in both momentum and
energy. -/
def jointFibrePencil (A : Field) (hA : BoundedField A) (z : ComplexPhaseEnergy) :
    formGraph 0 →L[ℂ] formGraph 0 :=
  complexFormPencil A hA 0 z.1 - (formGraphValue 0).adjoint.comp
    ((z.2 • ContinuousLinearMap.id ℂ CellL2).comp (formGraphValue 0))

theorem jointFibrePencil_realEnergy (A : Field) (hA : BoundedField A) (z : ComplexPhase) (E : ℝ) :
    jointFibrePencil A hA (z,(E : ℂ)) = complexFormPencil A hA E z := by
  ext1 u
  simp only [jointFibrePencil, complexFormPencil, Complex.ofReal_zero, zero_smul, sub_zero,
    sub_apply, ContinuousLinearMap.comp_apply, smul_apply, ContinuousLinearMap.id_apply, map_smul]

theorem analyticAt_jointFibrePencil (A : Field) (hA : BoundedField A) (p : ComplexPhaseEnergy) :
    AnalyticAt ℂ (jointFibrePencil A hA) p := by
  have hscale : AnalyticAt ℂ
      (fun z : ComplexPhaseEnergy => z.2 • ContinuousLinearMap.id ℂ CellL2) p :=
    ((ContinuousLinearMap.snd ℂ ComplexPhase ℂ).analyticAt p).smul analyticAt_const
  exact ((analyticAt_complexFormPencil A hA 0 p.1).comp
    ((ContinuousLinearMap.fst ℂ ComplexPhase ℂ).analyticAt p)).sub
      (Schur.analyticAt_comp_complex analyticAt_const
        (Schur.analyticAt_comp_complex hscale analyticAt_const))

/-- Real phases and energies embedded in the joint holomorphic pencil. -/
def realPhaseEnergy (p : Phase × ℝ) : ComplexPhaseEnergy :=
  ((fun j => (p.1 j : ℂ)), (p.2 : ℂ))

theorem analyticAt_realPhaseEnergy (p : Phase × ℝ) : AnalyticAt ℝ realPhaseEnergy p := by
  apply AnalyticAt.prod
  · apply AnalyticAt.pi
    intro j
    let J := Complex.ofRealCLM.comp
      ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) j).comp (ContinuousLinearMap.fst ℝ Phase ℝ))
    change AnalyticAt ℝ J p
    exact J.analyticAt p
  · exact (Complex.ofRealCLM.analyticAt p.2).comp ((ContinuousLinearMap.snd ℝ Phase ℝ).analyticAt p)

/-- The actual real phase-energy relation is locally the zero locus of one
jointly real-analytic complex-valued determinant. -/
theorem exists_local_joint_fibre_determinant (A : Field) (hA : BoundedField A) {a : ℝ} (ha : 0 < a)
    (hell : RealElliptic A a) (center : Phase × ℝ) :
    ∃ U : Set (Phase × ℝ), IsOpen U ∧ center ∈ U ∧ ∃ D : Phase × ℝ → ℂ,
      AnalyticOnNhd ℝ D U ∧ ∀ p ∈ U, Present A p.1 p.2 ↔ D p = 0 := by
  let q := realPhaseEnergy center
  let R := ∑ i, ‖q.1 i‖
  obtain ⟨K, hK⟩ := exists_uniform_isUnit_complexExteriorCompression A hA a ha hell center.2 R
  have hUnit : IsUnit ((exteriorGraph 0 (modeCube K)).orthogonalProjectionOnto.comp
      ((jointFibrePencil A hA q).comp (exteriorGraph 0 (modeCube K)).subtypeL)) := by
    change IsUnit ((exteriorGraph 0 (modeCube K)).orthogonalProjectionOnto.comp
      ((jointFibrePencil A hA (q.1,(center.2 : ℂ))).comp (exteriorGraph 0 (modeCube K)).subtypeL))
    rw [jointFibrePencil_realEnergy]
    exact hK q.1 (fun i => Finset.single_le_sum (fun j _ => norm_nonneg (q.1 j)) (Finset.mem_univ i)) _ le_rfl
  obtain ⟨V,hq,hV,_,D,hD,hker⟩ := local_holomorphic_det_of_analytic_pencil _
    (analyticAt_jointFibrePencil A hA) q (modeCube K) hUnit
  have hι : Continuous realPhaseEnergy := continuous_iff_continuousAt.mpr (fun p => (analyticAt_realPhaseEnergy p).continuousAt)
  refine ⟨realPhaseEnergy ⁻¹' V,hV.preimage hι,hq,D ∘ realPhaseEnergy,?_ ,?_⟩
  · exact fun p hp => ((hD (realPhaseEnergy p) hp).restrictScalars (𝕜 := ℝ)).comp
      (analyticAt_realPhaseEnergy p)
  · intro p hp
    have he := hker (realPhaseEnergy p) hp
    change (∃ u : formGraph 0, u ≠ 0 ∧
      jointFibrePencil A hA ((fun i => (p.1 i : ℂ)), (p.2 : ℂ)) u = 0) ↔ _ at he
    rw [jointFibrePencil_realEnergy] at he
    exact ((complexPresent_real_iff A hA p.2 p.1).symm.trans he)

/-- An affine real phase line containing one omission has a countable
set of incidences at the prescribed energy. -/
theorem countable_present_affine_phase_line (A : Field) (hA : BoundedField A) {a : ℝ} (ha : 0 < a)
    (hell : RealElliptic A a) (E : ℝ) (k v : Phase) (t₀ : ℝ) (hmiss : ¬ Present A (k+t₀ • v) E) :
    {t : ℝ | Present A (k+t • v) E}.Countable := by
  let P : Set ComplexPhase := {z | ComplexPresent A hA E z}
  have hP : HasLocalHolomorphicTests P := by
    intro z
    let R := ∑ i, ‖z i‖
    obtain ⟨K,hK⟩ := exists_uniform_isUnit_complexExteriorCompression A hA a ha hell E R
    exact local_holomorphic_det_of_unit_high A hA E z (modeCube K)
      (hK z (fun i => Finset.single_le_sum (fun j _ => norm_nonneg (z j)) (Finset.mem_univ i)) E le_rfl)
  let f (t : ℂ) : ComplexPhase := (fun j => (k j : ℂ)) + t • (fun j => (v j : ℂ))
  have hf (t : ℂ) : AnalyticAt ℂ f t := analyticAt_const.add (analyticAt_id.smul analyticAt_const)
  have hreal (t : ℝ) : f (t : ℂ) = fun i => ((k+t • v) i : ℂ) := by
    funext i
    simp only [f, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Complex.ofReal_add, Complex.ofReal_mul]
  have hm : (t₀ : ℂ) ∉ f ⁻¹' P := by
    change ¬ ComplexPresent A hA E (f (t₀ : ℂ))
    rwa [hreal, complexPresent_real_iff]
  have hh := (hP.preimage_line f hf).countable_real_trace_of_omitted ⟨_, hm⟩
  apply hh.mono
  intro t ht
  change ComplexPresent A hA E (f (t : ℂ))
  rwa [hreal, complexPresent_real_iff]

/-- A local determinant at a nonflat incident energy has a nonzero
phase germ along the line directed toward an omitting phase. -/
theorem fibreDeterminant_nonzero_direction (A : Field) (hA : BoundedField A) {a : ℝ} (ha : 0 < a)
    (hell : RealElliptic A a) {U : Set (Phase × ℝ)} {D : Phase × ℝ → ℂ}
    {p : Phase × ℝ} (hU : U ∈ 𝓝 p) (hdet : ∀ q ∈ U, Present A q.1 q.2 ↔ D q = 0)
    (hpres : Present A p.1 p.2) (hmiss : ∃ k, ¬ Present A k p.2) :
    ∃ v : Phase, v ≠ 0 ∧ ¬ ∀ᶠ t in 𝓝 (0 : ℝ), D (p.1+t • v, p.2) = 0 := by
  obtain ⟨k, hk⟩ := hmiss
  let v := k-p.1
  refine ⟨v, fun hv => hk ((sub_eq_zero.mp hv).symm ▸ hpres), ?_⟩
  intro hz
  have he : p.1 + (1 : ℝ) • v = k := by dsimp [v]; rw [one_smul]; abel
  have hct := countable_present_affine_phase_line A hA ha hell p.2 p.1 v 1 (he.symm ▸ hk)
  have hline : ContinuousAt (fun t : ℝ => (p.1+t • v, p.2)) 0 := by fun_prop
  have h₀ : (p.1+(0 : ℝ) • v, p.2) = p := by simp
  have hnear : ∀ᶠ t in 𝓝 (0 : ℝ), (p.1+t • v,p.2) ∈ U :=
    hline.tendsto.eventually (h₀.symm ▸ hU)
  have hall : ∀ᶠ t in 𝓝 (0 : ℝ), Present A (p.1+t • v) p.2 := by
    filter_upwards [hz,hnear] with t ht htU
    exact (hdet _ htU).mpr ht
  obtain ⟨t, hn, hp⟩ := (hct.dense_compl ℝ).inter_nhds_nonempty hall
  exact hn hp

end PeriodicAcoustic
