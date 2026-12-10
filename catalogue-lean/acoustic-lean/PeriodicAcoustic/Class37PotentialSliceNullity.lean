import PeriodicAcoustic.Class37ThomasAxis
import PeriodicAcoustic.Class37PotentialIncidence
import PeriodicAcoustic.Class43AxialSector
import PeriodicAcoustic.LocalZeros
import Mathlib.MeasureTheory.Function.Jacobian

/-! A single complex omission in the zero-axial plane gives a real
omission and Lebesgue-null incidence on that same transverse plane. -/

noncomputable section

open MeasureTheory Set UnitAddTorus
open scoped Topology

namespace PeriodicAcoustic.Class37

private abbrev TransversePhase := Fin 2 → ℝ

private def padPhase : TransversePhase →L[ℝ] Phase :=
  ContinuousLinearMap.pi (Fin.cases (0 : TransversePhase →L[ℝ] ℝ) (fun j => ContinuousLinearMap.proj j))

private theorem padPhase_eq (b : TransversePhase) : padPhase b = Class43.linkedPhase b 0 0 := by
  funext i
  refine Fin.cases ?_ (fun j => ?_) i
  · rfl
  · change b j = b j - (0 : TransversePhase) j * 0
    simp

private theorem pad_restrict_eq {k : Phase} (h₀ : k 0 = 0) :
    padPhase (fun j => k j.succ) = k := by
  funext i
  exact Fin.cases h₀.symm (fun _ => rfl) i

/-- Restrict the holomorphic equation to the complex line from the real
part of the supplied witness in its imaginary direction. -/
theorem exists_real_transverse_omission_of_complex_witness (A : Field) (hA : BoundedField A)
    {a : ℝ} (ha : 0 < a) (hell : RealElliptic A a)
    (W : CellL2 →L[ℂ] CellL2) (E : ℝ) (z : Fin 3 → ℂ) (h₀ : z 0 = 0)
    (hz : Function.Injective (complexPencilWithPotential A hA E W z)) :
    ∃ b : Fin 2 → ℝ, ¬ PresentWithPotential A W (Class43.linkedPhase b 0 0) E := by
  let P := {y : Fin 3 → ℂ | ∃ u : formGraph 0, u ≠ 0 ∧ complexPencilWithPotential A hA E W y u = 0}
  let g (t : ℂ) (j : Fin 3) := ((z j).re : ℂ) + t * ((z j).im : ℂ)
  have hg (t : ℂ) : AnalyticAt ℂ g t :=
    AnalyticAt.pi fun j => analyticAt_const.fun_add (analyticAt_id.fun_mul analyticAt_const)
  have hP : HasLocalHolomorphicTests P := potential_kernel_locus_hasLocalHolomorphicTests A hA a ha hell E W
  by_contra! hp
  have hr (r : ℝ) : (r : ℂ) ∈ g ⁻¹' P := by
    let k (j : Fin 3) : ℝ := (z j).re+r*(z j).im
    have hk : k 0 = 0 := by simp [k,h₀]
    have hi := hp (fun j => k j.succ)
    rw [← padPhase_eq,pad_restrict_eq hk] at hi
    have hcast : g (r : ℂ) = fun j => (k j : ℂ) := by
      funext j
      simp only [g,k,Complex.ofReal_add,Complex.ofReal_mul]
    change g (r : ℂ) ∈ P
    rw [hcast]
    exact (presentWithPotential_iff_real_pencil A hA W E k).mp hi
  have hall := complex_line_locus_eq_univ (hP.preimage_line g hg) hr
  have hI : g Complex.I ∈ P := (Set.eq_univ_iff_forall.mp hall) Complex.I
  have heq : g Complex.I = z := by
    funext j
    simpa only [g,mul_comm Complex.I] using Complex.re_add_im (z j)
  rw [heq] at hI
  obtain ⟨u,hu,hker⟩ := hI
  exact hu (hz (hker.trans (map_zero _).symm))

private theorem countable_radial_potential_incidence (A : Field) (hA : BoundedField A)
    {a : ℝ} (ha : 0 < a) (hell : RealElliptic A a) (W : CellL2 →L[ℂ] CellL2)
    (E : ℝ) (k d : Phase) (hk : ¬ PresentWithPotential A W k E) :
    {t : ℝ | PresentWithPotential A W (k+t • d) E}.Countable := by
  let P := {y : Fin 3 → ℂ | ∃ u : formGraph 0, u ≠ 0 ∧ complexPencilWithPotential A hA E W y u = 0}
  let g (t : ℂ) (j : Fin 3) := (k j : ℂ) + t * (d j : ℂ)
  have hg (t : ℂ) : AnalyticAt ℂ g t :=
    AnalyticAt.pi fun j => analyticAt_const.fun_add (analyticAt_id.fun_mul analyticAt_const)
  have hP : HasLocalHolomorphicTests P := potential_kernel_locus_hasLocalHolomorphicTests A hA a ha hell E W
  have hmiss : (0 : ℂ) ∉ g ⁻¹' P := by
    intro h
    have he : g 0 = fun j => (k j : ℂ) := by funext j; simp [g]
    change g 0 ∈ P at h
    rw [he] at h
    exact hk ((presentWithPotential_iff_real_pencil A hA W E k).mpr h)
  apply ((hP.preimage_line g hg).countable_real_trace_of_omitted ⟨0,hmiss⟩).mono
  intro t ht
  have he : g (t : ℂ) = fun j => ((k+t • d) j : ℂ) := by
    funext j
    simp only [g,Pi.add_apply,Pi.smul_apply,smul_eq_mul,Complex.ofReal_add,Complex.ofReal_mul]
  change g (t : ℂ) ∈ P
  rw [he]
  exact (presentWithPotential_iff_real_pencil A hA W E (k+t • d)).mp ht

/-- The radial-line argument only needs countable incidence along each
line through one omitted point, and measurability of the phase set. -/
private theorem volume_eq_zero_of_radial_countable (S : Set TransversePhase) (hS : MeasurableSet S)
    (b₀ : TransversePhase) (hcount : ∀ d : TransversePhase, {t : ℝ | b₀+t • d ∈ S}.Countable) :
    volume S = 0 := by
  let F (p : ℝ × ℝ) : TransversePhase := ![b₀ 0+p.2,b₀ 1+p.2*p.1]
  have hF : Continuous F := by
    apply continuous_pi
    intro i
    fin_cases i <;> dsimp [F] <;> fun_prop
  have hline (s t : ℝ) : F (s,t) = b₀+t • (![1,s] : TransversePhase) := by
    funext i
    fin_cases i <;> simp [F,Pi.add_apply,smul_eq_mul]
  have hsection (s : ℝ) : (volume : Measure ℝ) ((Prod.mk s) ⁻¹' (F ⁻¹' S)) = 0 := by
    have he : (Prod.mk s) ⁻¹' (F ⁻¹' S) = {t : ℝ | b₀+t • (![1,s] : TransversePhase) ∈ S} := by
      ext t
      change F (s,t) ∈ S ↔ b₀+t • (![1,s] : TransversePhase) ∈ S
      rw [hline]
    rw [he]
    exact (hcount ![1,s]).measure_zero _
  have hmeas := hS.preimage hF.measurable
  have hprod : (volume : Measure (ℝ × ℝ)) (F ⁻¹' S) = 0 := by
    change (volume.prod volume) (F ⁻¹' S) = 0
    rw [Measure.prod_apply hmeas]
    simp only [hsection,lintegral_zero]
  let H (p : TransversePhase) : TransversePhase := F (p 0,p 1)
  have hdiff : Differentiable ℝ H := by
    intro x
    apply differentiableAt_pi.mpr
    intro i
    fin_cases i <;> dsimp [H,F] <;> fun_prop
  have hH : volume (H ⁻¹' S) = 0 := by
    let e := MeasurableEquiv.piFinTwo (fun _ : Fin 2 => ℝ)
    have hme := (volume_preserving_piFinTwo (fun _ : Fin 2 => ℝ)).measure_preimage hmeas.nullMeasurableSet
    change volume (e ⁻¹' (F ⁻¹' S)) = 0
    exact hme.trans hprod
  have hnull := addHaar_image_eq_zero_of_differentiableOn_of_addHaar_eq_zero
    (volume : Measure TransversePhase) hdiff.differentiableOn hH
  let Z : Set TransversePhase := (fun b => b 0) ⁻¹' {b₀ 0}
  have hZ : volume Z = 0 := Measure.pi_eval_preimage_null (fun _ : Fin 2 => (volume : Measure ℝ))
    (measure_singleton _)
  apply measure_mono_null (t := H '' (H ⁻¹' S) ∪ Z) _ (measure_union_null hnull hZ)
  intro b hb
  by_cases hb' : b 0 = b₀ 0
  · exact Or.inr hb'
  let t := b 0-b₀ 0
  let s := (b 1-b₀ 1)/t
  have ht : t ≠ 0 := sub_ne_zero.mpr hb'
  have he : H (![s,t] : TransversePhase) = b := by
    funext i
    fin_cases i
    · dsimp [H,F,t]
      ring
    · change b₀ 1+t*s = b 1
      have hs : t*s = b 1-b₀ 1 := by
        dsimp only [s]
        rw [← mul_div_assoc,mul_div_cancel_left₀ _ ht]
      rw [hs]
      ring
  refine Or.inl ⟨![s,t],?_,he⟩
  change H (![s,t] : TransversePhase) ∈ S
  rwa [he]

/-- Actual weak-fibre incidence with a bounded potential has null
two-dimensional phase sections through the zero-axial plane as soon as
one point on the slice is omitted. -/
theorem volume_transverse_potential_incidence_eq_zero_of_omitted (A : Field) (hA : BoundedField A)
    {a : ℝ} (ha : 0 < a) (hell : RealElliptic A a) (W : CellL2 →L[ℂ] CellL2) (E : ℝ)
    (homit : ∃ b : Fin 2 → ℝ, ¬ PresentWithPotential A W (Class43.linkedPhase b 0 0) E) :
    volume {b : Fin 2 → ℝ | PresentWithPotential A W (Class43.linkedPhase b 0 0) E} = 0 := by
  obtain ⟨b₀,hb₀⟩ := homit
  let S := {b : TransversePhase | PresentWithPotential A W (Class43.linkedPhase b 0 0) E}
  have hclosed : IsClosed S := by
    have hpre := (isClosed_presentWithPotential_along A hA ha hell W padPhase padPhase.continuous).preimage
      (continuous_id.prodMk (continuous_const (y := E)))
    convert hpre using 1
    ext b
    change PresentWithPotential A W (Class43.linkedPhase b 0 0) E ↔ PresentWithPotential A W (padPhase b) E
    rw [padPhase_eq]
  apply volume_eq_zero_of_radial_countable S hclosed.measurableSet b₀
  intro d
  refine (countable_radial_potential_incidence A hA ha hell W E (padPhase b₀) (padPhase d) ?_).mono ?_
  · rwa [padPhase_eq]
  · intro t ht
    change PresentWithPotential A W (Class43.linkedPhase (b₀+t • d) 0 0) E at ht
    rw [← padPhase_eq,map_add,map_smul] at ht
    exact ht

theorem volume_transverse_potential_incidence_eq_zero_of_complex_witness (A : Field) (hA : BoundedField A)
    {a : ℝ} (ha : 0 < a) (hell : RealElliptic A a) (W : CellL2 →L[ℂ] CellL2)
    (E : ℝ) (z : Fin 3 → ℂ) (h₀ : z 0 = 0)
    (hz : Function.Injective (complexPencilWithPotential A hA E W z)) :
    volume {b : Fin 2 → ℝ | PresentWithPotential A W (Class43.linkedPhase b 0 0) E} = 0 :=
  volume_transverse_potential_incidence_eq_zero_of_omitted A hA ha hell W E
    (exists_real_transverse_omission_of_complex_witness A hA ha hell W E z h₀ hz)

/-- The transverse null-phase statement applies to any bounded lower
term when the constant principal matrix is block diagonal. -/
theorem volume_transverse_potential_incidence_eq_zero_of_constant_block
    (B : Fin 3 → Fin 3 → ℝ) (hB : ∀ i j, B i j = B j i) (hB₀ : 0 < B 0 0)
    (hblock : ∀ j, j ≠ 0 → B 0 j = 0)
    {a : ℝ} (ha : 0 < a) (hell : RealElliptic (constantTensor B hB).field a)
    (W : CellL2 →L[ℂ] CellL2) (E : ℝ) :
    volume {b : Fin 2 → ℝ |
      PresentWithPotential (constantTensor B hB).field W (Class43.linkedPhase b 0 0) E} = 0 := by
  obtain ⟨d,_,τ,_,h₀,hz⟩ := exists_complex_transverse_witness B hB hB₀ hblock a ha hell W E
    (axis := 1) (by decide)
  exact volume_transverse_potential_incidence_eq_zero_of_complex_witness
    (constantTensor B hB).field (constantTensor B hB).boundedField ha hell W E
    (constantThomasAxisPhase 1 d τ) h₀ hz

end PeriodicAcoustic.Class37
