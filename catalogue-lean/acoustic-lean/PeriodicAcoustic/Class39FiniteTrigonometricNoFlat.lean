import PeriodicAcoustic.Class39RepetitionTrigTensor
import PeriodicAcoustic.Class39VariableTransverseRepetition

/-! The independent transverse example at any prescribed positive scale,
with only physical finite Fourier and positivity assumptions. -/

noncomputable section

open Filter Set UnitAddTorus
open scoped ContDiff Topology

namespace PeriodicAcoustic.Class39

open Class37 Class43

theorem HasFiniteCharacterExpansion.smooth_lift {d : Type*} [Fintype d] {f : UnitAddTorus d → ℂ}
    (hf : HasFiniteCharacterExpansion f) :
    ContDiff ℝ ∞ (fun y : d → ℝ => f (fun i => (y i : UnitAddCircle))) := by
  obtain ⟨S,a,ha⟩ := hf
  simp_rw [ha]
  refine ContDiff.sum fun n _ => contDiff_const.mul ?_
  simp only [mFourier,ContinuousMap.coe_mk,fourier_coe_apply]
  apply contDiff_prod
  intro i _
  exact Complex.contDiff_exp.comp
    ((contDiff_const.mul (Complex.ofRealCLM.contDiff.comp (contDiff_apply ℝ ℝ i))).div_const _)

/-- A positive finite Fourier axial profile and two independent positive
circle polynomials produce, at each prescribed positive transverse scale,
native finite Fourier tensors with no flat bands for all large repetition
degrees. The conclusion excludes flat bands at every energy at once. -/
theorem eventually_exists_trigTensor_independentRepetition_noFlatOn_univ
    (α : Cell → ℝ) (a : Fin 2 → UnitAddCircle → ℝ) {c : ℝ} (hc : 0 < c)
    (hα : HasFiniteCharacterExpansion (fun x => (α x : ℂ))) (hαpos : ∀ x, 0 < α x)
    (ha : ∀ i, HasFiniteCharacterExpansion (fun x : UnitAddTorus (Fin 1) => (a i (x 0) : ℂ)))
    (hapos : ∀ i t, 0 < a i t) :
    ∀ᶠ r : ℕ in atTop, ∃ T : TrigTensor,
      T.field = stationaryField (α ∘ transverseCoverCell r)
        (independentTransverseConductivity (fun i t => c * a i t)) 0 ∧ NoFlatOn T.field univ := by
  let a' (i : Fin 2) (t : UnitAddCircle) := c * a i t
  have ha' (i : Fin 2) : HasFiniteCharacterExpansion (fun x : UnitAddTorus (Fin 1) => (a' i (x 0) : ℂ)) := by
    simpa only [a',Complex.ofReal_mul] using (ha i).const_mul (c : ℂ)
  have hs (i : Fin 2) : ContDiff ℝ ∞ (fun t : ℝ => a' i (t : UnitAddCircle)) := by
    have hs' := (ha' i).smooth_lift.comp (contDiff_pi.mpr (fun _ : Fin 1 => contDiff_id))
    exact Complex.reCLM.contDiff.comp hs'
  have hαs : SmoothPeriodicScalar (fun x => (α x : ℂ)) := hα.smooth_lift
  have hp (i : Fin 2) (t : UnitAddCircle) : 0 < a' i t := mul_pos hc (hapos i t)
  filter_upwards [eventually_ge_atTop (1 : ℕ),
    eventually_noFlatOn_univ_of_independent_transverse_repetition a' hs hp α hαs hαpos] with r hr hNoFlat
  obtain ⟨T,hT⟩ := exists_trigTensor_independentRepetition α a' hα ha' hr
  refine ⟨T,hT,?_⟩
  rw [hT]
  exact hNoFlat

end PeriodicAcoustic.Class39
