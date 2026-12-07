import FlatBands.TorusEnergy

open Set
open scoped Topology

namespace FlatBands.TorusFibre

open FourierTorus

variable {n : ℕ} {X : Type*} [TopologicalSpace X]

private lemma shiftedBlochForm_zero (D : Coefficients n) (k : Fin n → ℝ)
    (j : Fin n) (M : ℝ) :
    shiftedBlochForm D k j M 0 = blochForm D k + (M : ℂ) • massForm := by
  rw [shiftedBlochForm_eq_affine]
  ext v u
  simp only [add_apply, smul_apply, smul_eq_mul, zero_mul, add_zero]

/-- A norm-continuous family of Bloch forms with a common potential shift has
a closed graph of weak eigenvalues at each fixed phase. -/
theorem isClosed_variableWeakEnergyGraph (D : X → Coefficients n)
    (k : Fin n → ℝ) (j : Fin n) (M : ℝ)
    (hM : ∀ x, commonMassShift (D x) = M)
    (hadm : ∀ x, (0 : ℝ) ∈ admissible (D x) j)
    (hform : Continuous (fun x => blochForm (D x) k)) :
    IsClosed {p : X × ℝ | p.2 ∈ weakEnergies (D p.1) k j 0} := by
  let q (x : X) := shiftedBlochForm (D x) k j M 0
  have hq : Continuous q := by
    letI : ContinuousAdd (Form n) := (inferInstance : IsTopologicalAddGroup (Form n)).toContinuousAdd
    simp only [q, shiftedBlochForm_zero]
    apply Continuous.add hform continuous_const
  let B (x : X) := Fibre.formOperator (q x)
  have hB : Continuous B := by
    have hbil : Continuous (fun x => InnerProductSpace.continuousLinearMapOfBilin (q x)) :=
      hq.const_clm_comp (InnerProductSpace.toDual ℂ (H1Torus n)).symm.toContinuousLinearEquiv.toContinuousLinearMap
    exact ContinuousLinearMap.adjoint.continuous.comp hbil
  have hunit (x : X) : IsUnit (B x) := by
    obtain ⟨a, ha, hco⟩ := exists_coercive_commonMassShift (D x) k j (hadm x)
    rw [hM x] at hco
    exact Fibre.isUnit_formOperator_of_coercive _ (shiftedBlochForm_hermitian (D x) k j M 0)
      ha hco
  have hinv : Continuous (fun x => Ring.inverse (B x)) := by
    rw [continuous_iff_continuousAt]
    intro x
    have h : AnalyticAt ℂ Ring.inverse (B x) := analyticAt_inverse (hunit x).unit
    exact h.continuousAt.comp hB.continuousAt
  let R (x : X) := fibreResolvent (D x) k j M 0
  have hR : Continuous R :=
    (hinv.clm_comp_const h1TorusToL2.adjoint).const_clm_comp h1TorusToL2
  have hgraph := Fibre.isClosed_resolventEnergyGraph R hR
    (fun x => isCompactOperator_fibreResolvent (D x) k j M 0) M
  convert hgraph using 1
  ext p
  simpa only [Set.mem_ofPred_eq, R, hM, Complex.ofReal_zero] using
    mem_weakEnergies_iff_resolvent (D p.1) k j 0 p.2 (hadm p.1)

end FlatBands.TorusFibre
