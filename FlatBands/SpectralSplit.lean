import FlatBands.AnalyticBranches
import FlatBands.SpectralCluster

/-!
# Analytic proper spectral splits in finite dimension

At a non-scalar self-adjoint operator there are two distinct real eigenvalues.
Enclosing one of them while excluding the other gives a proper analytic
projection and a proper analytic complementary projection.
-/

open Metric Module.End TopologicalSpace

namespace FlatBands

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [CompleteSpace H] [FiniteDimensional ℂ H]

omit [CompleteSpace H] in
private theorem compact_finiteDimensional_operator (A : H →L[ℂ] H) :
    IsCompactOperator A := by
  have hid : IsCompactOperator (id : H → H) :=
    (isCompactOperator_id_iff_finiteDimensional (𝕜 := ℂ)).2 inferInstance
  exact hid.comp_clm A

/-- A non-scalar finite-dimensional self-adjoint operator has two distinct
real eigenvalues, with the first eigenvalue nonzero. -/
theorem exists_distinct_real_eigenvalues_of_nonscalar
    {A : H →L[ℂ] H} (hS : IsSelfAdjoint A)
    (hns : ∀ x : ℝ, A ≠ x • (1 : H →L[ℂ] H)) :
    ∃ μ ν : ℝ, μ ≠ 0 ∧ μ ≠ ν ∧
      HasEigenvalue A.toLinearMap (μ : ℂ) ∧ HasEigenvalue A.toLinearMap (ν : ℂ) := by
  classical
  have hK := compact_finiteDimensional_operator A
  have h₁ : ∃ μ : ℂ, μ ≠ 0 ∧ HasEigenvalue A.toLinearMap μ := by
    by_contra h
    have hz : A = 0 :=
      (ContinuousLinearMap.eq_zero_of_forall_hasEigenvalue_eq_zero hK hS.isSymmetric).1
        (fun μ hμ => by_contra fun hne => h ⟨μ, hne, hμ⟩)
    exact hns 0 (by simpa using hz)
  obtain ⟨μ, hμ0, hμ⟩ := h₁
  have hμr : (μ.re : ℂ) = μ :=
    Complex.conj_eq_iff_re.mp (hS.isSymmetric.conj_eigenvalue_eq_self hμ)
  have h₂ : ∃ ν : ℂ, ν ≠ μ ∧ HasEigenvalue A.toLinearMap ν := by
    by_contra h
    have hall (ν : ℂ) (hν : HasEigenvalue A.toLinearMap ν) : ν = μ := by
      by_contra hne
      exact h ⟨ν, hne, hν⟩
    have hs : (⨆ ν, eigenspace A.toLinearMap ν) = eigenspace A.toLinearMap μ := by
      refine le_antisymm (iSup_le ?_) (le_iSup (fun ν => eigenspace A.toLinearMap ν) μ)
      intro ν
      by_cases hν : HasEigenvalue A.toLinearMap ν
      · rw [hall ν hν]
      · have hbot : eigenspace A.toLinearMap ν = ⊥ :=
          not_ne_iff.mp (fun hh => hν (hasEigenvalue_iff.mpr hh))
        rw [hbot]
        exact bot_le
    have horth := ContinuousLinearMap.orthogonalComplement_iSup_eigenspaces_eq_bot
      hK hS.isSymmetric
    rw [hs] at horth
    have htop : eigenspace A.toLinearMap μ = ⊤ := Submodule.orthogonal_eq_bot_iff.mp horth
    refine hns μ.re ?_
    ext u
    have hu : u ∈ eigenspace A.toLinearMap μ := htop ▸ Submodule.mem_top
    have hu' : A u = μ • u := mem_eigenspace_iff.mp hu
    change A u = (μ.re : ℂ) • u
    rw [hu', hμr]
  obtain ⟨ν, hνμ, hν⟩ := h₂
  have hνr : (ν.re : ℂ) = ν :=
    Complex.conj_eq_iff_re.mp (hS.isSymmetric.conj_eigenvalue_eq_self hν)
  refine ⟨μ.re, ν.re, ?_, ?_, hμr.symm ▸ hμ, hνr.symm ▸ hν⟩
  · intro h
    exact hμ0 (by rw [← hμr, h, Complex.ofReal_zero])
  · intro h
    exact hνμ (by rw [← hνr, ← hμr, h])

/-- A non-scalar central operator allows a proper analytic spectral split.
Both complementary ranges have positive dimension at the base. -/
theorem exists_analytic_nontrivial_projection
    {A : ℝ → H →L[ℂ] H} {a : ℝ}
    (hA : AnalyticAt ℝ A a) (hS : ∀ᶠ t in nhds a, IsSelfAdjoint (A t))
    (hns : ∀ x : ℝ, A a ≠ x • (1 : H →L[ℂ] H)) :
    ∃ P : ℝ → H →L[ℂ] H, AnalyticAt ℝ P a ∧
      (∀ᶠ t in nhds a, IsIdempotentElem (P t) ∧ Commute (P t) (A t)) ∧
      (∀ᶠ t in nhds a, IsSelfAdjoint (P t)) ∧
      (0 < Module.finrank ℂ (P a).range ∧
        Module.finrank ℂ (P a).range < Module.finrank ℂ H) ∧
      (0 < Module.finrank ℂ (1 - P a).range ∧
        Module.finrank ℂ (1 - P a).range < Module.finrank ℂ H) := by
  obtain ⟨μ, ν, hμ0, hμν, hμ, hν⟩ := exists_distinct_real_eigenvalues_of_nonscalar
    hS.self_of_nhds hns
  let μc : ℂ := μ
  let νc : ℂ := ν
  have hμ0c : μc ≠ 0 := by
    change (μ : ℂ) ≠ 0
    exact_mod_cast hμ0
  have hνμc : νc ≠ μc := by
    change (ν : ℂ) ≠ (μ : ℂ)
    exact_mod_cast hμν.symm
  have hK : ∀ᶠ t in nhds a, IsCompactOperator (A t) :=
    Filter.Eventually.of_forall (fun t => compact_finiteDimensional_operator (A t))
  let _ : SecondCountableTopology H :=
    (Module.finBasis ℂ H).equivFunL.toHomeomorph.secondCountableTopology
  let C := localSpectralClusterWithin hA hK (hS.mono fun _ hs => hs.isSymmetric)
    hμ0c (dist_pos.mpr hνμc)
  let P := C.val.projection
  let Q : H →L[ℂ] H := 1 - P a
  have hP := C.val.eventually_projection
  have hPa := hP.self_of_nhds
  obtain ⟨u, hu, hu0⟩ := hμ.exists_hasEigenvector
  obtain ⟨v, hv, hv0⟩ := hν.exists_hasEigenvector
  have hPu : P a u = u := hPa.2.2.2.2 μc
    (mem_ball_self C.val.radius_pos) u (mem_eigenspace_iff.mp hu)
  have hPv : P a v = 0 := C.val.eventually_outside_eigenvector.self_of_nhds νc
    C.property v (mem_eigenspace_iff.mp hv)
  have hQu : Q u = 0 := by change u - P a u = 0; rw [hPu, sub_self]
  have hQv : Q v = v := by change v - P a v = v; rw [hPv, sub_zero]
  have hPne : P a ≠ 1 := by
    intro he
    apply hv0
    rw [he] at hPv
    exact hPv
  have hQne : Q ≠ 1 := by
    intro he
    apply hu0
    rw [he] at hQu
    exact hQu
  refine ⟨P, C.val.analyticAt_projection, hP.mono (fun _ ht => ⟨ht.1, ht.2.1⟩),
    C.val.eventually_isSelfAdjoint, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · exact Module.finrank_pos_iff_exists_ne_zero.mpr
      ⟨⟨u, ⟨u, hPu⟩⟩, fun he => hu0 (congrArg Subtype.val he)⟩
  · exact finrank_projection_range_lt_of_ne_one (P a)
      (fun x => congrArg (fun T : H →L[ℂ] H => T x) hPa.1) hPne
  · exact Module.finrank_pos_iff_exists_ne_zero.mpr
      ⟨⟨v, ⟨v, hQv⟩⟩, fun he => hv0 (congrArg Subtype.val he)⟩
  · exact finrank_projection_range_lt_of_ne_one Q
      (fun x => congrArg (fun T : H →L[ℂ] H => T x) hPa.1.one_sub) hQne

/-- An analytic non-scalar germ admits a projection giving a strict dimension
drop on both parts of the splitting. -/
theorem exists_analytic_proper_projection
    {A : ℝ → H →L[ℂ] H} {a : ℝ}
    (hA : AnalyticAt ℝ A a) (hS : ∀ᶠ t in nhds a, IsSelfAdjoint (A t))
    (hns : ∀ x : ℝ, A a ≠ x • (1 : H →L[ℂ] H)) :
    ∃ P : ℝ → H →L[ℂ] H, AnalyticAt ℝ P a ∧
      (∀ᶠ t in nhds a, IsIdempotentElem (P t) ∧ Commute (P t) (A t)) ∧
      Module.finrank ℂ (P a).range < Module.finrank ℂ H ∧
      Module.finrank ℂ (1 - P a).range < Module.finrank ℂ H := by
  obtain ⟨P, hP, hproj, _, hl, hr⟩ := exists_analytic_nontrivial_projection hA hS hns
  exact ⟨P, hP, hproj, hl.2, hr.2⟩

end FlatBands
