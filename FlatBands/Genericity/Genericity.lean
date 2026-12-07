import FlatBands.Genericity.GenericTopology
import FlatBands.Genericity.VariableGraph
import FlatBands.Genericity.CoefficientShifts
import FlatBands.IdentityTheorem

open Set

namespace FlatBands.TorusFibre
open FourierTorus

variable {n : ℕ} {X : Type*} [TopologicalSpace X]

/-- Coefficients with no single energy in every real Bloch fibre, at fixed potential. -/
def physicalNoFlat (j : Fin n) (V : RealPotential n) (field : X → SymField n) : Set X :=
  {x | ¬ ∃ E : ℝ, ∀ k : Fin n → ℝ, E ∈ weakEnergies (ofField V (field x)) k j 0}

private theorem zero_admissible_of_identity {D : Coefficients n} (j : Fin n)
    (h : (0 : ℝ) ∈ identityAdmissible D) : (0 : ℝ) ∈ admissible D j := by
  obtain ⟨a, ha, he⟩ := h
  exact ⟨a, ha, by simpa only [sub_zero] using (identityElliptic_iff_elliptic_base D j 0 a).mp he⟩

theorem weakEnergies_zero_eq_blochForm (D : Coefficients n) (k : Fin n → ℝ) (j : Fin n) :
    weakEnergies D k j 0 = weakEnergiesOfForm (blochForm D k) := by
  simp [weakEnergies, weakEnergiesOfForm, shiftedBlochForm_eq_affine]

/-- Coefficient families may use a stronger topology. The geometric hypotheses
only concern continuity of the coefficient map and small scalar shifts through
a dense subset. Spectral closedness and countability are proved internally. -/
theorem generic_noFlat_of_field_lines (j : Fin n) (V : RealPotential n)
    (field : X → SymField n) (hc : Continuous field)
    (ha : ∀ x, 0 ∈ identityAdmissible (ofField V (field x)))
    {S : Set X} (hS : Dense S)
    (lines : ∀ x ∈ S, ∃ (line : ℝ → X) (r : ℝ), line 0 = x ∧
      ContinuousAt line 0 ∧ 0 < r ∧ ∀ s ∈ Ioo 0 r, field (line s) = shiftField (field x) s) :
    Dense (physicalNoFlat j V field) ∧ IsGδ (physicalNoFlat j V field) := by
  let D (x : X) := ofField V (field x)
  let energy (x : X) (k : Fin n → ℝ) (E : ℝ) := E ∈ weakEnergies (D x) k j 0
  have graphs (k : Fin n → ℝ) : IsClosed {p : X × ℝ | energy p.1 k p.2} :=
    isClosed_variableWeakEnergyGraph D k j ((‖V.val‖₊ : ℝ) + 1) (fun _ => rfl)
      (fun x => zero_admissible_of_identity j (ha x)) ((continuous_blochForm_ofField V k).comp hc)
  refine ⟨GenericTopology.dense_no_flat_of_dense_lines energy hS ?_,
    GenericTopology.isGδ_no_flat energy graphs⟩
  intro x hx
  obtain ⟨line, r, hz, hline, hr, heq⟩ := lines x hx
  refine ⟨line, r, hz, hline, hr, ?_⟩
  apply (identity_perturbation_theorem (D x) j).2.2.2.mono
  rintro s ⟨hs, E, hE⟩
  refine ⟨(s, E), ⟨identityAdmissible_isUpperSet (D x) hs.1.le (ha x), ?_⟩, rfl⟩
  intro k
  have hk := hE k
  change E ∈ weakEnergies (ofField V (field (line s))) k j 0 at hk
  rwa [weakEnergies_zero_eq_blochForm, heq s hs, blochForm_shiftField] at hk

/-- The open ellipticity cone of real symmetric, essentially bounded tensor fields
with its entrywise L∞ norm topology. -/
abbrev EllipticFields (n : ℕ) (V : RealPotential n) :=
  {A : SymField n // (0 : ℝ) ∈ identityAdmissible (ofField V A)}

/-- Generic absence of flat bands in the actual L∞ coefficient space. -/
theorem generic_noFlat_Linfty (j : Fin n) (V : RealPotential n) :
    Dense (physicalNoFlat j V (Subtype.val : EllipticFields n V → SymField n)) ∧
    IsGδ (physicalNoFlat j V (Subtype.val : EllipticFields n V → SymField n)) := by
  apply generic_noFlat_of_field_lines j V Subtype.val continuous_subtype_val
    (fun x => x.property) (S := Set.univ) dense_univ
  intro x _
  let line : ℝ → EllipticFields n V := fun s =>
    ⟨shiftField x.val (max s 0), (identityAdmissible_shiftField V x.val (max s 0)).2
      (identityAdmissible_isUpperSet _ (le_max_right s 0) x.property)⟩
  have hline : Continuous line :=
    ((continuous_shiftField x.val).comp (continuous_id.max continuous_const)).subtype_mk _
  refine ⟨line, 1, ?_, hline.continuousAt, zero_lt_one, ?_⟩
  · apply Subtype.ext
    simp [line]
  · intro s hs
    change shiftField x.val (max s 0) = _
    rw [max_eq_left hs.1.le]

end FlatBands.TorusFibre
