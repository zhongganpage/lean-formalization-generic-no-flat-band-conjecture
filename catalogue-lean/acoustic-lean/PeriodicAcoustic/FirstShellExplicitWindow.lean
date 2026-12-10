import PeriodicAcoustic.FirstShellGram
import PeriodicAcoustic.FirstShellQuantitative
import PeriodicAcoustic.FirstShellGainRoot
import PeriodicAcoustic.FieldAERepresentative

/-! The explicit first periodic shell bound from the quantitative argument,
with the Gram value and the smaller root both identified exactly. -/

noncomputable section

open Set MeasureTheory UnitAddTorus
open scoped BigOperators

namespace PeriodicAcoustic

attribute [local instance] circleHaarMeasureSpace

/-- The least Gram eigenvalue is nonnegative and cannot exceed
`4π²` times the material ceiling. -/
theorem firstShellGramFloor_bounds (D : Field) (hD : BoundedField D)
    (hs : ∀ x i j, D x i j = D x j i) (hell : RealElliptic D 0) {M : ℝ}
    (hupper : ∀ x (z : Phase), (∑ i, ∑ j, D x i j * (z i*z j)) ≤ M*∑ i, z i^2) :
    0 ≤ firstShellGramFloor D ∧ firstShellGramFloor D ≤ M*(4*Real.pi^2) := by
  obtain ⟨u,hu,hsu,hfloor⟩ := firstShellGramFloor_attained D hD hs
  have hkin : kinetic 0 (mFourierCoeff u.val) = (4*Real.pi^2) := by
    have hw (n : Index) (hn : mFourierCoeff u.val n ≠ 0) :
        modeWeight 0 n = 4*Real.pi^2 :=
      (mem_firstPeriodicShellModes_iff n).mp (by
        by_contra hnS
        exact hn (hsu n hnS))
    have h := (kinetic_eq_iff_modeWeight_on_nonzero 0 u (4*Real.pi^2)
      (Or.inl (fun n hn => (hw n hn).le))).mpr hw
    simpa only [hu,one_pow,mul_one] using h
  constructor
  · have h := weakForm_floor hD hell u
    simpa only [zero_mul,hfloor] using h
  · have h := weakForm_ceiling hD hupper u
    simpa only [hfloor,hkin] using h

/-- The lower bound for the actual first periodic eigenvalue, with the
least excess Gram eigenvalue inserted in the explicit smaller root. -/
theorem periodicRayleighThreshold_firstShell_explicit (D : Field) (hD : BoundedField D)
    (hs : ∀ x i j, D x i j = D x j i) (hell : RealElliptic D 0)
    {a M : ℝ} (ha : 0 < a) (hM : 0 ≤ M)
    (hupper : ∀ x (z : Phase), (∑ i, ∑ j, D x i j * (z i*z j)) ≤ M*∑ i, z i^2) :
    4*Real.pi^2*a+firstShellGainRoot a M (firstShellGramFloor D) ≤
      periodicRayleighThreshold (affineField D identityField a) := by
  let δ := firstShellGramFloor D
  let t := firstShellGainRoot a M δ
  obtain ⟨hδ,hδM⟩ := firstShellGramFloor_bounds D hD hs hell hupper
  have hDGram := firstShellGramFloor_le_weakForm D hD hs
  by_cases hδ₀ : firstShellGramFloor D = 0
  · rw [hδ₀,firstShellGainRoot_zero ha.le hM,add_zero]
    exact periodicRayleighThreshold_floor ha.le
      (affineField_bounded D identityField hD identityField_bounded a)
      (affineIdentity_realElliptic D hell a)
  · have hδpos : 0 < δ := lt_of_le_of_ne hδ (Ne.symm hδ₀)
    have hMpos : 0 < M := by
      by_contra! hm
      have hm₀ := le_antisymm hm hM
      rw [hm₀,zero_mul] at hδM
      exact (not_lt_of_ge hδM) hδpos
    have ⟨ht₀,ht₁⟩ := firstShellGainRoot_pos_lt ha hMpos hδpos
    have hratio :
        t ≤ (a/2-t/(2*(4*Real.pi^2)))*δ/(a/2-t/(2*(4*Real.pi^2))+M) := by
      have hp : 0 < 4*Real.pi^2 := by positivity
      have hc : 0 < a/2-t/(2*(4*Real.pi^2)) := by
        apply sub_pos.mpr
        apply (div_lt_iff₀ (by positivity)).mpr
        have hcalc : (a/2)*(2*(4*Real.pi^2)) = 4*Real.pi^2*a := by ring
        rwa [hcalc]
      apply (le_div_iff₀ (add_pos_of_pos_of_nonneg hc hM)).mpr
      have hidentity := firstShellGainRoot_gain_identity ha hMpos hδpos
      rw [mul_comm]
      exact hidentity.le
    exact periodicRayleighThreshold_firstShell_lowerBound D hD hell ha hM hupper
      hDGram ht₀.le ht₁ hratio

/-- The explicit interval below the first-shell bound contains no flat
energy. The right endpoint is open. -/
theorem noFlatOn_firstShell_explicit (D : Field) (hD : BoundedField D)
    (hs : ∀ x i j, D x i j = D x j i) (hell : RealElliptic D 0)
    {a M : ℝ} (ha : 0 < a) (hM : 0 ≤ M)
    (hupper : ∀ x (z : Phase), (∑ i, ∑ j, D x i j * (z i*z j)) ≤ M*∑ i, z i^2) :
    NoFlatOn (affineField D identityField a)
      (Ico 0 (4*Real.pi^2*a+firstShellGainRoot a M (firstShellGramFloor D))) := by
  have hthreshold := periodicRayleighThreshold_firstShell_explicit D hD hs hell ha hM hupper
  have hlow := periodicRayleigh_noFlatOn (affineField D identityField a) a ha
    (affineField_bounded D identityField hD identityField_bounded a)
    (affineIdentity_realElliptic D hell a)
  intro E hE
  exact hlow E (hE.2.trans_le hthreshold)

/-- The actual first positive periodic eigenvalue exceeds the universal
floor exactly when the first-shell Gram matrix has positive least eigenvalue. -/
theorem periodicRayleighThreshold_strict_iff_firstShellGramFloor_pos
    (D : Field) (hD : BoundedField D) (hs : ∀ x i j, D x i j = D x j i)
    (hell : RealElliptic D 0) {a : ℝ} (ha : 0 < a) :
    4*Real.pi^2*a < periodicRayleighThreshold (affineField D identityField a) ↔
      0 < firstShellGramFloor D := by
  rw [periodicRayleighThreshold_strict_above_free_iff _ ha
    (affineField_bounded D identityField hD identityField_bounded a)
    (affineIdentity_realElliptic D hell a)]
  constructor
  · intro h
    obtain ⟨u,hu,hsu,he⟩ := firstShellGramFloor_attained D hD hs
    have hne : u.val ≠ 0 := norm_ne_zero_iff.mp (hu.trans_ne one_ne_zero)
    have hp := h u hne hsu
    rwa [weakForm_affineIdentity_energy D hD, he, lt_add_iff_pos_left] at hp
  · intro hp u hu hsu
    have hn : 0 < ‖u.val‖^2 := sq_pos_of_pos (norm_pos_iff.mpr hu)
    have hq := (mul_pos hp hn).trans_le (firstShellGramFloor_le_weakForm D hD hs u hsu)
    rwa [weakForm_affineIdentity_energy D hD, lt_add_iff_pos_left]

/-- The same explicit window uses essential material bounds. A common
full-measure matrix constraint admits a pointwise representative, and
the matrix Gram entries and the weak fibres are invariant under the change. -/
theorem noFlatOn_firstShell_explicit_ae (D : Field) (hD : BoundedField D)
    {a M : ℝ} (ha : 0 < a) (hM : 0 ≤ M)
    (hmaterial : ∀ᵐ x : Cell ∂volume, (∀ i j, D x i j = D x j i) ∧
      ∀ z : Phase, 0 ≤ (∑ i, ∑ j, D x i j * (z i*z j)) ∧
        (∑ i, ∑ j, D x i j * (z i*z j)) ≤ M*∑ i, z i^2) :
    NoFlatOn (affineField D identityField a)
      (Ico 0 (4*Real.pi^2*a+firstShellGainRoot a M (firstShellGramFloor D))) := by
  let constraint (B : Fin 3 → Fin 3 → ℝ) := (∀ i j, B i j = B j i) ∧
    ∀ z : Phase, 0 ≤ (∑ i, ∑ j, B i j * (z i*z j)) ∧
      (∑ i, ∑ j, B i j * (z i*z j)) ≤ M*∑ i, z i^2
  obtain ⟨P,hDP,hP,hpoint⟩ := hD.exists_pointwise_representative constraint hmaterial
  have hf : firstShellGram P = firstShellGram D := by
    apply Matrix.ext
    intro m n
    exact weakForm_congr_ae hDP.symm _ _
  have hδ : firstShellGramFloor P = firstShellGramFloor D := by
    have he : firstShellGramEnergy P = firstShellGramEnergy D := by
      funext z
      simp only [firstShellGramEnergy,hf]
    simp only [firstShellGramFloor,he]
  have hno := noFlatOn_firstShell_explicit P hP (fun x => (hpoint x).1)
    (fun x z => by simpa only [zero_mul] using ((hpoint x).2 z).1) ha hM
    (fun x z => ((hpoint x).2 z).2)
  rw [hδ] at hno
  have hfields : affineField D identityField a =ᵐ[volume] affineField P identityField a :=
    affineField_congr_ae hDP Filter.EventuallyEq.rfl a
  intro E hE
  obtain ⟨k,hk⟩ := hno E hE
  exact ⟨k,fun h => hk ((present_congr_ae hfields k E).mp h)⟩

end PeriodicAcoustic
