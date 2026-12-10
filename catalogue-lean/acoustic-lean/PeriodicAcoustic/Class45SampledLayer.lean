import PeriodicAcoustic.Class45OriginalWinding
import PeriodicAcoustic.Class41LayeredAxialOptical
import PeriodicAcoustic.Class45AxialBudget

/-! Uniform axial reference bounds for the sampled last layer. -/

noncomputable section

open Function Set Topology UnitAddTorus
open scoped ContDiff

namespace PeriodicAcoustic.Class45

open Class37 Class39 Class43

/-- The scalar reference multiplier carried by the last layer. -/
def sampledLastLayer (a₁ : TransverseCell → ℝ) (M : ℕ) (x : Cell) : ℝ :=
  a₁ ![x 2,M • x 2]

theorem sampledLastLayer_transverse (a₁ : TransverseCell → ℝ) (M : ℕ) :
    TransverseFunction (sampledLastLayer a₁ M) := by
  intro x y h
  simp only [sampledLastLayer,h 2 (by decide)]

theorem sampledLastLayer_smooth (a₁ : TransverseCell → ℝ)
    (ha₁ : ContDiff ℝ ∞ (a₁ ∘ transverseTorusProjection)) (M : ℕ) :
    SmoothPeriodicScalar (fun x => (sampledLastLayer a₁ M x : ℂ)) := by
  let P (y : Phase) : TransversePhase := ![y 2,(M : ℝ)*y 2]
  have hP : ContDiff ℝ ∞ P := by
    apply contDiff_pi.mpr
    intro i
    fin_cases i
    · exact contDiff_apply ℝ ℝ (2 : Fin 3)
    · exact contDiff_const.mul (contDiff_apply ℝ ℝ (2 : Fin 3))
  have h (y : Phase) : ![(torusProjection y) 2,M • (torusProjection y) 2] =
      transverseTorusProjection (P y) := by
    funext i
    fin_cases i
    · rfl
    · change M • (y 2 : UnitAddCircle) = (((M : ℝ)*y 2 : ℝ) : UnitAddCircle)
      rw [← nsmul_eq_mul,AddCircle.coe_nsmul]
  change ContDiff ℝ ∞ (fun y : Phase => (a₁ (![(torusProjection y) 2,M • (torusProjection y) 2]) : ℂ))
  simp_rw [h]
  exact Complex.ofRealCLM.contDiff.comp (ha₁.comp hP)

private theorem realCoordinateDeriv_zero_of_transverse {u : Cell → ℝ}
    (hu : TransverseFunction u) : realCoordinateDeriv 0 u = 0 := by
  funext x
  have huLine : (fun t : ℝ => u (x+coordinateShift 0 t)) = fun _ => u x := by
    funext t
    apply hu
    intro j hj
    simp [coordinateShift,Pi.single_eq_of_ne hj]
  simp [realCoordinateDeriv,huLine]

/-- A bound on the layer values is also an axial derivative bound at
every order. All positive-order derivatives vanish. -/
theorem axialDerivativesBounded_of_transverse {u : Cell → ℝ} {R : ℝ}
    (hu : TransverseFunction u) (hR : 0 ≤ R) (hbound : ∀ x, |u x| ≤ R) (K : ℕ) :
    AxialDerivativesBounded K R u := by
  intro j _ x
  cases j with
  | zero => exact hbound x
  | succ j =>
    have hZero : IsFixedPt (realCoordinateDeriv 0) (0 : Cell → ℝ) :=
      realCoordinateDeriv_zero_of_transverse (by intro x y h; rfl)
    rw [Function.iterate_succ_apply,realCoordinateDeriv_zero_of_transverse hu,
      (hZero.iterate j).eq,Pi.zero_apply,abs_zero]
    exact hR

/-- The common bounds for the scalar reference persist for every last
winding rate and at every axial derivative order. -/
theorem sampledLastLayer_referenceBounds (a₁ : TransverseCell → ℝ)
    {κ m R : ℝ} (hκ : 0 < κ) (hR : 0 ≤ R)
    (ha₁ : ∀ y, m ≤ a₁ y ∧ |a₁ y| ≤ R) (M K : ℕ) :
    let α : Cell → ℝ := κ • sampledLastLayer a₁ M
    (∀ x, κ*m ≤ α x) ∧ AxialDerivativesBounded K (κ*R) α := by
  dsimp only
  constructor
  · intro x
    exact mul_le_mul_of_nonneg_left (ha₁ _).1 hκ.le
  · refine axialDerivativesBounded_of_transverse
      (fun x y h => congrArg (κ*·) (sampledLastLayer_transverse a₁ M x y h))
      (mul_nonneg hκ.le hR) (fun x => ?_) K
    change |κ*sampledLastLayer a₁ M x| ≤ κ*R
    rw [abs_mul,abs_of_pos hκ]
    exact mul_le_mul_of_nonneg_left (ha₁ _).2 hκ.le


/-- Compactness gives a common strictly positive minimum and upper
bound for all samples of the last layer. -/
theorem exists_sampledLastLayer_bounds (a₁ : TransverseCell → ℝ)
    (ha₁ : ContDiff ℝ ∞ (a₁ ∘ transverseTorusProjection)) (hpos : ∀ y, 0 < a₁ y) :
    ∃ m > 0, ∃ R ≥ 0, ∀ M x, m ≤ sampledLastLayer a₁ M x ∧ |sampledLastLayer a₁ M x| ≤ R := by
  have hQ : IsQuotientMap transverseTorusProjection := by
    have h : ∀ _ : Fin 2, IsOpenQuotientMap (fun x : ℝ => (x : UnitAddCircle)) :=
      fun _ => QuotientAddGroup.isOpenQuotientMap_mk
    exact (IsOpenQuotientMap.piMap h).isQuotientMap
  have hc : Continuous a₁ := hQ.continuous_iff.mpr ha₁.continuous
  obtain ⟨y,_,hy⟩ := isCompact_univ.exists_isMinOn
    (univ_nonempty : (univ : Set TransverseCell).Nonempty) hc.continuousOn
  obtain ⟨z,_,hz⟩ := isCompact_univ.exists_isMaxOn
    (univ_nonempty : (univ : Set TransverseCell).Nonempty) hc.continuousOn
  refine ⟨a₁ y,hpos y,a₁ z,(hpos z).le,fun M x => ⟨hy (mem_univ _),?_⟩⟩
  rw [sampledLastLayer,abs_of_pos (hpos _)]
  exact hz (mem_univ _)

/-- Each compensated sample of a smooth five-torus symbol gives a
smooth physical coefficient. -/
theorem compensatedWinding_smooth {β : TransverseFastCell → ℝ}
    (hβ : ContDiff ℝ ∞ (β ∘ transverseFastProjection)) (N M : ℕ) (k : ℤ) :
    SmoothPeriodicScalar (fun x => (β (compensatedFastPoint N M k x) : ℂ)) := by
  let P (y : Phase) : (Fin 2 ⊕ Fin 3) → ℝ :=
    Sum.elim (![ (N : ℝ)*y 1+(k : ℝ)*y 2,(M : ℝ)*y 2]) y
  have hP : ContDiff ℝ ∞ P := by
    apply contDiff_pi.mpr
    intro i
    cases i with
    | inl j =>
      fin_cases j
      · exact (contDiff_const.mul (contDiff_apply ℝ ℝ (1 : Fin 3))).add
          (contDiff_const.mul (contDiff_apply ℝ ℝ (2 : Fin 3)))
      · exact contDiff_const.mul (contDiff_apply ℝ ℝ (2 : Fin 3))
    | inr j => exact contDiff_apply ℝ ℝ j
  have h (y : Phase) : compensatedFastPoint N M k (torusProjection y) =
      transverseFastProjection (P y) := by
    funext i
    cases i with
    | inl j =>
      fin_cases j
      · change N • (y 1 : UnitAddCircle)+k • (y 2 : UnitAddCircle) =
          (((N : ℝ)*y 1+(k : ℝ)*y 2 : ℝ) : UnitAddCircle)
        rw [AddCircle.coe_add,← nsmul_eq_mul,AddCircle.coe_nsmul,← zsmul_eq_mul,AddCircle.coe_zsmul]
      · change M • (y 2 : UnitAddCircle) = (((M : ℝ)*y 2 : ℝ) : UnitAddCircle)
        rw [← nsmul_eq_mul,AddCircle.coe_nsmul]
    | inr j => rfl
  change ContDiff ℝ ∞ (fun y : Phase =>
    (β (compensatedFastPoint N M k (torusProjection y)) : ℂ))
  simp_rw [h]
  exact Complex.ofRealCLM.contDiff.comp (hβ.comp hP)

/-- The sampled layer and fast symbol give the separated scalar used
in the optical normalization. -/
theorem tiltedCompensatedAxialProfile_eq_separated
    {a₀ : ℝ → ℝ} (hper : Periodic a₀ 1)
    (a₁ : TransverseCell → ℝ) (β : TransverseFastCell → ℝ) (N M : ℕ) (k : ℤ) (p : Cell → ℝ) :
    tiltedCompensatedAxialProfile hper.lift a₁ β N M k p =
      sampledLastLayer a₁ M * axialProfile a₀ +
        (fun x => β (compensatedFastPoint N M k x)) + p := by
  funext x
  obtain ⟨y,rfl⟩ := torusProjection_quotient.surjective x
  unfold tiltedCompensatedAxialProfile
  simp only [Pi.add_apply,Pi.mul_apply,axialProfile_lift a₀ hper,sampledLastLayer]
  change a₀ (y 0)*a₁ _ + _ + _ = a₁ _ * a₀ (y 0) + _ + _
  ring


/-- The exact source coefficient and its half-density correction have
the same sampled last-layer factor. -/
theorem fixedAxialOptical_sampledLastLayer_split
    (a₀ : ℝ → ℝ) (ha₀ : ContDiff ℝ ∞ a₀) (hper : Periodic a₀ 1) (hpos : ∀ t, 0 < a₀ t)
    (a₁ : TransverseCell → ℝ) (ha₁ : ContDiff ℝ ∞ (a₁ ∘ transverseTorusProjection))
    (β : TransverseFastCell → ℝ) (hβ : ContDiff ℝ ∞ (β ∘ transverseFastProjection))
    (N M : ℕ) (k : ℤ) :
    let Ch := fixedAxialOpticalDisplacement a₀ ha₀ hper hpos
    let J := axialProfile (opticalJacobian a₀ (fun _ => 1))
    let κ := 1/opticalLength a₀ (fun _ => 1)^2
    let f := axialOpticalHalfDensity Ch.ψ J
    let W := axialDensityCorrection (fun _ => κ) f
    let d := axialOpticalTransportedProfile Ch.ψ J (fun x => β (compensatedFastPoint N M k x))
    let U := axialDensityCorrection d f
    let a := axialOpticalTransportedProfile Ch.ψ J
      (tiltedCompensatedAxialProfile hper.lift a₁ β N M k 0)
    DependsOnlyOnAxial W ∧ ∀ x,
      a x = κ*a₁ ![x 2,M • x 2]+d x ∧
      axialDensityCorrection a f x = a₁ ![x 2,M • x 2]*W x+U x := by
  dsimp only
  rw [tiltedCompensatedAxialProfile_eq_separated,add_zero]
  exact Class41.fixedAxialOptical_separated_profile_and_correction a₀ ha₀ hper hpos
    (sampledLastLayer a₁ M) (fun x => β (compensatedFastPoint N M k x))
    (sampledLastLayer_transverse a₁ M) (sampledLastLayer_smooth a₁ ha₁ M)
    (compensatedWinding_smooth hβ N M k)

end PeriodicAcoustic.Class45

