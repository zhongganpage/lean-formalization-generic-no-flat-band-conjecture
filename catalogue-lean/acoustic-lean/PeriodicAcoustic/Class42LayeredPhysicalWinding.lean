import PeriodicAcoustic.Class42OneFastPhysicalTransfer
import PeriodicAcoustic.Class39ConstantTransverseSmallError
import PeriodicAcoustic.Class37LayeredNoFlat

/-! Original-coordinate physical preparation of the layered Class 42
slow profile and one-fast winding, with only an eventual axial floor. -/

noncomputable section

open Filter Function MeasureTheory Set UnitAddTorus
open scoped BigOperators ContDiff Topology

namespace PeriodicAcoustic.Class42

open Class37 Class39 Class41 Class43

attribute [local instance] circleHaarMeasureSpace

/-- The slow coupled axial coefficient. Taking ω independent of the final
coordinate gives the literal profile a₀(t)a₁(z)+B(z)ω(t,x). -/
def layeredCoupledSlowProfile (a₀ : ℝ → ℝ) (a₁ B : UnitAddCircle → ℝ)
    (slow : Cell → ℝ) (x : Cell) : ℝ :=
  axialProfile a₀ x * a₁ (x 2) + B (x 2) * slow x

theorem layeredCoupledSlowProfile_smooth
    (a₀ : ℝ → ℝ) (ha₀ : ContDiff ℝ ∞ a₀) (hper : Function.Periodic a₀ 1)
    (a₁ B : UnitAddCircle → ℝ)
    (ha₁ : ContDiff ℝ ∞ (fun z : ℝ => a₁ (z : UnitAddCircle)))
    (hB : ContDiff ℝ ∞ (fun z : ℝ => B (z : UnitAddCircle)))
    (slow : Cell → ℝ) (hSlow : SmoothPeriodicScalar (fun x => (slow x : ℂ))) :
    SmoothPeriodicScalar (fun x => (layeredCoupledSlowProfile a₀ a₁ B slow x : ℂ)) := by
  have h₀ : SmoothPeriodicScalar (fun x => (axialProfile a₀ x : ℂ)) :=
    Complex.ofRealCLM.contDiff.comp (axialProfile_smooth a₀ hper ha₀)
  have h₁ : SmoothPeriodicScalar (fun x : Cell => (a₁ (x 2) : ℂ)) :=
    Complex.ofRealCLM.contDiff.comp (ha₁.comp (contDiff_apply ℝ ℝ (2 : Fin 3)))
  have hB' : SmoothPeriodicScalar (fun x : Cell => (B (x 2) : ℂ)) :=
    Complex.ofRealCLM.contDiff.comp (hB.comp (contDiff_apply ℝ ℝ (2 : Fin 3)))
  change ContDiff ℝ ∞ (fun z : Phase => (layeredCoupledSlowProfile a₀ a₁ B slow (torusProjection z) : ℂ))
  simpa only [layeredCoupledSlowProfile,Complex.ofReal_add,Complex.ofReal_mul,Function.comp_apply] using
    (h₀.mul h₁).add (hB'.mul hSlow)

/-- Smoothness specialized to a slow coupling on the axial and first
transverse circles, as in the literal layered family. -/
theorem layeredCoupledSlowProfile_smooth_axialFirst
    (a₀ : ℝ → ℝ) (ha₀ : ContDiff ℝ ∞ a₀) (hper : Function.Periodic a₀ 1)
    (a₁ B : UnitAddCircle → ℝ)
    (ha₁ : ContDiff ℝ ∞ (fun z : ℝ => a₁ (z : UnitAddCircle)))
    (hB : ContDiff ℝ ∞ (fun z : ℝ => B (z : UnitAddCircle)))
    (slow : UnitAddCircle → UnitAddCircle → ℝ)
    (hSlow : ContDiff ℝ ∞ (fun z : ℝ × ℝ => slow (z.1 : UnitAddCircle) (z.2 : UnitAddCircle))) :
    SmoothPeriodicScalar
      (fun x => (layeredCoupledSlowProfile a₀ a₁ B (fun y => slow (y 0) (y 1)) x : ℂ)) :=
  layeredCoupledSlowProfile_smooth a₀ ha₀ hper a₁ B ha₁ hB _
    (Complex.ofRealCLM.contDiff.comp
      (hSlow.comp ((contDiff_apply ℝ ℝ (0 : Fin 3)).prodMk (contDiff_apply ℝ ℝ (1 : Fin 3)))))

/-- The physical layered one-fast family in the original coordinates. -/
def layeredOneFastWindingField (α : Cell → ℝ) (B F : UnitAddCircle → ℝ)
    (β : UnitAddTorus (Fin 4) → ℝ) (N : ℕ) : Field :=
  stationaryField (fun x => α x + β (fastCirclePoint x (N • x 1)))
    (layeredTransverseMatrix B 0 F) 0

theorem layeredOneFastWindingField_eq_oneFast
    (α : Cell → ℝ) (B F : UnitAddCircle → ℝ) (β : UnitAddTorus (Fin 4) → ℝ) (N : ℕ) :
    layeredOneFastWindingField α B F β N =
      oneFastWoundField (stationaryField α (layeredTransverseMatrix B 0 F) 0) β N := by
  funext x i j
  simp only [layeredOneFastWindingField,oneFastWoundField,stationaryField]
  split_ifs <;> ring

private theorem layeredStationaryField_axialEntry
    (α : Cell → ℝ) (B F : UnitAddCircle → ℝ) (x : Cell) :
    stationaryField α (layeredTransverseMatrix B 0 F) 0 x 0 0 = α x := by
  simp [stationaryField,horizontalLift]

private theorem layeredStationaryField_static
    (α : Cell → ℝ) (B F : UnitAddCircle → ℝ) (t : ℝ) (x : Cell)
    (i j : Fin 3) (h : ¬ (i = 0 ∧ j = 0)) :
    stationaryField α (layeredTransverseMatrix B 0 F) 0 (x+coordinateShift 0 t) i j =
      stationaryField α (layeredTransverseMatrix B 0 F) 0 x i j := by
  have he : transversePoint (x+coordinateShift 0 t) = transversePoint x := by
    funext k
    simp [transversePoint,coordinateShift]
  simp only [stationaryField,ite_eq_right h,he]

private theorem layeredStationaryField_axialEntryLipschitz
    {α : Cell → ℝ} (hα : SmoothPeriodicScalar (fun x => (α x : ℂ)))
    (B F : UnitAddCircle → ℝ) {L : ℝ} (hL : AxialDerivativesBounded 1 L α) :
    AxialEntryLipschitz (stationaryField α (layeredTransverseMatrix B 0 F) 0) L := by
  intro t x
  refine ⟨?_,layeredStationaryField_static α B F t x⟩
  simp only [layeredStationaryField_axialEntry]
  refine axialScalar_increment_le_of_deriv_le α L hα (fun y => ?_) t x
  rw [coordinateDeriv_ofReal α hα,Complex.norm_real]
  simpa only [Real.norm_eq_abs,Function.iterate_one] using hL 1 le_rfl y

/-- The layered diagonal tensor inherits the smallest common entry floor. -/
theorem layeredStationaryField_elliptic_of_floor
    (α : Cell → ℝ) (B F : UnitAddCircle → ℝ) {a : ℝ}
    (hα : ∀ x, a ≤ α x) (hB : ∀ z, a ≤ B z) (hF : ∀ z, a ≤ F z) :
    RealElliptic (stationaryField α (layeredTransverseMatrix B 0 F) 0) a := by
  intro x v
  have h1 (r : ℝ) (f : Fin 2 → ℝ) : Fin.cases r f 1 = f 0 := rfl
  have h2 (r : ℝ) (f : Fin 2 → ℝ) : Fin.cases r f 2 = f 1 := rfl
  have he : (∑ i, ∑ j, stationaryField α (layeredTransverseMatrix B 0 F) 0 x i j*(v i*v j)) =
      α x*v 0^2 + B (x 2)*v 1^2 + F (x 2)*v 2^2 := by
    simp [Fin.sum_univ_three,Fin.sum_univ_two,stationaryField,horizontalLift,layeredTransverseMatrix,
      transversePoint,h1,h2]
    ring
  rw [he,Fin.sum_univ_three,mul_add,mul_add]
  have h₀ := mul_le_mul_of_nonneg_right (hα x) (sq_nonneg (v 0))
  have h₁ := mul_le_mul_of_nonneg_right (hB (x 2)) (sq_nonneg (v 1))
  have h₂ := mul_le_mul_of_nonneg_right (hF (x 2)) (sq_nonneg (v 2))
  exact add_le_add (add_le_add h₀ h₁) h₂

/-- The reference and all sufficiently large literal windings share a
physical ellipticity floor if their axial profiles have the stated floors. -/
theorem exists_layeredOneFastWinding_common_ellipticity
    (α : Cell → ℝ) (hα : Continuous α) (hαpos : ∀ x, 0 < α x)
    (B F : UnitAddCircle → ℝ) {g : ℝ} (hg : 0 < g)
    (hB : ∀ z, g ≤ B z) (hF : ∀ z, g ≤ F z)
    (β : UnitAddTorus (Fin 4) → ℝ) {p : ℝ} (hp : 0 < p)
    (hFloor : ∀ᶠ N : ℕ in atTop, ∀ x, p ≤ α x+β (fastCirclePoint x (N • x 1))) :
    ∃ a > 0, RealElliptic (stationaryField α (layeredTransverseMatrix B 0 F) 0) a ∧
      ∀ᶠ N : ℕ in atTop, RealElliptic (layeredOneFastWindingField α B F β N) a := by
  obtain ⟨x₀,_,hmin⟩ := isCompact_univ.exists_isMinOn (univ_nonempty : (univ : Set Cell).Nonempty)
    hα.continuousOn
  let a := min (α x₀) (min g p)
  have ha : 0 < a := lt_min (hαpos x₀) (lt_min hg hp)
  have hag : a ≤ g := (min_le_right _ _).trans (min_le_left _ _)
  have hap : a ≤ p := (min_le_right _ _).trans (min_le_right _ _)
  have hBa (z : UnitAddCircle) := hag.trans (hB z)
  have hFa (z : UnitAddCircle) := hag.trans (hF z)
  refine ⟨a,ha,layeredStationaryField_elliptic_of_floor α B F
    (fun x => (min_le_left _ _).trans (hmin (mem_univ x))) hBa hFa,?_⟩
  filter_upwards [hFloor] with N hN
  exact layeredStationaryField_elliptic_of_floor _ B F (fun x => hap.trans (hN x)) hBa hFa

/-- A single finite panel clears the original compact omission window for
all sufficiently rapid literal layered windings. -/
theorem exists_layeredOneFastWinding_finite_omitting_panel
    (α : Cell → ℝ) (hα : SmoothPeriodicScalar (fun x => (α x : ℂ))) (hαpos : ∀ x, 0 < α x)
    (B F : UnitAddCircle → ℝ) (hBc : Continuous B) (hFc : Continuous F)
    {g : ℝ} (hg : 0 < g) (hB : ∀ z, g ≤ B z) (hF : ∀ z, g ≤ F z)
    (β : UnitAddTorus (Fin 4) → ℝ) (hβ : ContDiff ℝ ∞ (β ∘ fastTorusProjection))
    (hMean : ∀ x : Cell, (∫ u : UnitAddCircle, β (fastCirclePoint x u)) = 0)
    {p : ℝ} (hp : 0 < p)
    (hFloor : ∀ᶠ N : ℕ in atTop, ∀ x, p ≤ α x+β (fastCirclePoint x (N • x 1)))
    (I : Set ℝ) (hI : IsCompact I) (hI₀ : I ⊆ Ici 0)
    (hBase : NoFlatOn (stationaryField α (layeredTransverseMatrix B 0 F) 0) I) :
    ∃ S : Finset Phase, ∀ᶠ N : ℕ in atTop, ∀ E ∈ I,
      ∃ k ∈ S, ¬ Present (layeredOneFastWindingField α B F β N) k E := by
  let G := layeredTransverseMatrix B 0 F
  have hαc : Continuous α := Complex.continuous_re.comp hα.continuous
  obtain ⟨a,ha,hEll₀,hEll⟩ := exists_layeredOneFastWinding_common_ellipticity α hαc hαpos
    B F hg hB hF β hp hFloor
  have hA := stationaryField_continuous α G 0 hαc
    (layeredTransverseMatrix_continuous B 0 F hBc continuous_const hFc)
  have hs := stationaryField_symmetric α G 0 (layeredTransverseMatrix_symmetric B 0 F)
  have hAx : SmoothPeriodicScalar (fun x => (stationaryField α G 0 x 0 0 : ℂ)) := by
    simpa only [G,layeredStationaryField_axialEntry] using hα
  simp_rw [layeredOneFastWindingField_eq_oneFast] at hEll ⊢
  exact exists_oneFast_finite_omitting_panel_of_eventual_elliptic _ hA hs hAx
    (layeredStationaryField_static α B F) β hβ hMean ha hEll₀ hEll I hI hI₀ hBase

/-- Join the original layered compact window to a common high-energy
omission bound for the literal one-fast family. -/
theorem eventually_noFlatOn_layeredOneFastWinding_of_uniformHighEnergy
    (α : Cell → ℝ) (hα : SmoothPeriodicScalar (fun x => (α x : ℂ))) (hαpos : ∀ x, 0 < α x)
    (B F : UnitAddCircle → ℝ) (hBc : Continuous B) (hFc : Continuous F)
    {g : ℝ} (hg : 0 < g) (hB : ∀ z, g ≤ B z) (hF : ∀ z, g ≤ F z)
    (β : UnitAddTorus (Fin 4) → ℝ) (hβ : ContDiff ℝ ∞ (β ∘ fastTorusProjection))
    (hMean : ∀ x : Cell, (∫ u : UnitAddCircle, β (fastCirclePoint x u)) = 0)
    {p : ℝ} (hp : 0 < p)
    (hFloor : ∀ᶠ N : ℕ in atTop, ∀ x, p ≤ α x+β (fastCirclePoint x (N • x 1)))
    (hBase : NoFlatOn (stationaryField α (layeredTransverseMatrix B 0 F) 0) univ)
    (hHigh : ∃ T : ℝ, ∀ᶠ N : ℕ in atTop, NoFlatOn (layeredOneFastWindingField α B F β N) (Ici T)) :
    ∀ᶠ N : ℕ in atTop, NoFlatOn (layeredOneFastWindingField α B F β N) univ := by
  let G := layeredTransverseMatrix B 0 F
  have hαc : Continuous α := Complex.continuous_re.comp hα.continuous
  obtain ⟨a,ha,hEll₀,hEll⟩ := exists_layeredOneFastWinding_common_ellipticity α hαc hαpos
    B F hg hB hF β hp hFloor
  have hA := stationaryField_continuous α G 0 hαc
    (layeredTransverseMatrix_continuous B 0 F hBc continuous_const hFc)
  have hs := stationaryField_symmetric α G 0 (layeredTransverseMatrix_symmetric B 0 F)
  have hAx : SmoothPeriodicScalar (fun x => (stationaryField α G 0 x 0 0 : ℂ)) := by
    simpa only [G,layeredStationaryField_axialEntry] using hα
  simp_rw [layeredOneFastWindingField_eq_oneFast] at hEll hHigh ⊢
  exact eventually_noFlatOn_oneFast_wound_of_uniformHighEnergy _ hA hs hAx
    (layeredStationaryField_static α B F) β hβ hMean ha hEll₀ hEll hBase hHigh

theorem layeredStationaryField_bounded
    (α : Cell → ℝ) (hα : Continuous α) (B F : UnitAddCircle → ℝ)
    (hBc : Continuous B) (hFc : Continuous F) :
    BoundedField (stationaryField α (layeredTransverseMatrix B 0 F) 0) :=
  continuous_boundedField (stationaryField_continuous α _ 0 hα
    (layeredTransverseMatrix_continuous B 0 F hBc continuous_const hFc))

theorem layeredOneFastWindingField_bounded
    (α : Cell → ℝ) (hα : Continuous α) (B F : UnitAddCircle → ℝ)
    (hBc : Continuous B) (hFc : Continuous F)
    (β : UnitAddTorus (Fin 4) → ℝ) (hβ : ContDiff ℝ ∞ (β ∘ fastTorusProjection)) (N : ℕ) :
    BoundedField (layeredOneFastWindingField α B F β N) :=
  layeredStationaryField_bounded _
    (hα.add (Complex.continuous_re.comp (fastWinding_smooth hβ N).continuous)) B F hBc hFc

private theorem fibreResolvent_eq_of_field_eq {A A' : Field}
    (he : A = A') (hA : BoundedField A) (hA' : BoundedField A')
    {a : ℝ} (ha : 0 < a) (hE : RealElliptic A a) (hE' : RealElliptic A' a) (k : Phase) :
    fibreResolvent A hA a ha hE k = fibreResolvent A' hA' a ha hE' k := by
  subst A'
  rfl

/-- The original physical layered resolvents differ by at most C/N,
uniformly in the full real Bloch phase. -/
theorem exists_layeredOneFastWinding_fibreResolvent_rate
    (α : Cell → ℝ) (hα : SmoothPeriodicScalar (fun x => (α x : ℂ))) (hαpos : ∀ x, 0 < α x)
    (B F : UnitAddCircle → ℝ) (hBc : Continuous B) (hFc : Continuous F)
    {g : ℝ} (hg : 0 < g) (hB : ∀ z, g ≤ B z) (hF : ∀ z, g ≤ F z)
    (β : UnitAddTorus (Fin 4) → ℝ) (hβ : ContDiff ℝ ∞ (β ∘ fastTorusProjection))
    (hMean : ∀ x : Cell, (∫ u : UnitAddCircle, β (fastCirclePoint x u)) = 0)
    {p : ℝ} (hp : 0 < p)
    (hFloor : ∀ᶠ N : ℕ in atTop, ∀ x, p ≤ α x+β (fastCirclePoint x (N • x 1))) :
    let A₀ := stationaryField α (layeredTransverseMatrix B 0 F) 0
    let hαc : Continuous α := Complex.continuous_re.comp hα.continuous
    let hA₀ := layeredStationaryField_bounded α hαc B F hBc hFc
    let hA := layeredOneFastWindingField_bounded α hαc B F hBc hFc β hβ
    ∃ (a : ℝ) (ha : 0 < a) (hEll₀ : RealElliptic A₀ a), ∃ C ≥ 0,
      ∀ᶠ N : ℕ in atTop, ∃ hEll : RealElliptic (layeredOneFastWindingField α B F β N) a,
        ∀ k : Phase, ‖fibreResolvent A₀ hA₀ a ha hEll₀ k -
          fibreResolvent (layeredOneFastWindingField α B F β N) (hA N) a ha hEll k‖ ≤ C/(N : ℝ) := by
  dsimp only
  let G := layeredTransverseMatrix B 0 F
  let A₀ := stationaryField α G 0
  have hαc : Continuous α := Complex.continuous_re.comp hα.continuous
  have hA := stationaryField_continuous α G 0 hαc
    (layeredTransverseMatrix_continuous B 0 F hBc continuous_const hFc)
  have hs := stationaryField_symmetric α G 0 (layeredTransverseMatrix_symmetric B 0 F)
  obtain ⟨a,ha,hEll₀,hEll⟩ := exists_layeredOneFastWinding_common_ellipticity α hαc hαpos
    B F hg hB hF β hp hFloor
  obtain ⟨L₀,hL₀,hBud₀⟩ := exists_axialDerivativesBounded_of_smooth hα 1
  obtain ⟨L₁,hL₁,_,hBud₁⟩ := exists_fastAxialDerivativesBounded hβ 1
  let d (N : ℕ) (x : Cell) := β (fastCirclePoint x (N • x 1))
  have hds (N : ℕ) : SmoothPeriodicScalar (fun x => (d N x : ℂ)) := fastWinding_smooth hβ N
  have hPs (N : ℕ) : SmoothPeriodicScalar (fun x => ((α+d N) x : ℂ)) := by
    change ContDiff ℝ ∞ (fun x : Phase => ((α+d N) (torusProjection x) : ℂ))
    simpa only [Pi.add_apply,Complex.ofReal_add,Function.comp_apply] using hα.add (hds N)
  have hLip₀ : AxialEntryLipschitz A₀ (L₀+L₁) :=
    layeredStationaryField_axialEntryLipschitz hα B F
      (fun n hn x => (hBud₀ n hn x).trans (le_add_of_nonneg_right hL₁))
  have hLip (N : ℕ) : AxialEntryLipschitz (oneFastWoundField A₀ β N) (L₀+L₁) := by
    rw [← layeredOneFastWindingField_eq_oneFast α B F β N]
    exact layeredStationaryField_axialEntryLipschitz (hPs N) B F (hBud₀.add (hBud₁ N) hα (hds N))
  let hBound (N : ℕ) := continuous_boundedField (oneFastWoundField_continuous A₀ hA β hβ N)
  obtain ⟨C,hC,hRate⟩ := exists_oneFast_fibreResolvent_rate_of_axialEntryLipschitz
    A₀ (continuous_boundedField hA) hs β hβ hMean hBound ha (add_nonneg hL₀ hL₁) hEll₀ hLip₀ hLip
  refine ⟨a,ha,hEll₀,C,hC,?_⟩
  filter_upwards [hEll,eventually_gt_atTop (0 : ℕ)] with N hN hNpos
  refine ⟨hN,fun k => ?_⟩
  have he := layeredOneFastWindingField_eq_oneFast α B F β N
  have hN' : RealElliptic (oneFastWoundField A₀ β N) a := by
    rw [← he]
    exact hN
  have hr := hRate N hNpos hN' k
  have hR := fibreResolvent_eq_of_field_eq he.symm (hBound N)
    (layeredOneFastWindingField_bounded α hαc B F hBc hFc β hβ N) ha hN' hN k
  rwa [hR] at hr

end PeriodicAcoustic.Class42
