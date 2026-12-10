import PeriodicAcoustic.Class41LayeredWindingNoFlat
import PeriodicAcoustic.Class41LowKineticClearance
import PeriodicAcoustic.Class37LayeredNoFlat

/-! The literal Class 41 tensor with positive smooth circle profiles
admits omission throughout a growing quadratic interval. -/

noncomputable section

open Filter MeasureTheory Set UnitAddTorus
open scoped ContDiff

namespace PeriodicAcoustic.Class41

open Class35 Class37 Class38 Class39 Class43
attribute [local instance] circleHaarMeasureSpace

private theorem exists_positive_floor_of_smooth_circle (g : UnitAddCircle → ℝ)
    (hg : ContDiff ℝ ∞ (fun z : ℝ => g (z : UnitAddCircle))) (hPos : ∀ z, 0 < g z) :
    ∃ a > (0:ℝ), ∀ z, a ≤ g z := by
  obtain ⟨z,_,hz⟩ := isCompact_univ.exists_isMinOn
    (univ_nonempty : (univ : Set UnitAddCircle).Nonempty)
    (continuous_of_smooth_circle hg).continuousOn
  exact ⟨g z,hPos z,fun y => hz (mem_univ y)⟩

/-- The Class 41 field with a small additional axial entry. -/
def layeredWindingField (a₀ a₁ B F : UnitAddCircle → ℝ)
    (β : UnitAddTorus (Fin 4) → ℝ) (N : ℕ) (p : Cell → ℝ) : Field :=
  stationaryField (fun x => a₀ (x 0)*a₁ (x 2)+β (fastCirclePoint x (N • x 1))+p x)
    (layeredTransverseMatrix B 0 F) 0

/-- Smooth positive transverse profiles have a common positive floor. -/
theorem exists_layeredTransverse_common_floor (B F : UnitAddCircle → ℝ)
    (hBs : ContDiff ℝ ∞ (fun t : ℝ => B (t : UnitAddCircle)))
    (hFs : ContDiff ℝ ∞ (fun t : ℝ => F (t : UnitAddCircle)))
    (hPosB : ∀ z, 0 < B z) (hPosF : ∀ z, 0 < F z) :
    ∃ a > (0:ℝ), (∀ z, a ≤ B z) ∧ ∀ z, a ≤ F z := by
  obtain ⟨b,hb,hbFloor⟩ := exists_positive_floor_of_smooth_circle B hBs hPosB
  obtain ⟨f,hf,hfFloor⟩ := exists_positive_floor_of_smooth_circle F hFs hPosF
  exact ⟨min b f,lt_min hb hf,fun z => (min_le_left _ _).trans (hbFloor z),
    fun z => (min_le_right _ _).trans (hfFloor z)⟩

theorem layeredTransverseMatrix_zeroCross_nonnegative_of_floor (B F : UnitAddCircle → ℝ)
    {a : ℝ} (ha : 0 < a) (hBa : ∀ z, a ≤ B z) (hFa : ∀ z, a ≤ F z)
    (y : TransverseCell) (q : TransversePhase) :
    0 ≤ ∑ i, ∑ j, layeredTransverseMatrix B 0 F y i j*(q i*q j) := by
  have hGpos := layeredTransverseMatrix_positive B 0 F (fun z => ha.trans_le (hFa z)) (fun z => by
    simpa only [layeredPerpendicularConductivity,Pi.zero_apply,zero_pow (by decide : (2:ℕ) ≠ 0),
      zero_div,sub_zero] using ha.trans_le (hBa z))
  by_cases hvz : q = 0
  · simp [hvz]
  · exact (hGpos y q hvz).le

/-- The source formula in terms of the four circle profiles and
the common dangerous-channel phase premise. -/
theorem eventually_noFlatOn_circle_layered_winding_of_dangerous_clearance
    (a₀ a₁ B F : UnitAddCircle → ℝ)
    (ha₀ : ContDiff ℝ ∞ (fun t : ℝ => a₀ (t : UnitAddCircle)))
    (ha₁ : ContDiff ℝ ∞ (fun t : ℝ => a₁ (t : UnitAddCircle)))
    (hBs : ContDiff ℝ ∞ (fun t : ℝ => B (t : UnitAddCircle)))
    (hFs : ContDiff ℝ ∞ (fun t : ℝ => F (t : UnitAddCircle)))
    (hPos₀ : ∀ z, 0 < a₀ z) (hPos₁ : ∀ z, 0 < a₁ z)
    (β : UnitAddTorus (Fin 4) → ℝ) (hβ : ContDiff ℝ ∞ (β ∘ fastTorusProjection))
    (hMean : ∀ x : Cell, (∫ u : UnitAddCircle, β (fastCirclePoint x u)) = 0)
    {amin : ℝ} (ha : 0 < amin)
    (hFloor : ∀ᶠ N : ℕ in atTop, ∀ x : Cell,
      amin ≤ a₀ (x 0)*a₁ (x 2)+β (fastCirclePoint x (N • x 1)))
    {ap₀ : ℝ} (hap₀ : 0 < ap₀) (hBa : ∀ z, ap₀ ≤ B z) (hFa : ∀ z, ap₀ ≤ F z)
    (I : ℕ → Set ℝ) (hI : ∀ N, I N ⊆ Ici 0)
    (hPhase :
      let hG := layeredTransverseMatrix_continuous B 0 F
        (continuous_of_smooth_circle hBs) continuous_const (continuous_of_smooth_circle hFs)
      let hGsym := layeredTransverseMatrix_symmetric B 0 F
      ∀ L ≥ (0:ℝ), ∀ R : Finset (Fin 4 → ℤ), (∀ n ∈ R, n 0 ≠ 0) → ∀ D > (0:ℝ),
      ∀ᶠ N : ℕ in atTop, ∀ E ∈ I N, ∃ (b : TransversePhase) (p : ℝ),
        0 ≤ p ∧ ∃ hell : RealElliptic (stationaryField (fun _ => p) (layeredTransverseMatrix B 0 F) 0) ap₀,
          E+L < p*(2*Real.pi)^2 ∧ ∀ n ∈ R, ∀ m : ℤ,
            |b 0+2*Real.pi*(m:ℝ)+2*Real.pi*(windingCharacterIndex N n 1:ℝ)/2| ≤
              D*Real.sqrt (E+L+1)/N →
                (firstChannelL2Projection m).comp (paddedTransverseRowShell (layeredTransverseMatrix B 0 F)
                  hG hGsym p hap₀ hell b 0 E L 0).starProjection = 0) :
    ∃ ε > (0:ℝ), ∀ᶠ N : ℕ in atTop, ∀ p : Cell → ℝ,
      SmoothPeriodicScalar (fun x => (p x : ℂ)) → AxialDerivativesBounded 4 ε p →
      NoFlatOn (layeredWindingField a₀ a₁ B F β N p) (I N ∪ Iio 0) := by
  let a (t : ℝ) := a₀ (t : UnitAddCircle)
  let v (x : Cell) := a₁ (x 2)
  have hper : Function.Periodic a 1 := fun t => by
    simp only [a,AddCircle.coe_add,AddCircle.coe_period,add_zero]
  have hRef (x : Cell) : axialProfile a x = a₀ (x 0) := by
    obtain ⟨y,rfl⟩ := torusProjection_quotient.surjective x
    exact axialProfile_lift a hper y
  have hvt : TransverseFunction v :=
    fun x y hxy => congrArg a₁ (hxy 2 (by decide))
  have hv : SmoothPeriodicScalar (fun x => (v x : ℂ)) :=
    Complex.ofRealCLM.contDiff.comp (ha₁.comp (contDiff_apply ℝ ℝ (2 : Fin 3)))
  obtain ⟨vmin,hvmin,hvFloor⟩ := exists_positive_floor_of_smooth_circle a₁ ha₁ hPos₁
  have hFloor' : ∀ᶠ N : ℕ in atTop, ∀ x : Cell,
      amin ≤ v x*axialProfile a x+β (fastCirclePoint x (N • x 1)) := by
    filter_upwards [hFloor] with N hN
    intro x
    simpa only [v,hRef,mul_comm (a₁ (x 2))] using hN x
  obtain ⟨ε,hε,hOmit⟩ := eventually_noFlatOn_layered_winding_of_dangerous_clearance
    a ha₀ hper (fun t => hPos₀ _) v hvt hv hvmin (fun x => hvFloor (x 2))
    β hβ hMean ha hFloor' B F (continuous_of_smooth_circle hBs) (continuous_of_smooth_circle hFs)
    hBs hap₀ hBa hFa I hI hPhase
  refine ⟨ε,hε,?_⟩
  filter_upwards [hOmit] with N hN
  intro p hp hεp
  have hfield :
      stationaryField (v*axialProfile a+(fun x => β (fastCirclePoint x (N • x 1)))+p)
          (layeredTransverseMatrix B 0 F) 0 = layeredWindingField a₀ a₁ B F β N p := by
    unfold layeredWindingField
    congr 1
    funext x
    simp only [Pi.add_apply,Pi.mul_apply,hRef,v,mul_comm (a₁ (x 2))]
  exact hfield ▸ hN p hp hεp

/-- With the transverse floor chosen from the two circle profiles,
there is a quadratic energy window and a uniform positive tolerance
for the additional axial coefficient. -/
theorem eventually_noFlatOn_layered_winding_lowEnergy
    (a₀ a₁ B F : UnitAddCircle → ℝ)
    (ha₀ : ContDiff ℝ ∞ (fun t : ℝ => a₀ (t : UnitAddCircle)))
    (ha₁ : ContDiff ℝ ∞ (fun t : ℝ => a₁ (t : UnitAddCircle)))
    (hBs : ContDiff ℝ ∞ (fun t : ℝ => B (t : UnitAddCircle)))
    (hFs : ContDiff ℝ ∞ (fun t : ℝ => F (t : UnitAddCircle)))
    (hPos₀ : ∀ z, 0 < a₀ z) (hPos₁ : ∀ z, 0 < a₁ z)
    (hPosB : ∀ z, 0 < B z) (hPosF : ∀ z, 0 < F z)
    (β : UnitAddTorus (Fin 4) → ℝ) (hβ : ContDiff ℝ ∞ (β ∘ fastTorusProjection))
    (hMean : ∀ x : Cell, (∫ u : UnitAddCircle, β (fastCirclePoint x u)) = 0)
    {amin : ℝ} (ha : 0 < amin)
    (hFloor : ∀ᶠ N : ℕ in atTop, ∀ x : Cell,
      amin ≤ a₀ (x 0)*a₁ (x 2)+β (fastCirclePoint x (N • x 1))) :
    ∃ κ > (0:ℝ), ∃ ε > (0:ℝ), ∀ᶠ N : ℕ in atTop, ∀ p : Cell → ℝ,
      SmoothPeriodicScalar (fun x => (p x : ℂ)) → AxialDerivativesBounded 4 ε p →
      NoFlatOn (layeredWindingField a₀ a₁ B F β N p) (Iic (κ*(N:ℝ)^2)) := by
  obtain ⟨ap₀,hap₀,hBa,hFa⟩ := exists_layeredTransverse_common_floor B F hBs hFs hPosB hPosF
  let κ := ap₀*(Real.pi/4)^2/2
  have hκ : 0 < κ := by dsimp only [κ]; positivity
  let I (N : ℕ) := Icc 0 (κ*(N:ℝ)^2)
  have hI (N : ℕ) : I N ⊆ Ici 0 := fun _ hx => hx.1
  let hG := layeredTransverseMatrix_continuous B 0 F
    (continuous_of_smooth_circle hBs) continuous_const (continuous_of_smooth_circle hFs)
  let hGsym := layeredTransverseMatrix_symmetric B 0 F
  have hG₀ := layeredTransverseMatrix_zeroCross_nonnegative_of_floor B F hap₀ hBa hFa
  obtain ⟨ε,hε,hOmit⟩ := eventually_noFlatOn_circle_layered_winding_of_dangerous_clearance
    a₀ a₁ B F ha₀ ha₁ hBs hFs hPos₀ hPos₁ β hβ hMean ha hFloor hap₀ hBa hFa I hI
    (fun L hL R hR D hD =>
      eventually_exists_layeredWindingGoodPhase_lowKinetic B F hG hGsym hG₀
        hap₀ hBa hFa hL R hR D hD)
  refine ⟨κ,hκ,ε,hε,?_⟩
  filter_upwards [hOmit] with N hN
  intro p hp hεp E hE
  exact hN p hp hεp E (by
    by_cases hPos : 0 ≤ E
    · exact Or.inl ⟨hPos,hE⟩
    · exact Or.inr (lt_of_not_ge hPos))
end PeriodicAcoustic.Class41