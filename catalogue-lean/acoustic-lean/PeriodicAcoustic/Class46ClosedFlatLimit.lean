import PeriodicAcoustic.Class46AxialWeakDerivatives
import PeriodicAcoustic.Class46AxialIncrementLimit
import PeriodicAcoustic.Class46ClosedAELipschitz
import PeriodicAcoustic.Class46ClosedGeometry
import PeriodicAcoustic.Class46FlatEnergyPersistence
import PeriodicAcoustic.Class46WeakStarResolventAE

/-! Positive flat energies persist along a compact weak-star subsequence
at fixed marked transverse conductivity. -/

noncomputable section

open Filter Function MeasureTheory Set UnitAddTorus
open scoped BigOperators ContDiff Topology

namespace PeriodicAcoustic.Class46

open Class35 Class37 Class39 Class40 Class42 Class43

attribute [local instance] circleHaarMeasureSpace

set_option maxHeartbeats 2600000 in
/-- In the fixed marked closed-slope geometry, full flat energies of a
smooth axially bounded family have a positive finite subsequential limit.
The limit field has the same transverse and mixed entries, the same
axial floor and cap, and axial translation bounds at each fixed shift.
It retains the same weak axial derivative bounds through order four. -/
theorem exists_closedSlopeField_weakStar_flat_limit
    (η ζ : Fin 2 → TransverseCell → ℝ)
    (hη : ∀ j, ContDiff ℝ ∞ (η j ∘ transverseTorusProjection))
    (hζ : ∀ j, ContDiff ℝ ∞ (ζ j ∘ transverseTorusProjection))
    (hl : LeftInverse (transverseDisplacementLift ζ) (transverseDisplacementLift η))
    (hr : RightInverse (transverseDisplacementLift ζ) (transverseDisplacementLift η))
    (G : TransverseCell → Matrix (Fin 2) (Fin 2) ℝ)
    (hGc : ∀ i j, Continuous (fun y => G y i j))
    (hGsym : ∀ y i j, G y i j = G y j i)
    (hGpos : ∀ y (v : TransversePhase), v ≠ 0 → 0 < ∑ i, ∑ j, G y i j*(v i*v j))
    (C : Matrix (Fin 2) (Fin 2) ℝ) (hCsym : ∀ i j, C i j = C j i)
    (hG : ∀ y i j, (∑ p, ∑ r, transverseDisplacementMatrix η y i p*G y p r*
      transverseDisplacementMatrix η y j r) = C i j)
    {c₀ : ℝ} (hc₀ : 0 < c₀)
    (hC : ∀ x : TransversePhase, c₀*(x 0^2+x 1^2) ≤ transverseQuadratic C x)
    (c : TransversePhase) {ψ : Cell → ℝ}
    (hp : TransverseFunction ψ) (hψ : ContDiff ℝ ∞ (ψ ∘ torusProjection))
    (α : ℕ → Cell → ℝ) (hα : ∀ i, SmoothPeriodicScalar (fun x => (α i x : ℂ)))
    {a B : ℝ} (ha : 0 < a) (haB : a ≤ B)
    (hFloor : ∀ i x, a ≤ α i x) (hBudget : ∀ i, AxialDerivativesBounded 4 B (α i))
    (E : ℕ → ℝ) (hFlat : ∀ i, Flat (closedSlopeField (α i) G c ψ) (E i)) :
    ∃ (α₀ : Cell → ℝ) (σ : ℕ → ℕ) (E₀ : ℝ),
      StrictMono σ ∧ 0 < E₀ ∧ Integrable α₀ volume ∧
      (∀ x, a ≤ α₀ x ∧ α₀ x ≤ B) ∧
      (∀ t : ℝ, ∀ᵐ x : Cell, |α₀ (x+coordinateShift 0 t)-α₀ x| ≤ B*|t|) ∧
      (∀ j ≤ 4, ∃ d : Cell → ℝ, Integrable d volume ∧ (∀ᵐ x : Cell, |d x| ≤ B) ∧
        ∀ φ : Cell → ℝ, SmoothPeriodicScalar (fun x => (φ x : ℂ)) →
          (∫ x : Cell, α₀ x*((realCoordinateDeriv 0)^[j] φ) x) = (-1 : ℝ)^j*∫ x : Cell, d x*φ x) ∧
      (∀ φ : Cell → ℂ, Integrable φ volume →
        Tendsto (fun i => ∫ x : Cell, ((α (σ i) x-α₀ x : ℝ) : ℂ)*φ x) atTop (𝓝 0)) ∧
      Tendsto (E ∘ σ) atTop (𝓝 E₀) ∧ Flat (closedSlopeField α₀ G c ψ) E₀ := by
  have hB : 0 ≤ B := ha.le.trans haB
  have hαc (i : ℕ) : Continuous (α i) := Complex.continuous_re.comp (hα i).continuous
  have hBounds (i : ℕ) (x : Cell) : a ≤ α i x ∧ α i x ≤ B :=
    ⟨hFloor i x,(le_abs_self _).trans (hBudget i 0 (by decide) x)⟩
  have hDeriv (i : ℕ) (x : Cell) :
      ‖coordinateDeriv 0 (fun z => (α i z : ℂ)) x‖ ≤ B := by
    rw [coordinateDeriv_ofReal (α i) (hα i) 0,Complex.norm_real,Real.norm_eq_abs]
    simpa only [Function.iterate_one] using hBudget i 1 (by decide) x
  have hΔ (i : ℕ) := axialScalar_increment_le_of_deriv_le (α i) B (hα i) (hDeriv i)
  obtain ⟨α₀,σ,hσ,hα₀,hB₀,hΔ₀,hWeak⟩ := exists_axialWeakStarLimit_subseq_of_ae_increments
    α ha.le hB (fun i => (hαc i).aestronglyMeasurable)
    (fun i => Eventually.of_forall (hBounds i)) (fun i t => Eventually.of_forall (hΔ i t))
  obtain ⟨b,hb,hEll⟩ := exists_closedSlopeField_commonEllipticity G hGc hGpos c ψ hψ ha
  let A₀ := closedSlopeField α₀ G c ψ
  let A (i : ℕ) := closedSlopeField (α (σ i)) G c ψ
  let hell₀ := hEll α₀ (fun x => (hB₀ x).1)
  let hell (i : ℕ) := hEll (α (σ i)) (hFloor (σ i))
  have hs₀ (x : Cell) (i j : Fin 3) : A₀ x i j = A₀ x j i :=
    stationaryField_symmetric α₀ G (fun k => c k+realCoordinateDeriv k.succ ψ x) hGsym x i j
  have hA₀ : BoundedField A₀ := closedSlopeField_bounded_of_aemeasurable
    α₀ hα₀.aestronglyMeasurable G hGc c ψ hψ hB
    (fun x => abs_le.mpr ⟨by linarith only [(hB₀ x).1,ha,hB],(hB₀ x).2⟩)
  have hA (i : ℕ) : BoundedField (A i) :=
    continuous_boundedField (closedSlopeField_continuous _ (hαc (σ i)) G hGc c ψ hψ)
  have hLip₀ : AxialEntryAELipschitz A₀ B :=
    closedSlopeField_axialEntryAELipschitz α₀ G c hp hΔ₀
  have hLip (i : ℕ) : AxialEntryAELipschitz (A i) B :=
    (closedSlopeField_axialEntryLipschitz_of_budget _ (hα (σ i)) G c hp
      (fun n hn x => hBudget (σ i) n (hn.trans (by decide)) x)).ae
  let d (i : ℕ) (x : Cell) := α (σ i) x-α₀ x
  have hCap (i : ℕ) (x : Cell) : |d i x| ≤ 2*B := by
    have h := hB₀ x
    refine (abs_sub _ _).trans ?_
    rw [abs_of_nonneg (ha.le.trans (hFloor (σ i) x)),abs_of_nonneg (ha.le.trans h.1)]
    linarith only [(hBounds (σ i) x).2,h.2]
  have hd (i : ℕ) : BoundedPotential (d i) := ⟨(hαc (σ i)).aestronglyMeasurable.sub
    hα₀.aestronglyMeasurable,2*B,Eventually.of_forall (hCap i)⟩
  have hRes (k : Phase) : Tendsto (fun i => fibreResolvent (A i) (hA i) b hb (hell i) k)
      atTop (𝓝 (fibreResolvent A₀ hA₀ b hb hell₀ k)) := by
    apply Metric.tendsto_nhds.mpr
    intro ε hε
    have hConv := eventually_fibreResolvent_opNorm_le_of_axialEntryAELipschitz_of_weakStar
      atTop A₀ hA₀ hs₀ A hA hb hB hell₀ hell hLip₀ hLip d hd
      (fun i => closedSlopeField_axialReplacement (α (σ i)) α₀ G c ψ)
      (by positivity : 0 ≤ 2*B) (fun i => Eventually.of_forall (hCap i)) hWeak (half_pos hε)
    filter_upwards [hConv] with i hi
    rw [dist_comm,dist_eq_norm]
    exact (hi k).trans_lt (half_lt_self hε)
  obtain ⟨T,hT⟩ := eventually_atTop.mp (eventually_uniform_highEnergy_omission_of_closed_chart
    η ζ hη hζ hl hr G C hCsym hG hc₀ hC c hp hψ α hα ha haB hFloor hBudget)
  have hHigh (i : ℕ) : NoFlatOn (A i) (Ioi T) := fun z hz => hT z (mem_Ioi.mp hz).le (σ i)
  obtain ⟨E₀,hE₀,hLimit,τ,hτ,hE⟩ := exists_flatEnergy_flat_limit_of_fibreResolvent_tendsto
    A₀ hA₀ A hA hb hb hell₀ hell hHigh (E ∘ σ) (fun i => hFlat (σ i)) hRes
  refine ⟨α₀,σ ∘ τ,E₀,hσ.comp hτ,?_,hα₀,hB₀,hΔ₀,?_,?_,hE,hLimit⟩
  · exact (by positivity : 0 < 4*Real.pi^2*b).trans_le hE₀.1
  · exact exists_aeBounded_iteratedAxialWeakDeriv_of_weakStar (fun i => α (σ i))
      (fun i => hα (σ i)) α₀ hα₀ hB (fun i => hBudget (σ i)) hWeak
  · exact fun φ hφ => (hWeak φ hφ).comp hτ.tendsto_atTop

end PeriodicAcoustic.Class46
