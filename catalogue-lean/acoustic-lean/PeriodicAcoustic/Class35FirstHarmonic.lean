import PeriodicAcoustic.Class35Crossing
import PeriodicAcoustic.Class35AxialSectors
import PeriodicAcoustic.Class35SlopeBounds

/-! The single-harmonic crossing on the actual stationary weak kernel. -/

noncomputable section

open Filter Function Set UnitAddTorus
open scoped InnerProductSpace Topology

namespace PeriodicAcoustic.Class35

open Class43
attribute [local instance] circleHaarMeasureSpace

section StationaryKernel

variable (α : Cell → ℝ) (G : TransverseCell → Fin 2 → Fin 2 → ℝ) (b c : Fin 2 → ℝ)
    (hA : BoundedField (stationaryField α G c)) (E : ℝ)

local notation "A" => stationaryField α G c
local notation "k" => linkedPhase b c 0
local notation "T" => formPencil A hA E k
local notation "K" => LinearMap.ker (ContinuousLinearMap.toLinearMap T)
local notation "P" => axialSectorGraphProjection 0
local notation "D" => formPencilCrossingDerivative A hA E k (linkedDirection c)

/-- Each sign sector of the central physical weak kernel is the fixed space
of the corresponding Fourier projection. -/
def stationaryKernelSector (r : ℤ) : Submodule ℂ K :=
  LinearMap.ker ((P r - 1).toLinearMap.comp (Submodule.subtype K))

@[simp] theorem mem_stationaryKernelSector (r : ℤ) (u : K) :
    u ∈ stationaryKernelSector α G b c hA E r ↔ P r (u : formGraph 0) = (u : formGraph 0) := by
  change P r (u : formGraph 0) - (u : formGraph 0) = 0 ↔ _
  exact sub_eq_zero

/-- Once the transverse phase omits the energy, the positive and negative
axial parts span the full stationary weak kernel. -/
theorem stationaryKernelSector_sup_eq_top
    (hα : Continuous α) (hG : ∀ i j, Continuous fun y => G y i j)
    (hGsym : ∀ y i j, G y i j = G y j i) (hsupp : AxialFirstHarmonicSupport α)
    (homit : ¬ TransversePresent G b E) :
    stationaryKernelSector α G b c hA E 1 ⊔ stationaryKernelSector α G b c hA E (-1) = ⊤ := by
  apply top_unique
  intro u _
  have hT (r : ℤ) : T (P r (u : formGraph 0)) = 0 := by
    rw [stationaryField_formPencil_axialSector_reduce α G b c hα hG hGsym hsupp hA E,
      show T (u : formGraph 0) = 0 from u.property, map_zero]
  let v : K := ⟨P 1 (u : formGraph 0), hT 1⟩
  let w : K := ⟨P (-1) (u : formGraph 0), hT (-1)⟩
  have hz : P 0 (u : formGraph 0) = 0 := by
    rw [axialSectorGraphProjection_zero]
    exact axialMeanGraph_eq_zero_of_transverse_omission α G b c hA hGsym E homit u u.property
  refine Submodule.mem_sup.mpr ⟨v, ?_, w, ?_, Subtype.ext ?_⟩
  · exact (mem_stationaryKernelSector α G b c hA E 1 v).mpr
      (axialSectorGraphProjection_idempotent 0 1 (u : formGraph 0))
  · exact (mem_stationaryKernelSector α G b c hA E (-1) w).mpr
      (axialSectorGraphProjection_idempotent 0 (-1) (u : formGraph 0))
  · change P 1 (u : formGraph 0) + P (-1) (u : formGraph 0) = _
    rw [add_comm]
    simpa only [hz, add_zero] using axialSectorGraphProjection_sum 0 (u : formGraph 0)

/-- The stationary physical kernel derivative has exactly the axial
derivative pairings on its positive and negative sectors. -/
theorem inner_stationaryCrossingDerivative
    (hα : Continuous α) (hG : ∀ i j, Continuous fun y => G y i j) (v u : K) :
    inner ℂ v (D u) = inner ℂ (v : formGraph 0) (axialProfileDerivative α hα (u : formGraph 0)) := by
  unfold formPencilCrossingDerivative
  rw [inner_kernelCompression]
  simp_rw [← linkedPhase_eq_add_direction b c]
  rw [stationaryField_deriv_formPencil_linked α G b c hα hG hA E]

/-- A stationary first-harmonic crossing omits the energy once the two
signed axial derivative estimates are available. -/
theorem eventually_omitted_of_firstHarmonicSign
    (hα : Continuous α) (hG : ∀ i j, Continuous fun y => G y i j)
    (hGsym : ∀ y i j, G y i j = G y j i) (hsupp : AxialFirstHarmonicSupport α)
    (a : ℝ) (ha : 0 < a) (hell : RealElliptic A a)
    (homit : ¬ TransversePresent G b E)
    (hpm : ∀ v w : formGraph 0, P 1 v = v → P (-1) w = w →
      inner ℂ v (axialProfileDerivative α hα w) = 0)
    (hmp : ∀ w v : formGraph 0, P (-1) w = w → P 1 v = v →
      inner ℂ w (axialProfileDerivative α hα v) = 0)
    (hpos : ∀ v : formGraph 0, P 1 v = v → v ≠ 0 →
      0 < (inner ℂ v (axialProfileDerivative α hα v)).re)
    (hneg : ∀ w : formGraph 0, P (-1) w = w → w ≠ 0 →
      (inner ℂ w (axialProfileDerivative α hα w)).re < 0) :
    ∀ᶠ s : ℝ in 𝓝[≠] 0, ¬ Present A (linkedPhase b c s) E := by
  let hB := continuous_boundedField (stationaryField_continuous α G c hα hG)
  refine eventually_omitted_of_signed_kernel α G b c hB E hGsym a ha hell
    (stationaryKernelSector α G b c hB E 1) (stationaryKernelSector α G b c hB E (-1))
    (stationaryKernelSector_sup_eq_top α G b c hB E hα hG hGsym hsupp homit) ?_ ?_ ?_ ?_
  · intro v hv w hw
    rw [inner_stationaryCrossingDerivative α G b c hB E hα hG]
    exact hpm _ _ ((mem_stationaryKernelSector α G b c hB E 1 v).mp hv)
      ((mem_stationaryKernelSector α G b c hB E (-1) w).mp hw)
  · intro w hw v hv
    rw [inner_stationaryCrossingDerivative α G b c hB E hα hG]
    exact hmp _ _ ((mem_stationaryKernelSector α G b c hB E (-1) w).mp hw)
      ((mem_stationaryKernelSector α G b c hB E 1 v).mp hv)
  · intro v hv hne
    rw [inner_stationaryCrossingDerivative α G b c hB E hα hG]
    exact hpos _ ((mem_stationaryKernelSector α G b c hB E 1 v).mp hv)
      (fun h => hne (Subtype.ext h))
  · intro w hw hne
    rw [inner_stationaryCrossingDerivative α G b c hB E hα hG]
    exact hneg _ ((mem_stationaryKernelSector α G b c hB E (-1) w).mp hw)
      (fun h => hne (Subtype.ext h))

end StationaryKernel

/-- Positivity of the harmonic contrast is pointwise positivity of the
literal axial coefficient. -/
theorem firstHarmonicProfile_pos (a : TransverseCell → ℝ) (β : TransverseCell → ℂ)
    (h : ∀ y, 2 * ‖β y‖ < a y) (x : Cell) :
    0 < firstHarmonicProfile a β x := by
  have hchar : ‖fourier 1 (x 0)‖ = 1 := by rw [fourier_apply, Circle.norm_coe]
  have hre := (abs_le.mp (Complex.abs_re_le_norm (β (transversePoint x) * fourier 1 (x 0)))).1
  rw [norm_mul, hchar, mul_one] at hre
  unfold firstHarmonicProfile
  linarith only [hre, h (transversePoint x)]

private theorem signed_support_of_positive_projection {v : formGraph 0}
    (hv : axialSectorGraphProjection 0 1 v = v) : SignedAxialSupport 1 v := by
  apply (signedAxialSupport_one_iff v).mpr
  intro n hn
  rw [← hv]
  exact axialSectorGraphProjection_support 0 1 v n
    (fun h => (not_lt_of_ge hn) ((axialSectorLabel_eq_pos_iff n).mp h))

private theorem signed_support_of_negative_projection {v : formGraph 0}
    (hv : axialSectorGraphProjection 0 (-1) v = v) : SignedAxialSupport (-1) v := by
  apply (signedAxialSupport_neg_one_iff v).mpr
  intro n hn
  rw [← hv]
  exact axialSectorGraphProjection_support 0 (-1) v n
    (fun h => (not_lt_of_ge hn) ((axialSectorLabel_eq_neg_iff n).mp h))

/-- For a literal first harmonic with positive contrast, omission in the
transverse zero block implies omission in the physical fibre at every
sufficiently small nonzero linked parameter. -/
theorem stationaryFirstHarmonic_eventually_omitted
    (a : TransverseCell → ℝ) (ha : Continuous a) (β : TransverseCell → ℂ) (hβ : Continuous β)
    (hcontrast : ∀ y, 2 * ‖β y‖ < a y)
    (G : TransverseCell → Fin 2 → Fin 2 → ℝ) (hG : ∀ i j, Continuous fun y => G y i j)
    (hGsym : ∀ y i j, G y i j = G y j i)
    (hGpos : ∀ y (z : Fin 2 → ℝ), z ≠ 0 → 0 < ∑ i, ∑ j, G y i j * (z i * z j))
    (b c : Fin 2 → ℝ) (E : ℝ) (homit : ¬ TransversePresent G b E) :
    ∀ᶠ s : ℝ in 𝓝[≠] 0, ¬ Present (stationaryField (firstHarmonicProfile a β) G c)
      (linkedPhase b c s) E := by
  let α := firstHarmonicProfile a β
  have hα := firstHarmonicProfile_continuous ha hβ
  obtain ⟨γ, hγ, hell⟩ := (positiveField_iff_uniform (stationaryField_continuous α G c hα hG)).mp
    (stationaryField_positive α G c (firstHarmonicProfile_pos a β hcontrast) hGpos)
  refine eventually_omitted_of_firstHarmonicSign α G b c E hα hG hGsym
    (axialFirstHarmonicSupport_of_literal a β ha hβ) γ hγ hell homit ?_ ?_ ?_ ?_
  · intro v w hv hw
    exact firstHarmonicDerivative_opposite_pairing_zero a ha β hβ (σ := 1) (Or.inl rfl)
      (signed_support_of_positive_projection hv) (signed_support_of_negative_projection hw)
  · intro w v hw hv
    have hv' : SignedAxialSupport (-(-1 : ℝ)) v := by
      simpa only [neg_neg] using signed_support_of_positive_projection hv
    exact firstHarmonicDerivative_opposite_pairing_zero a ha β hβ (σ := -1) (Or.inr rfl)
      (signed_support_of_negative_projection hw) hv'
  · intro v hv hne
    simpa only [one_mul] using
      firstHarmonicDerivative_strict_signed a ha β hβ hcontrast (σ := 1) (Or.inl rfl)
        (signed_support_of_positive_projection hv) hne
  · intro w hw hne
    have hneg := firstHarmonicDerivative_strict_signed a ha β hβ hcontrast (σ := -1) (Or.inr rfl)
      (signed_support_of_negative_projection hw) hne
    simpa only [neg_one_mul, neg_pos] using hneg

/-- The original all-energy crossing argument with the only transverse
input stated as existence of an omitting phase at each tested energy. -/
theorem stationaryFirstHarmonic_noFlatOn_of_transverse_omission
    (a : TransverseCell → ℝ) (ha : Continuous a) (β : TransverseCell → ℂ) (hβ : Continuous β)
    (hcontrast : ∀ y, 2 * ‖β y‖ < a y)
    (G : TransverseCell → Fin 2 → Fin 2 → ℝ) (hG : ∀ i j, Continuous fun y => G y i j)
    (hGsym : ∀ y i j, G y i j = G y j i)
    (hGpos : ∀ y (z : Fin 2 → ℝ), z ≠ 0 → 0 < ∑ i, ∑ j, G y i j * (z i * z j))
    (c : Fin 2 → ℝ) (I : Set ℝ) (homit : ∀ E ∈ I, ∃ b, ¬ TransversePresent G b E) :
    NoFlatOn (stationaryField (firstHarmonicProfile a β) G c) I := by
  intro E hE
  obtain ⟨b, hb⟩ := homit E hE
  obtain ⟨s, hs⟩ := (stationaryFirstHarmonic_eventually_omitted a ha β hβ hcontrast G hG hGsym
    hGpos b c E hb).exists
  exact ⟨linkedPhase b c s, hs⟩

/-- A constant positive definite transverse matrix supplies the omitted
phase required by the stationary crossing at every energy. -/
theorem constantTransverse_exists_omission_of_posDef
    (M : Fin 2 → Fin 2 → ℝ) (hMsym : ∀ i j, M i j = M j i)
    (hMpos : ∀ z : Fin 2 → ℝ, z ≠ 0 → 0 < ∑ i, ∑ j, M i j * (z i * z j))
    (E : ℝ) : ∃ b, ¬ TransversePresent (fun _ => M) b E := by
  have hM₀ (z : Fin 2 → ℝ) : 0 ≤ ∑ i, ∑ j, M i j * (z i * z j) := by
    by_cases hz : z = 0
    · simp [hz]
    · exact (hMpos z hz).le
  have hu : (![1,0] : Fin 2 → ℝ) ≠ 0 := by
    intro h
    have hi := congrFun h 0
    norm_num at hi
  have hM00 : 0 < M 0 0 := by
    simpa [Fin.sum_univ_two] using hMpos ![1,0] hu
  exact constantTransverse_exists_omission M hMsym hM₀ hM00 E

/-- Constant positive transverse matrices supply the transverse omission
at every energy, so the first-harmonic class is unconditional here. -/
theorem stationaryFirstHarmonic_noFlatOn_constantTransverse
    (a : TransverseCell → ℝ) (ha : Continuous a) (β : TransverseCell → ℂ) (hβ : Continuous β)
    (hcontrast : ∀ y, 2 * ‖β y‖ < a y)
    (M : Fin 2 → Fin 2 → ℝ) (hMsym : ∀ i j, M i j = M j i)
    (hMpos : ∀ z : Fin 2 → ℝ, z ≠ 0 → 0 < ∑ i, ∑ j, M i j * (z i * z j))
    (c : Fin 2 → ℝ) : NoFlatOn (stationaryField (firstHarmonicProfile a β) (fun _ => M) c) univ := by
  exact stationaryFirstHarmonic_noFlatOn_of_transverse_omission a ha β hβ hcontrast (fun _ => M)
    (fun _ _ => continuous_const) (fun _ => hMsym) (fun _ => hMpos) c univ
    (fun E _ => constantTransverse_exists_omission_of_posDef M hMsym hMpos E)

end PeriodicAcoustic.Class35
