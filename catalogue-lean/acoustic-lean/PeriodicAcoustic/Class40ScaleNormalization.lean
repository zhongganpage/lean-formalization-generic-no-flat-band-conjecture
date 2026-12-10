import PeriodicAcoustic.Class40LocalScaleExceptions

/-! Scaling the full operator reduces local comparisons in the transverse
strength to the already controlled error in the axial profile. -/

noncomputable section

open MeasureTheory Filter Set UnitAddTorus
open scoped BigOperators ContDiff Topology InnerProductSpace

namespace PeriodicAcoustic.Class40

open Class37 Class39 Class43
attribute [local instance] circleHaarMeasureSpace

private theorem closedSlopeField_scaleTransverse_eq
    (α : Cell → ℝ) (G : TransverseCell → Fin 2 → Fin 2 → ℝ)
    (c : TransversePhase) (ψ : Cell → ℝ) {R : ℝ} (hR : R ≠ 0) :
    closedSlopeField α (scaleTransverseTensor G R) c ψ =
      fun x i j => R*closedSlopeField (fun y => R⁻¹*α y) G c ψ x i j := by
  funext x i j
  simp only [closedSlopeField,stationaryField,scaleTransverseTensor,mul_add,Finset.mul_sum]
  congr 1
  · split_ifs <;> simp [hR]
  · apply Finset.sum_congr rfl
    intro p _
    apply Finset.sum_congr rfl
    intro q _
    ring

private theorem weakForm_scale_all (A : Field) (r : ℝ) {k : Phase} (v u : FormVector k) :
    weakForm (fun x i j => r*A x i j) v u = (r : ℂ)*weakForm A v u := by
  unfold weakForm
  rw [← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with x
  simp only [pairing, Complex.ofReal_mul, Finset.mul_sum, mul_assoc]

/-- The weak fibre at transverse strength R is exactly the fibre at
strength one with the axial factor and energy divided by R. -/
theorem closedSlopeField_scaleTransverse_present_iff
    (α : Cell → ℝ) (G : TransverseCell → Fin 2 → Fin 2 → ℝ)
    (c : TransversePhase) (ψ : Cell → ℝ) {R : ℝ} (hR : R ≠ 0) (k : Phase) (E : ℝ) :
    Present (closedSlopeField α (scaleTransverseTensor G R) c ψ) k E ↔
      Present (closedSlopeField (fun y => R⁻¹*α y) G c ψ) k (E/R) := by
  rw [closedSlopeField_scaleTransverse_eq α G c ψ hR]
  have hr : (R : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hR
  constructor
  · rintro ⟨u,hu,h⟩
    refine ⟨u,hu,fun v => ?_⟩
    have hv := h v
    rw [weakForm_scale_all] at hv
    apply (mul_left_cancel₀ hr)
    rw [hv, Complex.ofReal_div]
    field_simp
  · rintro ⟨u,hu,h⟩
    refine ⟨u,hu,fun v => ?_⟩
    rw [weakForm_scale_all,h v,Complex.ofReal_div]
    field_simp

/-- A high-energy estimate with a small axial-error allowance, for the
fixed unscaled transverse block, controls every sufficiently nearby
positive transverse strength. -/
theorem transverseScale_locally_uniform_highEnergy_of_fixedTransverse
    (α : Cell → ℝ) (hs : SmoothPeriodicScalar (fun x => (α x : ℂ)))
    (G : TransverseCell → Fin 2 → Fin 2 → ℝ)
    (c : TransversePhase) (ψ : Cell → ℝ)
    (hfixed : ∀ R > 0, ∃ ε > 0, ∃ M : ℝ, ∀ r : Cell → ℝ,
      SmoothPeriodicScalar (fun x => (r x : ℂ)) → AxialDerivativesBounded 4 ε r →
      NoFlatOn (closedSlopeField ((fun x => R⁻¹*α x)+r) G c ψ) (Ioi M)) :
    ∀ R > 0, ∃ M : ℝ, ∀ᶠ R' in 𝓝 R, 0 < R' →
      NoFlatOn (closedSlopeField α (scaleTransverseTensor G R') c ψ) (Ioi M) := by
  intro R hR
  obtain ⟨ε,hε,M,hM⟩ := hfixed R hR
  obtain ⟨B,hB,hBd⟩ := exists_axialDerivativesBounded_of_smooth hs 4
  have hCont : ContinuousAt (fun t : ℝ => |t⁻¹-R⁻¹| * B) R :=
    (((continuousAt_id.inv₀ hR.ne').sub continuousAt_const).abs).mul continuousAt_const
  have hNear := hCont.eventually_lt continuousAt_const (show |R⁻¹-R⁻¹| * B < ε by simpa using hε)
  have hTop : Iio (R+1) ∈ 𝓝 R := Iio_mem_nhds (lt_add_one R)
  refine ⟨(R+1)*max M 0,?_⟩
  filter_upwards [hNear,hTop] with t ht htop ht₀
  let r : Cell → ℝ := fun x => (t⁻¹-R⁻¹)*α x
  have hrs : SmoothPeriodicScalar (fun x => (r x : ℂ)) := by
    simp only [r,Complex.ofReal_mul]
    exact contDiff_const.mul hs
  have hrB : AxialDerivativesBounded 4 ε r :=
    fun n hn x => ((axialDerivativesBounded_const_mul hBd (t⁻¹-R⁻¹)) n hn x).trans ht.le
  have he : ((fun x => R⁻¹*α x)+r) = fun x => t⁻¹*α x := by
    funext x
    simp only [Pi.add_apply,r]
    ring
  have hTail := hM r hrs hrB
  rw [he] at hTail
  intro E hE
  have hDiv : M < E/t := by
    apply (lt_div_iff₀ ht₀).mpr
    calc
      M*t ≤ max M 0*t := mul_le_mul_of_nonneg_right (le_max_left _ _) ht₀.le
      _ = t*max M 0 := mul_comm _ _
      _ ≤ (R+1)*max M 0 := mul_le_mul_of_nonneg_right htop.le (le_max_right _ _)
      _ < E := hE
  obtain ⟨k,hk⟩ := hTail _ hDiv
  exact ⟨k,fun hp => hk ((closedSlopeField_scaleTransverse_present_iff α G c ψ ht₀.ne' k E).mp hp)⟩

end PeriodicAcoustic.Class40


