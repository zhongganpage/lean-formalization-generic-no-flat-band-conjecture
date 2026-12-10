import PeriodicAcoustic.GenericMeanPathUnconditional

/-! Empty interior of the flat-energy locus in a fixed Fourier coefficient space. -/

noncomputable section

open Set
open scoped Topology

namespace PeriodicAcoustic.Remark136

/-- The real and complex symmetric matrix coordinates of a fixed frequency list. -/
abbrev FourierCoordinates (S : Finset Index) :=
  {B : Fin 3 → Fin 3 → ℝ // ∀ i j, B i j = B j i} ×
    (S → {B : Fin 3 → Fin 3 → ℂ // ∀ i j, B i j = B j i})

/-- Materialize the fixed-support coordinates as a finite Fourier tensor. -/
def FourierCoordinates.tensor {S : Finset Index} (x : FourierCoordinates S) : TrigTensor where
  frequencies := S
  background := x.1.1
  amplitude g := if h : g ∈ S then (x.2 ⟨g, h⟩).1 else 0
  background_symm := x.1.2
  amplitude_symm g hg := by simpa only [dite_eq_left hg] using (x.2 ⟨g, hg⟩).2

/-- Coefficient-space lift of the interpolation to the arithmetic mean. -/
def FourierCoordinates.meanPath {S : Finset Index} (x : FourierCoordinates S) (t : ℝ) :
    FourierCoordinates S :=
  (⟨fun i j => (1 - t) * x.1.1 i j + t * x.tensor.meanMatrix i j, by
      intro i j
      dsimp
      rw [x.1.2 i j, x.tensor.meanMatrix_symm i j]⟩,
    fun g => ⟨fun i j => ((1 - t : ℝ) : ℂ) * (x.2 g).1 i j, by
      intro i j
      dsimp
      rw [(x.2 g).2 i j]⟩)

@[simp] theorem FourierCoordinates.meanPath_zero {S : Finset Index} (x : FourierCoordinates S) :
    x.meanPath 0 = x := by
  apply Prod.ext
  · apply Subtype.ext
    funext i j
    simp [meanPath]
  · funext g
    apply Subtype.ext
    funext i j
    simp [meanPath]

theorem FourierCoordinates.continuous_meanPath {S : Finset Index} (x : FourierCoordinates S) :
    Continuous x.meanPath := by
  apply Continuous.prodMk
  · apply Continuous.subtype_mk
    exact continuous_pi fun i => continuous_pi fun j => by
      change Continuous (fun t : ℝ => (1 - t) * x.1.1 i j + t * x.tensor.meanMatrix i j)
      fun_prop
  · apply continuous_pi
    intro g
    apply Continuous.subtype_mk
    exact continuous_pi fun i => continuous_pi fun j => by
      change Continuous (fun t : ℝ => ((1 - t : ℝ) : ℂ) * (x.2 g).1 i j)
      fun_prop

theorem FourierCoordinates.meanPath_tensor_field {S : Finset Index} (x : FourierCoordinates S)
    (t : ℝ) : (x.meanPath t).tensor.field = (x.tensor.meanPath t).field := by
  funext y i j
  simp only [TrigTensor.field, tensor, TrigTensor.meanPath, meanPath]
  congr 1
  apply Finset.sum_congr rfl
  intro g hg
  simp [hg]

/-- In the ambient fixed-support coordinates, the flat-energy locus in any
energy window has empty interior on every uniformly elliptic coefficient region. -/
theorem interior_windowFlat_eq_empty {S : Finset Index} (K : Set (FourierCoordinates S))
    (W : Set ℝ) {a : ℝ} (ha : 0 < a)
    (hK : ∀ x ∈ K, RealElliptic x.tensor.field a) :
    interior {x ∈ K | ∃ E ∈ W, Flat x.tensor.field E} = ∅ := by
  let F : Set (FourierCoordinates S) := {x ∈ K | ∃ E ∈ W, Flat x.tensor.field E}
  change interior F = ∅
  apply Set.eq_empty_iff_forall_notMem.mpr
  intro x hx
  have hxK : x ∈ K := (interior_subset hx : x ∈ F).1
  have hF : F ∈ 𝓝 (x.meanPath 0) := by simpa using mem_interior_iff_mem_nhds.mp hx
  have hnear : x.meanPath ⁻¹' F ∈ 𝓝 (0 : ℝ) :=
    x.continuous_meanPath.continuousAt.preimage_mem_nhds hF
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp hnear
  obtain ⟨t, ht, htε, hno⟩ := x.tensor.meanPath_exists_noFlat_near_zero_unconditional ha
    (hK x hxK) hε
  have htball : t ∈ Metric.ball (0 : ℝ) ε := by
    simpa [Metric.mem_ball, Real.dist_eq, abs_of_pos ht] using htε.trans_le (min_le_left ε 1)
  obtain ⟨_, E, _, hE⟩ := (hball htball : x.meanPath t ∈ F)
  rw [x.meanPath_tensor_field t] at hE
  exact (noFlatOn_iff_not_flat _ _).mp hno E (mem_univ E) hE

end PeriodicAcoustic.Remark136
