import PeriodicAcoustic.UniformApproximationJointCompleteness

/-! The joint spectral test with a total uniform coefficient error.
The external coordinates determining the error can have any finite
dimension. The checker itself uses a constant affine path. -/

open Filter MeasureTheory Set UnitAddTorus
open scoped Topology

namespace PeriodicAcoustic.UniformAffineChecker

open RationalTrigTensor

attribute [local instance] circleHaarMeasureSpace

private def zeroRationalTensor : RationalTrigTensor where
  frequencies := ∅
  background := 0
  amplitude := 0
  background_symm := fun _ _ => rfl
  amplitude_symm := fun _ _ _ _ => rfl

private theorem zeroRationalTensor_field : zeroRationalTensor.toTrig.field = 0 := by
  funext x i j
  simp [zeroRationalTensor,RationalTrigTensor.toTrig,TrigTensor.field]

private theorem affineField_zero_right (A : Field) (s : ℝ) : affineField A 0 s = A := by
  funext x i j
  simp [affineField]

private theorem continuous_zero_field (i j : Fin 3) : Continuous (fun x : Cell => (0 : Field) x i j) :=
  continuous_const

/-- Supply an entrywise error bound for the actual field directly. The
accepted certificate gives omission on the full closed energy interval. -/
theorem decodedAffineRectangleCheck_sound_of_uniformError (A : Field)
    (B : RationalTrigTensor) (b : AffineRectangleSpec) (δ : ℚ)
    {S F : Finset Index} (X : SchurTrial S F) (c : SchurPointWitness S)
    (hAcont : ∀ i j, Continuous (fun x => A x i j))
    (hSym : ∀ x i j, A x i j = A x j i)
    (hAB : EntrywiseUniformError A B.toTrig.field (δ : ℝ)) (hδ : 0 ≤ δ)
    (h : decodedAffineRectangleCheck (encodeAffineRectangleInput B b.zeroParameter δ 0 0 X c) = true) :
    ∀ e ∈ Icc (b.energyLo : ℝ) (b.energyHi : ℝ),
      ¬ Present A (normalizedRationalRealPhase b.phase) (fourierEnergyUnit * e) := by
  have hSym' (s : ℝ) : ∀ x i j, affineField A 0 s x i j = affineField A 0 s x j i := by
    rw [affineField_zero_right]
    exact hSym
  have hB : B.toTrig.field = affineField B.toTrig.field 0 (b.zeroParameter.referenceParam : ℝ) :=
    (affineField_zero_right _ _).symm
  have h0 : EntrywiseUniformError 0 0 ((0 : ℚ) : ℝ) := by
    intro i j
    filter_upwards [] with x using by norm_num
  have hD (i j : Fin 3) : ∀ᵐ x : Cell ∂volume, |(0 : Field) x i j| ≤ ((0 : ℚ) : ℝ) := by
    filter_upwards [] with x using by norm_num
  have hO := decodedAffineRectangleCheck_sound_at_real_phase A 0 B.toTrig.field 0 B b.zeroParameter δ 0 0
    X c hAcont continuous_zero_field hSym' hB hAB h0 hD hδ le_rfl le_rfl h
  have hs : (0 : ℝ) ∈ Icc (b.zeroParameter.paramLo : ℝ) (b.zeroParameter.paramHi : ℝ) := by
    simp [AffineRectangleSpec.zeroParameter]
  simpa only [affineField_zero_right,AffineRectangleSpec.zeroParameter] using hO 0 hs

private noncomputable def uniformReferenceName (A : Field) (B : ℕ → RationalTrigTensor) (δ : ℕ → ℚ)
    (hδ : ∀ n, 0 ≤ δ n) (hδlim : Tendsto (fun n => (δ n : ℝ)) atTop (𝓝 0))
    (hAB : ∀ n, EntrywiseUniformError A (B n).toTrig.field (δ n : ℝ)) : AffineReferenceName A 0 where
  intercept := B
  direction := fun _ => zeroRationalTensor
  reference := fun n _ => B n
  errorA := δ
  errorC := 0
  directionBound := 0
  errorA_nonneg := hδ
  errorC_nonneg := fun _ => le_rfl
  directionBound_nonneg := fun _ => le_rfl
  errorA_tendsto := hδlim
  errorC_tendsto := by simp
  errorA_sound := hAB
  errorC_sound := by
    intro n i j
    rw [zeroRationalTensor_field]
    filter_upwards [] with x using by norm_num
  directionBound_sound := by
    intro n i j
    rw [zeroRationalTensor_field]
    filter_upwards [] with x using by norm_num
  reference_eq := fun n t => by rw [zeroRationalTensor_field,affineField_zero_right]

/-- At an elliptic nonflat point, every convergent sequence of rational
reference tensors with certified shrinking errors produces a finite
certificate on an energy neighbourhood. The returned reference index
can also index the original coefficient box. -/
theorem exists_passing_zeroParameter_rectangle_of_uniformApproximations
    (A : Field) (B : ℕ → RationalTrigTensor) (δ : ℕ → ℚ)
    (hAcont : ∀ i j, Continuous (fun x => A x i j)) (hSym : ∀ x i j, A x i j = A x j i)
    (hδ : ∀ n, 0 ≤ δ n) (hδlim : Tendsto (fun n => (δ n : ℝ)) atTop (𝓝 0))
    (hAB : ∀ n, EntrywiseUniformError A (B n).toTrig.field (δ n : ℝ))
    (e : ℝ) {γ : ℝ} (hγ : 0 < γ) (hEll : RealElliptic A γ)
    (hO : ¬ Flat A (fourierEnergyUnit * e)) :
    ∃ (b : AffineRectangleSpec) (n : ℕ) (S F : Finset Index) (X : SchurTrial S F) (c : SchurPointWitness S),
      e ∈ Ioo (b.energyLo : ℝ) (b.energyHi : ℝ) ∧
      decodedAffineRectangleCheck (encodeAffineRectangleInput (B n) b.zeroParameter (δ n) 0 0 X c) = true := by
  have hSym' (s : ℝ) : ∀ x i j, affineField A 0 s x i j = affineField A 0 s x j i := by
    rw [affineField_zero_right]
    exact hSym
  have hEll' : RealElliptic (affineField A 0 0) γ := by rwa [affineField_zero_right]
  have hO' : ¬ Flat (affineField A 0 0) (fourierEnergyUnit * e) := by rwa [affineField_zero_right]
  obtain ⟨b,n,S,F,X,c,hp,_,hpass⟩ := exists_passing_affine_rectangle_of_not_flat A 0
    (uniformReferenceName A B δ hδ hδlim hAB) hAcont continuous_zero_field hSym'
    isOpen_univ (0,e) (mem_univ 0) hγ hEll' hO'
  have hb : b.paramLo ≤ b.paramHi := Rat.cast_le.mp (hp.1.1.le.trans hp.1.2.le)
  refine ⟨b,n,S,F,X,c,hp.2,?_⟩
  rw [decodedAffineRectangleCheck_zeroParameter _ _ _ _ _ hb]
  exact hpass

end PeriodicAcoustic.UniformAffineChecker
