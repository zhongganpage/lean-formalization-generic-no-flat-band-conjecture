import PeriodicAcoustic.Class36GenericPaths
import PeriodicAcoustic.Class37StrongTransverse
import PeriodicAcoustic.Class40WindowStability

/-! An all-energy comparison parameter and uniform upper energy cutoffs
give locally finite exceptional transverse scales. The same mechanism
gives finitely many exceptions on a compact axial interpolation. -/

noncomputable section

open Set Filter UnitAddTorus
open scoped BigOperators ContDiff Topology

namespace PeriodicAcoustic.Class40

open Class35 Class37 Class43
attribute [local instance] circleHaarMeasureSpace

/-- An all-energy affine anchor turns a high-energy cutoff on the
parameter interval into genuine finite exceptional parameters. -/
theorem affine_flatParameters_finite_of_highEnergy (A B : Field)
    (hA : BoundedField A) (hB : BoundedField B)
    (hBc : ∀ i j, Continuous (fun x => B x i j))
    (hsym : ∀ t x i j, affineField A B t x i j = affineField A B t x j i)
    (h0 : (0 : ℝ) ∈ incrementEllipticityDomain A B)
    (hanchor : NoFlatOn A univ) {l u : ℝ} (hlu : l ≤ u)
    (hI : Icc l u ⊆ incrementEllipticityDomain A B) {M : ℝ}
    (hhigh : ∀ t ∈ Icc l u, NoFlatOn (affineField A B t) (Ioi M)) :
    {t ∈ Icc l u | ∃ E, Flat (affineField A B t) E}.Finite := by
  have hfin := UniformAffineCover.affine_flatParameters_finite_on_window A B hA hB
    (UniformAffineChecker.isOpen_natural_affine_domain A B hBc)
    (UniformAffineCover.incrementDomain_ordConnected A B).isPreconnected h0 hsym (fun _ h => h)
    hanchor hlu hI (E₀ := 0) (E₁ := M) le_rfl
  apply hfin.subset
  rintro t ⟨ht,E,hE⟩
  obtain ⟨a,ha,hell⟩ := hI ht
  have hE₀ : 0 ≤ E := present_nonneg ha.le (affineField_bounded _ _ hA hB t) hell (hE 0)
  have hEM : E ≤ M := by
    by_contra! h
    exact (noFlatOn_iff_not_flat _ _).mp (hhigh t ht) E h hE
  exact ⟨ht,E,⟨hE₀,hEM⟩,hE⟩

private theorem scaledTransverse_quadratic_pos
    (G : TransverseCell → Fin 2 → Fin 2 → ℝ)
    (hG : ∀ y (v : TransversePhase), v ≠ 0 → 0 < ∑ i, ∑ j, G y i j*(v i*v j))
    {R : ℝ} (hR : 0 < R) (y : TransverseCell) (v : TransversePhase) (hv : v ≠ 0) :
    0 < ∑ i, ∑ j, scaleTransverseTensor G R y i j*(v i*v j) := by
  simp only [scaleTransverseTensor, mul_assoc, ← Finset.mul_sum]
  exact mul_pos hR (hG y v hv)

/-- Transverse scaling is literally an affine path after the periodic
shear, with direction the purely transverse piece. -/
theorem stationaryField_scaleTransverse_affine
    (α : Cell → ℝ) (G : TransverseCell → Fin 2 → Fin 2 → ℝ)
    (c : TransversePhase) (R t : ℝ) :
    affineField (stationaryField α (scaleTransverseTensor G R) c)
      (stationaryField 0 G c) t =
        stationaryField α (scaleTransverseTensor G (R+t)) c := by
  funext x i j
  simp only [affineField, stationaryField, scaleTransverseTensor,
    Pi.zero_apply, ite_self, zero_add]
  rw [add_assoc, Finset.mul_sum, ← Finset.sum_add_distrib]
  congr 1
  apply Finset.sum_congr rfl
  intro p _
  rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro q _
  ring

set_option maxHeartbeats 800000 in
/-- The exceptional positive transverse scales locally form a finite set,
given one all-energy regular scale and uniform high-energy exclusion on
compact scale intervals. The collision argument uses the actual fibres. -/
theorem transverseScale_flatParameters_finite_of_highEnergy
    (α : Cell → ℝ) (hα : Continuous α) (hαpos : ∀ x, 0 < α x)
    (G : TransverseCell → Fin 2 → Fin 2 → ℝ)
    (hG : ∀ i j, Continuous fun y => G y i j) (hGsym : ∀ y i j, G y i j = G y j i)
    (hGpos : ∀ y (v : TransversePhase), v ≠ 0 →
      0 < ∑ i, ∑ j, G y i j*(v i*v j))
    (c : TransversePhase) {ψ : Cell → ℝ} (hp : TransverseFunction ψ)
    (hψ : ContDiff ℝ ∞ (ψ ∘ torusProjection)) {Rref : ℝ} (hRef : 0 < Rref)
    (hanchor : NoFlatOn (closedSlopeField α (scaleTransverseTensor G Rref) c ψ) univ)
    {l u : ℝ} (hl : 0 < l) (hlu : l ≤ u)
    (hhigh : ∃ M : ℝ, ∀ R ∈ Icc l u,
      NoFlatOn (closedSlopeField α (scaleTransverseTensor G R) c ψ) (Ioi M)) :
    {R ∈ Icc l u | ∃ E, Flat (closedSlopeField α (scaleTransverseTensor G R) c ψ) E}.Finite := by
  obtain ⟨M,hM⟩ := hhigh
  let q := transportedAxialProfile α ψ
  let A := stationaryField q (scaleTransverseTensor G Rref) c
  let B := stationaryField 0 G c
  let D := incrementEllipticityDomain A B
  have hq : Continuous q := Class36.continuous_transportedAxialProfile hα hψ
  have hA := continuous_boundedField (stationaryField_continuous q (scaleTransverseTensor G Rref) c hq
    (scaleTransverseTensor_continuous G hG Rref))
  have hBc := stationaryField_continuous (0 : Cell → ℝ) G c continuous_const hG
  have hB := continuous_boundedField hBc
  have hField (t : ℝ) : affineField A B t = stationaryField q (scaleTransverseTensor G (Rref+t)) c :=
    stationaryField_scaleTransverse_affine q G c Rref t
  have hD (t : ℝ) (ht : 0 < Rref+t) : t ∈ D := by
    change ∃ a > 0, RealElliptic (affineField A B t) a
    rw [hField t]
    exact (positiveField_iff_uniform (stationaryField_continuous q (scaleTransverseTensor G (Rref+t)) c hq
      (scaleTransverseTensor_continuous G hG (Rref+t)))).mp
        (stationaryField_positive q _ c (fun x => hαpos _)
          (scaledTransverse_quadratic_pos G hGpos ht))
  have he (t : ℝ) (W : Set ℝ) :
      NoFlatOn (closedSlopeField α (scaleTransverseTensor G (Rref+t)) c ψ) W ↔
        NoFlatOn (affineField A B t) W := by
    rw [hField t]
    exact closedSlopeField_noFlatOn_iff _ _ c hp hψ W
  have hSt (t : ℝ) (ht : t ∈ Icc (l-Rref) (u-Rref)) : Rref+t ∈ Icc l u := by
    constructor <;> linarith only [ht.1,ht.2]
  have hInterval : Icc (l-Rref) (u-Rref) ⊆ D := fun t ht =>
    hD t (hl.trans_le (hSt t ht).1)
  have hsym (t : ℝ) (x : Cell) (i j : Fin 3) : affineField A B t x i j = affineField A B t x j i := by
    rw [hField t]
    exact stationaryField_symmetric q _ c (fun y i j => by simp only [scaleTransverseTensor,hGsym y i j]) x i j
  have hAnchor : NoFlatOn A univ :=
    (closedSlopeField_noFlatOn_iff α (scaleTransverseTensor G Rref) c hp hψ _).mp hanchor
  have h0 : (0 : ℝ) ∈ D := hD 0 (by rwa [add_zero])
  have hfin := affine_flatParameters_finite_of_highEnergy A B hA hB hBc hsym h0 hAnchor
    (sub_le_sub_right hlu Rref) hInterval (fun t ht => (he t _).mp (hM _ (hSt t ht)))
  apply (hfin.image (fun t => Rref+t)).subset
  rintro R ⟨hR,E,hE⟩
  let t := R-Rref
  have ht : t ∈ Icc (l-Rref) (u-Rref) :=
    ⟨sub_le_sub_right hR.1 _,sub_le_sub_right hR.2 _⟩
  have hRt : Rref+t = R := by dsimp [t]; ring
  have hf : Flat (affineField A B t) E := by
    intro k
    rw [hField t,hRt]
    exact (closedSlopeField_present_iff α (scaleTransverseTensor G R) c hp hψ k E).mp (hE k)
  exact ⟨t,⟨ht,E,hf⟩,hRt⟩

/-- The compact axial interpolation from a smaller constant has finitely
many exceptional parameters under a uniform high-energy cutoff. -/
theorem axialInterpolation_flatParameters_finite_of_highEnergy
    (α : Cell → ℝ) (hα : Continuous α) {a : ℝ} (ha : 0 < a)
    (hαpos : ∀ x, a < α x)
    (G : TransverseCell → Fin 2 → Fin 2 → ℝ)
    (hG : ∀ i j, Continuous fun y => G y i j) (hGsym : ∀ y i j, G y i j = G y j i)
    (hGpos : ∀ y (v : TransversePhase), v ≠ 0 → 0 < ∑ i, ∑ j, G y i j*(v i*v j))
    (c : TransversePhase) {ψ : Cell → ℝ} (hp : TransverseFunction ψ)
    (hψ : ContDiff ℝ ∞ (ψ ∘ torusProjection))
    (homit : ∀ E : ℝ, ∃ b, ¬ TransversePresent G b E)
    (hhigh : ∃ M : ℝ, ∀ η ∈ Icc (0 : ℝ) 1,
      NoFlatOn (closedSlopeField (fun x => a+η*(α x-a)) G c ψ) (Ioi M)) :
    {η ∈ Icc (0 : ℝ) 1 | ∃ E, Flat (closedSlopeField (fun x => a+η*(α x-a)) G c ψ) E}.Finite := by
  let r : Cell → ℝ := fun x => α x-a
  have hr : Continuous r := hα.sub continuous_const
  have hAnchor : NoFlatOn (closedSlopeField (fun _ => a) G c ψ) univ := by
    have h := closedSlopeAxialHarmonic_noFlatOn_of_transverse_omission 1 Nat.one_pos
        (fun _ => a) continuous_const (fun _ => 0) continuous_const
        (fun _ => by simpa only [norm_zero,mul_zero] using ha) G hG hGsym hGpos c hp hψ univ
        (fun E _ => homit E)
    have he : axialHarmonicProfile 1 (fun _ => a) (fun _ => 0) = fun _ => a := by
      funext x
      simp [axialHarmonicProfile]
    rwa [Nat.cast_one, he] at h
  have hpos (η : ℝ) (hη : 0 ≤ η) (x : Cell) : 0 < a+η*r x :=
    add_pos_of_pos_of_nonneg ha (mul_nonneg hη (sub_pos.mpr (hαpos x)).le)
  have hI : Icc (0 : ℝ) 1 ⊆ Class36.positiveProfileScales (fun _ => a) r :=
    fun η hη x => hpos η hη.1 x
  obtain ⟨M,hM⟩ := hhigh
  have hfin := (Class36.closedSlope_scaledProfile_exceptions (fun _ => a) r continuous_const hr
    (fun _ => ha) G hG hGsym hGpos c hp hψ hAnchor).2 0 1 M zero_le_one hI
  apply hfin.subset
  rintro η ⟨hη,E,hE⟩
  have hEM : E ≤ M := by
    by_contra! h
    exact (noFlatOn_iff_not_flat _ _).mp (hM η hη) E h hE
  let q := transportedAxialProfile (fun x => a+η*r x) ψ
  have hq : Continuous q := Class36.continuous_transportedAxialProfile
    (continuous_const.add (continuous_const.mul hr)) hψ
  have hc := stationaryField_continuous q G c hq hG
  obtain ⟨γ,hγ,hγE⟩ := (positiveField_iff_uniform hc).mp
    (stationaryField_positive q G c (fun _ => hpos η hη.1 _) hGpos)
  have hE₀ : 0 ≤ E := present_nonneg hγ.le (continuous_boundedField hc) hγE
    ((closedSlopeField_present_iff (fun x => a+η*r x) G c hp hψ 0 E).mp (hE 0))
  exact ⟨hη,E,⟨hE₀,hEM⟩,hE⟩

end PeriodicAcoustic.Class40

