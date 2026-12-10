import PeriodicAcoustic.Class43EllipseCounting
import PeriodicAcoustic.Class38LayeredPhysicalCross
import PeriodicAcoustic.TransverseOmissionPersistence

/-! Reciprocal periodicity and maximum attainment for the full transverse
Rayleigh bottom with the axial slice potential. -/

noncomputable section

open MeasureTheory Set UnitAddTorus
open scoped ComplexConjugate InnerProductSpace

namespace PeriodicAcoustic.Class43

attribute [local instance] circleHaarMeasureSpace

private def shiftRayleighVector {k l : Phase} (r : Index)
    (h : ∀ j, l j = k j-2*Real.pi*(r j : ℝ)) (u : FormVector k) : FormVector l where
  val := characterL2Mul r u.val
  grad j := characterL2Mul r (u.grad j)
  grad_coeff j n := by
    rw [characterL2Mul_coeff,characterL2Mul_coeff,u.grad_coeff]
    congr 2
    simp only [momentum,h,Pi.sub_apply,Int.cast_sub]
    ring

private theorem character_norm (r : Index) (x : Cell) : ‖mFourier r x‖ = 1 := by
  simp [mFourier,fourier_apply,norm_prod,Circle.norm_coe]

private theorem shiftRayleighVector_weakForm (A : Field) {k l : Phase} (r : Index)
    (h : ∀ j, l j = k j-2*Real.pi*(r j : ℝ)) (u : FormVector k) :
    weakForm A (shiftRayleighVector r h u) (shiftRayleighVector r h u) = weakForm A u u := by
  unfold weakForm
  apply integral_congr_ae
  filter_upwards [ae_all_iff.mpr (fun j => characterL2Mul_ae r (u.grad j))] with x hx
  have hc : conj (mFourier r x) * mFourier r x = 1 := by
    rw [← Complex.normSq_eq_conj_mul_self,Complex.normSq_eq_norm_sq,character_norm]
    norm_num
  have hi (a b : ℂ) : inner ℂ (mFourier r x*a) (mFourier r x*b) = inner ℂ a b := by
    simp only [RCLike.inner_apply,map_mul]
    calc
      _ = (conj (mFourier r x)*mFourier r x)*(b*conj a) := by ring
      _ = _ := by rw [hc,one_mul]
  simp only [pairing,shiftRayleighVector,hx,hi]

private theorem character_threshold_re {α : Cell → ℝ} (hα : Continuous α)
    (hα₀ : ∀ x, 0 ≤ α x) (r : Index) (u : CellL2) :
    (inner ℂ (characterL2Mul r u)
      (axialThresholdMultiplier hα hα₀ (characterL2Mul r u))).re =
      (inner ℂ u (axialThresholdMultiplier hα hα₀ u)).re := by
  unfold axialThresholdMultiplier axialSliceThreshold
  rw [(potentialOperator_re_eq_weighted_integral _ _ _).2,
    (potentialOperator_re_eq_weighted_integral _ _ _).2]
  apply integral_congr_ae
  filter_upwards [characterL2Mul_ae r u] with x hx
  rw [hx,norm_mul,character_norm,one_mul]

private theorem transverseRayleighValues_subset_of_shift
    (α : Cell → ℝ) (G : TransverseCell → Fin 2 → Fin 2 → ℝ)
    (hα : Continuous α) (hα₀ : ∀ x, 0 ≤ α x) (δ : ℝ) {b c : TransversePhase}
    (r : Index) (hr : r 0 = 0)
    (h : ∀ j, linkedPhase c 0 0 j = linkedPhase b 0 0 j-2*Real.pi*(r j : ℝ)) :
    transverseRayleighValues α G hα hα₀ δ b ⊆ transverseRayleighValues α G hα hα₀ δ c := by
  rintro e ⟨u,hu,hzero,rfl⟩
  let v := shiftRayleighVector r h u
  have hn : ‖v.val‖ = ‖u.val‖ := Class38.characterL2Mul_norm_eq r u.val
  refine ⟨v,norm_ne_zero_iff.mp (hn.trans_ne (norm_ne_zero_iff.mpr hu)),?_,?_⟩
  · intro n hn'
    change mFourierCoeff (characterL2Mul r u.val) n = 0
    rw [characterL2Mul_coeff]
    exact hzero (n-r) (by simpa only [Pi.sub_apply,hr,sub_zero] using hn')
  · rw [show weakForm (stationaryField (fun _ => 0) G 0) v v =
        weakForm (stationaryField (fun _ => 0) G 0) u u from shiftRayleighVector_weakForm _ r h u,
      show (inner ℂ v.val (axialThresholdMultiplier hα hα₀ v.val)).re =
        (inner ℂ u.val (axialThresholdMultiplier hα hα₀ u.val)).re from
        character_threshold_re hα hα₀ r u.val,hn]

/-- The entire transverse Rayleigh set is invariant under a transverse
reciprocal lattice shift. Character multiplication preserves axial label
zero, the kinetic form, and the slice potential. -/
theorem transverseRayleighValues_add_latticeShift
    (α : Cell → ℝ) (G : TransverseCell → Fin 2 → Fin 2 → ℝ)
    (hα : Continuous α) (hα₀ : ∀ x, 0 ≤ α x) (δ : ℝ)
    (b : TransversePhase) (r : TransverseIndex) :
    transverseRayleighValues α G hα hα₀ δ (b+transverseLatticeShift (2*Real.pi) r) =
      transverseRayleighValues α G hα hα₀ δ b := by
  let ρ : Index := Fin.cases 0 r
  apply Set.Subset.antisymm
  · apply transverseRayleighValues_subset_of_shift α G hα hα₀ δ ρ rfl
    intro i
    refine Fin.cases ?_ (fun j => ?_) i
    · simp [linkedPhase,ρ]
    · simp [linkedPhase,ρ,transverseLatticeShift,Pi.add_apply]
  · apply transverseRayleighValues_subset_of_shift α G hα hα₀ δ (-ρ)
      (by simp [ρ,Pi.neg_apply])
    intro i
    refine Fin.cases ?_ (fun j => ?_) i
    · simp [linkedPhase,ρ,Pi.neg_apply]
    · simp [linkedPhase,ρ,transverseLatticeShift,Pi.add_apply,Pi.neg_apply]

theorem transverseRayleighBottom_add_latticeShift
    (α : Cell → ℝ) (G : TransverseCell → Fin 2 → Fin 2 → ℝ)
    (hα : Continuous α) (hα₀ : ∀ x, 0 ≤ α x) (δ : ℝ)
    (b : TransversePhase) (r : TransverseIndex) :
    transverseRayleighBottom α G hα hα₀ δ (b+transverseLatticeShift (2*Real.pi) r) =
      transverseRayleighBottom α G hα hα₀ δ b :=
  congrArg sInf (transverseRayleighValues_add_latticeShift α G hα hα₀ δ b r)

private theorem exists_reciprocal_phase_representative (p : TransversePhase) :
    ∃ (q : TransversePhase) (r : TransverseIndex), (∀ j, |q j| ≤ Real.pi) ∧
      q+transverseLatticeShift (2*Real.pi) r = p := by
  let t (j : Fin 2) := p j/(2*Real.pi)
  let r (j : Fin 2) : ℤ := round (t j)
  let q (j : Fin 2) := (2*Real.pi)*(t j-(r j : ℝ))
  have hp : 0 < 2*Real.pi := by positivity
  have hq (j : Fin 2) : |q j| ≤ Real.pi := by
    dsimp only [q,r]
    rw [abs_mul,abs_of_pos hp]
    calc
      _ ≤ (2*Real.pi)*(1/2) := mul_le_mul_of_nonneg_left (abs_sub_round (t j)) hp.le
      _ = _ := by ring
  refine ⟨q,r,hq,?_⟩
  funext j
  simp only [Pi.add_apply,transverseLatticeShift,q,t]
  field_simp [Real.pi_ne_zero]
  ring

/-- The bottom has a uniform modulus over the full phase plane,
including across the boundary of a Brillouin square. -/
theorem uniformContinuous_transverseRayleighBottom
    (α : Cell → ℝ) (G : TransverseCell → Fin 2 → Fin 2 → ℝ)
    (hα : Continuous α) (hα₀ : ∀ x, 0 ≤ α x)
    (hG : ∀ i j, Continuous fun y => G y i j)
    (hG₀ : RealElliptic (stationaryField (fun _ => 0) G 0) 0)
    {δ : ℝ} (hδ : δ ≤ 1) :
    UniformContinuous (transverseRayleighBottom α G hα hα₀ δ) := by
  let f := transverseRayleighBottom α G hα hα₀ δ
  let Q := Icc (fun _ : Fin 2 => -(Real.pi+1)) (fun _ => Real.pi+1)
  have hc := transverseRayleighBottom_continuous α G hα hα₀ hG hG₀ hδ
  have hUC : UniformContinuousOn f Q :=
    (show IsCompact Q from isCompact_Icc).uniformContinuousOn_of_continuous hc.continuousOn
  rw [Metric.uniformContinuous_iff]
  intro ε hε
  obtain ⟨ρ,hρ,hmod⟩ := Metric.uniformContinuousOn_iff.mp hUC ε hε
  refine ⟨min ρ 1,lt_min hρ zero_lt_one,?_⟩
  intro p q hd
  obtain ⟨p',r,hp',hp⟩ := exists_reciprocal_phase_representative p
  let q' := q-transverseLatticeShift (2*Real.pi) r
  have hq : q'+transverseLatticeShift (2*Real.pi) r = q := sub_add_cancel _ _
  have hdist : dist p' q' = dist p q := by
    rw [dist_eq_norm,dist_eq_norm]
    congr 1
    rw [← hp]
    dsimp only [q']
    abel
  have hpQ (j : Fin 2) : |p' j| ≤ Real.pi+1 := (hp' j).trans (by linarith)
  have hqQ (j : Fin 2) : |q' j| ≤ Real.pi+1 := by
    have hnear : dist p' q' < 1 := hdist ▸ hd.trans_le (min_le_right _ _)
    have hcoord := (dist_pi_lt_iff zero_lt_one).mp hnear j
    rw [Real.dist_eq,abs_sub_comm] at hcoord
    calc
      |q' j| = |(q' j-p' j)+p' j| := by rw [sub_add_cancel]
      _ ≤ |q' j-p' j|+|p' j| := abs_add_le _ _
      _ ≤ _ := by linarith only [hcoord,hp' j]
  have hmem (x : TransversePhase) (hx : ∀ j, |x j| ≤ Real.pi+1) : x ∈ Q :=
    ⟨fun j => (abs_le.mp (hx j)).1,fun j => (abs_le.mp (hx j)).2⟩
  have hfp : f p = f p' := hp ▸ transverseRayleighBottom_add_latticeShift α G hα hα₀ δ p' r
  have hfq : f q = f q' := hq ▸ transverseRayleighBottom_add_latticeShift α G hα hα₀ δ q' r
  change dist (f p) (f q) < ε
  rw [hfp,hfq]
  exact hmod p' (hmem p' hpQ) q' (hmem q' hqQ) (hdist ▸ hd.trans_le (min_le_left _ _))

/-- The variational bottom has a global maximizing phase in a closed
Brillouin square. The proof allows every `δ ≤ 1`. -/
theorem exists_transverseRayleighBottom_maximizer
    (α : Cell → ℝ) (G : TransverseCell → Fin 2 → Fin 2 → ℝ)
    (hα : Continuous α) (hα₀ : ∀ x, 0 ≤ α x)
    (hG : ∀ i j, Continuous fun y => G y i j)
    (hG₀ : RealElliptic (stationaryField (fun _ => 0) G 0) 0)
    {δ : ℝ} (hδ : δ ≤ 1) :
    ∃ b : TransversePhase, (∀ j, |b j| ≤ Real.pi) ∧
      ∀ p, transverseRayleighBottom α G hα hα₀ δ p ≤
        transverseRayleighBottom α G hα hα₀ δ b := by
  let Q := Icc (fun _ : Fin 2 => -Real.pi) (fun _ => Real.pi)
  have hne : Q.Nonempty := ⟨0,fun i => neg_nonpos.mpr Real.pi_pos.le,fun i => Real.pi_pos.le⟩
  have hc := transverseRayleighBottom_continuous α G hα hα₀ hG hG₀ hδ
  obtain ⟨b,hb,hMax⟩ := (show IsCompact Q from isCompact_Icc).exists_isMaxOn hne hc.continuousOn
  refine ⟨b,fun j => abs_le.mpr ⟨hb.1 j,hb.2 j⟩, fun p => ?_⟩
  obtain ⟨q,r,hq,hpq⟩ := exists_reciprocal_phase_representative p
  have hqQ : q ∈ Q := ⟨fun j => (abs_le.mp (hq j)).1,fun j => (abs_le.mp (hq j)).2⟩
  rw [← hpq,transverseRayleighBottom_add_latticeShift]
  exact hMax hqQ

/-- At zero slope the bottom exclusion window can be taken up to the
maximum of the transverse Rayleigh bottom with the full axial slice
potential. The transverse omission input remains explicit. -/
theorem exists_stationaryField_zeroSlope_noFlatOn_below_maximum
    (α : Cell → ℝ) (G : TransverseCell → Fin 2 → Fin 2 → ℝ)
    (hα : Continuous α) (hG : ∀ i j, Continuous fun y => G y i j)
    (hGsym : ∀ y i j, G y i j = G y j i)
    (hG₀ : RealElliptic (stationaryField (fun _ => 0) G 0) 0)
    {a : ℝ} (ha : 0 ≤ a) (hαa : ∀ x, a ≤ α x)
    (homit : ∀ E (U : Set TransversePhase), IsOpen U → U.Nonempty →
      ∃ p ∈ U, ¬ TransversePresent G p E) :
    ∃ b : TransversePhase, (∀ j, |b j| ≤ Real.pi) ∧
      (∀ p, transverseRayleighBottom α G hα (fun x => ha.trans (hαa x)) 0 p ≤
        transverseRayleighBottom α G hα (fun x => ha.trans (hαa x)) 0 b) ∧
      NoFlatOn (stationaryField α G 0)
        (Iio (transverseRayleighBottom α G hα (fun x => ha.trans (hαa x)) 0 b)) := by
  have hα₀ (x : Cell) : 0 ≤ α x := ha.trans (hαa x)
  obtain ⟨b,hb,hMax⟩ :=
    exists_transverseRayleighBottom_maximizer α G hα hα₀ hG hG₀ zero_le_one
  refine ⟨b,hb,hMax,?_⟩
  intro E hE
  apply not_forall.mp
  exact stationaryField_not_flat_zeroSlope_of_transverseBottom α G b hα hG hGsym hG₀
    ha hαa (transverseRayleighBottom_continuous α G hα hα₀ hG hG₀ zero_le_one) (homit E) hE

/-- Strict positivity of the transverse block and one omitting
transverse phase at each energy suffice for the zero-slope window.
The single-phase omission is the external spectral input. -/
theorem exists_stationaryField_zeroSlope_noFlatOn_below_maximum_of_omission
    (α : Cell → ℝ) (G : TransverseCell → Fin 2 → Fin 2 → ℝ)
    (hα : Continuous α) (hG : ∀ i j, Continuous fun y => G y i j)
    (hGsym : ∀ y i j, G y i j = G y j i)
    (hGpos : ∀ y (z : TransversePhase), z ≠ 0 → 0 < ∑ i, ∑ j, G y i j*(z i*z j))
    {a : ℝ} (ha : 0 ≤ a) (hαa : ∀ x, a ≤ α x)
    (homit : ∀ E, ∃ b, ¬ TransversePresent G b E) :
    ∃ b : TransversePhase, (∀ j, |b j| ≤ Real.pi) ∧
      (∀ p, transverseRayleighBottom α G hα (fun x => ha.trans (hαa x)) 0 p ≤
        transverseRayleighBottom α G hα (fun x => ha.trans (hαa x)) 0 b) ∧
      NoFlatOn (stationaryField α G 0)
        (Iio (transverseRayleighBottom α G hα (fun x => ha.trans (hαa x)) 0 b)) := by
  have hG₀ : RealElliptic (stationaryField (fun _ => 0) G 0) 0 := by
    apply stationaryHorizontal_zeroSlope_nonnegative
    intro y z
    by_cases hz : z = 0
    · simp [hz]
    · exact (hGpos y z hz).le
  exact exists_stationaryField_zeroSlope_noFlatOn_below_maximum α G hα hG hGsym hG₀
    ha hαa (fun E => exists_transverse_omitted_in_open G hG hGsym hGpos E (homit E))

end PeriodicAcoustic.Class43

