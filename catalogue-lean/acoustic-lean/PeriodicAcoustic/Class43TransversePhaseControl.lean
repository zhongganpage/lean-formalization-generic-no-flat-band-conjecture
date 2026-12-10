import PeriodicAcoustic.Class43ShiftedSectors

/-! Relative phase control of the transverse Rayleigh quotients. -/

noncomputable section

open Filter MeasureTheory UnitAddTorus
open scoped BigOperators InnerProductSpace ComplexConjugate Topology

namespace PeriodicAcoustic

attribute [local instance] circleHaarMeasureSpace

private theorem pairing_upper {A : Field} {B : ℝ}
    (hB : ∀ x (v : Phase), (∑ i, ∑ j, A x i j * (v i*v j)) ≤ B*∑ i, v i^2)
    (x : Cell) (z : Fin 3 → ℂ) :
    (pairing A x z z).re ≤ B*∑ i, ‖z i‖^2 := by
  have hn : RealElliptic (-A) (-B) := by
    intro y v
    simpa only [Pi.neg_apply,neg_mul,Finset.sum_neg_distrib,neg_le_neg_iff] using
      neg_le_neg (hB y v)
  have hq := pairing_floor hn x z
  simp only [pairing,Pi.neg_apply,Complex.ofReal_neg,neg_mul,Finset.sum_neg_distrib,
    Complex.neg_re,neg_le_neg_iff] at hq
  exact hq

private theorem pairing_real_add_relative {A : Field} (hA : RealElliptic A 0)
    {η : ℝ} (hη : 0 < η) (x : Cell) (f g : Fin 3 → ℂ) :
    (pairing A x (f+g) (f+g)).re ≤
      (1+η)*(pairing A x f f).re+(1+η⁻¹)*(pairing A x g g).re := by
  let w : Fin 3 → ℂ := fun j => (η : ℂ)*f j-g j
  have hd := pairing_floor hA x w
  rw [zero_mul] at hd
  have hexp : (pairing A x w w).re =
      (η^2+η)*(pairing A x f f).re+(1+η)*(pairing A x g g).re-
        η*(pairing A x (f+g) (f+g)).re := by
    simp only [pairing,w,Pi.add_apply,Fin.sum_univ_three,RCLike.inner_apply,Complex.mul_re,
      Complex.mul_im,Complex.add_re,Complex.add_im,Complex.sub_re,Complex.sub_im,Complex.conj_re,
      Complex.conj_im,Complex.ofReal_re,Complex.ofReal_im]
    ring
  rw [hexp] at hd
  apply le_of_mul_le_mul_left ?_ hη
  calc
    η*(pairing A x (f+g) (f+g)).re ≤
        (η^2+η)*(pairing A x f f).re+(1+η)*(pairing A x g g).re := by linarith only [hd]
    _ = η*((1+η)*(pairing A x f f).re+(1+η⁻¹)*(pairing A x g g).re) := by
      field_simp [hη.ne']
      ring

/-- Keep the same periodic function and change only its shifted derivatives. -/
def rephaseFormVector {k : Phase} (l : Phase) (u : FormVector k) : FormVector l where
  val := u.val
  grad j := u.grad j+((l j-k j : ℝ) : ℂ) • u.val
  grad_coeff j n := by
    rw [← coefficientCLM_apply n,map_add,map_smul]
    simp only [coefficientCLM_apply,smul_eq_mul]
    rw [u.grad_coeff,← add_mul]
    congr 1
    simp only [momentum,Complex.ofReal_add,Complex.ofReal_sub]
    ring

/-- A relative form estimate under a change of real quasimomentum. The
coercive term is the original form, and the additive error is quadratic
in the momentum difference. -/
theorem rephaseFormVector_relative_upper {A : Field} (hA : BoundedField A) (hA₀ : RealElliptic A 0)
    {B : ℝ} (hB : ∀ x (v : Phase), (∑ i, ∑ j, A x i j * (v i*v j)) ≤ B*∑ i, v i^2)
    {η : ℝ} (hη : 0 < η) {k l : Phase} (u : FormVector k) :
    (weakForm A (rephaseFormVector l u) (rephaseFormVector l u)).re ≤
      (1+η)*(weakForm A u u).re +(1+η⁻¹)*B*(∑ i, (l i-k i)^2)*‖u.val‖^2 := by
  let v := rephaseFormVector l u
  let d := fun j => l j-k j
  let C := (1+η⁻¹)*B*(∑ i, (d i)^2)
  obtain ⟨hvi,hv⟩ := weakForm_re_eq_integral_pairing A hA v
  obtain ⟨hui,hu⟩ := weakForm_re_eq_integral_pairing A hA u
  have hmass : ∫ x, ‖u.val x‖^2 = ‖u.val‖^2 :=
    (mass_fourierCoeff _).symm.trans (mass_eq_norm _)
  have hmi : Integrable (fun x => ‖u.val x‖^2) :=
    (Lp.memLp u.val).integrable_norm_pow (by decide : 2 ≠ 0)
  change (weakForm A v v).re ≤ (1+η)*(weakForm A u u).re + C*‖u.val‖^2
  rw [hv,hu,← hmass,← integral_const_mul,← integral_const_mul,
    ← integral_add (hui.const_mul _) (hmi.const_mul _)]
  apply integral_mono_ae hvi ((hui.const_mul _).add (hmi.const_mul _))
  have hvgrad (j : Fin 3) : ∀ᵐ x ∂(volume : Measure Cell),
      v.grad j x = u.grad j x+(d j : ℂ)*u.val x := by
    filter_upwards [Lp.coeFn_add (u.grad j) ((d j : ℂ) • u.val),Lp.coeFn_smul (d j : ℂ) u.val] with x ha hs
    change (u.grad j+((d j : ℂ) • u.val) : CellL2) x = _
    rw [ha,Pi.add_apply,hs,Pi.smul_apply,smul_eq_mul]
  filter_upwards [ae_all_iff.mpr hvgrad] with x hx
  let f := fun j => u.grad j x
  let g := fun j => (d j : ℂ)*u.val x
  have hg := pairing_upper hB x g
  have hs : ∑ j, ‖g j‖^2 = (∑ j, (d j)^2)*‖u.val x‖^2 := by
    simp only [g,norm_mul,mul_pow,Complex.norm_real,Real.norm_eq_abs,sq_abs,Finset.sum_mul]
  rw [hs] at hg
  simp only [hx]
  change (pairing A x (f+g) (f+g)).re ≤ (1+η)*(pairing A x f f).re + C*‖u.val x‖^2
  apply (pairing_real_add_relative hA₀ hη x f g).trans
  apply add_le_add_right
  calc
    (1+η⁻¹)*(pairing A x g g).re ≤ (1+η⁻¹)*(B*((∑ i, (d i)^2)*‖u.val x‖^2)) :=
      mul_le_mul_of_nonneg_left hg (by positivity)
    _ = C*‖u.val x‖^2 := by dsimp [C]; ring

/-- Continuous entries on the compact torus give a global quadratic ceiling. -/
theorem exists_quadratic_ceiling_of_continuous {A : Field}
    (hA : ∀ i j, Continuous (fun x => A x i j)) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ x (v : Phase), (∑ i, ∑ j, A x i j * (v i*v j)) ≤ B*∑ i, v i^2 := by
  let F := fun i j => (⟨fun x => A x i j,hA i j⟩ : C(Cell,ℝ))
  let B := ∑ i, ∑ j, ‖F i j‖
  refine ⟨B, Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => norm_nonneg _, ?_⟩
  intro x v
  let S := ∑ i, v i^2
  have hS i : (v i)^2 ≤ S := Finset.single_le_sum (fun j _ => sq_nonneg (v j)) (Finset.mem_univ i)
  have hs i j : |v i*v j| ≤ S := by
    rw [abs_mul]
    nlinarith only [sq_nonneg (|v i|-|v j|), hS i, hS j, sq_abs (v i), sq_abs (v j)]
  calc
    _ ≤ ∑ i, ∑ j, ‖F i j‖*S := by
      apply Finset.sum_le_sum
      intro i _
      apply Finset.sum_le_sum
      intro j _
      have hF : |A x i j| ≤ ‖F i j‖ := (F i j).norm_coe_le_norm x
      calc
        A x i j * (v i*v j) ≤ |A x i j| * |v i*v j| := by rw [← abs_mul]; exact le_abs_self _
        _ ≤ ‖F i j‖*S := mul_le_mul hF (hs i j) (abs_nonneg _) (norm_nonneg _)
    _ = B*∑ i, v i^2 := by simp only [B,S,Finset.sum_mul]

namespace Class43

private theorem thresholdPotential_nonneg {α : Cell → ℝ} (hα : Continuous α) (hα₀ : ∀ x, 0 ≤ α x)
    (f : CellL2) : 0 ≤ (inner ℂ f (axialThresholdMultiplier hα hα₀ f)).re := by
  unfold axialThresholdMultiplier axialSliceThreshold
  rw [(potentialOperator_re_eq_weighted_integral _ _ f).2]
  apply integral_nonneg
  intro x
  have hh := axialSliceThreshold_ge hα (a := 0) le_rfl hα₀ ((passiveSliceChart {0} x).2)
  rw [zero_mul] at hh
  exact mul_nonneg hh (sq_nonneg _)

private theorem transverseRayleigh_nonempty_for_phase (α : Cell → ℝ)
    (G : TransverseCell → Fin 2 → Fin 2 → ℝ) (hα : Continuous α) (hα₀ : ∀ x, 0 ≤ α x)
    (δ : ℝ) (b : Fin 2 → ℝ) : (transverseRayleighValues α G hα hα₀ δ b).Nonempty := by
  refine ⟨_, modeVector (linkedPhase b 0 0) 0, mFourierBasis.orthonormal.ne_zero 0, ?_, rfl⟩
  intro n hn
  have hn' : n ≠ 0 := fun he => hn (by rw [he]; rfl)
  change mFourierCoeff (mFourierBasis (d := Fin 3) (0 : Index)) n = 0
  rw [← mFourierBasis_repr,HilbertBasis.repr_self,lp.single_apply,Pi.single_eq_of_ne hn']

/-- Changing transverse phase controls the full variational bottom by the
old bottom and a uniform quadratic error. The constant does not depend
on the lattice translate of either phase. -/
theorem transverseRayleighBottom_relative (α : Cell → ℝ) (G : TransverseCell → Fin 2 → Fin 2 → ℝ)
    (hα : Continuous α) (hα₀ : ∀ x, 0 ≤ α x) (hG : ∀ i j, Continuous fun y => G y i j)
    (hG₀ : RealElliptic (stationaryField (fun _ => 0) G 0) 0)
    {B : ℝ} (hB : ∀ x (v : Phase),
      (∑ i, ∑ j, stationaryField (fun _ => 0) G 0 x i j * (v i*v j)) ≤ B*∑ i, v i^2)
    {δ η : ℝ} (hδ₁ : δ ≤ 1) (hη : 0 < η) (b p : Fin 2 → ℝ) :
    transverseRayleighBottom α G hα hα₀ δ p ≤
      (1+η)*transverseRayleighBottom α G hα hα₀ δ b +
        (1+η⁻¹)*B*∑ j, (p j-b j)^2 := by
  let A := stationaryField (fun _ => 0) G 0
  let hA := continuous_boundedField (stationaryField_continuous (fun _ => 0) G 0 continuous_const hG)
  let W := axialThresholdMultiplier hα hα₀
  let C := (1+η⁻¹)*B*∑ j, (p j-b j)^2
  let q := transverseRayleighBottom α G hα hα₀ δ
  have hb (k : Fin 2 → ℝ) : BddBelow (transverseRayleighValues α G hα hα₀ δ k) := by
    refine ⟨0, ?_⟩
    rintro _ ⟨u,_,_,rfl⟩
    have hu : 0 ≤ (weakForm A u u).re := by simpa only [zero_mul] using weakForm_floor hA hG₀ u
    exact div_nonneg (add_nonneg hu (mul_nonneg (sub_nonneg.mpr hδ₁)
      (thresholdPotential_nonneg hα hα₀ u.val))) (sq_nonneg _)
  have hpos : 0 < 1+η := by positivity
  have hInf : (q p-C)/(1+η) ≤ q b := by
    apply le_csInf (transverseRayleigh_nonempty_for_phase α G hα hα₀ δ b)
    rintro _ ⟨u,hu,hzero,rfl⟩
    let v := rephaseFormVector (linkedPhase p 0 0) u
    let Bu := (weakForm A u u).re
    let Bv := (weakForm A v v).re
    let V := (1-δ)*(inner ℂ u.val (W u.val)).re
    have hqv : q p ≤ (Bv+V)/‖u.val‖^2 :=
      csInf_le (hb p) ⟨v,hu,hzero,rfl⟩
    have hnorm : 0 < ‖u.val‖^2 := sq_pos_of_pos (norm_pos_iff.mpr hu)
    have hrel := rephaseFormVector_relative_upper hA hG₀ hB hη
      (l := linkedPhase p 0 0) u
    have hs : ∑ j : Fin 3, (linkedPhase p 0 0 j-linkedPhase b 0 0 j)^2 = ∑ j, (p j-b j)^2 := by
      rw [Fin.sum_univ_succ]
      simp [linkedPhase]
    rw [hs] at hrel
    change Bv ≤ (1+η)*Bu+C*‖u.val‖^2 at hrel
    have hv : 0 ≤ V := mul_nonneg (sub_nonneg.mpr hδ₁) (thresholdPotential_nonneg hα hα₀ u.val)
    apply (div_le_iff₀ hpos).mpr
    change q p-C ≤ ((Bu+V)/‖u.val‖^2)*(1+η)
    rw [div_mul_eq_mul_div]
    apply (le_div_iff₀ hnorm).mpr
    have hqv' := (le_div_iff₀ hnorm).mp hqv
    nlinarith only [hqv',hrel,mul_nonneg hη.le hv]
  have hfinal := (div_le_iff₀ hpos).mp hInf
  change q p ≤ (1+η)*q b+C
  linarith only [hfinal]

/-- The transverse variational bottom is continuous in the real phase. -/
theorem transverseRayleighBottom_continuous (α : Cell → ℝ) (G : TransverseCell → Fin 2 → Fin 2 → ℝ)
    (hα : Continuous α) (hα₀ : ∀ x, 0 ≤ α x) (hG : ∀ i j, Continuous fun y => G y i j)
    (hG₀ : RealElliptic (stationaryField (fun _ => 0) G 0) 0)
    {δ : ℝ} (hδ₁ : δ ≤ 1) :
    Continuous (transverseRayleighBottom α G hα hα₀ δ) := by
  let q := transverseRayleighBottom α G hα hα₀ δ
  change Continuous q
  obtain ⟨B,_,hB⟩ := exists_quadratic_ceiling_of_continuous
    (stationaryField_continuous (fun _ => 0) G 0 continuous_const hG)
  have hq := transverseRayleighBottom_nonneg α G hα hα₀ hG hG₀ hδ₁
  apply continuous_iff_continuousAt.mpr
  intro b
  apply Metric.continuousAt_iff.mpr
  intro ε hε
  let η := ε/(4*(q b+1))
  have hη : 0 < η := div_pos hε (by have := hq b; positivity)
  have hl : η*q b < ε/2 := by
    have he : η*(q b+1) = ε/4 := by
      dsimp [η]
      field_simp [show q b+1 ≠ 0 by have := hq b; positivity]
    linarith only [he,hη,hε]
  let D : (Fin 2 → ℝ) → ℝ := fun p => (1+η⁻¹)*B*∑ j, (p j-b j)^2
  have hD : Continuous D := by unfold D; fun_prop
  have hb : D b < ε/2 := by simpa [D] using (div_pos hε (by norm_num : (0 : ℝ) < 2))
  have hnb : {p | D p < ε/2} ∈ 𝓝 b := (isOpen_lt hD continuous_const).mem_nhds hb
  obtain ⟨s,hs,hm⟩ := Metric.eventually_nhds_iff.mp hnb
  refine ⟨s,hs,fun p hp => ?_⟩
  have hd := hm hp
  have hu := transverseRayleighBottom_relative α G hα hα₀ hG hG₀ hB hδ₁ hη b p
  change q p ≤ (1+η)*q b+D p at hu
  have hrev := transverseRayleighBottom_relative α G hα hα₀ hG hG₀ hB hδ₁ hη p b
  have hs' : ∑ j, (b j-p j)^2 = ∑ j, (p j-b j)^2 := by
    apply Finset.sum_congr rfl
    intro j _
    ring
  rw [hs'] at hrev
  change q b ≤ (1+η)*q p+D p at hrev
  change D p < ε/2 at hd
  rw [Real.dist_eq,abs_lt]
  constructor
  · by_cases hp' : q p ≤ q b
    · linarith only [hrev,hl,hd,mul_le_mul_of_nonneg_left hp' hη.le]
    · linarith only [not_le.mp hp',hε]
  · linarith only [hu,hl,hd]

/-- Positive semidefiniteness of the physical transverse matrix is
preserved by padding its missing axial row and column with zeroes. -/
theorem stationaryHorizontal_zeroSlope_nonnegative (G : TransverseCell → Fin 2 → Fin 2 → ℝ)
    (hG₀ : ∀ y (z : Fin 2 → ℝ), 0 ≤ ∑ i, ∑ j, G y i j*(z i*z j)) :
    RealElliptic (stationaryField (fun _ => 0) G 0) 0 := by
  intro x z
  rw [zero_mul]
  have h₁ : (1 : Fin 3) = (0 : Fin 2).succ := rfl
  have h₂ : (2 : Fin 3) = (1 : Fin 2).succ := rfl
  have he : (∑ i, ∑ j, stationaryField (fun _ => 0) G 0 x i j*(z i*z j)) =
      ∑ i, ∑ j, G (transversePoint x) i j*(z i.succ*z j.succ) := by
    simp only [stationaryField,horizontalLift,Fin.sum_univ_three,Fin.sum_univ_two,h₁,h₂,
      Fin.cases_zero,Fin.cases_succ,Pi.zero_apply,ite_true,ite_self,zero_add]
    norm_num
  rw [he]
  exact hG₀ _ (fun l => z l.succ)

/-- A relative phase bound yields an open strict shifted-sector window
uniformly in the axial labels. It works with or without a kinetic penalty. -/
theorem shiftedPhaseInfimum_isOpen_relative (q : (Fin 2 → ℝ) → ℝ) (hq : ∀ b, 0 ≤ q b)
    (B : ℝ) (hc : ∀ η > (0 : ℝ), ∀ b p : Fin 2 → ℝ,
      q p ≤ (1+η)*q b+(1+η⁻¹)*B*∑ j, (p j-b j)^2)
    {θ : ℝ} (hθ : 0 ≤ θ) (c : Fin 2 → ℝ) (E : ℝ) :
    IsOpen {b | E < shiftedPhaseInfimum q θ b c} := by
  apply isOpen_iff_mem_nhds.mpr
  intro b hb
  let R := shiftedPhaseInfimum q θ b c
  let L := (E+R)/2
  have hm : E < L ∧ L < R := by
    change E < R at hb
    dsimp [L]
    constructor <;> linarith
  let η := (R-L)/(2*(|L|+1))
  have hη : 0 < η := div_pos (sub_pos.mpr hm.2) (by positivity)
  have hηL : (1+η)*L < R := by
    have he : η*(|L|+1) = (R-L)/2 := by
      dsimp [η]
      field_simp [show |L|+1 ≠ 0 by positivity]
    have hl := mul_le_mul_of_nonneg_left (show L ≤ |L|+1 by linarith [le_abs_self L]) hη.le
    linarith only [hm.2,he,hl]
  let W : (Fin 2 → ℝ) → ℝ := fun p => (1+η)*L+(1+η⁻¹)*B*∑ j, (b j-p j)^2
  have hW : Continuous W := by unfold W; fun_prop
  have hWb : W b < R := by simpa [W] using hηL
  have hnb : {p | W p < R} ∈ 𝓝 b := (isOpen_lt hW continuous_const).mem_nhds hWb
  have hR (r : ℤ) (hr : r ≠ 0) :
      R ≤ q (shiftedTransversePhase b c r)+θ*(2*Real.pi*r)^2 := by
    unfold R shiftedPhaseInfimum
    apply csInf_le
    · refine ⟨0, ?_⟩
      rintro _ ⟨j,rfl⟩
      exact add_nonneg (hq _) (mul_nonneg hθ (sq_nonneg _))
    · exact Set.mem_range_self (⟨r,hr⟩ : {j : ℤ // j ≠ 0})
  filter_upwards [hnb] with p hp
  apply hm.1.trans_le
  unfold shiftedPhaseInfimum
  apply le_csInf
  · exact ⟨_,Set.mem_range_self (⟨1,one_ne_zero⟩ : {j : ℤ // j ≠ 0})⟩
  · rintro _ ⟨r,rfl⟩
    have ht := hc η hη (shiftedTransversePhase p c r) (shiftedTransversePhase b c r)
    have hd : ∑ j, (shiftedTransversePhase b c r j-shiftedTransversePhase p c r j)^2 =
        ∑ j, (b j-p j)^2 := by
      apply Finset.sum_congr rfl
      intro j _
      unfold shiftedTransversePhase
      ring
    rw [hd] at ht
    have hn := hR r r.property
    change W p < R at hp
    dsimp [W] at hp
    have hk := mul_nonneg hη.le (mul_nonneg hθ (sq_nonneg (2*Real.pi*(r : ℤ))))
    have hl : (1+η)*L ≤ (1+η)*(q (shiftedTransversePhase p c r)+θ*(2*Real.pi*(r : ℤ))^2) := by
      linarith only [hp,hn,ht,hk]
    exact le_of_mul_le_mul_left hl (by positivity)

/-- The actual shifted-sector bound is open in the transverse phase. No
separate continuity hypothesis on the variational bottom is needed. -/
theorem shiftedSectorBottom_isOpen (α : Cell → ℝ) (G : TransverseCell → Fin 2 → Fin 2 → ℝ)
    (hα : Continuous α) (hα₀ : ∀ x, 0 ≤ α x) (hG : ∀ i j, Continuous fun y => G y i j)
    (hG₀ : RealElliptic (stationaryField (fun _ => 0) G 0) 0)
    {a δ : ℝ} (ha : 0 ≤ a) (hδ : 0 ≤ δ) (hδ₁ : δ ≤ 1) (c : Fin 2 → ℝ) (E : ℝ) :
    IsOpen {b | E < shiftedSectorBottom α G hα hα₀ a δ b c} := by
  let q := transverseRayleighBottom α G hα hα₀ δ
  obtain ⟨B,_,hB⟩ := exists_quadratic_ceiling_of_continuous
    (stationaryField_continuous (fun _ => 0) G 0 continuous_const hG)
  exact shiftedPhaseInfimum_isOpen_relative q
    (transverseRayleighBottom_nonneg α G hα hα₀ hG hG₀ hδ₁)
    B (fun η hη => transverseRayleighBottom_relative α G hα hα₀ hG hG₀ hB hδ₁ hη)
    (mul_nonneg hδ ha) c E

/-- One strict shifted-sector bound excludes a flat energy when the
transverse zero-label eigenvalue can be omitted on every nonempty open
set. Phase openness follows from the physical form estimates. -/
theorem stationaryField_not_flat_of_shiftedSectorBottom_relative (α : Cell → ℝ)
    (G : TransverseCell → Fin 2 → Fin 2 → ℝ) (b c : Fin 2 → ℝ)
    (hα : Continuous α) (hG : ∀ i j, Continuous fun y => G y i j)
    (hGsym : ∀ y i j, G y i j = G y j i) (hG₀ : RealElliptic (stationaryField (fun _ => 0) G 0) 0)
    {a δ E : ℝ} (ha : 0 ≤ a) (hαa : ∀ x, a ≤ α x) (hδ : 0 ≤ δ) (hδ₁ : δ ≤ 1)
    (homit : ∀ U : Set (Fin 2 → ℝ), IsOpen U → U.Nonempty → ∃ p ∈ U, ¬ TransversePresent G p E)
    (hE : E < shiftedSectorBottom α G hα (fun x => ha.trans (hαa x)) a δ b c) :
    ¬ Flat (stationaryField α G c) E := by
  have ho := shiftedSectorBottom_isOpen α G hα (fun x => ha.trans (hαa x)) hG hG₀ ha hδ hδ₁ c E
  obtain ⟨p,hp,hnp⟩ := homit _ ho ⟨b,hE⟩
  have heq := stationaryField_present_iff_transverse_below_shiftedSectorBottom α G p c
    hα hG hGsym hG₀ ha hαa hδ hδ₁ hp
  exact fun hflat => hnp (heq.mp (hflat (linkedPhase p c 0)))

/-- For a constant transverse matrix the open-set omission condition is
automatic. The full shifted-sector bound applies for every slope. -/
theorem stationaryField_not_flat_constantTransverse_below_shiftedSectorBottom (α : Cell → ℝ)
    (M : Fin 2 → Fin 2 → ℝ) (b c : Fin 2 → ℝ)
    (hα : Continuous α) (hMsym : ∀ i j, M i j = M j i)
    (hM₀ : ∀ (z : Fin 2 → ℝ), 0 ≤ ∑ i, ∑ j, M i j*(z i*z j)) (h00 : 0 < M 0 0)
    {a δ E : ℝ} (ha : 0 ≤ a) (hαa : ∀ x, a ≤ α x) (hδ : 0 ≤ δ) (hδ₁ : δ ≤ 1)
    (hE : E < shiftedSectorBottom α (fun _ => M) hα (fun x => ha.trans (hαa x)) a δ b c) :
    ¬ Flat (stationaryField α (fun _ => M) c) E :=
  stationaryField_not_flat_of_shiftedSectorBottom_relative α (fun _ => M) b c hα (fun _ _ => continuous_const)
    (fun _ => hMsym) (stationaryHorizontal_zeroSlope_nonnegative (fun _ => M) (fun _ => hM₀))
    ha hαa hδ hδ₁ (constantTransverse_exists_omission_in_open M hMsym hM₀ h00 E) hE

end Class43

end PeriodicAcoustic
