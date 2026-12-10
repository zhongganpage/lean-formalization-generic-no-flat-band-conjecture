import PeriodicAcoustic.Class39HalfShiftSign
import PeriodicAcoustic.Class39ReferenceInverse

/-! The physical Class 39 block reference at conjugate half-shift
heights, with the actual principal part on both exterior tails. -/

noncomputable section

open Filter MeasureTheory Set UnitAddTorus
open scoped BigOperators ComplexConjugate InnerProductSpace

namespace PeriodicAcoustic.Class39

open Class31 Class35 Class37 Class38 Class43

attribute [local instance] circleHaarMeasureSpace

theorem halfShiftPhase_conj (b : TransversePhase) (τ : ℝ) :
    (fun i => conj (halfShiftPhase b τ i)) = halfShiftPhase b (-τ) := by
  funext i
  simp only [halfShiftPhase,alignedShift,map_add,map_mul,Complex.conj_ofReal,Complex.conj_I,Complex.ofReal_neg]
  ring

theorem complexPencilWithPotential_conjugate_pairing
    (A : Field) (hA : BoundedField A) (hs : ∀ x i j, A x i j = A x j i)
    (W : CellL2 →L[ℂ] CellL2) (hW : IsSelfAdjoint W)
    (E : ℝ) (z : Fin 3 → ℂ) (v u : formGraph 0) :
    inner ℂ v (complexPencilWithPotential A hA E W z u) =
      star (inner ℂ u (complexPencilWithPotential A hA E W (fun i => conj (z i)) v)) := by
  rw [inner_complexPencilWithPotential,inner_complexPencilWithPotential]
  change _ = conj (_+_)
  rw [map_add,complexFormPencil_conjugate_pairing A hA hs E z v u]
  congr 1
  have hSym := (ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp hW)
    (formGraphValue 0 v) (formGraphValue 0 u)
  change inner ℂ (W (formGraphValue 0 v)) (formGraphValue 0 u) =
    inner ℂ (formGraphValue 0 v) (W (formGraphValue 0 u)) at hSym
  rw [← hSym,inner_conj_symm]

theorem physicalGarding_withPotential (A : Field) (hA : BoundedField A)
    (hc : ∀ i j, Continuous fun x => A x i j) (hs : ∀ x i j, A x i j = A x j i)
    {a : ℝ} (ha : 0 < a) (hell : RealElliptic A a)
    (W : CellL2 →L[ℂ] CellL2) (E : ℝ) (z : Fin 3 → ℂ) :
    ∃ c > 0, ∃ D ≥ 0, ∀ u : formGraph 0,
      c*‖u‖^2 ≤ (inner ℂ u (complexPencilWithPotential A hA E W z u)).re+D*‖formGraphValue 0 u‖^2 := by
  obtain ⟨c,hc',D,hD,h⟩ := physicalGarding A hA hc hs ha hell (E+‖W‖) z
  exact ⟨c,hc',D,hD,fun u => (h u).trans
    (add_le_add (realForm_le_withPotential A hA E W z u) le_rfl)⟩

theorem eventually_halfShiftReferenceCutoff (e : ℤ → ℝ) {a : ℝ} (ha : 0 < a) (A a₀ : ℝ) :
    ∀ᶠ N : ℕ in atTop, axialSameSignError N e ≤ a ∧ a₀ ≤ a*((N:ℝ)+1)-A := by
  obtain ⟨J,hJ⟩ := exists_nat_ge ((A+a₀)/a)
  filter_upwards [(tendsto_axialSameSignError e).eventually (gt_mem_nhds ha),eventually_ge_atTop J] with N hN hJN
  refine ⟨hN.le,?_⟩
  have hJ' := (div_le_iff₀ ha).mp hJ
  have hN' : (J:ℝ) ≤ N := by exact_mod_cast hJN
  have hprod := mul_le_mul_of_nonneg_right hN' ha.le
  nlinarith only [hJ',hprod,ha]

theorem halfShiftReferenceBlock_signedGap
    (α : Cell → ℝ) (hα : Continuous α) {a A a₀ : ℝ} (ha : 0 < a) (ha₀ : 0 < a₀)
    (hFloor : ∀ x, a ≤ α x) (hCap : ∀ x, |α x| ≤ A)
    (e : ℤ → ℝ) (he : ∀ j, 0 ≤ e j) (hMoment : Summable (fun j : ℤ => |(j:ℝ)|^2*e j))
    (hLag : ∀ r m {v u : CellL2}, AxialL2SupportedOn {r} v → AxialL2SupportedOn {m} u →
      ‖inner ℂ v (axialProfileMultiplier α hα u)‖ ≤ e (r-m)*‖v‖*‖u‖)
    (G : TransverseCell → Fin 2 → Fin 2 → ℝ) (hG : ∀ y i j, G y i j = G y j i) (b : TransversePhase)
    (hA : BoundedField (stationaryField α G 0))
    (hA₀ : BoundedField (stationaryField (fun _ => a₀) G 0))
    (hB : BoundedField (stationaryField 0 G 0)) (E : ℝ) {τ : ℝ} (hτ : 0 ≤ τ)
    (W V : CellL2 →L[ℂ] CellL2) (hW : IsSelfAdjoint W) (hV : IsSelfAdjoint V) {N : ℕ}
    (hN : axialSameSignError N e ≤ a) (hRadius : a₀ ≤ a*((N:ℝ)+1)-A)
    (r : HalfShiftReferenceBlock N) (u : finiteBlockGraph N r) :
    let Tout := complexPencilWithPotential (stationaryField α G 0) hA E (W+V) (halfShiftPhase b τ)
    let Tin := complexPencilWithPotential (stationaryField (fun _ => a₀) G 0) hA₀ E V (halfShiftPhase b τ)
    τ*(2*Real.pi*a₀)*‖finiteBlockValue N r u‖^2 ≤
      halfShiftSign r * (inner ℂ u.1 (halfShiftReferenceBlockPencil N Tout Tin r u.1)).im := by
  dsimp only
  rw [finiteBlockValue_apply,halfShiftReferenceBlockPencil]
  by_cases hr : |(r:ℤ)| ≤ (N:ℤ)
  · rw [ite_eq_left hr]
    have hu : axialProjection (r:ℤ) u.1 = u.1 :=
      (finiteReferenceGraphProjection_central (abs_le.mp hr) u.1).symm.trans
        (finiteBlockGraph_projection_self N r u)
    exact halfShiftPencil_signed_row a₀ ha₀ G hG b hA₀ hB E hτ V hV r u.1 hu
  rw [ite_eq_right hr]
  obtain ⟨hlo,hhi⟩ := Finset.mem_Icc.mp r.property
  have hr' : (r:ℤ) = -(N:ℤ)-1 ∨ (r:ℤ) = (N:ℤ)+1 := by
    by_contra! hboth
    exact hr (abs_le.mpr (by omega))
  have hSupp := finiteBlockValue_support N r u
  rw [finiteBlockValue_apply] at hSupp
  rcases hr' with hn | hp
  · have hn' : ¬0 ≤ (r:ℤ) := by omega
    rw [halfShiftSign,ite_eq_right hn']
    have hu : AxialL2SupportedOn (Iio (-(N:ℤ))) (formGraphValue 0 u.1) := by
      intro n h
      apply hSupp n
      intro hl
      exact h ((finiteReferenceLabel_eq_negTail_iff N (n 0)).mp (hl.trans hn))
    refine halfShiftPencil_signed_outer α hα ha hFloor hCap e he hMoment hLag G hG b hA hB E hτ
      (W+V) (hW.add hV) hN hRadius (-1) (by norm_num) ?_ ?_ hu
    · intro m hm
      change m < -(N:ℤ) at hm
      omega
    · intro m hm
      change m < -(N:ℤ) at hm
      have hmr : (m:ℝ) < 0 := by exact_mod_cast (show m < 0 by omega)
      rw [axialLabelMomentum,abs_of_neg (mul_neg_of_pos_of_neg (by positivity) hmr),neg_one_mul]
  · have hp' : 0 ≤ (r:ℤ) := by omega
    rw [halfShiftSign,ite_eq_left hp']
    have hu : AxialL2SupportedOn (Ioi (N:ℤ)) (formGraphValue 0 u.1) := by
      intro n h
      apply hSupp n
      intro hl
      exact h ((finiteReferenceLabel_eq_posTail_iff N (n 0)).mp (hl.trans hp))
    refine halfShiftPencil_signed_outer α hα ha hFloor hCap e he hMoment hLag G hG b hA hB E hτ
      (W+V) (hW.add hV) hN hRadius 1 (by norm_num) ?_ ?_ hu
    · intro m hm
      change (N:ℤ) < m at hm
      omega
    · intro m hm
      change (N:ℤ) < m at hm
      have hmr : 0 ≤ (m:ℝ) := by exact_mod_cast (show 0 ≤ m by omega)
      rw [axialLabelMomentum,abs_of_nonneg (mul_nonneg (by positivity) hmr),one_mul]

set_option maxHeartbeats 800000 in
theorem exists_halfShiftReferenceInverse
    (α : Cell → ℝ) (hα : Continuous α) {a A a₀ : ℝ} (ha : 0 < a) (ha₀ : 0 < a₀)
    (hFloor : ∀ x, a ≤ α x) (hCap : ∀ x, |α x| ≤ A)
    (e : ℤ → ℝ) (he : ∀ j, 0 ≤ e j) (hMoment : Summable (fun j : ℤ => |(j:ℝ)|^2*e j))
    (hLag : ∀ r m {v u : CellL2}, AxialL2SupportedOn {r} v → AxialL2SupportedOn {m} u →
      ‖inner ℂ v (axialProfileMultiplier α hα u)‖ ≤ e (r-m)*‖v‖*‖u‖)
    (G : TransverseCell → Fin 2 → Fin 2 → ℝ) (hG : ∀ i j, Continuous fun y => G y i j)
    (hGsym : ∀ y i j, G y i j = G y j i)
    (hGpos : ∀ y (z : Fin 2 → ℝ), z ≠ 0 → 0 < ∑ i, ∑ j, G y i j * (z i * z j))
    (b : TransversePhase) (hA : BoundedField (stationaryField α G 0))
    (hA₀ : BoundedField (stationaryField (fun _ => a₀) G 0))
    (hB : BoundedField (stationaryField 0 G 0)) (E : ℝ) {τ : ℝ} (hτ : 0 < τ)
    (W V : CellL2 →L[ℂ] CellL2) (hW : IsSelfAdjoint W) (hV : IsSelfAdjoint V) {N : ℕ}
    (hN : axialSameSignError N e ≤ a) (hRadius : a₀ ≤ a*((N:ℝ)+1)-A) :
    let Tout := complexPencilWithPotential (stationaryField α G 0) hA E (W+V) (halfShiftPhase b τ)
    let Tin := complexPencilWithPotential (stationaryField (fun _ => a₀) G 0) hA₀ E V (halfShiftPhase b τ)
    let Uout := complexPencilWithPotential (stationaryField α G 0) hA E (W+V) (halfShiftPhase b (-τ))
    let Uin := complexPencilWithPotential (stationaryField (fun _ => a₀) G 0) hA₀ E V (halfShiftPhase b (-τ))
    let ρ := (τ*(2*Real.pi*a₀))⁻¹
    ∃ Y Y' : CellL2 →L[ℂ] formGraph 0,
      let R := (formGraphValue 0).comp Y
      let R' := (formGraphValue 0).comp Y'
      IsHalfShiftReferenceInverse N Tout Tin Y ∧ IsHalfShiftReferenceInverse N Uout Uin Y' ∧
      ‖R‖ ≤ ρ ∧ R.adjoint = R' ∧
      HasHalfShiftReferenceRows N Tout Tin R ρ ∧ HasHalfShiftReferenceRows N Uout Uin R' ρ := by
  dsimp only
  let Aout := stationaryField α G 0
  let Ain := stationaryField (fun _ => a₀) G 0
  let z := halfShiftPhase b τ
  let z' := halfShiftPhase b (-τ)
  let Tout := complexPencilWithPotential Aout hA E (W+V) z
  let Tin := complexPencilWithPotential Ain hA₀ E V z
  let Uout := complexPencilWithPotential Aout hA E (W+V) z'
  let Uin := complexPencilWithPotential Ain hA₀ E V z'
  let γ := τ*(2*Real.pi*a₀)
  have hγ : 0 < γ := by dsimp only [γ]; positivity
  have hCo := stationaryField_continuous α G 0 hα hG
  have hCi := stationaryField_continuous (fun _ => a₀) G 0 continuous_const hG
  have hSo := stationaryField_symmetric α G 0 hGsym
  have hSi := stationaryField_symmetric (fun _ => a₀) G 0 hGsym
  obtain ⟨ao,hao,ho⟩ := (positiveField_iff_uniform hCo).mp
    (stationaryField_positive α G 0 (fun x => ha.trans_le (hFloor x)) hGpos)
  obtain ⟨ai,hai,hi⟩ := (positiveField_iff_uniform hCi).mp
    (stationaryField_positive (fun _ => a₀) G 0 (fun _ => ha₀) hGpos)
  have hAdjOut (v u : formGraph 0) : inner ℂ v (Tout u) = star (inner ℂ u (Uout v)) := by
    have h := complexPencilWithPotential_conjugate_pairing Aout hA hSo (W+V) (hW.add hV) E z v u
    rw [show (fun i => conj (z i)) = z' from halfShiftPhase_conj b τ] at h
    exact h
  have hAdjIn (v u : formGraph 0) : inner ℂ v (Tin u) = star (inner ℂ u (Uin v)) := by
    have h := complexPencilWithPotential_conjugate_pairing Ain hA₀ hSi V hV E z v u
    rw [show (fun i => conj (z i)) = z' from halfShiftPhase_conj b τ] at h
    exact h
  let T (r : HalfShiftReferenceBlock N) := halfShiftReferenceBlockPencil N Tout Tin r
  let U (r : HalfShiftReferenceBlock N) := halfShiftReferenceBlockPencil N Uout Uin r
  have hAdj (r : HalfShiftReferenceBlock N) (v u : formGraph 0) :
      inner ℂ v (T r u) = star (inner ℂ u (U r v)) := by
    dsimp only [T,U,halfShiftReferenceBlockPencil]
    split_ifs with h
    · exact hAdjIn v u
    · exact hAdjOut v u
  have hReT (r : HalfShiftReferenceBlock N) :
      ∃ d > 0, ∃ B ≥ 0, ∀ u : formGraph 0,
        d*‖u‖^2 ≤ (inner ℂ u (T r u)).re+B*‖formGraphValue 0 u‖^2 := by
    dsimp only [T,halfShiftReferenceBlockPencil]
    split_ifs
    · exact physicalGarding_withPotential Ain hA₀ hCi hSi hai hi V E z
    · exact physicalGarding_withPotential Aout hA hCo hSo hao ho (W+V) E z
  have hReU (r : HalfShiftReferenceBlock N) :
      ∃ d > 0, ∃ B ≥ 0, ∀ u : formGraph 0,
        d*‖u‖^2 ≤ (inner ℂ u (U r u)).re+B*‖formGraphValue 0 u‖^2 := by
    dsimp only [U,halfShiftReferenceBlockPencil]
    split_ifs
    · exact physicalGarding_withPotential Ain hA₀ hCi hSi hai hi V E z'
    · exact physicalGarding_withPotential Aout hA hCo hSo hao ho (W+V) E z'
  have hImT (r : HalfShiftReferenceBlock N) (u : finiteBlockGraph N r) :
      γ*‖finiteBlockValue N r u‖^2 ≤ halfShiftSign r*(inner ℂ u.1 (T r u.1)).im :=
    halfShiftReferenceBlock_signedGap α hα ha ha₀ hFloor hCap e he hMoment hLag G hGsym b hA hA₀ hB E hτ.le
      W V hW hV hN hRadius r u
  have hImU (r : HalfShiftReferenceBlock N) (u : finiteBlockGraph N r) :
      γ*‖finiteBlockValue N r u‖^2 ≤ (-halfShiftSign r)*(inner ℂ u.1 (U r u.1)).im := by
    have h := congrArg Complex.im (hAdj r u.1 u.1)
    change (inner ℂ u.1 (T r u.1)).im = (conj (inner ℂ u.1 (U r u.1))).im at h
    rw [Complex.conj_im] at h
    rw [neg_mul,← mul_neg,← h]
    exact hImT r u
  have hTsolve (r : HalfShiftReferenceBlock N) :=
    (fun ⟨d,hd,B,hB',h⟩ =>
      exists_finiteBlockWeakInverse_signed N r (T r) hd hB' hγ (abs_halfShiftSign r) h (hImT r)) (hReT r)
  have hUsolve (r : HalfShiftReferenceBlock N) :=
    (fun ⟨d,hd,B,hB',h⟩ =>
      exists_finiteBlockWeakInverse_signed N r (U r) hd hB' hγ
        (by rw [abs_neg,abs_halfShiftSign]) h (hImU r)) (hReU r)
  choose S hS hNormS hUniqueS using hTsolve
  choose Q hQ hNormQ hUniqueQ using hUsolve
  exact ⟨halfShiftGraphSum S,halfShiftGraphSum Q,
    halfShiftGraphSum_inverse Tout Tin S hS hUniqueS,
    halfShiftGraphSum_inverse Uout Uin Q hQ hUniqueQ,
    halfShiftValueSum_norm_le Tout Tin S hS hγ (fun r => halfShiftSign r)
      (fun r => abs_halfShiftSign r) hImT,
    halfShiftValueSum_adjoint Tout Tin Uout Uin hAdj S Q hS hQ,
    halfShiftValueSum_hasRows Tout Tin S hS hNormS,
    halfShiftValueSum_hasRows Uout Uin Q hQ hNormQ⟩

end PeriodicAcoustic.Class39
