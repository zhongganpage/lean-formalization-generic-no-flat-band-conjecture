import PeriodicAcoustic.AxialLimitNearCollision

/-! Compact-cover assembly for quantitative physical resolvent
near-collisions, independent of the coefficient model. -/

noncomputable section

open Set Filter Module MeasureTheory
open scoped Topology BigOperators

namespace PeriodicAcoustic

/-- The two shifted resolvent labels arise from nonnegative energies
each within ε of the same window energy. -/
def ResolventNearEnergy {X H : Type*} [NormedAddCommGroup H] [NormedSpace ℂ H]
    (T U : X → ℂ → H →L[ℂ] H) (y : X) (s E ε : ℝ) : Prop :=
  ∃ e₀ ≥ 0, ∃ e₁ ≥ 0, |e₀-E| ≤ ε ∧ |e₁-E| ≤ ε ∧
    End.HasEigenvalue (T y (s : ℂ)).toLinearMap (shiftedResolventLabel e₀) ∧
    End.HasEigenvalue (U y (s : ℂ)).toLinearMap (shiftedResolventLabel e₁)

/-- The energy-coordinate bound follows from the local labelled estimate.
Only the continuity and the 1-Lipschitz estimate for the reference
resolvent coordinates enter this step. -/
private theorem eventually_local_shiftedResolventEnergy_bound_of_label_bound
    {X H : Type*} [TopologicalSpace X] [NormedAddCommGroup H] [NormedSpace ℂ H]
    (T U : X → ℂ → H →L[ℂ] H) (x : X) {α β E D γ δ : ℝ} {Z : Set ℂ}
    (hE : 0 ≤ E) (hD : 0 < D) (hδ : 0 < δ) (hZ : Z ∈ 𝓝 (shiftedResolventLabel E))
    (hmeasure : ∀ᶠ y in 𝓝 x, ∀ ε ∈ Ioo 0 δ,
        volume {t ∈ Ioo α β | ∃ v ∈ Z, ∃ w ∈ Z, ‖v-w‖ ≤ ε ∧
          End.HasEigenvalue (T y (t : ℂ)).toLinearMap v ∧
          End.HasEigenvalue (U y (t : ℂ)).toLinearMap w} ≤ ENNReal.ofReal (D*ε^γ)) :
    ∃ η D' δ' : ℝ, 0 < η ∧ 0 < D' ∧ 0 < δ' ∧
      ∀ᶠ y in 𝓝 x, ∀ ε ∈ Ioo 0 δ',
        volume {t ∈ Ioo α β | ∃ e, |e-E| < η ∧ ResolventNearEnergy T U y t e ε} ≤
          ENNReal.ofReal (D'*ε^γ) := by
  have hlabel : ContinuousAt shiftedResolventLabel E := by
    have he : (E : ℂ)+1 ≠ 0 := by exact_mod_cast (add_pos_of_nonneg_of_pos hE zero_lt_one).ne'
    exact (Complex.continuous_ofReal.continuousAt.add continuousAt_const).inv₀ he
  obtain ⟨r,hr,hrZ⟩ := Metric.mem_nhds_iff.mp (hlabel.tendsto.eventually hZ)
  let η := r/2
  let δ' := min (δ/2) η
  refine ⟨η,D*2^γ,δ',half_pos hr,mul_pos hD (Real.rpow_pos_of_pos two_pos _),lt_min (half_pos hδ) (half_pos hr),?_⟩
  filter_upwards [hmeasure] with y hy
  intro ε hε
  have hε' : 2*ε ∈ Ioo 0 δ := ⟨mul_pos two_pos hε.1,by
    have h := hε.2.trans_le (min_le_left (δ/2) η)
    linarith only [h]⟩
  have hsub : {t ∈ Ioo α β | ∃ e, |e-E| < η ∧ ResolventNearEnergy T U y t e ε} ⊆
      {t ∈ Ioo α β | ∃ v ∈ Z, ∃ w ∈ Z, ‖v-w‖ ≤ 2*ε ∧
      End.HasEigenvalue (T y (t : ℂ)).toLinearMap v ∧ End.HasEigenvalue (U y (t : ℂ)).toLinearMap w} := by
    rintro t ⟨ht,e,he,e₀,he₀,e₁,he₁,h₀,h₁,hp₀,hp₁⟩
    have hz (e' : ℝ) (he' : |e'-e| ≤ ε) : shiftedResolventLabel e' ∈ Z := by
      apply hrZ
      rw [Metric.mem_ball,Real.dist_eq]
      have htri := abs_sub_le e' e E
      have hεη := hε.2.trans_le (min_le_right (δ/2) η)
      dsimp only [η] at he hεη
      linarith only [htri,he',he,hεη]
    have hclose := (norm_shiftedResolventLabel_sub_le he₀ he₁).trans (abs_sub_le e₀ e e₁)
    rw [abs_sub_comm e e₁] at hclose
    exact ⟨ht,_,hz e₀ h₀,_,hz e₁ h₁,by linarith only [hclose,h₀,h₁],hp₀,hp₁⟩
  refine (measure_mono hsub).trans ?_
  have h := hy (2*ε) hε'
  rwa [Real.mul_rpow (by norm_num) hε.1.le,← mul_assoc] at h

/-- Local power estimates with data, adjustment, and energy neighborhoods
give one uniform measure estimate on the compact product of these sets. -/
theorem uniform_nearEnergy_volume_of_local_bounds {X : Type*} [TopologicalSpace X] [CompactSpace X]
    (Bad : X → ℝ → ℝ → ℝ → Prop) (J I : Set ℝ) (hJ : IsCompact J) (hI : IsCompact I)
    (hlocal : ∀ (x : X) (s : ℝ), s ∈ J → ∀ E ∈ I,
      ∃ α β η D γ δ : ℝ, s ∈ Ioo α β ∧ 0 < η ∧ 0 < D ∧ 0 < γ ∧ 0 < δ ∧
        ∀ᶠ y in 𝓝 x, ∀ ε ∈ Ioo 0 δ,
          volume {t ∈ Ioo α β | ∃ e, |e-E| < η ∧ Bad y t e ε} ≤ ENNReal.ofReal (D * ε^γ)) :
    ∃ D γ δ : ℝ, 0 < D ∧ 0 < γ ∧ 0 < δ ∧ ∀ (y : X) (ε : ℝ), ε ∈ Ioo 0 δ →
      volume {t ∈ J | ∃ e ∈ I, Bad y t e ε} ≤ ENNReal.ofReal (D * ε^γ) := by
  classical
  let Q := (univ : Set X) ×ˢ (J ×ˢ I)
  have hQ : IsCompact Q := isCompact_univ.prod (hJ.prod hI)
  rcases Q.eq_empty_or_nonempty with hQempty | hQne
  · refine ⟨1,1,1,zero_lt_one,zero_lt_one,zero_lt_one,fun y ε _ => ?_⟩
    have hempty : {t ∈ J | ∃ e ∈ I, Bad y t e ε} = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      rintro t ⟨ht,e,he,_⟩
      have h : (y,t,e) ∈ Q := ⟨mem_univ _,ht,he⟩
      rwa [hQempty] at h
    simp [hempty]
  have hloc (p : Q) : ∃ (α β η D γ δ : ℝ) (W : Set X),
      p.1.2.1 ∈ Ioo α β ∧ 0 < η ∧ 0 < D ∧ 0 < γ ∧ 0 < δ ∧ p.1.1 ∈ W ∧ IsOpen W ∧
      ∀ y ∈ W, ∀ ε ∈ Ioo 0 δ,
        volume {t ∈ Ioo α β | ∃ e, |e-p.1.2.2| < η ∧ Bad y t e ε} ≤ ENNReal.ofReal (D * ε^γ) := by
    obtain ⟨α,β,η,D,γ,δ,hab,hη,hD,hγ,hδ,hloc⟩ := hlocal p.1.1 _ p.2.2.1 _ p.2.2.2
    obtain ⟨W,hW,hWo,hpW⟩ := eventually_nhds_iff.mp hloc
    exact ⟨α,β,η,D,γ,δ,W,hab,hη,hD,hγ,hδ,hpW,hWo,hW⟩
  choose α β η D γ δ W hab hη hD hγ hδ hpW hWo hlocalW using hloc
  let G (p : Q) := W p ×ˢ (Ioo (α p) (β p) ×ˢ Metric.ball p.1.2.2 (η p))
  have hGo (p : Q) : IsOpen (G p) := (hWo p).prod (isOpen_Ioo.prod Metric.isOpen_ball)
  have hpG (p : Q) : p.1 ∈ G p := ⟨hpW p,hab p,Metric.mem_ball_self (hη p)⟩
  obtain ⟨P,hP⟩ := hQ.elim_finite_subcover G hGo
    (fun x hx => mem_iUnion.mpr ⟨⟨x,hx⟩,hpG ⟨x,hx⟩⟩)
  obtain ⟨q,hq⟩ := hQne
  obtain ⟨p,hp,_⟩ := mem_iUnion₂.mp (hP hq)
  obtain ⟨pγ,_,hγmin⟩ := P.exists_min_image γ ⟨p,hp⟩
  obtain ⟨pδ,_,hδmin⟩ := P.exists_min_image δ ⟨p,hp⟩
  have hsum : 0 ≤ ∑ p ∈ P, D p := Finset.sum_nonneg fun p _ => (hD p).le
  refine ⟨1 + ∑ p ∈ P, D p,γ pγ,min 1 (δ pδ),add_pos_of_pos_of_nonneg zero_lt_one hsum,
    hγ pγ,lt_min zero_lt_one (hδ pδ),?_⟩
  intro y ε hε
  let Z (p : Q) := if y ∈ W p then {t ∈ Ioo (α p) (β p) | ∃ e, |e-p.1.2.2| < η p ∧ Bad y t e ε} else ∅
  have hsZ : {t ∈ J | ∃ e ∈ I, Bad y t e ε} ⊆ ⋃ p ∈ P, Z p := by
    rintro t ⟨ht,e,he,hn⟩
    have htest : (y,t,e) ∈ Q := ⟨mem_univ _,ht,he⟩
    obtain ⟨p,hp,hy,htp,hep⟩ := mem_iUnion₂.mp (hP htest)
    refine mem_iUnion₂.mpr ⟨p,hp,?_⟩
    simp only [Z,hy,ite_true,mem_ofPred_eq]
    exact ⟨htp,e,(show |e-p.1.2.2| < η p from by simpa only [Metric.mem_ball,Real.dist_eq] using hep),hn⟩
  have hε₁ : ε ≤ 1 := hε.2.le.trans (min_le_left _ _)
  calc
    _ ≤ volume (⋃ p ∈ P, Z p) := measure_mono hsZ
    _ ≤ ∑ p ∈ P, volume (Z p) := measure_biUnion_finset_le P Z
    _ ≤ ∑ p ∈ P, ENNReal.ofReal (D p * ε^(γ pγ)) := by
      apply Finset.sum_le_sum
      intro p hp
      by_cases hy : y ∈ W p
      · have hεp : ε < δ p := hε.2.trans_le ((min_le_right _ _).trans (hδmin p hp))
        have h := hlocalW p y hy ε ⟨hε.1,hεp⟩
        simp only [Z,hy,ite_true]
        exact h.trans (ENNReal.ofReal_le_ofReal
          (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_ge hε.1 hε₁ (hγmin p hp)) (hD p).le))
      · simp [Z,hy]
    _ = ENNReal.ofReal ((∑ p ∈ P, D p) * ε^(γ pγ)) := by
      rw [← ENNReal.ofReal_sum_of_nonneg (fun p _ => mul_nonneg (hD p).le (Real.rpow_nonneg hε.1.le _)),
        Finset.sum_mul]
    _ ≤ _ := ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (by linarith) (Real.rpow_nonneg hε.1.le _))

/-- Compact-family near-collision estimate for shifted resolvent labels.
The concrete coefficient model enters only through the curve hypotheses
and the nonpersistence theorem. -/
theorem uniform_shiftedResolventNearEnergy_volume_le
    {X H : Type*} [TopologicalSpace X] [CompactSpace X] [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] (T U : X → ℂ → H →L[ℂ] H)
    {V : Set ℂ} (hV : IsOpen V) (J I : Set ℝ) (hJ : IsCompact J) (hI : IsCompact I)
    (hJV : ∀ s ∈ J, (s : ℂ) ∈ V) (hIpos : ∀ E ∈ I, 0 ≤ E)
    (hcT : ∀ x z, z ∈ V → ContinuousAt (Function.uncurry T) (x,z))
    (hcU : ∀ x z, z ∈ V → ContinuousAt (Function.uncurry U) (x,z))
    (haT : ∀ x, DifferentiableOn ℂ (T x) V) (haU : ∀ x, DifferentiableOn ℂ (U x) V)
    (hop : ∀ x (s : ℝ), s ∈ J → IsCompactOperator (T x s) ∧ IsCompactOperator (U x s) ∧
      IsSelfAdjoint (T x s) ∧ IsSelfAdjoint (U x s))
    (hnon : ∀ x (s : ℝ), s ∈ J → ∀ E ∈ I,
      ¬ (∀ W ∈ 𝓝 (shiftedResolventLabel E), ∀ᶠ t : ℝ in 𝓝 s,
        ∃ ν ∈ W, ν ≠ 0 ∧ End.HasEigenvalue (T x t).toLinearMap ν ∧
          End.HasEigenvalue (U x t).toLinearMap ν)) :
    ∃ D γ δ : ℝ, 0 < D ∧ 0 < γ ∧ 0 < δ ∧ ∀ (y : X) (ε : ℝ), ε ∈ Ioo 0 δ →
      volume {t ∈ J | ∃ e ∈ I, ResolventNearEnergy T U y t e ε} ≤ ENNReal.ofReal (D*ε^γ) := by
  apply uniform_nearEnergy_volume_of_local_bounds (ResolventNearEnergy T U) J I hJ hI
  intro x s hs E he
  have hE := hIpos E he
  have hμ : shiftedResolventLabel E ≠ 0 := inv_ne_zero (by
    exact_mod_cast (add_pos_of_nonneg_of_pos hE zero_lt_one).ne')
  obtain ⟨hkT,hkU,hsT,hsU⟩ := hop x s hs
  obtain ⟨α,β,D,γ,δ,Z,hsαβ,hD,hγ,hδ,hZ,hmeasure⟩ :=
    eventually_local_operator_nearEigenvalue_volume_le T U x s (shiftedResolventLabel E) hμ
      hV (hJV s hs) (hcT x) (hcU x) (Eventually.of_forall haT) (Eventually.of_forall haU)
      hkT hkU hsT hsU (hnon x s hs E he)
  obtain ⟨η,D',δ',hη,hD',hδ',hbound⟩ :=
    eventually_local_shiftedResolventEnergy_bound_of_label_bound T U x hE hD hδ hZ hmeasure
  exact ⟨α,β,η,D',γ,δ',hsαβ,hη,hD',hγ,hδ',hbound⟩

end PeriodicAcoustic
