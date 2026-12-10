import PeriodicAcoustic.AxialLimitNearCollision

/-! A finite cover of the whole compact data, adjustment and energy box
uniformizes the local power-law near-collision estimates. -/

noncomputable section

open Set Filter Module MeasureTheory
open scoped Topology BoundedContinuousFunction BigOperators

namespace PeriodicAcoustic

/-- Two shifted resolvent labels come from nonnegative energies within ε
of the same reference energy. -/
def AxialLimitNearEnergy {j : Fin 3} {K : Set ℂ} {a M : ℝ}
    (y : axialLimitResolventPairs j K a M) (s E ε : ℝ) : Prop :=
  ∃ e₀ ≥ 0, ∃ e₁ ≥ 0, |e₀-E| ≤ ε ∧ |e₁-E| ≤ ε ∧
    End.HasEigenvalue (extendBoundedCurve y.1.1 (s : ℂ)).toLinearMap (shiftedResolventLabel e₀) ∧
    End.HasEigenvalue (extendBoundedCurve y.1.2 (s : ℂ)).toLinearMap (shiftedResolventLabel e₁)

/-- Uniform near-collision measure bound on compact adjustment and energy
sets in the axial finite corridor. The compact cover includes both the
data and energy variables, so different local resultants are permitted. -/
theorem uniform_axial_limit_nearEnergy_volume_le
    (j : Fin 3) {K : Set ℂ} (hKcompact : IsCompact K) (hK : ∀ z ∈ K, 0 ≤ z.re)
    {a M : ℝ} (ha : 0 < a) (hM : 0 ≤ M) (J I : Set ℝ) (hJ : IsCompact J) (hI : IsCompact I)
    {L U C : ℝ} (hbox : ∀ t ∈ Icc L U, (Real.exp t : ℂ) ∈ interior K)
    (hs : ∀ s ∈ J, 0 < s ∧ Real.log s ∈ Ioo L U) (hE : ∀ e ∈ I, 0 ≤ e)
    (hcorr : ∀ s ∈ J, ∀ e ∈ I, (e+1)/s < C ∧ (e+1)/s < axialLimitCommonDriftRate a M*(U-Real.log s)) :
    ∃ D γ δ : ℝ, 0 < D ∧ 0 < γ ∧ 0 < δ ∧
      ∀ y : axialLimitResolventPairs j K a M, ∀ ε ∈ Ioo 0 δ,
        volume {t ∈ J | ∃ e ∈ I, AxialLimitNearEnergy y t e ε} ≤ ENNReal.ofReal (D * ε^γ) := by
  classical
  let X := axialLimitResolventPairs j K a M
  have hcomp (k : Phase) : IsCompact (closure (boundedAxialResolventCurves j k K a M)) :=
    (isCompact_closure_symmetricAffineResolventCurves (axialStiffnessField j) (axialStiffnessField_bounded j)
      (axialStiffnessField_symmetric j) k hKcompact ha).of_isClosed_subset isClosed_closure
      (closure_mono (boundedAxialResolventCurves_subset j k hK a M))
  let : CompactSpace X := isCompact_iff_compactSpace.mp ((hcomp 0).prod (hcomp (axialComparisonPhase j)))
  let Q := (univ : Set X) ×ˢ (J ×ˢ I)
  have hQ : IsCompact Q := isCompact_univ.prod (hJ.prod hI)
  rcases Q.eq_empty_or_nonempty with hQempty | hQne
  · refine ⟨1,1,1,zero_lt_one,zero_lt_one,zero_lt_one,fun y ε _ => ?_⟩
    have hempty : {t ∈ J | ∃ e ∈ I, AxialLimitNearEnergy y t e ε} = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      rintro t ⟨ht,e,he,_⟩
      have h : (y,t,e) ∈ Q := ⟨mem_univ _,ht,he⟩
      rwa [hQempty] at h
    simp [hempty]
  have hlocal (p : Q) : ∃ (α β η D γ δ : ℝ) (W : Set X),
      p.1.2.1 ∈ Ioo α β ∧ 0 < η ∧ 0 < D ∧ 0 < γ ∧ 0 < δ ∧ p.1.1 ∈ W ∧ IsOpen W ∧
      ∀ y ∈ W, ∀ ε ∈ Ioo 0 δ,
        volume {t ∈ Ioo α β | ∃ e, |e-p.1.2.2| < η ∧ AxialLimitNearEnergy y t e ε} ≤
          ENNReal.ofReal (D * ε^γ) := by
    have hp : p.1.2.1 ∈ J ∧ p.1.2.2 ∈ I := p.2.2
    obtain ⟨α,β,η,D,γ,δ,hab,hη,hD,hγ,hδ,hloc⟩ :=
      eventually_local_axial_limit_nearEnergy_volume_le j hK ha hM p.1.1 hbox
        (hs _ hp.1).1 (hs _ hp.1).2 (hE _ hp.2) (hcorr _ hp.1 _ hp.2).1 (hcorr _ hp.1 _ hp.2).2
    obtain ⟨W,hW,hWo,hpW⟩ := eventually_nhds_iff.mp hloc
    exact ⟨α,β,η,D,γ,δ,W,hab,hη,hD,hγ,hδ,hpW,hWo,hW⟩
  choose α β η D γ δ W hab hη hD hγ hδ hpW hWo hlocalW using hlocal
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
  let Z (p : Q) := if y ∈ W p then
    {t ∈ Ioo (α p) (β p) | ∃ e, |e-p.1.2.2| < η p ∧ AxialLimitNearEnergy y t e ε} else ∅
  have hsZ : {t ∈ J | ∃ e ∈ I, AxialLimitNearEnergy y t e ε} ⊆ ⋃ p ∈ P, Z p := by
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

end PeriodicAcoustic
