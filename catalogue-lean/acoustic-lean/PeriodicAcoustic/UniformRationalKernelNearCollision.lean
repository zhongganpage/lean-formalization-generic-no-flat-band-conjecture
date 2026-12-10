import PeriodicAcoustic.UniformRationalKernelBoundedPotential
import PeriodicAcoustic.UniformMeasurableAxialPotentialNearCollision
import PeriodicAcoustic.UniformRationalKernelPotentialCounting

/-! Near-collision estimates at positive translated scales and shifted
energies transfer to any compact window lying above an elliptic scale. -/

noncomputable section

open Set Filter MeasureTheory Matrix
open scoped BigOperators

namespace PeriodicAcoustic

attribute [local instance] circleHaarMeasureSpace

set_option maxHeartbeats 1700000 in
/-- Transport a two-phase power law for positive scales and coercive
potentials to the original energies and a compact signed scale window. -/
theorem uniform_constant_nearCollision_on_admissible_compact_of_shifted
    (Q : Matrix (Fin 3) (Fin 3) ℝ) (hQ : Q.PosSemidef) (k₀ k : Phase)
    (hshift : ∀ {a M W₀ s₀ s₁ H : ℝ}, 0 < a → 0 ≤ M → 0 < s₀ → 0 ≤ H →
      ∃ D γ δ : ℝ, 0 < D ∧ 0 < γ ∧ 0 < δ ∧
        ∀ (A : Field) (_hA : BoundedField A) (W : CellL2 →L[ℂ] CellL2),
          (∀ x i l, A x i l = A x l i) → RealElliptic A a →
          (∀ i l, ∀ᵐ x : Cell ∂volume, |A x i l| ≤ M) → IsSelfAdjoint W → ComplexCoercive W 1 → ‖W‖ ≤ W₀ →
          ∀ ε ∈ Ioo 0 δ,
            volume {s ∈ Icc s₀ s₁ | ¬ TwoPhaseShiftedPotentialWindowClearance
              (affineField A (constantIncrementField Q hQ) s) W k₀ k (Icc 0 H) ε} ≤
              ENNReal.ofReal (D*ε^γ))
    {a M V₀ t H : ℝ} (ha : 0 < a) (hM : 0 ≤ M) (hV₀ : 0 ≤ V₀)
    (J I : Set ℝ) (hJ : IsCompact J) (hJt : J ⊆ Ioi t) (hI : I ⊆ Iic H) :
    let B := constantIncrementField Q hQ
    ∃ D γ δ : ℝ, 0 < D ∧ 0 < γ ∧ 0 < δ ∧
      ∀ (A : Field) (_hA : BoundedField A) (W : CellL2 →L[ℂ] CellL2),
        (∀ x i l, A x i l = A x l i) → RealElliptic (affineField A B t) a →
        (∀ i l, ∀ᵐ x : Cell ∂volume, |A x i l| ≤ M) → IsSelfAdjoint W → ‖W‖ ≤ V₀ →
        ∀ ε ∈ Ioo 0 δ,
          volume {s ∈ J | ¬ TwoPhasePotentialWindowClearance (affineField A B s) W k₀ k I ε} ≤
            ENNReal.ofReal (D*ε^γ) := by
  dsimp only
  rcases J.eq_empty_or_nonempty with rfl | hne
  · refine ⟨1,1,1,zero_lt_one,zero_lt_one,zero_lt_one,?_⟩
    simp
  obtain ⟨s₀,hs₀⟩ := hJ.exists_isLeast hne
  obtain ⟨s₁,hs₁⟩ := hJ.exists_isGreatest hne
  have ht₀ : t < s₀ := hJt hs₀.1
  let B := constantIncrementField Q hQ
  have hB := constantIncrementField_bounded Q hQ
  have hBs : ∀ x i j, B x i j = B x j i := constantIncrementField_symmetric Q hQ
  let d := ∑ i : Fin 3, ∑ j : Fin 3, |Q i j|
  have hd : 0 ≤ d := Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _
  have hBentry (x : Cell) (i j : Fin 3) : |B x i j| ≤ d := by
    change |(constantTensor (fun i j => Q i j) (real_psd_symmetric hQ)).field x i j| ≤ d
    rw [constantTensor_field]
    exact (Finset.single_le_sum (fun l _ => abs_nonneg (Q i l)) (Finset.mem_univ j)).trans
      (Finset.single_le_sum (fun l _ => Finset.sum_nonneg fun m _ => abs_nonneg (Q l m)) (Finset.mem_univ i))
  let H' := max H 0
  obtain ⟨D,γ,δ,hD,hγ,hδ,hmeasure⟩ := hshift (M := M + |t| * d) (W₀ := 2*V₀+1) (s₁ := s₁-t)
    ha (add_nonneg hM (mul_nonneg (abs_nonneg t) hd)) (sub_pos.mpr ht₀)
    (add_nonneg (le_max_right H 0) hV₀ : 0 ≤ H'+V₀)
  refine ⟨D,γ,δ,hD,hγ,hδ,?_⟩
  intro A hA W hAs hEll hBound hWs hW ε hε
  let A' := affineField A B t
  have hA' : BoundedField A' := affineField_bounded A B hA hB t
  have hAs' (x : Cell) (i j : Fin 3) : A' x i j = A' x j i := by
    simp only [A',affineField,hAs x i j,hBs x i j]
  have hBound' (i j : Fin 3) : ∀ᵐ x : Cell ∂volume, |A' x i j| ≤ M + |t| * d := by
    filter_upwards [hBound i j] with x hx
    calc
      |A' x i j| ≤ |A x i j| + |t*B x i j| := abs_add_le _ _
      _ ≤ _ := add_le_add hx (by rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hBentry x i j) (abs_nonneg _))
  have htranslate (s : ℝ) : affineField A' B (s-t) = affineField A B s := by
    change affineField (affineField A B t) B (s-t) = _
    rw [affineField_translate,show t+(s-t)=s by ring]
  let W' := W + ((V₀+1 : ℝ) : ℂ) • (1 : CellL2 →L[ℂ] CellL2)
  obtain ⟨hWs',hWco',hWnorm'⟩ := common_shift_of_bounded_selfAdjoint_potential W hWs hW
  let S := {s ∈ J | ¬ TwoPhasePotentialWindowClearance (affineField A B s) W k₀ k I ε}
  let T := {s ∈ Icc (s₀-t) (s₁-t) | ¬ TwoPhaseShiftedPotentialWindowClearance
    (affineField A' B s) W' k₀ k (Icc 0 (H'+V₀)) ε}
  have hsub : S ⊆ (fun s : ℝ => s-t) ⁻¹' T := by
    rintro s ⟨hs,hbad⟩
    have htS : t < s := hJt hs
    have hs' : s-t ∈ Icc (s₀-t) (s₁-t) :=
      ⟨sub_le_sub_right (hs₀.2 hs) t,sub_le_sub_right (hs₁.2 hs) t⟩
    refine ⟨hs',fun hclear => hbad ?_⟩
    have hEllS := affineField_elliptic_of_nonneg_psd A' B hEll
      (constantTensor_realElliptic_zero Q hQ) (sub_nonneg.mpr htS.le)
    rw [htranslate] at hEllS
    have hEllS0 : RealElliptic (affineField A B s) 0 := by
      intro x v
      rw [zero_mul]
      exact (mul_nonneg ha.le (Finset.sum_nonneg fun i _ => sq_nonneg (v i))).trans (hEllS x v)
    have hlower (l : Phase) (e : ℝ) (hp : PresentWithPotential (affineField A B s) W l e) : -V₀ ≤ e :=
      presentWithPotential_lower_bound _ (affineField_bounded A B hA hB s) hEllS0 W hW l e hp
    have hpShift (l : Phase) (e : ℝ) (hp : PresentWithPotential (affineField A B s) W l e) :
        PresentWithPotential (affineField A' B (s-t)) W' l ((e+V₀)+1) := by
      rw [htranslate]
      simpa only [add_assoc] using (presentWithPotential_shift_iff (affineField A B s) W l e (V₀+1)).mpr hp
    intro E hE
    let E' := max E (-V₀)
    have hlo : -V₀ ≤ E' := le_max_right _ _
    have hhi : E' ≤ H' := max_le ((hI hE).trans (le_max_left _ _))
      ((neg_nonpos.mpr hV₀).trans (le_max_right _ _))
    have hE' : E'+V₀ ∈ Icc 0 (H'+V₀) := ⟨by linarith only [hlo],add_le_add hhi le_rfl⟩
    have hdist (e : ℝ) (he : |e-E| < ε) (heV : -V₀ ≤ e) : |(e+V₀)-(E'+V₀)| < ε := by
      rw [show (e+V₀)-(E'+V₀)=e-E' by ring]
      by_cases h : -V₀ ≤ E
      · simpa only [E',max_eq_left h] using he
      · have hh : E ≤ -V₀ := le_of_not_ge h
        rw [show E' = -V₀ from max_eq_right hh]
        rw [abs_of_nonneg (sub_nonneg.mpr heV)]
        rw [abs_of_nonneg (sub_nonneg.mpr (hh.trans heV))] at he
        exact (sub_le_sub_left hh _).trans_lt he
    exact (hclear (E'+V₀) hE').imp
      (fun h e he hp => h (e+V₀) (hdist e he (hlower k₀ e hp)) (hpShift k₀ e hp))
      (fun h e he hp => h (e+V₀) (hdist e he (hlower k e hp)) (hpShift k e hp))
  calc
    volume S ≤ volume ((fun s : ℝ => s-t) ⁻¹' T) := measure_mono hsub
    _ = volume T := by simpa only [sub_eq_add_neg] using measure_preimage_add_right volume (-t) T
    _ ≤ _ := hmeasure A' hA' W' hAs' hEll hBound' hWs' hWco' hWnorm' ε hε

/-- A single comparison phase in the prescribed open set works for all
admissible compact scale windows and all upper-bounded real energy windows. -/
theorem uniform_rationalKernel_nearCollision_on_admissible_compact_with_bounded_potential
    (Q : Matrix (Fin 3) (Fin 3) ℝ) (hQ : Q.PosSemidef) (hQ₀ : Q ≠ 0)
    (hker : HasRationalKernel Q) (k₀ : Phase) (O : Set Phase) (hO : IsOpen O) (hO₀ : O.Nonempty) :
    ∃ k ∈ O, ∀ {a M V₀ t H : ℝ}, 0 < a → 0 ≤ M → 0 ≤ V₀ →
      ∀ (J I : Set ℝ), IsCompact J → J ⊆ Ioi t → I ⊆ Iic H →
        let B := constantIncrementField Q hQ
        ∃ D γ δ : ℝ, 0 < D ∧ 0 < γ ∧ 0 < δ ∧
          ∀ (A : Field) (_hA : BoundedField A) (W : CellL2 →L[ℂ] CellL2),
            (∀ x i l, A x i l = A x l i) → RealElliptic (affineField A B t) a →
            (∀ i l, ∀ᵐ x : Cell ∂volume, |A x i l| ≤ M) → IsSelfAdjoint W → ‖W‖ ≤ V₀ →
            ∀ ε ∈ Ioo 0 δ,
              volume {s ∈ J | ¬ TwoPhasePotentialWindowClearance (affineField A B s) W k₀ k I ε} ≤
                ENNReal.ofReal (D*ε^γ) := by
  obtain ⟨k,hk,hboth⟩ :=
    uniform_rationalKernel_potential_count_clearance_and_nearCollision_below Q hQ hQ₀ hker k₀ O hO hO₀
  refine ⟨k,hk,?_⟩
  intro a M V₀ t H ha hM hV₀ J I hJ hJt hI
  exact uniform_constant_nearCollision_on_admissible_compact_of_shifted Q hQ k₀ k
    (fun ha' hM' hs₀ hH' => (hboth (s₁ := _) ha' hM' hs₀ hH').2)
    ha hM hV₀ J I hJ hJt hI

/-- The signed compact near-collision law for bounded real multiplication potentials. -/
theorem uniform_rationalKernel_nearCollision_on_admissible_compact_with_real_potential
    (Q : Matrix (Fin 3) (Fin 3) ℝ) (hQ : Q.PosSemidef) (hQ₀ : Q ≠ 0)
    (hker : HasRationalKernel Q) (k₀ : Phase) (O : Set Phase) (hO : IsOpen O) (hO₀ : O.Nonempty) :
    ∃ k ∈ O, ∀ {a M V₀ t H : ℝ}, 0 < a → 0 ≤ M → 0 ≤ V₀ →
      ∀ (J I : Set ℝ), IsCompact J → J ⊆ Ioi t → I ⊆ Iic H →
        let B := constantIncrementField Q hQ
        ∃ D γ δ : ℝ, 0 < D ∧ 0 < γ ∧ 0 < δ ∧
          ∀ (A : Field) (_hA : BoundedField A) (V : Cell → ℝ) (hV : BoundedPotential V),
            (∀ x i l, A x i l = A x l i) → RealElliptic (affineField A B t) a →
            (∀ i l, ∀ᵐ x : Cell ∂volume, |A x i l| ≤ M) → (∀ᵐ x : Cell ∂volume, |V x| ≤ V₀) →
            ∀ ε ∈ Ioo 0 δ,
              volume {s ∈ J | ¬ TwoPhasePotentialWindowClearance
                (affineField A B s) (potentialOperator V hV) k₀ k I ε} ≤ ENNReal.ofReal (D*ε^γ) := by
  obtain ⟨k,hk,hnear⟩ :=
    uniform_rationalKernel_nearCollision_on_admissible_compact_with_bounded_potential Q hQ hQ₀ hker k₀ O hO hO₀
  refine ⟨k,hk,?_⟩
  intro a M V₀ t H ha hM hV₀ J I hJ hJt hI
  obtain ⟨D,γ,δ,hD,hγ,hδ,hmeasure⟩ := hnear ha hM hV₀ J I hJ hJt hI
  exact ⟨D,γ,δ,hD,hγ,hδ,fun A hA V hV hAs hEll hBound hVb =>
    hmeasure A hA (potentialOperator V hV) hAs hEll hBound (potentialOperator_isSelfAdjoint V hV)
      (potentialOperator_norm_le_of_ae_bound V hV hV₀ hVb)⟩

end PeriodicAcoustic
