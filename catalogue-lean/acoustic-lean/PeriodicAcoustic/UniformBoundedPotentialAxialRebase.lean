import PeriodicAcoustic.UniformBoundedPotentialAxial
import PeriodicAcoustic.FieldAERepresentative

/-! Transport the physical potential count and clearance to compact
subsets of the full common axial ellipticity half-line. -/

noncomputable section

open Set Filter MeasureTheory UnitAddTorus
open scoped BigOperators ENat

namespace PeriodicAcoustic

attribute [local instance] circleHaarMeasureSpace

/-- Axial rebasing changes the base tensor and the adjustment by opposite
amounts, so the weak potential eigen-equation stays exactly the same. -/
theorem presentWithPotential_axial_rebase_iff (A : Field) (W : CellL2 →L[ℂ] CellL2)
    (j : Fin 3) (k : Phase) (q s E : ℝ) :
    PresentWithPotential (affineField (affineField A (axialStiffnessField j) (-q))
      (axialStiffnessField j) (s+q)) W k E ↔
      PresentWithPotential (affineField A (axialStiffnessField j) s) W k E := by
  rw [affineField_translate, show -q+(s+q)=s by ring]

private theorem axialPotential_floor_of_lower_adjustment (A : Field) (j : Fin 3) {a q s : ℝ}
    (hq : 0 ≤ q) (hEll : RealElliptic A a) (hs : -q ≤ s) :
    RealElliptic (affineField A (axialStiffnessField j) s) (a-q) := by
  intro x v
  simp only [affineField,add_mul,mul_assoc,Finset.sum_add_distrib,← Finset.mul_sum,
    axialStiffnessField_real_pairing]
  have hsingle : (v j)^2 ≤ ∑ i, v i^2 :=
    Finset.single_le_sum (fun i _ => sq_nonneg (v i)) (Finset.mem_univ j)
  have hcompare := mul_le_mul_of_nonpos_left hsingle (neg_nonpos.mpr hq)
  linarith only [hEll x v,hcompare,mul_le_mul_of_nonneg_right hs (sq_nonneg (v j)),
    sub_mul a q (∑ i, v i^2)]

/-- For bounded self-adjoint potentials, the uniform collision count and
finite-list clearance hold on every compact subset of the common
ellipticity half-line. The original energy set only needs an upper bound. -/
theorem uniform_measurable_axial_potential_count_and_clearance_on_admissible_compact
    (j : Fin 3) {a M V₀ H : ℝ} (ha : 0 < a) (hM : 0 ≤ M) (hV₀ : 0 ≤ V₀)
    (J I : Set ℝ) (hJ : IsCompact J) (hJadm : J ⊆ Ioi (-a)) (hI : I ⊆ Iic H) :
    ∃ N : ℕ, (∀ (A : Field) (_hA : BoundedField A) (W : CellL2 →L[ℂ] CellL2),
      (∀ x i l, A x i l = A x l i) → RealElliptic A a →
      (∀ i l, ∀ᵐ x : Cell ∂volume, |A x i l| ≤ M) → IsSelfAdjoint W → ‖W‖ ≤ V₀ →
      {s ∈ J | ∃ E ∈ I, PresentWithPotential (affineField A (axialStiffnessField j) s) W 0 E ∧
        PresentWithPotential (affineField A (axialStiffnessField j) s) W (axialComparisonPhase j) E}.encard ≤ N) ∧
      ∀ F : Finset ℝ, (↑F : Set ℝ) ⊆ J → N < F.card →
        ∃ r > 0, ∀ (A : Field) (_hA : BoundedField A) (W : CellL2 →L[ℂ] CellL2),
          (∀ x i l, A x i l = A x l i) → RealElliptic A a →
          (∀ i l, ∀ᵐ x : Cell ∂volume, |A x i l| ≤ M) → IsSelfAdjoint W → ‖W‖ ≤ V₀ →
          ∃ s ∈ F, TwoPhasePotentialWindowClearance (affineField A (axialStiffnessField j) s)
            W 0 (axialComparisonPhase j) I r := by
  rcases J.eq_empty_or_nonempty with rfl | hne
  · refine ⟨0,by simp,fun F hF hcard => ?_⟩
    have hempty : F = ∅ := Finset.coe_eq_empty.mp (subset_empty_iff.mp hF)
    simp [hempty] at hcard
  obtain ⟨s₀,hs₀⟩ := hJ.exists_isLeast hne
  obtain ⟨s₁,hs₁⟩ := hJ.exists_isGreatest hne
  have hs₀a : -a < s₀ := hJadm hs₀.1
  have hmax : max 0 (-s₀) < a := max_lt ha (by linarith only [hs₀a])
  let q := (max 0 (-s₀)+a)/2
  have hq : 0 ≤ q := by dsimp [q]; positivity
  have hqa : q < a := by dsimp [q]; linarith only [hmax]
  have hqs : -q < s₀ := by
    dsimp [q]
    linarith only [hmax,le_max_right (0 : ℝ) (-s₀)]
  have hs₀q : 0 < s₀+q := by linarith only [hqs]
  let H' := max H 0
  obtain ⟨N,hcount,hclear⟩ := uniform_measurable_axial_count_and_clearance_with_bounded_potential j
    (a := a-q) (M := M+q) (s₁ := s₁+q) (sub_pos.mpr hqa) (add_nonneg hM hq)
    hV₀ hs₀q (le_max_right H 0)
  let K := axialStiffnessField j
  let k := axialComparisonPhase j
  let A' (A : Field) := affineField A K (-q)
  have hA' (A : Field) (hA : BoundedField A) : BoundedField (A' A) :=
    affineField_bounded A K hA (axialStiffnessField_bounded j) _
  have hAs' (A : Field) (hAs : ∀ x i l, A x i l = A x l i)
      (x : Cell) (i l : Fin 3) : A' A x i l = A' A x l i := by
    simp only [A',K,affineField,hAs x i l,axialStiffnessField_symmetric j x i l]
  have hEll' (A : Field) (hEll : RealElliptic A a) : RealElliptic (A' A) (a-q) :=
    axialPotential_floor_of_lower_adjustment A j hq hEll le_rfl
  have hK (x : Cell) (i l : Fin 3) : |K x i l| ≤ 1 := by
    by_cases hi : i = j <;> by_cases hl : l = j <;> simp [K,axialStiffnessField,hi,hl]
  have hBound' (A : Field) (hBound : ∀ i l, ∀ᵐ x : Cell ∂volume, |A x i l| ≤ M)
      (i l : Fin 3) : ∀ᵐ x : Cell ∂volume, |A' A x i l| ≤ M+q := by
    filter_upwards [hBound i l] with x hx
    calc
      |A' A x i l| ≤ |A x i l| + |(-q)*K x i l| := abs_add_le _ _
      _ ≤ M+q := add_le_add hx (by
        rw [abs_mul,abs_neg,abs_of_nonneg hq]
        simpa only [mul_one] using mul_le_mul_of_nonneg_left (hK x i l) hq)
  let T (s : ℝ) := s+q
  have hT : Function.Injective T := fun _ _ h => add_right_cancel h
  have hTJ (s : ℝ) (hs : s ∈ J) : T s ∈ Icc (s₀+q) (s₁+q) :=
    ⟨add_le_add (hs₀.2 hs) (le_refl _),add_le_add (hs₁.2 hs) (le_refl _)⟩
  have hLower (A : Field) (hA : BoundedField A) (hEll : RealElliptic A a)
      (W : CellL2 →L[ℂ] CellL2) (hW : ‖W‖ ≤ V₀)
      (s : ℝ) (hs : s ∈ J) (l : Phase) (E : ℝ) (hp : PresentWithPotential (affineField A K s) W l E) :
      -V₀ ≤ E := by
    let F := affineField A K s
    have hFloor : RealElliptic F (a-q) :=
      axialPotential_floor_of_lower_adjustment A j hq hEll (hqs.le.trans (hs₀.2 hs))
    have hF : RealElliptic F 0 := by
      intro x v
      rw [zero_mul]
      exact (mul_nonneg (sub_nonneg.mpr hqa.le) (Finset.sum_nonneg fun _ _ => sq_nonneg _)).trans (hFloor x v)
    exact presentWithPotential_lower_bound F (affineField_bounded A K hA (axialStiffnessField_bounded j) s)
      hF W hW l E hp
  refine ⟨N,?_,?_⟩
  · intro A hA W hAs hEll hBound hWs hW
    rw [← hT.encard_image]
    refine (encard_le_encard ?_).trans (hcount (A' A) (hA' A hA) W (hAs' A hAs)
      (hEll' A hEll) (hBound' A hBound) hWs hW)
    rintro _ ⟨s,⟨hs,E,hE,h₀,h₁⟩,rfl⟩
    exact ⟨hTJ s hs,E,⟨hLower A hA hEll W hW s hs 0 E h₀,(hI hE).trans (le_max_left H 0)⟩,
      (presentWithPotential_axial_rebase_iff A W j 0 q s E).mpr h₀,
      (presentWithPotential_axial_rebase_iff A W j k q s E).mpr h₁⟩
  · intro F hF hcard
    have hG : (↑(F.image T) : Set ℝ) ⊆ Icc (s₀+q) (s₁+q) := by
      intro b hb
      obtain ⟨s,hs,rfl⟩ := Finset.mem_image.mp hb
      exact hTJ s (hF hs)
    have hGcard : N < (F.image T).card := (Finset.card_image_of_injective F hT).symm ▸ hcard
    obtain ⟨r,hr,hRadius⟩ := hclear (F.image T) hG hGcard
    refine ⟨r,hr,fun A hA W hAs hEll hBound hWs hW => ?_⟩
    obtain ⟨b,hb,hsep⟩ := hRadius (A' A) (hA' A hA) W (hAs' A hAs) (hEll' A hEll)
      (hBound' A hBound) hWs hW
    obtain ⟨s,hs,rfl⟩ := Finset.mem_image.mp hb
    have hforbid (E' : ℝ) (hE' : E' ∈ Icc (-V₀) H') :
        (∀ e, |e-E'| < r → ¬ PresentWithPotential (affineField A K s) W 0 e) ∨
        (∀ e, |e-E'| < r → ¬ PresentWithPotential (affineField A K s) W k e) :=
      (hsep E' hE').imp
        (fun hn e he hp => hn e he ((presentWithPotential_axial_rebase_iff A W j 0 q s e).mpr hp))
        (fun hn e he hp => hn e he ((presentWithPotential_axial_rebase_iff A W j k q s e).mpr hp))
    refine ⟨s,hs,fun E hE => ?_⟩
    by_cases hge : -V₀ ≤ E
    · exact hforbid E ⟨hge,(hI hE).trans (le_max_left H 0)⟩
    have hbottom : -V₀ ∈ Icc (-V₀) H' := ⟨le_rfl,(neg_nonpos.mpr hV₀).trans (le_max_right H 0)⟩
    have hnear (l : Phase) (hn : ∀ e, |e-(-V₀)| < r → ¬ PresentWithPotential (affineField A K s) W l e)
        (e : ℝ) (he : |e-E| < r) : ¬ PresentWithPotential (affineField A K s) W l e := by
      intro hp
      have hlo := hLower A hA hEll W hW s (hF hs) l e hp
      have he₀ : 0 ≤ e-E := by linarith only [hlo,lt_of_not_ge hge]
      rw [abs_of_nonneg he₀] at he
      exact hn e (by rw [abs_of_nonneg (sub_nonneg.mpr hlo)]; linarith only [he,lt_of_not_ge hge]) hp
    exact (hforbid (-V₀) hbottom).imp (hnear 0) (hnear k)

/-- Replacing the principal tensor on a null set preserves the weak
potential eigenset. -/
theorem presentWithPotential_congr_ae {A B : Field} (hAB : A =ᵐ[volume] B)
    (W : CellL2 →L[ℂ] CellL2) (k : Phase) (E : ℝ) :
    PresentWithPotential A W k E ↔ PresentWithPotential B W k E := by
  constructor <;> rintro ⟨u,hu,h⟩ <;> refine ⟨u,hu,fun v => ?_⟩
  · rw [← weakForm_congr_ae hAB]
    exact h v
  · rw [weakForm_congr_ae hAB]
    exact h v

/-- Full measurable real-multiplier version on a compact admissible
adjustment set, with symmetry and ellipticity imposed almost everywhere. -/
theorem uniform_ae_measurable_axial_real_potential_count_and_clearance_on_admissible_compact
    (j : Fin 3) {a M V₀ H : ℝ} (ha : 0 < a) (hM : 0 ≤ M) (hV₀ : 0 ≤ V₀)
    (J I : Set ℝ) (hJ : IsCompact J) (hJadm : J ⊆ Ioi (-a)) (hI : I ⊆ Iic H) :
    ∃ N : ℕ, (∀ (A : Field) (_hA : BoundedField A) (V : Cell → ℝ) (hV : BoundedPotential V),
      (∀ᵐ x : Cell ∂volume, ∀ i l, A x i l = A x l i) →
      (∀ᵐ x : Cell ∂volume, ∀ v : Phase,
        a * (∑ i, v i^2) ≤ ∑ i, ∑ l, A x i l * (v i*v l)) →
      (∀ i l, ∀ᵐ x : Cell ∂volume, |A x i l| ≤ M) →
      (∀ᵐ x : Cell ∂volume, |V x| ≤ V₀) →
      {s ∈ J | ∃ E ∈ I,
        PresentWithPotential (affineField A (axialStiffnessField j) s) (potentialOperator V hV) 0 E ∧
        PresentWithPotential (affineField A (axialStiffnessField j) s) (potentialOperator V hV)
          (axialComparisonPhase j) E}.encard ≤ N) ∧
      ∀ F : Finset ℝ, (↑F : Set ℝ) ⊆ J → N < F.card →
        ∃ r > 0, ∀ (A : Field) (_hA : BoundedField A) (V : Cell → ℝ) (hV : BoundedPotential V),
          (∀ᵐ x : Cell ∂volume, ∀ i l, A x i l = A x l i) →
          (∀ᵐ x : Cell ∂volume, ∀ v : Phase,
            a * (∑ i, v i^2) ≤ ∑ i, ∑ l, A x i l * (v i*v l)) →
          (∀ i l, ∀ᵐ x : Cell ∂volume, |A x i l| ≤ M) →
          (∀ᵐ x : Cell ∂volume, |V x| ≤ V₀) →
          ∃ s ∈ F, TwoPhasePotentialWindowClearance (affineField A (axialStiffnessField j) s)
            (potentialOperator V hV) 0 (axialComparisonPhase j) I r := by
  obtain ⟨N,hcount,hclear⟩ := uniform_measurable_axial_potential_count_and_clearance_on_admissible_compact
    j ha hM hV₀ J I hJ hJadm hI
  refine ⟨N,?_,?_⟩
  · intro A hA V hV hAs hEll hBound hNorm
    obtain ⟨B,hAB,hB,hBs,hBell,hBbound⟩ := hA.exists_symmetric_elliptic_representative hAs hEll hBound
    refine (encard_le_encard ?_).trans (hcount B hB (potentialOperator V hV) hBs hBell
      (fun i l => Eventually.of_forall fun x => hBbound x i l)
      (potentialOperator_isSelfAdjoint V hV) (potentialOperator_norm_le_of_ae_bound V hV hV₀ hNorm))
    rintro s ⟨hs,E,hE,h₀,h₁⟩
    have hab := affineField_congr_ae hAB (EventuallyEq.rfl (f := axialStiffnessField j)) s
    exact ⟨hs,E,hE,(presentWithPotential_congr_ae hab _ 0 E).mp h₀,
      (presentWithPotential_congr_ae hab _ (axialComparisonPhase j) E).mp h₁⟩
  · intro F hF hcard
    obtain ⟨r,hr,hsep⟩ := hclear F hF hcard
    refine ⟨r,hr,fun A hA V hV hAs hEll hBound hNorm => ?_⟩
    obtain ⟨B,hAB,hB,hBs,hBell,hBbound⟩ := hA.exists_symmetric_elliptic_representative hAs hEll hBound
    obtain ⟨s,hs,hsep'⟩ := hsep B hB (potentialOperator V hV) hBs hBell
      (fun i l => Eventually.of_forall fun x => hBbound x i l)
      (potentialOperator_isSelfAdjoint V hV) (potentialOperator_norm_le_of_ae_bound V hV hV₀ hNorm)
    have hab := affineField_congr_ae hAB (EventuallyEq.rfl (f := axialStiffnessField j)) s
    exact ⟨s,hs,fun E hE => (hsep' E hE).imp
      (fun h e he hp => h e he ((presentWithPotential_congr_ae hab _ 0 e).mp hp))
      (fun h e he hp => h e he ((presentWithPotential_congr_ae hab _ (axialComparisonPhase j) e).mp hp))⟩

end PeriodicAcoustic
