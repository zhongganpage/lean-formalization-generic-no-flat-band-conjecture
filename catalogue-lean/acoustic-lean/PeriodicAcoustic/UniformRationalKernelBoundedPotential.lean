import PeriodicAcoustic.UniformRationalKernelPotentialCounting
import PeriodicAcoustic.UniformBoundedPotentialAxial

/-! Counts and clearance in the original energy for rational-kernel increments
and bounded self-adjoint potentials. -/

noncomputable section

open Set Filter MeasureTheory Matrix
open scoped ENat
namespace PeriodicAcoustic
attribute [local instance] circleHaarMeasureSpace

/-- Uniform counting and clearance with a given separated phase pair.
The energies are those of the original bounded self-adjoint potential. -/
theorem uniform_constant_count_and_clearance_with_bounded_potential_of_gap
    (Q : Matrix (Fin 3) (Fin 3) ℝ) (hQ : Q.PosSemidef) (k₀ k : Phase)
    (hsep : ∀ K : Set ℝ, IsCompact K → ∃ δ > 0, ∀ E ∈ K,
      eitherSpectralGap (range (constantModeEnergy Q k₀)) (range (constantModeEnergy Q k)) E δ)
    {a M V₀ s₀ s₁ H : ℝ} (ha : 0 < a) (hM : 0 ≤ M) (_hV₀ : 0 ≤ V₀)
    (hs₀ : 0 < s₀) (hH : -V₀ ≤ H) :
      ∃ N : ℕ, (∀ (A : Field) (_hA : BoundedField A) (W : CellL2 →L[ℂ] CellL2),
        (∀ x i l, A x i l = A x l i) → RealElliptic A a →
        (∀ i l, ∀ᵐ x : Cell ∂volume, |A x i l| ≤ M) → IsSelfAdjoint W → ‖W‖ ≤ V₀ →
        {s ∈ Icc s₀ s₁ | ∃ E ∈ Icc (-V₀) H,
          PresentWithPotential (affineField A (constantIncrementField Q hQ) s) W k₀ E ∧
          PresentWithPotential (affineField A (constantIncrementField Q hQ) s) W k E}.encard ≤ N) ∧
        ∀ F : Finset ℝ, (↑F : Set ℝ) ⊆ Icc s₀ s₁ → N < F.card →
          ∃ r > 0, ∀ (A : Field) (_hA : BoundedField A) (W : CellL2 →L[ℂ] CellL2),
            (∀ x i l, A x i l = A x l i) → RealElliptic A a →
            (∀ i l, ∀ᵐ x : Cell ∂volume, |A x i l| ≤ M) → IsSelfAdjoint W → ‖W‖ ≤ V₀ →
            ∃ s ∈ F, TwoPhasePotentialWindowClearance (affineField A (constantIncrementField Q hQ) s)
              W k₀ k (Icc (-V₀) H) r := by
  obtain ⟨N,hN,hclear⟩ := (uniform_constant_potential_count_clearance_and_nearCollision_below_of_gap Q hQ k₀ k hsep
    (W₀ := 2*V₀+1) (s₁ := s₁) ha hM hs₀ (by linarith : 0 ≤ H+V₀)).1
  let Wshift (W : CellL2 →L[ℂ] CellL2) := W + ((V₀+1 : ℝ) : ℂ) • (1 : CellL2 →L[ℂ] CellL2)
  have hpShift (A : Field) (W : CellL2 →L[ℂ] CellL2) (l : Phase) (E : ℝ) :
      PresentWithPotential A (Wshift W) l ((E+V₀)+1) ↔ PresentWithPotential A W l E := by
    simpa only [add_assoc] using presentWithPotential_shift_iff A W l E (V₀+1)
  have heShift (E : ℝ) (hE : E ∈ Icc (-V₀) H) : E+V₀ ∈ Icc 0 (H+V₀) :=
    ⟨by linarith only [hE.1],add_le_add hE.2 (le_refl _)⟩
  refine ⟨N,?_,?_⟩
  · intro A hA W hAs hell hBound hWs hW
    obtain ⟨hsa,hco,hnorm⟩ := common_shift_of_bounded_selfAdjoint_potential W hWs hW
    refine (encard_le_encard ?_).trans (hN A hA (Wshift W) hAs hell hBound hsa hco hnorm)
    rintro s ⟨hs,E,hE,h₀,h₁⟩
    exact ⟨hs,E+V₀,heShift E hE,(hpShift _ _ k₀ E).mpr h₀,(hpShift _ _ k E).mpr h₁⟩
  · intro F hF hcard
    obtain ⟨r,hr,hradius⟩ := hclear F hF hcard
    refine ⟨r,hr,fun A hA W hAs hell hBound hWs hW => ?_⟩
    obtain ⟨hsa,hco,hnorm⟩ := common_shift_of_bounded_selfAdjoint_potential W hWs hW
    obtain ⟨s,hs,hsep⟩ := hradius A hA (Wshift W) hAs hell hBound hsa hco hnorm
    refine ⟨s,hs,fun E hE => ?_⟩
    have hdist (e : ℝ) (he : |e-E| < r) : |(e+V₀)-(E+V₀)| < r := by
      rwa [show (e+V₀)-(E+V₀)=e-E by ring]
    exact (hsep (E+V₀) (heShift E hE)).imp
      (fun hk e he hp => hk (e+V₀) (hdist e he) ((hpShift _ _ k₀ e).mpr hp))
      (fun hl e he hp => hl (e+V₀) (hdist e he) ((hpShift _ _ k e).mpr hp))

/-- A rational kernel supplies phases for the original-energy count and clearance. -/
theorem uniform_rationalKernel_count_and_clearance_with_bounded_potential
    (Q : Matrix (Fin 3) (Fin 3) ℝ) (hQ : Q.PosSemidef) (hQ₀ : Q ≠ 0)
    (hker : HasRationalKernel Q) (k₀ : Phase) (O : Set Phase) (hO : IsOpen O) (hO₀ : O.Nonempty) :
    ∃ k ∈ O, ∀ {a M V₀ s₀ s₁ H : ℝ}, 0 < a → 0 ≤ M → 0 ≤ V₀ → 0 < s₀ → -V₀ ≤ H →
      ∃ N : ℕ, (∀ (A : Field) (_hA : BoundedField A) (W : CellL2 →L[ℂ] CellL2),
        (∀ x i l, A x i l = A x l i) → RealElliptic A a →
        (∀ i l, ∀ᵐ x : Cell ∂volume, |A x i l| ≤ M) → IsSelfAdjoint W → ‖W‖ ≤ V₀ →
        {s ∈ Icc s₀ s₁ | ∃ E ∈ Icc (-V₀) H,
          PresentWithPotential (affineField A (constantIncrementField Q hQ) s) W k₀ E ∧
          PresentWithPotential (affineField A (constantIncrementField Q hQ) s) W k E}.encard ≤ N) ∧
        ∀ F : Finset ℝ, (↑F : Set ℝ) ⊆ Icc s₀ s₁ → N < F.card →
          ∃ r > 0, ∀ (A : Field) (_hA : BoundedField A) (W : CellL2 →L[ℂ] CellL2),
            (∀ x i l, A x i l = A x l i) → RealElliptic A a →
            (∀ i l, ∀ᵐ x : Cell ∂volume, |A x i l| ≤ M) → IsSelfAdjoint W → ‖W‖ ≤ V₀ →
            ∃ s ∈ F, TwoPhasePotentialWindowClearance (affineField A (constantIncrementField Q hQ) s)
              W k₀ k (Icc (-V₀) H) r := by
  obtain ⟨k,hk,hsep⟩ := rationalKernel_compact_gaps Q hQ hQ₀ hker k₀ O hO hO₀
  exact ⟨k,hk,fun {a M V₀ s₀ s₁ H} ha hM hV₀ hs₀ hH =>
    uniform_constant_count_and_clearance_with_bounded_potential_of_gap Q hQ k₀ k hsep (s₁ := s₁) ha hM hV₀ hs₀ hH⟩

/-- A common ellipticity floor at one adjustment strictly below a compact
parameter window gives uniform counting and clearance throughout that window.
An upper bound on the original energy set suffices. -/
theorem uniform_constant_count_and_clearance_on_admissible_compact_of_gap
    (Q : Matrix (Fin 3) (Fin 3) ℝ) (hQ : Q.PosSemidef) (k₀ k : Phase)
    (hsep : ∀ K : Set ℝ, IsCompact K → ∃ δ > 0, ∀ E ∈ K,
      eitherSpectralGap (range (constantModeEnergy Q k₀)) (range (constantModeEnergy Q k)) E δ)
    {a M V₀ t H : ℝ} (ha : 0 < a) (hM : 0 ≤ M) (hV₀ : 0 ≤ V₀)
    (J I : Set ℝ) (hJ : IsCompact J) (hJt : J ⊆ Ioi t) (hI : I ⊆ Iic H) :
      let B := constantIncrementField Q hQ
      ∃ N : ℕ, (∀ (A : Field) (_hA : BoundedField A) (W : CellL2 →L[ℂ] CellL2),
        (∀ x i l, A x i l = A x l i) → RealElliptic (affineField A B t) a →
        (∀ i l, ∀ᵐ x : Cell ∂volume, |A x i l| ≤ M) → IsSelfAdjoint W → ‖W‖ ≤ V₀ →
        {s ∈ J | ∃ E ∈ I, PresentWithPotential (affineField A B s) W k₀ E ∧
          PresentWithPotential (affineField A B s) W k E}.encard ≤ N) ∧
        ∀ F : Finset ℝ, (↑F : Set ℝ) ⊆ J → N < F.card →
          ∃ r > 0, ∀ (A : Field) (_hA : BoundedField A) (W : CellL2 →L[ℂ] CellL2),
            (∀ x i l, A x i l = A x l i) → RealElliptic (affineField A B t) a →
            (∀ i l, ∀ᵐ x : Cell ∂volume, |A x i l| ≤ M) → IsSelfAdjoint W → ‖W‖ ≤ V₀ →
            ∃ s ∈ F, TwoPhasePotentialWindowClearance (affineField A B s) W k₀ k I r := by
  dsimp only
  rcases J.eq_empty_or_nonempty with rfl | hne
  · refine ⟨0,by simp,fun F hF hcard => ?_⟩
    have hempty : F = ∅ := Finset.coe_eq_empty.mp (subset_empty_iff.mp hF)
    simp [hempty] at hcard
  obtain ⟨s₀,hs₀⟩ := hJ.exists_isLeast hne
  obtain ⟨s₁,hs₁⟩ := hJ.exists_isGreatest hne
  have ht₀ : t < s₀ := hJt hs₀.1
  let B := constantIncrementField Q hQ
  have hb := constantIncrementField_bounded Q hQ
  have hbs : ∀ x i j, B x i j = B x j i := constantIncrementField_symmetric Q hQ
  have hPSD := constantTensor_realElliptic_zero Q hQ
  let D := ∑ i : Fin 3, ∑ l : Fin 3, |Q i l|
  have hD : 0 ≤ D := Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _
  have hBentry (x : Cell) (i l : Fin 3) : |B x i l| ≤ D := by
    change |(constantTensor (fun i l => Q i l) (real_psd_symmetric hQ)).field x i l| ≤ D
    rw [constantTensor_field]
    exact (Finset.single_le_sum (fun j _ => abs_nonneg (Q i j)) (Finset.mem_univ l)).trans
      (Finset.single_le_sum (fun j _ => Finset.sum_nonneg fun m _ => abs_nonneg (Q j m)) (Finset.mem_univ i))
  let H' := max H 0
  have hHb : -V₀ ≤ H' := (neg_nonpos.mpr hV₀).trans (le_max_right H 0)
  obtain ⟨N,hcount,hclear⟩ := uniform_constant_count_and_clearance_with_bounded_potential_of_gap Q hQ k₀ k hsep
    (M := M + |t| * D) (s₁ := s₁-t) ha
    (add_nonneg hM (mul_nonneg (abs_nonneg t) hD)) hV₀ (sub_pos.mpr ht₀) hHb
  let A' (A : Field) := affineField A B t
  have hA' (A : Field) (hA : BoundedField A) : BoundedField (A' A) := affineField_bounded A B hA hb t
  have hAs' (A : Field) (hAs : ∀ x i l, A x i l = A x l i)
      (x : Cell) (i l : Fin 3) : A' A x i l = A' A x l i := by
    simp only [A',affineField,hAs x i l,hbs x i l]
  have hBound' (A : Field) (hBound : ∀ i l, ∀ᵐ x : Cell ∂volume, |A x i l| ≤ M)
      (i l : Fin 3) : ∀ᵐ x : Cell ∂volume, |A' A x i l| ≤ M + |t| * D := by
    filter_upwards [hBound i l] with x hx
    calc
      |A' A x i l| ≤ |A x i l| + |t*B x i l| := abs_add_le _ _
      _ ≤ M + |t| * D := add_le_add hx (by rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hBentry x i l) (abs_nonneg _))
  have htranslate (A : Field) (s : ℝ) : affineField (A' A) B (s-t) = affineField A B s := by
    change affineField (affineField A B t) B (s-t) = _
    rw [affineField_translate, show t+(s-t)=s by ring]
  let T (s : ℝ) := s-t
  have hT : Function.Injective T := by
    intro s u h
    change s-t = u-t at h
    linarith only [h]
  have hTJ (s : ℝ) (hs : s ∈ J) : T s ∈ Icc (s₀-t) (s₁-t) :=
    ⟨sub_le_sub_right (hs₀.2 hs) t,sub_le_sub_right (hs₁.2 hs) t⟩
  have hLower (A : Field) (hA : BoundedField A) (hEll : RealElliptic (A' A) a)
      (W : CellL2 →L[ℂ] CellL2) (hW : ‖W‖ ≤ V₀)
      (s : ℝ) (hs : s ∈ J) (l : Phase) (E : ℝ) (hp : PresentWithPotential (affineField A B s) W l E) :
      -V₀ ≤ E := by
    have hfloor := affineField_elliptic_of_nonneg_psd (A' A) B hEll hPSD (sub_nonneg.mpr (hJt hs).le)
    rw [htranslate A s] at hfloor
    have hF : RealElliptic (affineField A B s) 0 := by
      intro x v
      rw [zero_mul]
      exact (mul_nonneg ha.le (Finset.sum_nonneg fun _ _ => sq_nonneg _)).trans (hfloor x v)
    exact presentWithPotential_lower_bound (affineField A B s) (affineField_bounded A B hA hb s) hF W hW l E hp
  refine ⟨N,?_,?_⟩
  · intro A hA W hAs hEll hBound hWs hW
    rw [← hT.encard_image]
    refine (encard_le_encard ?_).trans (hcount (A' A) (hA' A hA) W (hAs' A hAs)
      hEll (hBound' A hBound) hWs hW)
    rintro _ ⟨s,⟨hs,E,hE,h₀,h₁⟩,rfl⟩
    refine ⟨hTJ s hs,E,⟨hLower A hA hEll W hW s hs k₀ E h₀,(hI hE).trans (le_max_left H 0)⟩,?_⟩
    change PresentWithPotential (affineField (A' A) B (s-t)) W k₀ E ∧
      PresentWithPotential (affineField (A' A) B (s-t)) W k E
    rw [htranslate]
    exact ⟨h₀,h₁⟩
  · intro F hF hcard
    have hG : (↑(F.image T) : Set ℝ) ⊆ Icc (s₀-t) (s₁-t) := by
      intro u hu
      obtain ⟨s,hs,rfl⟩ := Finset.mem_image.mp hu
      exact hTJ s (hF hs)
    have hGcard : N < (F.image T).card := (Finset.card_image_of_injective F hT).symm ▸ hcard
    obtain ⟨r,hr,hRadius⟩ := hclear (F.image T) hG hGcard
    refine ⟨r,hr,fun A hA W hAs hEll hBound hWs hW => ?_⟩
    obtain ⟨u,hu,hsep⟩ := hRadius (A' A) (hA' A hA) W (hAs' A hAs) hEll (hBound' A hBound) hWs hW
    obtain ⟨s,hs,rfl⟩ := Finset.mem_image.mp hu
    change TwoPhasePotentialWindowClearance (affineField (A' A) B (s-t)) W k₀ k (Icc (-V₀) H') r at hsep
    rw [htranslate] at hsep
    refine ⟨s,hs,fun E hE => ?_⟩
    by_cases hge : -V₀ ≤ E
    · exact hsep E ⟨hge,(hI hE).trans (le_max_left H 0)⟩
    have hnear (l : Phase) (hn : ∀ e, |e-(-V₀)| < r → ¬ PresentWithPotential (affineField A B s) W l e)
        (e : ℝ) (he : |e-E| < r) : ¬ PresentWithPotential (affineField A B s) W l e := by
      intro hp
      have hlo := hLower A hA hEll W hW s (hF hs) l e hp
      have he₀ : 0 ≤ e-E := by linarith only [hlo,lt_of_not_ge hge]
      rw [abs_of_nonneg he₀] at he
      exact hn e (by rw [abs_of_nonneg (sub_nonneg.mpr hlo)]; linarith only [he,lt_of_not_ge hge]) hp
    exact (hsep (-V₀) ⟨le_rfl,hHb⟩).imp (hnear k₀) (hnear k)

/-- A rational-kernel increment supplies a separated phase for all compact signed windows. -/
theorem uniform_rationalKernel_count_and_clearance_on_admissible_compact
    (Q : Matrix (Fin 3) (Fin 3) ℝ) (hQ : Q.PosSemidef) (hQ₀ : Q ≠ 0)
    (hker : HasRationalKernel Q) (k₀ : Phase) (O : Set Phase) (hO : IsOpen O) (hO₀ : O.Nonempty) :
    ∃ k ∈ O, ∀ {a M V₀ t H : ℝ}, 0 < a → 0 ≤ M → 0 ≤ V₀ →
      ∀ J I : Set ℝ, IsCompact J → J ⊆ Ioi t → I ⊆ Iic H →
      let B := constantIncrementField Q hQ
      ∃ N : ℕ, (∀ (A : Field) (_hA : BoundedField A) (W : CellL2 →L[ℂ] CellL2),
        (∀ x i l, A x i l = A x l i) → RealElliptic (affineField A B t) a →
        (∀ i l, ∀ᵐ x : Cell ∂volume, |A x i l| ≤ M) → IsSelfAdjoint W → ‖W‖ ≤ V₀ →
        {s ∈ J | ∃ E ∈ I, PresentWithPotential (affineField A B s) W k₀ E ∧
          PresentWithPotential (affineField A B s) W k E}.encard ≤ N) ∧
        ∀ F : Finset ℝ, (↑F : Set ℝ) ⊆ J → N < F.card →
          ∃ r > 0, ∀ (A : Field) (_hA : BoundedField A) (W : CellL2 →L[ℂ] CellL2),
            (∀ x i l, A x i l = A x l i) → RealElliptic (affineField A B t) a →
            (∀ i l, ∀ᵐ x : Cell ∂volume, |A x i l| ≤ M) → IsSelfAdjoint W → ‖W‖ ≤ V₀ →
            ∃ s ∈ F, TwoPhasePotentialWindowClearance (affineField A B s) W k₀ k I r := by
  obtain ⟨k,hk,hsep⟩ := rationalKernel_compact_gaps Q hQ hQ₀ hker k₀ O hO hO₀
  exact ⟨k,hk,fun ha hM hV₀ J I hJ hJt hI =>
    uniform_constant_count_and_clearance_on_admissible_compact_of_gap Q hQ k₀ k hsep ha hM hV₀ J I hJ hJt hI⟩

end PeriodicAcoustic
