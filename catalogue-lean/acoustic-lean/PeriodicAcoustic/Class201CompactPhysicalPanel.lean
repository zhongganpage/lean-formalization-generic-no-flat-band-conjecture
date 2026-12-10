import PeriodicAcoustic.Class201UniformPhysicalPanel
import PeriodicAcoustic.UniformBoundedPotentialAxial

/-! Return from positive count parameters and shifted energies to the
original variables on compact admissible windows. -/

noncomputable section

open Set Filter MeasureTheory
open scoped ENat BigOperators

namespace PeriodicAcoustic

attribute [local instance] circleHaarMeasureSpace

def PanelPotentialWindowClearance {ι : Type*} (A : Field) (W : CellL2 →L[ℂ] CellL2)
    (k : ι → Phase) (I : Set ℝ) (r : ℝ) : Prop :=
  ∀ E ∈ I, ∃ j, ∀ e, |e-E| < r → ¬ PresentWithPotential A W (k j) e

/-- A bounded real zero-order background is allowed with its original
energy coordinate. -/
theorem class201_uniform_panel_count_and_clearance_with_bounded_potential
    {ι : Type*} [Fintype ι] (j₀ : ι) (B : Field) (hB : BoundedField B)
    (hBs : ∀ x i l, B x i l = B x l i) (hPSD : RealElliptic B 0) (k : ι → Phase)
    {b₀ : ℝ} (hb₀ : 0 < b₀) (R₀ : ∀ j, IncrementGraphResolvent B (k j) b₀)
    (hsep : IncrementPanelSeparates R₀)
    {a M V₀ s₀ s₁ H : ℝ} (ha : 0 < a) (hM : 0 ≤ M) (_hV₀ : 0 ≤ V₀)
    (hs₀ : 0 < s₀) (hH : -V₀ ≤ H) :
      ∃ N : ℕ, (∀ (A : Field) (_hA : BoundedField A) (W : CellL2 →L[ℂ] CellL2),
        (∀ x i l, A x i l = A x l i) → RealElliptic A a →
        (∀ i l, ∀ᵐ x : Cell ∂volume, |A x i l| ≤ M) → IsSelfAdjoint W → ‖W‖ ≤ V₀ →
        {s ∈ Icc s₀ s₁ | ∃ E ∈ Icc (-V₀) H,
          ∀ j, PresentWithPotential (affineField A B s) W (k j) E}.encard ≤ N) ∧
        ∀ F : Finset ℝ, (↑F : Set ℝ) ⊆ Icc s₀ s₁ → N < F.card →
          ∃ r > 0, ∀ (A : Field) (_hA : BoundedField A) (W : CellL2 →L[ℂ] CellL2),
            (∀ x i l, A x i l = A x l i) → RealElliptic A a →
            (∀ i l, ∀ᵐ x : Cell ∂volume, |A x i l| ≤ M) → IsSelfAdjoint W → ‖W‖ ≤ V₀ →
            ∃ s ∈ F, PanelPotentialWindowClearance (affineField A B s) W k (Icc (-V₀) H) r := by
  obtain ⟨N,hN,hclear⟩ := class201_uniform_physical_panel_count_and_clearance_below j₀ B hB hBs hPSD k hb₀ R₀ hsep
    (W₀ := 2*V₀+1) (s₁ := s₁) ha hM hs₀ (by linarith : 0 ≤ H+V₀)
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
    rintro s ⟨hs,E,hE,hpresent⟩
    exact ⟨hs,E+V₀,heShift E hE,fun j => (hpShift _ _ (k j) E).mpr (hpresent j)⟩
  · intro F hF hcard
    obtain ⟨r,hr,hradius⟩ := hclear F hF hcard
    refine ⟨r,hr,fun A hA W hAs hell hBound hWs hW => ?_⟩
    obtain ⟨hsa,hco,hnorm⟩ := common_shift_of_bounded_selfAdjoint_potential W hWs hW
    obtain ⟨s,hs,hsep⟩ := hradius A hA (Wshift W) hAs hell hBound hsa hco hnorm
    refine ⟨s,hs,fun E hE => ?_⟩
    have hdist (e : ℝ) (he : |e-E| < r) : |(e+V₀)-(E+V₀)| < r := by
      rwa [show (e+V₀)-(E+V₀)=e-E by ring]
    obtain ⟨j,hj⟩ := hsep (E+V₀) (heShift E hE)
    exact ⟨j,fun e he hp => hj (e+V₀) (hdist e he) ((hpShift _ _ (k j) e).mpr hp)⟩

/-- Uniformly admissible compact scale sets are covered by shifting the
base to a single earlier coercive scale. -/
theorem class201_uniform_panel_count_and_clearance_on_admissible_compact
    {ι : Type*} [Fintype ι] (j₀ : ι) (B : Field) (hB : BoundedField B)
    (hBs : ∀ x i l, B x i l = B x l i) (hPSD : RealElliptic B 0) (k : ι → Phase)
    {b₀ : ℝ} (hb₀ : 0 < b₀) (R₀ : ∀ j, IncrementGraphResolvent B (k j) b₀)
    (hsep : IncrementPanelSeparates R₀)
    {D : ℝ} (hD : 0 ≤ D) (hBentry : ∀ i l, ∀ᵐ x : Cell ∂volume, |B x i l| ≤ D)
    {a M V₀ t H : ℝ} (ha : 0 < a) (hM : 0 ≤ M) (hV₀ : 0 ≤ V₀)
    (J I : Set ℝ) (hJ : IsCompact J) (hJt : J ⊆ Ioi t) (hI : I ⊆ Iic H) :
      ∃ N : ℕ, (∀ (A : Field) (_hA : BoundedField A) (W : CellL2 →L[ℂ] CellL2),
        (∀ x i l, A x i l = A x l i) → RealElliptic (affineField A B t) a →
        (∀ i l, ∀ᵐ x : Cell ∂volume, |A x i l| ≤ M) → IsSelfAdjoint W → ‖W‖ ≤ V₀ →
        {s ∈ J | ∃ E ∈ I, ∀ j, PresentWithPotential (affineField A B s) W (k j) E}.encard ≤ N) ∧
        ∀ F : Finset ℝ, (↑F : Set ℝ) ⊆ J → N < F.card →
          ∃ r > 0, ∀ (A : Field) (_hA : BoundedField A) (W : CellL2 →L[ℂ] CellL2),
            (∀ x i l, A x i l = A x l i) → RealElliptic (affineField A B t) a →
            (∀ i l, ∀ᵐ x : Cell ∂volume, |A x i l| ≤ M) → IsSelfAdjoint W → ‖W‖ ≤ V₀ →
            ∃ s ∈ F, PanelPotentialWindowClearance (affineField A B s) W k I r := by
  rcases J.eq_empty_or_nonempty with rfl | hne
  · refine ⟨0,by simp,fun F hF hcard => ?_⟩
    have hempty : F = ∅ := Finset.coe_eq_empty.mp (subset_empty_iff.mp hF)
    simp [hempty] at hcard
  obtain ⟨s₀,hs₀⟩ := hJ.exists_isLeast hne
  obtain ⟨s₁,hs₁⟩ := hJ.exists_isGreatest hne
  have ht₀ : t < s₀ := hJt hs₀.1
  let H' := max H 0
  have hHb : -V₀ ≤ H' := (neg_nonpos.mpr hV₀).trans (le_max_right H 0)
  obtain ⟨N,hcount,hclear⟩ := class201_uniform_panel_count_and_clearance_with_bounded_potential j₀ B hB hBs hPSD k hb₀ R₀ hsep
    (M := M + |t| * D) (s₁ := s₁-t) ha
    (add_nonneg hM (mul_nonneg (abs_nonneg t) hD)) hV₀ (sub_pos.mpr ht₀) hHb
  let A' (A : Field) := affineField A B t
  have hA' (A : Field) (hA : BoundedField A) : BoundedField (A' A) := affineField_bounded A B hA hB t
  have hAs' (A : Field) (hAs : ∀ x i l, A x i l = A x l i)
      (x : Cell) (i l : Fin 3) : A' A x i l = A' A x l i := by
    simp only [A',affineField,hAs x i l,hBs x i l]
  have hBound' (A : Field) (hBound : ∀ i l, ∀ᵐ x : Cell ∂volume, |A x i l| ≤ M)
      (i l : Fin 3) : ∀ᵐ x : Cell ∂volume, |A' A x i l| ≤ M + |t| * D := by
    filter_upwards [hBound i l,hBentry i l] with x hx hxB
    calc
      |A' A x i l| ≤ |A x i l| + |t*B x i l| := abs_add_le _ _
      _ ≤ M + |t| * D := add_le_add hx (by rw [abs_mul]; exact mul_le_mul_of_nonneg_left hxB (abs_nonneg _))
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
    exact presentWithPotential_lower_bound (affineField A B s) (affineField_bounded A B hA hB s) hF W hW l E hp
  refine ⟨N,?_,?_⟩
  · intro A hA W hAs hEll hBound hWs hW
    rw [← hT.encard_image]
    refine (encard_le_encard ?_).trans (hcount (A' A) (hA' A hA) W (hAs' A hAs)
      hEll (hBound' A hBound) hWs hW)
    rintro _ ⟨s,⟨hs,E,hE,hpresent⟩,rfl⟩
    refine ⟨hTJ s hs,E,⟨hLower A hA hEll W hW s hs (k j₀) E (hpresent j₀),
      (hI hE).trans (le_max_left H 0)⟩,?_⟩
    change ∀ j, PresentWithPotential (affineField (A' A) B (s-t)) W (k j) E
    rw [htranslate]
    exact hpresent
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
    change PanelPotentialWindowClearance (affineField (A' A) B (s-t)) W k (Icc (-V₀) H') r at hsep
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
    obtain ⟨j,hj⟩ := hsep (-V₀) ⟨le_rfl,hHb⟩
    exact ⟨j,hnear (k j) hj⟩

/-- A shared quadratic bound on the increment produces a common earlier
coercive scale from a shared positive floor at the left endpoint. -/
theorem class201_uniform_coercive_rebase (A B : Field) {a β s₀ : ℝ}
    (ha : 0 < a) (hβ : 0 ≤ β)
    (hBound : ∀ x (v : Phase), (∑ i, ∑ j, B x i j * (v i * v j)) ≤ β * ∑ i, v i^2)
    (hEll : RealElliptic (affineField A B s₀) a) :
    RealElliptic (affineField A B (s₀-a/(2*(β+1)))) (a/2) := by
  let δ := a/(2*(β+1))
  have hd : 0 ≤ δ := by dsimp [δ]; positivity
  have hβδ : δ*β ≤ a/2 := by
    have hden : 0 < 2*(β+1) := by positivity
    dsimp only [δ]
    rw [div_mul_eq_mul_div]
    apply (div_le_iff₀ hden).mpr
    nlinarith only [ha]
  intro x v
  have hh := hEll x v
  have hv : 0 ≤ ∑ i, v i^2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  calc
    (a/2) * ∑ i, v i^2 = a * (∑ i, v i^2) - (a/2) * (∑ i, v i^2) := by ring
    _ ≤ (∑ i, ∑ j, affineField A B s₀ x i j * (v i*v j)) -
        δ * (∑ i, ∑ j, B x i j * (v i*v j)) :=
      sub_le_sub hh ((mul_le_mul_of_nonneg_left (hBound x v) hd).trans (by
        rw [← mul_assoc]
        exact mul_le_mul_of_nonneg_right hβδ hv))
    _ = ∑ i, ∑ j, ((A x i j+s₀*B x i j)*(v i*v j) -
        δ*(B x i j*(v i*v j))) := by
      simp only [affineField,Finset.sum_sub_distrib,Finset.mul_sum]
    _ = ∑ i, ∑ j, affineField A B (s₀-a/(2*(β+1))) x i j * (v i*v j) := by
      apply Finset.sum_congr rfl
      intro i _
      apply Finset.sum_congr rfl
      intro j _
      simp only [affineField,δ]
      ring

end PeriodicAcoustic
