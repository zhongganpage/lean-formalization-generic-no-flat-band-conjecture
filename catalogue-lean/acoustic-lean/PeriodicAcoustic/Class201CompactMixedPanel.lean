import PeriodicAcoustic.Class201UniformMixedPanel
import PeriodicAcoustic.Class201CompactPhysicalPanel

/-! Original energies and signed compact parameter intervals for
the fully mixed affine increment. -/

noncomputable section

open Set Filter MeasureTheory
open scoped ENat

namespace PeriodicAcoustic

attribute [local instance] circleHaarMeasureSpace
open private potential_inner_lower_bound from PeriodicAcoustic.UniformBoundedPotentialAxial

/-- A bounded real zero-order background is allowed with its original
energy coordinate. -/
theorem class201_uniform_mixed_count_and_clearance_with_bounded_potential
    {ι : Type*} [Fintype ι] (j₀ : ι) (B : Field) (hB : BoundedField B)
    (hBs : ∀ x i l, B x i l = B x l i) (hPSD : RealElliptic B 0)
    (V : CellL2 →L[ℂ] CellL2) (hVs : IsSelfAdjoint V) (hV : ComplexCoercive V 0) (k : ι → Phase)
    {b₀ : ℝ} (hb₀ : 0 < b₀) (R₀ : ∀ j, IncrementGraphResolventWithPotential B V (k j) b₀)
    (hsep : MixedIncrementPanelSeparates R₀)
    {a M V₀ s₀ s₁ H : ℝ} (ha : 0 < a) (hM : 0 ≤ M) (_hV₀ : 0 ≤ V₀)
    (hs₀ : 0 < s₀) (hH : -V₀ ≤ H) :
      ∃ N : ℕ, (∀ (A : Field) (_hA : BoundedField A) (W : CellL2 →L[ℂ] CellL2),
        (∀ x i l, A x i l = A x l i) → RealElliptic A a →
        (∀ i l, ∀ᵐ x : Cell ∂volume, |A x i l| ≤ M) → IsSelfAdjoint W → ‖W‖ ≤ V₀ →
        {s ∈ Icc s₀ s₁ | ∃ E ∈ Icc (-V₀) H,
          ∀ j, PresentWithPotential (affineField A B s) (W+(s : ℂ) • V) (k j) E}.encard ≤ N) ∧
        ∀ F : Finset ℝ, (↑F : Set ℝ) ⊆ Icc s₀ s₁ → N < F.card →
          ∃ r > 0, ∀ (A : Field) (_hA : BoundedField A) (W : CellL2 →L[ℂ] CellL2),
            (∀ x i l, A x i l = A x l i) → RealElliptic A a →
            (∀ i l, ∀ᵐ x : Cell ∂volume, |A x i l| ≤ M) → IsSelfAdjoint W → ‖W‖ ≤ V₀ →
            ∃ s ∈ F, PanelPotentialWindowClearance (affineField A B s) (W+(s : ℂ) • V) k (Icc (-V₀) H) r := by
  obtain ⟨N,hN,hclear⟩ := class201_uniform_mixed_panel_count_and_clearance_below j₀ B hB hBs hPSD V hVs hV k hb₀ R₀ hsep
    (W₀ := 2*V₀+1) (s₁ := s₁) ha hM hs₀ (by linarith : 0 ≤ H+V₀)
  let Wshift (W : CellL2 →L[ℂ] CellL2) := W + ((V₀+1 : ℝ) : ℂ) • (1 : CellL2 →L[ℂ] CellL2)
  have hWshift (W : CellL2 →L[ℂ] CellL2) (s : ℝ) :
      Wshift W + (s : ℂ) • V = Wshift (W+(s : ℂ) • V) := by
    dsimp only [Wshift]
    abel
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
    refine ⟨hs,E+V₀,heShift E hE,fun j => ?_⟩
    rw [hWshift]
    exact (hpShift _ _ (k j) E).mpr (hpresent j)
  · intro F hF hcard
    obtain ⟨r,hr,hradius⟩ := hclear F hF hcard
    refine ⟨r,hr,fun A hA W hAs hell hBound hWs hW => ?_⟩
    obtain ⟨hsa,hco,hnorm⟩ := common_shift_of_bounded_selfAdjoint_potential W hWs hW
    obtain ⟨s,hs,hsep⟩ := hradius A hA (Wshift W) hAs hell hBound hsa hco hnorm
    refine ⟨s,hs,fun E hE => ?_⟩
    have hdist (e : ℝ) (he : |e-E| < r) : |(e+V₀)-(E+V₀)| < r := by
      rwa [show (e+V₀)-(E+V₀)=e-E by ring]
    obtain ⟨j,hj⟩ := hsep (E+V₀) (heShift E hE)
    refine ⟨j,fun e he hp => hj (e+V₀) (hdist e he) ?_⟩
    rw [hWshift]
    exact (hpShift _ _ (k j) e).mpr hp

/-- Uniformly admissible compact scale sets are covered by shifting the
base to a single earlier coercive scale. -/
theorem class201_uniform_mixed_count_and_clearance_on_admissible_compact
    {ι : Type*} [Fintype ι] (j₀ : ι) (B : Field) (hB : BoundedField B)
    (hBs : ∀ x i l, B x i l = B x l i) (hPSD : RealElliptic B 0)
    (V : CellL2 →L[ℂ] CellL2) (hVs : IsSelfAdjoint V) (hV : ComplexCoercive V 0) (k : ι → Phase)
    {b₀ : ℝ} (hb₀ : 0 < b₀) (R₀ : ∀ j, IncrementGraphResolventWithPotential B V (k j) b₀)
    (hsep : MixedIncrementPanelSeparates R₀)
    {D : ℝ} (hD : 0 ≤ D) (hBentry : ∀ i l, ∀ᵐ x : Cell ∂volume, |B x i l| ≤ D)
    {a M V₀ t H : ℝ} (ha : 0 < a) (hM : 0 ≤ M) (hV₀ : 0 ≤ V₀)
    (J I : Set ℝ) (hJ : IsCompact J) (hJt : J ⊆ Ioi t) (hI : I ⊆ Iic H) :
      ∃ N : ℕ, (∀ (A : Field) (_hA : BoundedField A) (W : CellL2 →L[ℂ] CellL2),
        (∀ x i l, A x i l = A x l i) → RealElliptic (affineField A B t) a →
        (∀ i l, ∀ᵐ x : Cell ∂volume, |A x i l| ≤ M) → IsSelfAdjoint W → ‖W‖ ≤ V₀ →
        {s ∈ J | ∃ E ∈ I, ∀ j, PresentWithPotential (affineField A B s) (W+(s : ℂ) • V) (k j) E}.encard ≤ N) ∧
        ∀ F : Finset ℝ, (↑F : Set ℝ) ⊆ J → N < F.card →
          ∃ r > 0, ∀ (A : Field) (_hA : BoundedField A) (W : CellL2 →L[ℂ] CellL2),
            (∀ x i l, A x i l = A x l i) → RealElliptic (affineField A B t) a →
            (∀ i l, ∀ᵐ x : Cell ∂volume, |A x i l| ≤ M) → IsSelfAdjoint W → ‖W‖ ≤ V₀ →
            ∃ s ∈ F, PanelPotentialWindowClearance (affineField A B s) (W+(s : ℂ) • V) k I r := by
  rcases J.eq_empty_or_nonempty with rfl | hne
  · refine ⟨0,by simp,fun F hF hcard => ?_⟩
    have hempty : F = ∅ := Finset.coe_eq_empty.mp (subset_empty_iff.mp hF)
    simp [hempty] at hcard
  obtain ⟨s₀,hs₀⟩ := hJ.exists_isLeast hne
  obtain ⟨s₁,hs₁⟩ := hJ.exists_isGreatest hne
  have ht₀ : t < s₀ := hJt hs₀.1
  let H' := max H 0
  let V' := V₀+|t| *‖V‖
  have hV' : 0 ≤ V' := add_nonneg hV₀ (mul_nonneg (abs_nonneg t) (norm_nonneg V))
  have hHb : -V' ≤ H' := (neg_nonpos.mpr hV').trans (le_max_right H 0)
  obtain ⟨N,hcount,hclear⟩ := class201_uniform_mixed_count_and_clearance_with_bounded_potential j₀ B hB hBs hPSD V hVs hV k hb₀ R₀ hsep
    (M := M + |t| * D) (s₁ := s₁-t) ha
    (add_nonneg hM (mul_nonneg (abs_nonneg t) hD)) hV' (sub_pos.mpr ht₀) hHb
  let W' (W : CellL2 →L[ℂ] CellL2) := W + (t : ℂ) • V
  have hWs' (W : CellL2 →L[ℂ] CellL2) (hWs : IsSelfAdjoint W) : IsSelfAdjoint (W' W) :=
    ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mpr
      (hWs.isSymmetric.add (hVs.isSymmetric.smul (Complex.conj_ofReal t)))
  have hWBound' (W : CellL2 →L[ℂ] CellL2) (hW : ‖W‖ ≤ V₀) : ‖W' W‖ ≤ V' := by
    exact (norm_add_le W ((t : ℂ) • V)).trans (add_le_add hW (by rw [norm_smul, Complex.norm_real, Real.norm_eq_abs]))
  have hWtranslate (W : CellL2 →L[ℂ] CellL2) (s : ℝ) : W' W + ((s-t : ℝ) : ℂ) • V = W+(s : ℂ) • V := by
    dsimp only [W']
    rw [add_assoc, ← add_smul, ← Complex.ofReal_add, show t+(s-t)=s by ring]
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
      (s : ℝ) (hs : s ∈ J) (l : Phase) (E : ℝ) (hp : PresentWithPotential (affineField A B s) (W+(s : ℂ) • V) l E) :
      -V' ≤ E := by
    have hfloor := affineField_elliptic_of_nonneg_psd (A' A) B hEll hPSD (sub_nonneg.mpr (hJt hs).le)
    rw [htranslate A s] at hfloor
    have hF : RealElliptic (affineField A B s) 0 := by
      intro x v
      rw [zero_mul]
      exact (mul_nonneg ha.le (Finset.sum_nonneg fun _ _ => sq_nonneg _)).trans (hfloor x v)
    have hWfloor : ComplexCoercive (W' W) (-V') := by
      intro u
      simpa only [neg_mul] using potential_inner_lower_bound (W' W) (hWBound' W hW) u
    have hWfull : ComplexCoercive (W+(s : ℂ) • V) (-V') := by
      rw [← hWtranslate W s]
      exact affinePotential_coercive (W' W) V hVs hV hWfloor
        ((s-t : ℝ) : ℂ) (sub_nonneg.mpr (hJt hs).le)
    obtain ⟨u,hu,he⟩ := hp
    have h := congrArg Complex.re (he u)
    have huNorm : (inner ℂ u.val u.val).re = ‖u.val‖^2 := (norm_sq_eq_re_inner (𝕜 := ℂ) u.val).symm
    simp only [Complex.add_re,Complex.re_ofReal_mul,huNorm] at h
    have hWeak : 0 ≤ (weakForm (affineField A B s) u u).re := by
      simpa only [zero_mul] using weakForm_floor (affineField_bounded A B hA hB s) hF u
    apply (mul_le_mul_iff_left₀ (sq_pos_of_pos (norm_pos_iff.mpr hu))).mp
    rw [← h]
    exact (hWfull u.val).trans (le_add_of_nonneg_left hWeak)
  refine ⟨N,?_,?_⟩
  · intro A hA W hAs hEll hBound hWs hW
    rw [← hT.encard_image]
    refine (encard_le_encard ?_).trans (hcount (A' A) (hA' A hA) (W' W) (hAs' A hAs)
      hEll (hBound' A hBound) (hWs' W hWs) (hWBound' W hW))
    rintro _ ⟨s,⟨hs,E,hE,hpresent⟩,rfl⟩
    refine ⟨hTJ s hs,E,⟨hLower A hA hEll W hW s hs (k j₀) E (hpresent j₀),
      (hI hE).trans (le_max_left H 0)⟩,?_⟩
    change ∀ j, PresentWithPotential (affineField (A' A) B (s-t)) (W' W + ((s-t : ℝ) : ℂ) • V) (k j) E
    rw [htranslate,hWtranslate]
    exact hpresent
  · intro F hF hcard
    have hG : (↑(F.image T) : Set ℝ) ⊆ Icc (s₀-t) (s₁-t) := by
      intro u hu
      obtain ⟨s,hs,rfl⟩ := Finset.mem_image.mp hu
      exact hTJ s (hF hs)
    have hGcard : N < (F.image T).card := (Finset.card_image_of_injective F hT).symm ▸ hcard
    obtain ⟨r,hr,hRadius⟩ := hclear (F.image T) hG hGcard
    refine ⟨r,hr,fun A hA W hAs hEll hBound hWs hW => ?_⟩
    obtain ⟨u,hu,hsep⟩ := hRadius (A' A) (hA' A hA) (W' W) (hAs' A hAs) hEll (hBound' A hBound) (hWs' W hWs) (hWBound' W hW)
    obtain ⟨s,hs,rfl⟩ := Finset.mem_image.mp hu
    change PanelPotentialWindowClearance (affineField (A' A) B (s-t))
      (W' W + ((s-t : ℝ) : ℂ) • V) k (Icc (-V') H') r at hsep
    rw [htranslate,hWtranslate] at hsep
    refine ⟨s,hs,fun E hE => ?_⟩
    by_cases hge : -V' ≤ E
    · exact hsep E ⟨hge,(hI hE).trans (le_max_left H 0)⟩
    have hnear (l : Phase) (hn : ∀ e, |e-(-V')| < r → ¬ PresentWithPotential (affineField A B s) (W+(s : ℂ) • V) l e)
        (e : ℝ) (he : |e-E| < r) : ¬ PresentWithPotential (affineField A B s) (W+(s : ℂ) • V) l e := by
      intro hp
      have hlo := hLower A hA hEll W hW s (hF hs) l e hp
      have he₀ : 0 ≤ e-E := by linarith only [hlo,lt_of_not_ge hge]
      rw [abs_of_nonneg he₀] at he
      exact hn e (by rw [abs_of_nonneg (sub_nonneg.mpr hlo)]; linarith only [he,lt_of_not_ge hge]) hp
    obtain ⟨j,hj⟩ := hsep (-V') ⟨le_rfl,hHb⟩
    exact ⟨j,hnear (k j) hj⟩

end PeriodicAcoustic
