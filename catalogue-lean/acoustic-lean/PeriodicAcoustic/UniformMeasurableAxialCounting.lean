import PeriodicAcoustic.PhysicalAxialNonpersistence
import PeriodicAcoustic.PhysicalLimitCollisionCounting
import PeriodicAcoustic.PhysicalResolventClearance

/-! The finite-corridor exclusion and the physical compact collision
count give one exceptional-parameter bound for measurable axial bases. -/

noncomputable section

open Set Filter Module MeasureTheory UnitAddTorus
open scoped Topology BoundedContinuousFunction ENat

namespace PeriodicAcoustic

attribute [local instance] circleHaarMeasureSpace

set_option maxHeartbeats 3200000 in
/-- A common ellipticity floor and essential entry bound give a uniform
collision count and finite-list clearance on positive adjustment intervals. -/
theorem uniform_measurable_axial_count_and_clearance_below (j : Fin 3) {a M s₀ s₁ H : ℝ}
    (ha : 0 < a) (hM : 0 ≤ M) (hs₀ : 0 < s₀) (hH : 0 ≤ H) :
    ∃ N : ℕ, (∀ A : Field, BoundedField A → (∀ x i l, A x i l = A x l i) →
      RealElliptic A a → (∀ i l, ∀ᵐ x : Cell ∂volume, |A x i l| ≤ M) →
      {s ∈ Icc s₀ s₁ | ∃ E ∈ Icc 0 H, Present (affineField A (axialStiffnessField j) s) 0 E ∧
        Present (affineField A (axialStiffnessField j) s) (axialComparisonPhase j) E}.encard ≤ N) ∧
      ∀ F : Finset ℝ, (↑F : Set ℝ) ⊆ Icc s₀ s₁ → N < F.card →
        ∃ r > 0, ∀ A : Field, BoundedField A → (∀ x i l, A x i l = A x l i) →
          RealElliptic A a → (∀ i l, ∀ᵐ x : Cell ∂volume, |A x i l| ≤ M) →
          ∃ s ∈ F, TwoPhaseWindowClearance (affineField A (axialStiffnessField j) s)
            0 (axialComparisonPhase j) (Icc 0 H) r := by
  let c := axialLimitCommonDriftRate a M
  have hc : 0 < c := axialLimitCommonDriftRate_pos a M
  let C := (H+1)/s₀+1
  let L := Real.log s₀ - 1
  let U := Real.log s₁ + (C+1)/c
  have hC : 0 < C := by dsimp [C]; positivity
  have hU : Real.log s₁ < U := lt_add_of_pos_right _ (div_pos (by linarith) hc)
  let K : Set ℂ := Icc (Real.exp L/2) (Real.exp U+1) ×ℂ Icc (-1 : ℝ) 1
  have hKcompact : IsCompact K := isCompact_Icc.reProdIm isCompact_Icc
  have hK (z : ℂ) (hz : z ∈ K) : 0 ≤ z.re :=
    (half_pos (Real.exp_pos L)).le.trans hz.1.1
  have hbox (t : ℝ) (ht : t ∈ Icc L U) : (Real.exp t : ℂ) ∈ interior K := by
    change (Real.exp t : ℂ) ∈ interior (Icc (Real.exp L/2) (Real.exp U+1) ×ℂ Icc (-1 : ℝ) 1)
    rw [Complex.interior_reProdIm, interior_Icc, interior_Icc]
    exact ⟨⟨(half_lt_self (Real.exp_pos L)).trans_le (Real.exp_le_exp.mpr ht.1),
        (Real.exp_le_exp.mpr ht.2).trans_lt (lt_add_one _)⟩, by simp⟩
  let B := axialStiffnessField j
  let hB := axialStiffnessField_bounded j
  let hBs := axialStiffnessField_symmetric j
  let k := axialComparisonPhase j
  let D := closure (boundedAxialResolventCurves j 0 K a M) ×ˢ
    closure (boundedAxialResolventCurves j k K a M)
  have hsub (q : Phase) := closure_mono (boundedAxialResolventCurves_subset j q hK a M)
  have hcompact (q : Phase) : IsCompact (closure (boundedAxialResolventCurves j q K a M)) :=
    (isCompact_closure_symmetricAffineResolventCurves B hB hBs q hKcompact ha).of_isClosed_subset
      isClosed_closure (hsub q)
  have hD : IsCompact D := (hcompact 0).prod (hcompact k)
  have hDsub : D ⊆ closure (symmetricAffineResolventCurves B hB 0 K a) ×ˢ
      closure (symmetricAffineResolventCurves B hB k K a) := fun _ hp => ⟨hsub 0 hp.1,hsub k hp.2⟩
  let P := Icc s₀ s₁ ×ˢ Icc 0 H
  have hP : IsCompact P := isCompact_Icc.prod isCompact_Icc
  have hlog (p : ℝ × ℝ) (hp : p ∈ P) : Real.log p.1 ∈ Ioo L U := by
    have hp₀ : 0 < p.1 := hs₀.trans_le hp.1.1
    exact ⟨(sub_lt_self _ zero_lt_one).trans_le (Real.log_le_log hs₀ hp.1.1),
      (Real.log_le_log hp₀ hp.1.2).trans_lt hU⟩
  have hPK (p : ℝ × ℝ) (hp : p ∈ P) : (p.1 : ℂ) ∈ interior K := by
    simpa only [Real.exp_log (hs₀.trans_le hp.1.1)] using hbox (Real.log p.1) (Ioo_subset_Icc_self (hlog p hp))
  let μ (p : ℝ × ℝ) := ((p.2 : ℂ)+1)⁻¹
  have hEpos (p : ℝ × ℝ) (hp : p ∈ P) : 0 < p.2+1 := by linarith only [hp.2.1]
  have hμden (p : ℝ × ℝ) (hp : p ∈ P) : (p.2 : ℂ)+1 ≠ 0 := by
    exact_mod_cast (hEpos p hp).ne'
  have hμ (p : ℝ × ℝ) (hp : p ∈ P) : ContinuousAt μ p ∧ μ p ≠ 0 :=
    ⟨((Complex.continuous_ofReal.comp continuous_snd).continuousAt.add continuousAt_const).inv₀ (hμden p hp),
      inv_ne_zero (hμden p hp)⟩
  have hnon (x : D) (p : ℝ × ℝ) (hp : p ∈ P) :
      ¬ (∀ V ∈ 𝓝 (μ p), ∀ᶠ t : ℝ in 𝓝 p.1, ∃ ν ∈ V, ν ≠ 0 ∧
        End.HasEigenvalue (extendBoundedCurve x.1.1 t).toLinearMap ν ∧
        End.HasEigenvalue (extendBoundedCurve x.1.2 t).toLinearMap ν) := by
    let t := Real.log p.1
    let E := (p.2+1)/p.1
    have hpos : 0 < p.1 := hs₀.trans_le hp.1.1
    have hEadd : p.2+1 ≤ H+1 := by linarith only [hp.2.2]
    have hE' : E ≤ (H+1)/s₀ :=
      (div_le_div_of_nonneg_right hEadd hpos.le).trans
        (div_le_div_of_nonneg_left (by linarith) hs₀ hp.1.1)
    have hEC : E < C := hE'.trans_lt (lt_add_one _)
    have hLen : E < c * (U-t) := by
      have ht : t ≤ Real.log s₁ := Real.log_le_log hpos hp.1.2
      have hD : (C+1)/c ≤ U-t := by dsimp [U]; linarith only [ht]
      have hmul := (div_le_iff₀ hc).mp hD
      linarith only [hEC,hmul,mul_comm (U-t) c]
    exact axial_limit_nonpersistence_of_finite_corridor j hK ha hM x.property.1 x.property.2
      hbox hpos (hlog p hp) hp.2.1 hEC hLen
  obtain ⟨N,hN⟩ := uniform_physical_curve_collisions_of_nonpersistence B hB hBs 0 k ha hD hDsub
    hP hPK μ hμ (fun x p hp _ _ => hnon x p hp)
  have hJK (s : ℝ) (hs : s ∈ Icc s₀ s₁) : (s : ℂ) ∈ K :=
    interior_subset (hPK (s,0) ⟨hs,⟨le_rfl,hH⟩⟩)
  have hWeak (A : Field) (hEll : RealElliptic A a) (s : ℝ) (hs : s ∈ Icc s₀ s₁) :
      RealElliptic (affineField A B s) a := axial_add_nonneg_elliptic A hEll j (hs₀.trans_le hs.1).le
  let R (A : Field) (hA : BoundedField A) (hEll : RealElliptic A a) (i : Phase)
      (s : ℝ) (hs : s ∈ Icc s₀ s₁) :=
    fibreResolvent (affineField A B s) (affineField_bounded A B hA hB s) a ha (hWeak A hEll s hs) i
  have hpair (A : Field) (hA : BoundedField A) (hAs : ∀ x i l, A x i l = A x l i)
      (hEll : RealElliptic A a) (hBound : ∀ i l, ∀ᵐ x : Cell ∂volume, |A x i l| ≤ M) :
      ∃ x : D, ∀ s (hs : s ∈ Icc s₀ s₁),
        extendBoundedCurve x.1.1 s = R A hA hEll 0 s hs ∧
        extendBoundedCurve x.1.2 s = R A hA hEll k s hs := by
    have hEll' (z : ℂ) (hz : z ∈ K) : RealElliptic (affineField A B z.re) a :=
      axial_add_nonneg_elliptic A hEll j (hK z hz)
    obtain ⟨f,_,hf⟩ := exists_mem_symmetricAffineResolventCurves A B hA hB hAs hBs 0 hKcompact ha hEll'
    obtain ⟨g,_,hg⟩ := exists_mem_symmetricAffineResolventCurves A B hA hB hAs hBs k hKcompact ha hEll'
    have hfD : f ∈ boundedAxialResolventCurves j 0 K a M := ⟨A,hA,hAs,hEll,hBound,hf⟩
    have hgD : g ∈ boundedAxialResolventCurves j k K a M := ⟨A,hA,hAs,hEll,hBound,hg⟩
    refine ⟨⟨(f,g),⟨subset_closure hfD,subset_closure hgD⟩⟩,fun s hs => ?_⟩
    let z : K := ⟨(s : ℂ),hJK s hs⟩
    have hEval (i : Phase) (y : K →ᵇ (CellL2 →L[ℂ] CellL2))
        (hy : y z = complexAffineResolvent A B hA hB i (z : ℂ)) :
        extendBoundedCurve y s = R A hA hEll i s hs := by
      rw [extendBoundedCurve_apply y z,hy,complexAffineResolvent_real A B hA hB i s ha (hWeak A hEll s hs)]
    exact ⟨hEval 0 f (hf z),hEval k g (hg z)⟩
  refine ⟨N,?_,?_⟩
  · intro A hA hAs hEll hBound
    obtain ⟨x,hx⟩ := hpair A hA hAs hEll hBound
    refine (encard_le_encard ?_).trans (hN x)
    rintro s ⟨hs,E,hE,h₀,h₁⟩
    have hp : (s,E) ∈ P := ⟨hs,hE⟩
    refine ⟨E,hp,?_⟩
    rw [(hx s hs).1,(hx s hs).2]
    exact ⟨(present_iff_fibreResolvent_eigenvalue _ _ a ha (hWeak A hEll s hs) 0 E (hμden (s,E) hp)).mp h₀,
      (present_iff_fibreResolvent_eigenvalue _ _ a ha (hWeak A hEll s hs) k E (hμden (s,E) hp)).mp h₁⟩
  · intro F hF hcard
    obtain ⟨r,hr,hclear⟩ := uniform_physical_curve_windowClearance_of_count B hB hBs 0 k ha hD hDsub
      isCompact_Icc (fun E (hE : E ∈ Icc 0 H) => hE.1) hJK hN F hF hcard
    refine ⟨r,hr,fun A hA hAs hEll hBound => ?_⟩
    obtain ⟨x,hx⟩ := hpair A hA hAs hEll hBound
    obtain ⟨s,hs,hsep⟩ := hclear x
    have hsJ := hF hs
    rw [(hx s hsJ).1,(hx s hsJ).2] at hsep
    exact ⟨s,hs,twoPhaseWindowClearance_of_twoResolventWindowClearance _ _ ha (hWeak A hEll s hsJ) 0 k hsep⟩

/-- A common ellipticity floor and essential entry bound suffice for a
uniform count on positive compact adjustment intervals. -/
theorem uniform_measurable_axial_collisions_below (j : Fin 3) {a M s₀ s₁ H : ℝ}
    (ha : 0 < a) (hM : 0 ≤ M) (hs₀ : 0 < s₀) (hH : 0 ≤ H) :
    ∃ N : ℕ, ∀ A : Field, BoundedField A → (∀ x i l, A x i l = A x l i) →
      RealElliptic A a → (∀ i l, ∀ᵐ x : Cell ∂volume, |A x i l| ≤ M) →
      {s ∈ Icc s₀ s₁ | ∃ E ∈ Icc 0 H, Present (affineField A (axialStiffnessField j) s) 0 E ∧
        Present (affineField A (axialStiffnessField j) s) (axialComparisonPhase j) E}.encard ≤ N :=
  (uniform_measurable_axial_count_and_clearance_below j (s₁ := s₁) ha hM hs₀ hH).imp (fun _ h => h.1)

private theorem axial_floor_of_lower_adjustment (A : Field) (j : Fin 3) {a q s : ℝ}
    (hq : 0 ≤ q) (hEll : RealElliptic A a) (hs : -q ≤ s) :
    RealElliptic (affineField A (axialStiffnessField j) s) (a-q) := by
  intro x v
  simp only [affineField,add_mul,mul_assoc,Finset.sum_add_distrib,← Finset.mul_sum,
    axialStiffnessField_real_pairing]
  have hsingle : (v j)^2 ≤ ∑ i, (v i)^2 :=
    Finset.single_le_sum (fun i _ => sq_nonneg (v i)) (Finset.mem_univ j)
  have hcompare := mul_le_mul_of_nonpos_left hsingle (neg_nonpos.mpr hq)
  linarith only [hEll x v,hcompare,mul_le_mul_of_nonneg_right hs (sq_nonneg (v j)),
    sub_mul a q (∑ i, (v i)^2)]

/-- The constant base `a I` reaches zero axial stiffness at `-a`.
Thus the uniform positive ellipticity half-line cannot be enlarged. -/
theorem axial_constant_base_not_elliptic_below_boundary (j : Fin 3) {a s : ℝ} (hs : s ≤ -a) :
    ¬ ∃ b > 0, RealElliptic
      (affineField (fun _ i l => if i = l then a else 0) (axialStiffnessField j) s) b := by
  rintro ⟨b,hb,hEll⟩
  let v : Phase := fun i => if i = j then 1 else 0
  have hv : ∑ i, v i ^ 2 = 1 := by simp [v]
  have hvj : v j ^ 2 = 1 := by simp [v]
  have hA : (∑ i, ∑ l, (if i = l then a else 0) * (v i * v l)) = a := by
    simp only [ite_mul, zero_mul]
    simp only [Finset.sum_ite_eq,Finset.mem_univ,ite_true,← pow_two,← Finset.mul_sum,hv,mul_one]
  have he := hEll (0 : Cell) v
  simp only [affineField,add_mul,mul_assoc,Finset.sum_add_distrib,← Finset.mul_sum,
    axialStiffnessField_real_pairing,hA,hv,hvj,mul_one] at he
  linarith only [he,hs,hb]

/-- Translate the interval into positive relative adjustments and retain
the count and clearance with the floor reduced by the chosen shift. -/
theorem uniform_measurable_axial_count_and_clearance_below_of_shift (j : Fin 3) {a q M s₀ s₁ H : ℝ}
    (hq : 0 ≤ q) (hqa : q < a) (hM : 0 ≤ M) (hs₀ : -q < s₀) (hH : 0 ≤ H) :
    ∃ N : ℕ, (∀ A : Field, BoundedField A → (∀ x i l, A x i l = A x l i) →
      RealElliptic A a → (∀ i l, ∀ᵐ x : Cell ∂volume, |A x i l| ≤ M) →
      {s ∈ Icc s₀ s₁ | ∃ E ∈ Icc 0 H, Present (affineField A (axialStiffnessField j) s) 0 E ∧
        Present (affineField A (axialStiffnessField j) s) (axialComparisonPhase j) E}.encard ≤ N) ∧
      ∀ F : Finset ℝ, (↑F : Set ℝ) ⊆ Icc s₀ s₁ → N < F.card →
        ∃ r > 0, ∀ A : Field, BoundedField A → (∀ x i l, A x i l = A x l i) →
          RealElliptic A a → (∀ i l, ∀ᵐ x : Cell ∂volume, |A x i l| ≤ M) →
          ∃ s ∈ F, TwoPhaseWindowClearance (affineField A (axialStiffnessField j) s)
            0 (axialComparisonPhase j) (Icc 0 H) r := by
  have hs₀' : 0 < s₀+q := by linarith only [hs₀]
  obtain ⟨N,hN,hClear⟩ := uniform_measurable_axial_count_and_clearance_below j
    (a := a-q) (M := M+q) (s₁ := s₁+q)
    (sub_pos.mpr hqa) (add_nonneg hM hq) hs₀' hH
  let B := axialStiffnessField j
  let Translate (A : Field) := affineField A B (-q)
  have hA' (A : Field) (hA : BoundedField A) : BoundedField (Translate A) :=
    affineField_bounded A B hA (axialStiffnessField_bounded j) _
  have hAs' (A : Field) (hAs : ∀ x i l, A x i l = A x l i)
      (x : Cell) (i l : Fin 3) : Translate A x i l = Translate A x l i := by
    simp only [Translate,B,affineField,hAs x i l,axialStiffnessField_symmetric j x i l]
  have hEll' (A : Field) (hEll : RealElliptic A a) : RealElliptic (Translate A) (a-q) :=
    axial_floor_of_lower_adjustment A j hq hEll le_rfl
  have hB (x : Cell) (i l : Fin 3) : |B x i l| ≤ 1 := by
    by_cases hi : i = j <;> by_cases hl : l = j <;> simp [B,axialStiffnessField,hi,hl]
  have hBound' (A : Field) (hBound : ∀ i l, ∀ᵐ x : Cell ∂volume, |A x i l| ≤ M)
      (i l : Fin 3) : ∀ᵐ x : Cell ∂volume, |Translate A x i l| ≤ M+q := by
    filter_upwards [hBound i l] with x hx
    calc
      |Translate A x i l| ≤ |A x i l| + |(-q)*B x i l| := abs_add_le _ _
      _ ≤ M+q := add_le_add hx (by
        rw [abs_mul,abs_neg,abs_of_nonneg hq]
        simpa only [mul_one] using mul_le_mul_of_nonneg_left (hB x i l) hq)
  have hTranslate (A : Field) (s : ℝ) : affineField (Translate A) B (s+q) = affineField A B s := by
    funext x i l
    simp only [Translate,affineField]
    ring
  let T (s : ℝ) := s+q
  have hT : Function.Injective T := fun _ _ h => add_right_cancel h
  have hTJ (s : ℝ) (hs : s ∈ Icc s₀ s₁) : T s ∈ Icc (s₀+q) (s₁+q) :=
    ⟨by dsimp [T]; linarith only [hs.1],by dsimp [T]; linarith only [hs.2]⟩
  refine ⟨N,?_,?_⟩
  · intro A hA hAs hEll hBound
    rw [← hT.encard_image]
    refine (encard_le_encard ?_).trans (hN (Translate A) (hA' A hA) (hAs' A hAs)
      (hEll' A hEll) (hBound' A hBound))
    rintro _ ⟨s,⟨hs,E,hE,hk,hl⟩,rfl⟩
    refine ⟨hTJ s hs,E,hE,?_⟩
    change Present (affineField (Translate A) B (s+q)) 0 E ∧
      Present (affineField (Translate A) B (s+q)) (axialComparisonPhase j) E
    rw [hTranslate A s]
    exact ⟨hk,hl⟩
  · intro F hF hcard
    have hG : (↑(F.image T) : Set ℝ) ⊆ Icc (s₀+q) (s₁+q) := by
      intro b hb
      obtain ⟨s,hs,rfl⟩ := Finset.mem_image.mp hb
      exact hTJ s (hF hs)
    have hGcard : N < (F.image T).card := (Finset.card_image_of_injective F hT).symm ▸ hcard
    obtain ⟨r,hr,hRadius⟩ := hClear (F.image T) hG hGcard
    refine ⟨r,hr,fun A hA hAs hEll hBound => ?_⟩
    obtain ⟨b,hb,hclear⟩ := hRadius (Translate A) (hA' A hA) (hAs' A hAs) (hEll' A hEll) (hBound' A hBound)
    obtain ⟨s,hs,rfl⟩ := Finset.mem_image.mp hb
    change TwoPhaseWindowClearance (affineField (Translate A) B (s+q)) 0 (axialComparisonPhase j) (Icc 0 H) r at hclear
    rw [hTranslate A s] at hclear
    exact ⟨s,hs,hclear⟩

/-- Using half of the reference floor as the shift. -/
theorem uniform_measurable_axial_count_and_clearance_below_from_ellipticity (j : Fin 3) {a M s₀ s₁ H : ℝ}
    (ha : 0 < a) (hM : 0 ≤ M) (hs₀ : -a/2 < s₀) (hH : 0 ≤ H) :
    ∃ N : ℕ, (∀ A : Field, BoundedField A → (∀ x i l, A x i l = A x l i) →
      RealElliptic A a → (∀ i l, ∀ᵐ x : Cell ∂volume, |A x i l| ≤ M) →
      {s ∈ Icc s₀ s₁ | ∃ E ∈ Icc 0 H, Present (affineField A (axialStiffnessField j) s) 0 E ∧
        Present (affineField A (axialStiffnessField j) s) (axialComparisonPhase j) E}.encard ≤ N) ∧
      ∀ F : Finset ℝ, (↑F : Set ℝ) ⊆ Icc s₀ s₁ → N < F.card →
        ∃ r > 0, ∀ A : Field, BoundedField A → (∀ x i l, A x i l = A x l i) →
          RealElliptic A a → (∀ i l, ∀ᵐ x : Cell ∂volume, |A x i l| ≤ M) →
          ∃ s ∈ F, TwoPhaseWindowClearance (affineField A (axialStiffnessField j) s)
            0 (axialComparisonPhase j) (Icc 0 H) r :=
  uniform_measurable_axial_count_and_clearance_below_of_shift j (q := a/2) (s₁ := s₁) (half_pos ha).le
    (half_lt_self ha) hM (by linarith only [hs₀]) hH

/-- Uniform count on an interval extending to negative admissible adjustments. -/
theorem uniform_measurable_axial_collisions_below_from_ellipticity (j : Fin 3) {a M s₀ s₁ H : ℝ}
    (ha : 0 < a) (hM : 0 ≤ M) (hs₀ : -a/2 < s₀) (hH : 0 ≤ H) :
    ∃ N : ℕ, ∀ A : Field, BoundedField A → (∀ x i l, A x i l = A x l i) →
      RealElliptic A a → (∀ i l, ∀ᵐ x : Cell ∂volume, |A x i l| ≤ M) →
      {s ∈ Icc s₀ s₁ | ∃ E ∈ Icc 0 H, Present (affineField A (axialStiffnessField j) s) 0 E ∧
        Present (affineField A (axialStiffnessField j) s) (axialComparisonPhase j) E}.encard ≤ N :=
  (uniform_measurable_axial_count_and_clearance_below_from_ellipticity j (s₁ := s₁) ha hM hs₀ hH).imp
    (fun _ h => h.1)

/-- The uniform count and list clearance on a compact subset of the full
uniform ellipticity half-line, in ordinary mass and zero potential. -/
theorem uniform_measurable_axial_count_and_clearance_on_admissible_compact (j : Fin 3) {a M H : ℝ}
    (ha : 0 < a) (hM : 0 ≤ M) (J I : Set ℝ) (hJ : IsCompact J)
    (hJs : J ⊆ Ioi (-a)) (hI : I ⊆ Iic H) :
    ∃ N : ℕ, (∀ A : Field, BoundedField A → (∀ x i l, A x i l = A x l i) →
      RealElliptic A a → (∀ i l, ∀ᵐ x : Cell ∂volume, |A x i l| ≤ M) →
      {s ∈ J | ∃ E ∈ I, Present (affineField A (axialStiffnessField j) s) 0 E ∧
        Present (affineField A (axialStiffnessField j) s) (axialComparisonPhase j) E}.encard ≤ N) ∧
      ∀ F : Finset ℝ, (↑F : Set ℝ) ⊆ J → N < F.card →
        ∃ r > 0, ∀ A : Field, BoundedField A → (∀ x i l, A x i l = A x l i) →
          RealElliptic A a → (∀ i l, ∀ᵐ x : Cell ∂volume, |A x i l| ≤ M) →
          ∃ s ∈ F, TwoPhaseWindowClearance (affineField A (axialStiffnessField j) s)
            0 (axialComparisonPhase j) I r := by
  rcases J.eq_empty_or_nonempty with rfl | hne
  · refine ⟨0,by simp,fun F hF hcard => ?_⟩
    have hFempty : F = ∅ := Finset.coe_eq_empty.mp (subset_empty_iff.mp hF)
    simp [hFempty] at hcard
  obtain ⟨s₀,hs₀⟩ := hJ.exists_isLeast hne
  obtain ⟨s₁,hs₁⟩ := hJ.exists_isGreatest hne
  have hs₀a : -a < s₀ := hJs hs₀.1
  have hmax : max 0 (-s₀) < a := max_lt ha (by linarith only [hs₀a])
  let q := (max 0 (-s₀)+a)/2
  have hq : 0 ≤ q := by dsimp [q]; positivity
  have hqa : q < a := by dsimp [q]; linarith only [hmax]
  have hqs : -q < s₀ := by
    dsimp [q]
    linarith only [hmax,le_max_right (0 : ℝ) (-s₀)]
  obtain ⟨N,hN,hClear⟩ := uniform_measurable_axial_count_and_clearance_below_of_shift j
    (s₁ := s₁) hq hqa hM hqs (le_max_right H 0)
  let B := axialStiffnessField j
  have hNonneg (A : Field) (hA : BoundedField A) (hEll : RealElliptic A a)
      (s : ℝ) (hs : s ∈ J) (k : Phase) (E : ℝ) (h : Present (affineField A B s) k E) : 0 ≤ E := by
    exact present_nonneg (sub_nonneg.mpr hqa.le) (affineField_bounded A B hA (axialStiffnessField_bounded j) s)
      (axial_floor_of_lower_adjustment A j hq hEll (hqs.le.trans (hs₀.2 hs))) h
  refine ⟨N,?_,?_⟩
  · intro A hA hSym hEll hBound
    refine (encard_le_encard ?_).trans (hN A hA hSym hEll hBound)
    rintro s ⟨hs,E,hE,h₀,h₁⟩
    exact ⟨⟨hs₀.2 hs,hs₁.2 hs⟩,E,⟨hNonneg A hA hEll s hs 0 E h₀,(hI hE).trans (le_max_left H 0)⟩,h₀,h₁⟩
  · intro F hF hcard
    obtain ⟨r,hr,hRadius⟩ := hClear F (fun _ hs => ⟨hs₀.2 (hF hs),hs₁.2 (hF hs)⟩) hcard
    refine ⟨r,hr,fun A hA hSym hEll hBound => ?_⟩
    obtain ⟨s,hs,hclear⟩ := hRadius A hA hSym hEll hBound
    refine ⟨s,hs,fun E hE => ?_⟩
    by_cases hpos : 0 ≤ E
    · exact hclear E ⟨hpos,(hI hE).trans (le_max_left H 0)⟩
    have hzero := hclear 0 ⟨le_rfl,le_max_right H 0⟩
    have hk (k : Phase) (hforbid : ∀ e, |e - 0| < r → ¬ Present (affineField A B s) k e)
        (e : ℝ) (he : |e-E| < r) : ¬ Present (affineField A B s) k e := by
      intro hp
      have hne := hNonneg A hA hEll s (hF hs) k e hp
      have hdiff : 0 ≤ e-E := by linarith only [hne,le_of_not_ge hpos]
      rw [abs_of_nonneg hdiff] at he
      exact hforbid e (by rw [sub_zero,abs_of_nonneg hne]; linarith only [he,le_of_not_ge hpos]) hp
    exact hzero.imp (hk 0) (hk (axialComparisonPhase j))

/-- The uniform count and list clearance on the catalogue's compact
adjustment sets contained in the half-floor range. -/
theorem uniform_measurable_axial_count_and_clearance_on_compact (j : Fin 3) {a M H : ℝ}
    (ha : 0 < a) (hM : 0 ≤ M) (J I : Set ℝ) (hJ : IsCompact J)
    (hJs : J ⊆ Ioi (-a/2)) (hI : I ⊆ Iic H) :
    ∃ N : ℕ, (∀ A : Field, BoundedField A → (∀ x i l, A x i l = A x l i) →
      RealElliptic A a → (∀ i l, ∀ᵐ x : Cell ∂volume, |A x i l| ≤ M) →
      {s ∈ J | ∃ E ∈ I, Present (affineField A (axialStiffnessField j) s) 0 E ∧
        Present (affineField A (axialStiffnessField j) s) (axialComparisonPhase j) E}.encard ≤ N) ∧
      ∀ F : Finset ℝ, (↑F : Set ℝ) ⊆ J → N < F.card →
        ∃ r > 0, ∀ A : Field, BoundedField A → (∀ x i l, A x i l = A x l i) →
          RealElliptic A a → (∀ i l, ∀ᵐ x : Cell ∂volume, |A x i l| ≤ M) →
          ∃ s ∈ F, TwoPhaseWindowClearance (affineField A (axialStiffnessField j) s)
            0 (axialComparisonPhase j) I r :=
  uniform_measurable_axial_count_and_clearance_on_admissible_compact j ha hM J I hJ
    (fun s hs => (show -a < -a/2 by linarith only [ha]).trans (hJs hs)) hI

/-- Uniform collision count on a compact admissible adjustment set. -/
theorem uniform_measurable_axial_collisions_on_compact (j : Fin 3) {a M H : ℝ}
    (ha : 0 < a) (hM : 0 ≤ M) (J I : Set ℝ) (hJ : IsCompact J)
    (hJs : J ⊆ Ioi (-a/2)) (hI : I ⊆ Iic H) :
    ∃ N : ℕ, ∀ A : Field, BoundedField A → (∀ x i l, A x i l = A x l i) →
      RealElliptic A a → (∀ i l, ∀ᵐ x : Cell ∂volume, |A x i l| ≤ M) →
      {s ∈ J | ∃ E ∈ I, Present (affineField A (axialStiffnessField j) s) 0 E ∧
        Present (affineField A (axialStiffnessField j) s) (axialComparisonPhase j) E}.encard ≤ N :=
  (uniform_measurable_axial_count_and_clearance_on_compact j ha hM J I hJ hJs hI).imp (fun _ h => h.1)

end PeriodicAcoustic
