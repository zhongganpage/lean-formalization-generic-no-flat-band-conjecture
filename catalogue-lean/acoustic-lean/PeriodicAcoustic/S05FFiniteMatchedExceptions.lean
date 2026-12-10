import PeriodicAcoustic.AffineCollisionContinuation
import PeriodicAcoustic.SeparatedAnchor
import PeriodicAcoustic.SmoothScalarConductivity

/-! Finite exceptional couplings from the small-coupling anchor and the
uniform high-energy omission for the matched family. -/

noncomputable section

open Set Filter
open scoped Topology BigOperators

namespace PeriodicAcoustic.S05F

private theorem affineElliptic_mono (A B : Field) {s t a : ℝ} (hst : s ≤ t)
    (hB : RealElliptic B 0) (hs : RealElliptic (affineField A B s) a) :
    RealElliptic (affineField A B t) a := by
  intro x v
  have h := hs x v
  have hB0 : 0 ≤ ∑ i, ∑ j, B x i j * (v i * v j) := by simpa using hB x v
  simp only [affineField, add_mul, mul_assoc, Finset.sum_add_distrib, ← Finset.mul_sum] at h ⊢
  linarith only [h, mul_nonneg (sub_nonneg.mpr hst) hB0]

private theorem negDirection_bounded (B : Field) (hB : BoundedField B) :
    BoundedField (fun x i j => -B x i j) := by
  obtain ⟨b, hb⟩ := hB.bound
  exact ⟨fun i j => (hB.measurable i j).neg,
    ⟨b, fun i j => by simpa only [abs_neg] using hb i j⟩⟩

private theorem affine_negDirection (A B : Field) (s : ℝ) :
    affineField A (fun x i j => -B x i j) s = affineField A B (-s) := by
  funext x i j
  simp [affineField, mul_neg, neg_mul]

/-- The physical two-phase collision set is countable on a positive interval
starting at a separated anchor. Reversing the parameter uses the existing
analytic endpoint continuation along the same tensor path. -/
theorem countable_collision_parameters_after_anchor (A B : Field)
    (hA : BoundedField A) (hB : BoundedField B)
    (hsym : ∀ s x i j, affineField A B s x i j = affineField A B s x j i)
    (hB0 : RealElliptic B 0) (hadm : ∀ s > 0, ∃ a > 0, RealElliptic (affineField A B s) a)
    {t₀ t₁ : ℝ} (ht₀ : 0 < t₀) (k l : Phase)
    (hsep : SeparatedFibres (affineField A B t₀) k l) :
    {t ∈ Icc t₀ t₁ | ∃ e, Present (affineField A B t) k e ∧
      Present (affineField A B t) l e}.Countable := by
  let D : Field := fun x i j => -B x i j
  have hrev (s : ℝ) : affineField A D s = affineField A B (-s) := affine_negDirection A B s
  obtain ⟨a, ha, ha₀⟩ := hadm t₀ ht₀
  have hEll (s : ℝ) (hs : s ∈ Icc (-t₁) (-t₀)) : RealElliptic (affineField A D s) a := by
    rw [hrev]
    exact affineElliptic_mono A B (by linarith only [hs.2]) hB0 ha₀
  have hLocal (s : ℝ) (hs : s ∈ Icc (-t₁) (-t₀)) :
      ∀ᶠ t in 𝓝 s, ∃ a > 0, RealElliptic (affineField A D t) a := by
    filter_upwards [Iio_mem_nhds (show s < 0 by linarith only [hs.2, ht₀])] with t ht
    rw [hrev]
    exact hadm (-t) (neg_pos.mpr ht)
  have hsep' : SeparatedFibres (affineField A D (-t₀)) k l := by simpa only [hrev, neg_neg] using hsep
  have hCount := affineCollisionParameters_countable_of_separated_endpoint A D hA
    (negDirection_bounded B hB) (-t₁) (-t₀) k l (fun s => by rw [hrev]; exact hsym (-s))
    ha hEll hLocal hsep'
  apply (hCount.image (fun t : ℝ => -t)).mono
  rintro t ⟨ht, E, hk, hl⟩
  refine ⟨-t, ⟨⟨neg_le_neg ht.2, neg_le_neg ht.1⟩, ?_⟩, neg_neg _⟩
  rw [hrev, neg_neg]
  exact fun h => h E ⟨hk, hl⟩

/-- The compact-energy and small-coupling bounds yield finitely many
exceptions for the entire energy axis. Both bounds are supplied by §4. -/
theorem finite_exceptions_one_of_uniform_tail (A B : Field)
    (hA : BoundedField A) (hB : BoundedField B)
    (hsym : ∀ t x i j, affineField A B t x i j = affineField A B t x j i)
    (hB0 : RealElliptic B 0) (hadm : ∀ t > 0, ∃ a > 0, RealElliptic (affineField A B t) a)
    {δ H : ℝ} (hδ : 0 < δ)
    (hsmall : ∀ t ∈ Ioc 0 δ, NoFlatOn (affineField A B t) univ)
    (htail : ∀ t ∈ Ioc 0 1, NoFlatOn (affineField A B t) (Ioi H)) :
    {t ∈ Ioc 0 1 | ∃ E, Flat (affineField A B t) E}.Finite := by
  let u := min δ 1
  have hu : 0 < u := lt_min hδ zero_lt_one
  have hud : u ≤ δ := min_le_left _ _
  let t₀ := u / 2
  have ht₀ : 0 < t₀ := by dsimp [t₀]; positivity
  have ht₀u : t₀ < u := by dsimp [t₀]; linarith
  obtain ⟨a, ha, hell⟩ := hadm t₀ ht₀
  obtain ⟨l, _, hsep⟩ := exists_separatedFibres_in_open_of_noFlat (affineField A B t₀)
    (affineField_bounded A B hA hB t₀) (hsym t₀) ha hell
    (hsmall t₀ ⟨ht₀, ht₀u.le.trans hud⟩) 0 univ isOpen_univ univ_nonempty
  let K := Icc u 1 ×ˢ Icc (0 : ℝ) H
  let J := Icc t₀ 2
  have hCount := countable_collision_parameters_after_anchor A B hA hB hsym hB0 hadm ht₀ 0 l
    (t₁ := 2) hsep
  have hFinite := affine_two_phase_collision_finite_on_compact A B hA hB 0 l
    (K := K) (isCompact_Icc.prod isCompact_Icc) (J := J)
    (fun p hp => Icc_mem_nhds (ht₀u.trans_le hp.1.1) (hp.1.2.trans_lt (by norm_num)))
    (fun p hp => hp.2.1) (fun t ht => hadm t (ht₀.trans_le ht.1))
    (fun t _ => hsym t) hCount
  apply hFinite.subset
  rintro t ⟨ht, E, hf⟩
  have htu : u ≤ t := by
    by_contra h
    obtain ⟨k, hk⟩ := hsmall t ⟨ht.1, (lt_of_not_ge h).le.trans hud⟩ E (mem_univ _)
    exact hk (hf k)
  have he : E ≤ H := by
    by_contra h
    obtain ⟨k, hk⟩ := htail t ht E (lt_of_not_ge h)
    exact hk (hf k)
  obtain ⟨b, hb, htEll⟩ := hadm t ht.1
  have h0 := present_nonneg hb.le (affineField_bounded A B hA hB t) htEll (hf 0)
  exact ⟨(t,E), ⟨⟨⟨htu, ht.2⟩, ⟨h0, he⟩⟩, hf 0, hf l⟩, rfl⟩

def scaleDirection (R : ℝ) (B : Field) : Field := fun x i j => R * B x i j

theorem affine_scaleDirection (A B : Field) (R t : ℝ) :
    affineField A (scaleDirection R B) t = affineField A B (R*t) := by
  funext x i j
  simp only [scaleDirection, affineField]
  ring

private theorem scaleDirection_bounded (R : ℝ) (B : Field) (hB : BoundedField B) :
    BoundedField (scaleDirection R B) := by
  obtain ⟨b, hb⟩ := hB.bound
  refine ⟨fun i j => (hB.measurable i j).const_mul R, ⟨|R| * b, fun i j => ?_⟩⟩
  filter_upwards [hb i j] with x hx
  simpa only [scaleDirection, abs_mul] using mul_le_mul_of_nonneg_left hx (abs_nonneg R)

private theorem scaleDirection_nonnegative (R : ℝ) (hR : 0 ≤ R) {B : Field}
    (hB : RealElliptic B 0) : RealElliptic (scaleDirection R B) 0 := by
  intro x v
  have h0 : 0 ≤ ∑ i, ∑ j, B x i j * (v i * v j) := by simpa using hB x v
  simp only [scaleDirection, zero_mul, mul_assoc, ← Finset.mul_sum]
  exact mul_nonneg hR h0

/-- Scaling the matched transverse profile by R preserves the shape of the
tensor. A uniform high tail for each rescaled family and a single original
small-coupling anchor prove finiteness on every bounded interval (0,R]. -/
theorem finite_exceptions_of_scaled_uniform_tails (A B : Field)
    (hA : BoundedField A) (hB : BoundedField B)
    (hsym : ∀ t x i j, affineField A B t x i j = affineField A B t x j i)
    (hB0 : RealElliptic B 0) (hadm : ∀ t > 0, ∃ a > 0, RealElliptic (affineField A B t) a)
    {δ : ℝ} (hδ : 0 < δ)
    (hsmall : ∀ t ∈ Ioc 0 δ, NoFlatOn (affineField A B t) univ)
    (htails : ∀ R > 0, ∃ H : ℝ,
      ∀ t ∈ Ioc 0 1, NoFlatOn (affineField A (scaleDirection R B) t) (Ioi H))
    {R : ℝ} (hR : 0 < R) :
    {t ∈ Ioc 0 R | ∃ E, Flat (affineField A B t) E}.Finite := by
  obtain ⟨H, htail⟩ := htails R hR
  have hfin := finite_exceptions_one_of_uniform_tail A (scaleDirection R B) hA
    (scaleDirection_bounded R B hB) (fun t => by rw [affine_scaleDirection]; exact hsym _)
    (scaleDirection_nonnegative R hR.le hB0)
    (fun t ht => by rw [affine_scaleDirection]; exact hadm _ (mul_pos hR ht))
    (div_pos hδ hR) (fun t ht => by
      rw [affine_scaleDirection]
      exact hsmall _ ⟨mul_pos hR ht.1, by
        simpa [mul_comm] using (le_div_iff₀ hR).mp ht.2⟩) htail
  apply (hfin.image (fun t => R*t)).subset
  rintro t ⟨ht, E, hf⟩
  have hscale : R*(t/R) = t := by field_simp
  refine ⟨t/R, ⟨⟨div_pos ht.1 hR, (div_le_one hR).mpr ht.2⟩, E, ?_⟩, hscale⟩
  rw [affine_scaleDirection, hscale]
  exact hf

abbrev TransverseCell := UnitAddTorus (Fin 2)
abbrev TransverseField := TransverseCell → Fin 2 → Fin 2 → ℝ

def axialPart (α : Cell → ℝ) : Field :=
  fun x => Fin.cases (Fin.cases (α x) (fun _ => 0)) (fun _ _ => 0)

def transversePart (α : Cell → ℝ) (B : TransverseField) (e : ℝ) : Field :=
  fun x => Fin.cases (fun _ => 0)
    (fun i => Fin.cases 0 (fun j => (e + α x) * B (fun l => x l.succ) i j))

/-- The physical block diagonal tensor with a fixed optical match. The
transverse coefficient depends on the two angular coordinates only. -/
def matchedTensor (α : Cell → ℝ) (B : TransverseField) (e ε : ℝ) : Field :=
  affineField (axialPart α) (transversePart α B e) ε

def scaleTransverse (R : ℝ) (B : TransverseField) : TransverseField := fun y i j => R * B y i j

theorem transversePart_scale (α : Cell → ℝ) (B : TransverseField) (e R : ℝ) :
    transversePart α (scaleTransverse R B) e = scaleDirection R (transversePart α B e) := by
  funext x i j
  refine Fin.cases ?_ (fun i => ?_) i
  · simp [transversePart, scaleDirection]
  · refine Fin.cases ?_ (fun j => ?_) j
    · simp [transversePart, scaleDirection]
    · change (e + α x) * (R * B (fun l => x l.succ) i j) =
        R * ((e + α x) * B (fun l => x l.succ) i j)
      ring

theorem matchedTensor_scaled (α : Cell → ℝ) (B : TransverseField) (e R t : ℝ) :
    matchedTensor α (scaleTransverse R B) e t = matchedTensor α B e (R*t) := by
  unfold matchedTensor
  rw [transversePart_scale, affine_scaleDirection]

private def quad (A : Field) (x : Cell) (v : Phase) : ℝ :=
  ∑ i, ∑ j, A x i j * (v i * v j)

private def transQuad (B : TransverseField) (y : TransverseCell) (w : Fin 2 → ℝ) : ℝ :=
  ∑ i, ∑ j, B y i j * (w i * w j)

private theorem quad_affine (A B : Field) (t : ℝ) (x : Cell) (v : Phase) :
    quad (affineField A B t) x v = quad A x v + t * quad B x v := by
  simp only [quad, affineField, add_mul, mul_assoc, Finset.sum_add_distrib, ← Finset.mul_sum]

private theorem quad_axialPart (α : Cell → ℝ) (x : Cell) (v : Phase) :
    quad (axialPart α) x v = α x * v 0 ^ 2 := by
  simp only [quad, Fin.sum_univ_succ, axialPart, Fin.cases_zero, Fin.cases_succ,
    zero_mul, Finset.sum_const_zero, add_zero, sq]

private theorem quad_transversePart (α : Cell → ℝ) (B : TransverseField) (e : ℝ)
    (x : Cell) (v : Phase) :
    quad (transversePart α B e) x v =
      (e + α x) * transQuad B (fun l => x l.succ) (fun i => v i.succ) := by
  rw [quad, Fin.sum_univ_succ]
  have hz : ∑ j : Fin 3, transversePart α B e x 0 j * (v 0 * v j) = 0 := by
    simp [transversePart]
  rw [hz, zero_add]
  simp_rw [Fin.sum_univ_succ (fun j : Fin 3 =>
    transversePart α B e x (Fin.succ _) j * (_ * v j))]
  simp only [transversePart, Fin.cases_succ, Fin.cases_zero, zero_mul, zero_add]
  simp only [transQuad, mul_assoc, ← Finset.mul_sum]

private theorem axialPart_bounded (α : Cell → ℝ) (hα : Continuous α) : BoundedField (axialPart α) := by
  apply continuous_boundedField
  intro i j
  refine Fin.cases ?_ (fun _ => ?_) i
  · refine Fin.cases ?_ (fun _ => ?_) j
    · exact hα
    · exact continuous_const
  · exact continuous_const

private theorem transversePart_bounded (α : Cell → ℝ) (hα : Continuous α)
    (B : TransverseField) (hB : ∀ i j, Continuous (fun y => B y i j)) (e : ℝ) :
    BoundedField (transversePart α B e) := by
  apply continuous_boundedField
  intro i j
  refine Fin.cases ?_ (fun i => ?_) i
  · exact continuous_const
  · refine Fin.cases ?_ (fun j => ?_) j
    · exact continuous_const
    · exact (continuous_const.add hα).mul ((hB i j).comp
        (continuous_pi fun l => continuous_apply l.succ))

theorem matchedTensor_elliptic (α : Cell → ℝ) (B : TransverseField) {e ε a b : ℝ}
    (he : 0 < e) (hε : 0 < ε) (ha : 0 < a) (hα : ∀ x, a ≤ α x) (hb : 0 < b)
    (hB : ∀ y (w : Fin 2 → ℝ), b * (∑ i, w i ^ 2) ≤ transQuad B y w) :
    RealElliptic (matchedTensor α B e ε) (min a (ε*e*b)) := by
  intro x v
  change min a (ε*e*b) * (∑ i, v i ^ 2) ≤
    quad (affineField (axialPart α) (transversePart α B e) ε) x v
  rw [quad_affine, quad_axialPart, quad_transversePart, Fin.sum_univ_succ, mul_add, ← mul_assoc ε]
  have hsum : 0 ≤ ∑ i : Fin 2, v i.succ ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  apply add_le_add
  · exact mul_le_mul_of_nonneg_right ((min_le_left _ _).trans (hα x)) (sq_nonneg _)
  · have hpos : 0 ≤ ε * (e + α x) :=
      mul_nonneg hε.le (add_nonneg he.le (ha.le.trans (hα x)))
    have hlow : min a (ε*e*b) ≤ ε*(e+α x)*b := by
      apply (min_le_right _ _).trans
      gcongr
      linarith [hα x]
    exact (mul_le_mul_of_nonneg_right hlow hsum).trans (by
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left (hB _ _) hpos)

/-- The stated matched block family satisfies the hypotheses of the affine
argument. The small-coupling and uniform-tail estimates are the supplied
analytical inputs. Each rescaling preserves the exact block matching. -/
theorem matchedTensor_finite_exceptions
    (α : Cell → ℝ) (hαc : Continuous α) (B : TransverseField)
    (hBc : ∀ i j, Continuous (fun y => B y i j)) (hBs : ∀ y i j, B y i j = B y j i)
    {e a b δ R : ℝ} (he : 0 < e) (ha : 0 < a) (hα : ∀ x, a ≤ α x) (hb : 0 < b)
    (hB : ∀ y (w : Fin 2 → ℝ), b * (∑ i, w i ^ 2) ≤ transQuad B y w)
    (hδ : 0 < δ)
    (hsmall : ∀ t ∈ Ioc 0 δ, NoFlatOn (matchedTensor α B e t) univ)
    (htails : ∀ R > 0, ∃ H : ℝ,
      ∀ t ∈ Ioc 0 1, NoFlatOn (matchedTensor α (scaleTransverse R B) e t) (Ioi H))
    (hR : 0 < R) :
    {t ∈ Ioc 0 R | ∃ E, Flat (matchedTensor α B e t) E}.Finite := by
  apply finite_exceptions_of_scaled_uniform_tails (axialPart α) (transversePart α B e)
    (axialPart_bounded α hαc) (transversePart_bounded α hαc B hBc e)
    ?_ ?_ ?_ hδ hsmall ?_ hR
  · intro t x i j
    refine Fin.cases ?_ (fun i => ?_) i <;> refine Fin.cases ?_ (fun j => ?_) j
    · rfl
    · simp [affineField, axialPart, transversePart]
    · simp [affineField, axialPart, transversePart]
    · simp [affineField, axialPart, transversePart, hBs]
  · intro x v
    change 0 * (∑ i, v i ^ 2) ≤ quad (transversePart α B e) x v
    rw [zero_mul, quad_transversePart]
    exact mul_nonneg (add_nonneg he.le (ha.le.trans (hα x)))
      ((mul_nonneg hb.le (Finset.sum_nonneg fun _ _ => sq_nonneg _)).trans (hB _ _))
  · intro t ht
    exact ⟨min a (t*e*b), lt_min ha (by positivity), matchedTensor_elliptic α B he ht ha hα hb hB⟩
  · intro S hS
    obtain ⟨H, hH⟩ := htails S hS
    exact ⟨H, fun t ht => by simpa only [matchedTensor, transversePart_scale] using hH t ht⟩

end PeriodicAcoustic.S05F
