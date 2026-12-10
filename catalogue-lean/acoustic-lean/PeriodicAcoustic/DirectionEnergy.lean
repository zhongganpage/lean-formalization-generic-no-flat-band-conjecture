import PeriodicAcoustic.PhysicalAnalyticPersistence

/-! Energy estimates on the Fourier hyperplanes d·n=r for any nonzero
integer direction. The real phase making a sector positive works for every
vector of that sector simultaneously. -/

noncomputable section

open UnitAddTorus
open scoped BigOperators InnerProductSpace

namespace PeriodicAcoustic

attribute [local instance] circleHaarMeasureSpace

def directionNormSq (d : Index) : ℝ := ∑ i, (d i : ℝ)^2

theorem directionNormSq_pos {d : Index} (hd : d ≠ 0) : 0 < directionNormSq d := by
  have hex : ∃ j, d j ≠ 0 := by
    by_contra! hall
    exact hd (funext hall)
  obtain ⟨j, hj⟩ := hex
  have hj' : (d j : ℝ) ≠ 0 := by exact_mod_cast hj
  exact (sq_pos_of_ne_zero hj').trans_le (Finset.single_le_sum (fun i _ => sq_nonneg (d i : ℝ))
    (Finset.mem_univ j))

/-- On a Fourier hyperplane the momentum has a prescribed component along
d. Finite Cauchy–Schwarz bounds the full momentum by that component. -/
theorem direction_mode_floor (d : Index) (hd : d ≠ 0) (r : ℤ) (k : Phase) (n : Index)
    (hn : (∑ i, d i * n i) = r) :
    (2*Real.pi*(r : ℝ) + ∑ i, (d i : ℝ)*k i)^2 / directionNormSq d ≤ modeWeight k n := by
  have hcast : (∑ i, (d i : ℝ)*(n i : ℝ)) = (r : ℝ) := by exact_mod_cast hn
  have heq : (∑ i, (d i : ℝ)*momentum k n i) = 2*Real.pi*r + ∑ i, (d i : ℝ)*k i := by
    simp only [momentum, mul_add, Finset.sum_add_distrib]
    rw [← hcast, Finset.mul_sum]
    congr 1
    exact Finset.sum_congr rfl (fun i _ => by ring)
  apply (div_le_iff₀ (directionNormSq_pos hd)).mpr
  rw [← heq, mul_comm (modeWeight k n)]
  exact Finset.sum_mul_sq_le_sq_mul_sq _ (fun i => (d i : ℝ)) (momentum k n)

/-- The scalar sector form estimate, valid also when k has transverse
components and with no invariance assumption on the coefficient field. -/
theorem direction_slice_form_lower (A : Field) (hA : BoundedField A) (a : ℝ)
    (ha : 0 ≤ a) (hell : RealElliptic A a) (d : Index) (hd : d ≠ 0) (r : ℤ)
    (E : ℝ) (k : Phase) (u : formGraph 0)
    (hu : ∀ n, (∑ i, d i * n i) ≠ r → mFourierCoeff (formGraphValue 0 u) n = 0) :
    (a * ((2*Real.pi*(r : ℝ) + ∑ i, (d i : ℝ)*k i)^2 / directionNormSq d) - E) *
      ‖formGraphValue 0 u‖^2 ≤ (inner ℂ u (formPencil A hA E k u)).re := by
  let f := formGraphEquiv k (formGraphShift 0 k u)
  let w := (2*Real.pi*(r : ℝ) + ∑ i, (d i : ℝ)*k i)^2 / directionNormSq d
  have hval : f.val = formGraphValue 0 u := formGraphValue_shift 0 k u
  have hkin : w * mass (mFourierCoeff f.val) ≤ kinetic k (mFourierCoeff f.val) := by
    unfold mass kinetic
    rw [← tsum_mul_left]
    apply ((hasSum_sq_mFourierCoeff f.val).summable.mul_left w).tsum_le_tsum _
      (gradient_parseval k f.val f.grad f.grad_coeff).summable
    intro n
    by_cases hn : (∑ i, d i * n i) = r
    · exact mul_le_mul_of_nonneg_right (direction_mode_floor d hd r k n hn) (sq_nonneg _)
    · simp [hval, hu n hn]
  have hquad := (mul_le_mul_of_nonneg_left hkin ha).trans (weakForm_floor hA hell f)
  rw [mass_eq_norm, hval] at hquad
  rw [inner_formPencil_physical, Complex.sub_re, Complex.mul_re, Complex.ofReal_re,
    Complex.ofReal_im, zero_mul, sub_zero]
  have hnorm : (inner ℂ (formGraphValue 0 u) (formGraphValue 0 u)).re =
      ‖formGraphValue 0 u‖^2 := (norm_sq_eq_re_inner (𝕜 := ℂ) _).symm
  rw [hnorm, sub_mul, mul_assoc]
  exact sub_le_sub_right hquad _

/-- For every energy there is a single real phase on the line q + t d where
the complex pencil has strictly positive real part on the whole sector. -/
theorem exists_positive_direction_slice_at_offset (A : Field) (hA : BoundedField A) (a : ℝ)
    (ha : 0 < a) (hell : RealElliptic A a) (d : Index) (hd : d ≠ 0) (r : ℤ) (E : ℝ)
    (q : Phase) :
    ∃ t : ℝ, ∀ u : formGraph 0, u ≠ 0 →
      (∀ n, (∑ i, d i * n i) ≠ r → mFourierCoeff (formGraphValue 0 u) n = 0) →
      0 < (inner ℂ u (complexFormPencil A hA E (fun j => (q j : ℂ)+(t : ℂ)*(d j : ℂ)) u)).re := by
  let D := directionNormSq d
  have hD : 0 < D := directionNormSq_pos hd
  let W := (|E|+1)/a
  have hW : 0 ≤ W := by dsimp [W]; positivity
  let b := ∑ i, (d i : ℝ)*q i
  let t := (Real.sqrt (W*D) - 2*Real.pi*r - b)/D
  let k : Phase := fun j => q j + t*(d j : ℝ)
  have hdot : (∑ i, (d i : ℝ)*k i) = b + t*D := by
    dsimp only [k, D, directionNormSq]
    simp only [mul_add, Finset.sum_add_distrib, b]
    rw [Finset.mul_sum]
    congr 1
    exact Finset.sum_congr rfl (fun i _ => by ring)
  have hscalar : 0 < a * ((2*Real.pi*(r : ℝ) + ∑ i, (d i : ℝ)*k i)^2 / D) - E := by
    have hlin : 2*Real.pi*r + (b + t*D) = Real.sqrt (W*D) := by
      dsimp only [t]
      rw [div_mul_cancel₀ _ hD.ne']
      ring
    rw [hdot, hlin, Real.sq_sqrt (mul_nonneg hW hD.le), mul_div_cancel_right₀ _ hD.ne']
    have hcancel : a * W = |E|+1 := by dsimp [W]; field_simp
    rw [hcancel]
    linarith [le_abs_self E]
  have hphase : (fun j => (k j : ℂ)) = (fun j => (q j : ℂ)+(t : ℂ)*(d j : ℂ)) := by
    funext j
    simp [k]
  refine ⟨t, fun u hu hs => ?_⟩
  rw [← hphase, ← formPencil_eq_complexFormPencil]
  have hval : formGraphValue 0 u ≠ 0 := fun hv => hu (formGraph_zero_of_value_zero 0 u hv)
  exact (mul_pos hscalar (sq_pos_of_pos (norm_pos_iff.mpr hval))).trans_le
    (direction_slice_form_lower A hA a ha.le hell d hd r E k u hs)

/-- The zero-offset specialization of the affine-line sector bound. -/
theorem exists_positive_direction_slice (A : Field) (hA : BoundedField A) (a : ℝ)
    (ha : 0 < a) (hell : RealElliptic A a) (d : Index) (hd : d ≠ 0) (r : ℤ) (E : ℝ) :
    ∃ t : ℝ, ∀ u : formGraph 0, u ≠ 0 →
      (∀ n, (∑ i, d i * n i) ≠ r → mFourierCoeff (formGraphValue 0 u) n = 0) →
      0 < (inner ℂ u (complexFormPencil A hA E (fun j => (t : ℂ)*(d j : ℂ)) u)).re := by
  simpa using exists_positive_direction_slice_at_offset A hA a ha hell d hd r E 0

end PeriodicAcoustic
