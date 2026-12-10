import PeriodicAcoustic.Class37CirclePolynomialMomentum

/-! A uniform radial separation of an outer root supplies a strict
phase margin throughout the unit circle. -/

noncomputable section

open MeasureTheory Polynomial UnitAddTorus

namespace PeriodicAcoustic.Class37

attribute [local instance] circleHaarMeasureSpace
local instance rootPhaseCircleProbability : IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (IsProbabilityMeasure AddCircle.haarAddCircle)

/-- If an outer root has relative radial separation at least `δ`,
its doubled phase contribution on the unit circle is at most `1-δ/2`. -/
theorem twice_root_phase_le_of_relative_separation {z r : ℂ} (hz : ‖z‖ = 1) (hr : 1 < ‖r‖)
    {δ : ℝ} (hδ : 0 ≤ δ) (hsep : δ ≤ 1-‖r‖⁻¹) :
    2*(z/(z-r)).re ≤ 1-δ/2 := by
  have hzr : z ≠ r := fun he => (ne_of_lt hr) (hz.symm.trans (congrArg norm he))
  have hr₀ : 0 < ‖r‖ := zero_lt_one.trans hr
  have hδr : δ*‖r‖ ≤ ‖r‖-1 := by
    calc
      _ ≤ (1-‖r‖⁻¹)*‖r‖ := mul_le_mul_of_nonneg_right hsep hr₀.le
      _ = _ := by rw [sub_mul,one_mul,inv_mul_cancel₀ hr₀.ne']
  have hsmall : δ/2*(‖r‖+1) ≤ ‖r‖-1 := by
    calc
      _ = δ*((‖r‖+1)/2) := by ring
      _ ≤ δ*‖r‖ := mul_le_mul_of_nonneg_left (by linarith only [hr]) hδ
      _ ≤ _ := hδr
  have hdist : ‖z-r‖ ≤ ‖r‖+1 := by
    calc
      _ ≤ ‖z‖+‖r‖ := norm_sub_le _ _
      _ = _ := by rw [hz,add_comm]
  have hsquare : ‖z-r‖^2 ≤ (‖r‖+1)^2 :=
    pow_le_pow_left₀ (norm_nonneg _) hdist 2
  have hnum : (δ/2)*‖z-r‖^2 ≤ ‖r‖^2-‖z‖^2 := by
    calc
      _ ≤ (δ/2)*(‖r‖+1)^2 := mul_le_mul_of_nonneg_left hsquare (by positivity)
      _ = (δ/2*(‖r‖+1))*(‖r‖+1) := by ring
      _ ≤ (‖r‖-1)*(‖r‖+1) := mul_le_mul_of_nonneg_right hsmall (by positivity)
      _ = _ := by rw [hz]; ring
  have hden : 0 < ‖z-r‖^2 := sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hzr))
  have hratio : δ/2 ≤ (‖r‖^2-‖z‖^2)/‖z-r‖^2 := (le_div_iff₀ hden).mpr hnum
  have he := one_sub_two_re_div_sub z r hzr
  simp only [Complex.normSq_eq_norm_sq] at he
  rw [← he] at hratio
  linarith only [hratio]

/-- For an outer polynomial with at most two roots, evaluating at the
nearest unit-circle point detects the relative distance of either root.
The evaluation at zero is the exact normalization. -/
theorem norm_eval_at_root_direction_le_of_degree_two (roots : List ℂ)
    (hlen : roots.length ≤ 2) (hout : ∀ r ∈ roots, 1 < ‖r‖) {r : ℂ} (hr : r ∈ roots) :
    let p := linearFactorPolynomial roots
    ‖p.eval (r/(‖r‖ : ℂ))‖ ≤ 2*(1-‖r‖⁻¹)*‖p.eval 0‖ := by
  let z : ℂ := r/(‖r‖ : ℂ)
  let D := 1-‖r‖⁻¹
  have hr₁ := hout r hr
  have hr₀ : 0 < ‖r‖ := zero_lt_one.trans hr₁
  have hD : 0 ≤ D := sub_nonneg.mpr (inv_le_one_of_one_le₀ hr₁.le)
  have hz : ‖z‖ = 1 := by
    dsimp [z]
    rw [norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hr₀,div_self hr₀.ne']
  have hnear : ‖z-r‖ = D*‖r‖ := by
    have he : z-r = ((‖r‖⁻¹-1 : ℝ) : ℂ)*r := by
      simp only [z,Complex.ofReal_sub,Complex.ofReal_inv,Complex.ofReal_one]
      rw [div_eq_mul_inv]
      ring
    rw [he,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonpos (by linarith only [hD])]
    simp only [D,neg_sub]
  have hfar (s : ℂ) (hs : 1 < ‖s‖) : ‖z-s‖ ≤ 2*‖s‖ := by
    have hh := norm_sub_le z s
    rw [hz] at hh
    linarith only [hh,hs]
  change ‖(linearFactorPolynomial roots).eval z‖ ≤ 2*D*‖(linearFactorPolynomial roots).eval 0‖
  rcases roots with _ | ⟨r₁,tail⟩
  · exact (List.not_mem_nil hr).elim
  rcases tail with _ | ⟨r₂,tail⟩
  · have he : r = r₁ := List.mem_singleton.mp hr
    subst r₁
    simp only [linearFactorPolynomial,List.map_cons,List.map_nil,List.prod_cons,List.prod_nil,mul_one,
      eval_sub,eval_X,eval_C,zero_sub,norm_neg,hnear]
    nlinarith only [mul_nonneg hD hr₀.le]
  · have hnil : tail = [] := List.length_eq_zero_iff.mp (by simpa using hlen)
    subst tail
    have he : r = r₁ ∨ r = r₂ := by simpa using hr
    simp only [linearFactorPolynomial,List.map_cons,List.map_nil,List.prod_cons,List.prod_nil,mul_one,
      eval_mul,eval_sub,eval_X,eval_C,norm_mul,zero_sub,norm_neg]
    rcases he with h | h
    · subst r₁
      rw [hnear]
      exact (mul_le_mul_of_nonneg_left (hfar r₂ (hout r₂ (by simp))) (mul_nonneg hD hr₀.le)).trans_eq (by ring)
    · subst r₂
      rw [hnear]
      exact (mul_le_mul_of_nonneg_right (hfar r₁ (hout r₁ (by simp))) (mul_nonneg hD hr₀.le)).trans_eq (by ring)

/-- Positive upper and lower modulus bounds turn the preceding estimate
into a uniform root separation for every degree-two outer factor. -/
theorem relative_root_separation_of_degree_two (roots : List ℂ)
    (hlen : roots.length ≤ 2) (hout : ∀ r ∈ roots, 1 < ‖r‖)
    {a b : ℝ} (hb : 0 < b) (hlo : ∀ z : ℂ, ‖z‖ = 1 → a ≤ ‖(linearFactorPolynomial roots).eval z‖)
    (hhi : ‖(linearFactorPolynomial roots).eval 0‖ ≤ b) {r : ℂ} (hr : r ∈ roots) :
    a/(2*b) ≤ 1-‖r‖⁻¹ := by
  have hr₀ : 0 < ‖r‖ := zero_lt_one.trans (hout r hr)
  have hz : ‖r/(‖r‖ : ℂ)‖ = 1 := by
    rw [norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hr₀,div_self hr₀.ne']
  have hD : 0 ≤ 1-‖r‖⁻¹ := sub_nonneg.mpr (inv_le_one_of_one_le₀ (hout r hr).le)
  apply (div_le_iff₀ (by positivity : 0 < 2*b)).mpr
  calc
    _ ≤ _ := (hlo _ hz).trans (norm_eval_at_root_direction_le_of_degree_two roots hlen hout hr)
    _ ≤ 2*(1-‖r‖⁻¹)*b := mul_le_mul_of_nonneg_left hhi (by positivity)
    _ = _ := by ring

/-- For the positive normalized factor of a degree-two profile, the
relative root separation depends only on the physical floor and cap. -/
theorem relative_root_separation_of_normalized_degree_two (roots : List ℂ)
    (hlen : roots.length ≤ 2) (hout : ∀ r ∈ roots, 1 < ‖r‖)
    {a A c : ℝ} (ha : 0 < a) (hA : 0 < A) (hc : 0 < c)
    (hbound : ∀ t : UnitAddCircle,
      a ≤ c*‖circlePolynomialValue (linearFactorPolynomial roots) t‖^2 ∧
        c*‖circlePolynomialValue (linearFactorPolynomial roots) t‖^2 ≤ A)
    {r : ℂ} (hr : r ∈ roots) :
    Real.sqrt (a/A)/2 ≤ 1-‖r‖⁻¹ := by
  let p := linearFactorPolynomial roots
  have hlow (z : ℂ) (hz : ‖z‖ = 1) : Real.sqrt (a/c) ≤ ‖p.eval z‖ := by
    obtain ⟨t,rfl⟩ := exists_fourier_one_eq hz
    have ht : a ≤ c*‖p.eval (fourier 1 t)‖^2 := (hbound t).1
    exact Real.sqrt_le_iff.mpr ⟨norm_nonneg _,(div_le_iff₀ hc).mpr (ht.trans_eq (mul_comm _ _))⟩
  have hz : ‖p.eval 0‖^2 ≤ ∫ t, ‖circlePolynomialValue p t‖^2 := by
    rw [circlePolynomial_mass_sum,← coeff_zero_eq_eval_zero]
    by_cases h : (0 : ℕ) ∈ p.support
    · exact Finset.single_le_sum (fun i _ => sq_nonneg ‖p.coeff i‖) h
    · rw [notMem_support_iff.mp h,norm_zero,zero_pow (by decide : 2 ≠ 0)]
      exact Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hmass : (∫ t, ‖circlePolynomialValue p t‖^2) ≤ A/c := by
    have hi : Integrable (fun t => ‖circlePolynomialValue p t‖^2) :=
      ((circlePolynomialValue_continuous p).norm.pow 2).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    have hm := integral_mono hi (integrable_const (μ := volume) (A/c)) (fun t =>
      (le_div_iff₀ hc).mpr (by simpa only [mul_comm] using (hbound t).2))
    simpa using hm
  have hhigh : ‖p.eval 0‖ ≤ Real.sqrt (A/c) := Real.le_sqrt_of_sq_le (hz.trans hmass)
  have hnorm := relative_root_separation_of_degree_two roots hlen hout
    (Real.sqrt_pos_of_pos (div_pos hA hc)) hlow hhigh hr
  have he : Real.sqrt (a/c)/(2*Real.sqrt (A/c)) = Real.sqrt (a/A)/2 := by
    rw [Real.sqrt_div ha.le c,Real.sqrt_div hA.le c,Real.sqrt_div ha.le A]
    field_simp [(Real.sqrt_pos_of_pos hc).ne',(Real.sqrt_pos_of_pos hA).ne']
  rwa [he] at hnorm

end PeriodicAcoustic.Class37
