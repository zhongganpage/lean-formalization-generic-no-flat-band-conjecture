import PeriodicAcoustic.Class43PeriodicShear

/-! A closed transverse shear rotates the first axial harmonic coefficient.
The winding family realizes arbitrary contrast on an axial slice. -/

noncomputable section

open Set UnitAddTorus
open scoped ContDiff ComplexConjugate

namespace PeriodicAcoustic.Class35

open Class43

/-- The real axial harmonic of order `m` with transverse mean and coefficient. -/
def axialHarmonicProfile (m : ℤ) (a : TransverseCell → ℝ) (β : TransverseCell → ℂ) (x : Cell) : ℝ :=
  a (transversePoint x) + 2 * (β (transversePoint x) * fourier m (x 0)).re

private def axialPoint (t : UnitAddCircle) (y : TransverseCell) : Cell := Fin.cases t y

private theorem axialPoint_continuous (t : UnitAddCircle) : Continuous (axialPoint t) :=
  continuous_pi fun i => Fin.cases (motive := fun i => Continuous fun y => axialPoint t y i)
    continuous_const (fun j => continuous_apply j) i

private theorem shearValue_eq {ψ : Cell → ℝ} (hp : TransverseFunction ψ) (x : Cell) :
    ψ (axialPoint 0 (transversePoint x)) = ψ x := by
  apply hp
  intro i hi
  rcases Fin.eq_zero_or_eq_succ i with h | ⟨j,rfl⟩
  · exact (hi h).elim
  · rfl

private theorem character_add (n : ℤ) (s t : UnitAddCircle) :
    fourier n (s+t) = fourier n s * fourier n t := by
  simp only [fourier_apply,smul_add,AddCircle.toCircle_add,Circle.coe_mul]

private theorem character_norm (n : ℤ) (t : UnitAddCircle) : ‖fourier n t‖ = 1 := by
  rw [fourier_apply,Circle.norm_coe]

/-- Rotation of the harmonic coefficient by the transverse displacement. -/
def transportedHarmonicCoefficient (m : ℤ) (ψ : Cell → ℝ) (β : TransverseCell → ℂ) :
    TransverseCell → ℂ :=
  fun y => β y * fourier m (ψ (axialPoint 0 y) : UnitAddCircle)

@[simp] theorem transportedHarmonicCoefficient_norm (m : ℤ) (ψ : Cell → ℝ)
    (β : TransverseCell → ℂ) (y : TransverseCell) :
    ‖transportedHarmonicCoefficient m ψ β y‖ = ‖β y‖ := by
  rw [transportedHarmonicCoefficient,norm_mul,character_norm,mul_one]

theorem transportedHarmonicCoefficient_continuous (m : ℤ) {ψ : Cell → ℝ}
    {β : TransverseCell → ℂ} (hψ : Continuous ψ) (hβ : Continuous β) :
    Continuous (transportedHarmonicCoefficient m ψ β) :=
  hβ.mul ((fourier m).continuous.comp ((AddCircle.continuous_mk' 1).comp
    (hψ.comp (axialPoint_continuous 0))))

/-- The transported profile has the same order and the same mean. -/
theorem transportedAxialProfile_axialHarmonicProfile {ψ : Cell → ℝ} (hp : TransverseFunction ψ)
    (m : ℤ) (a : TransverseCell → ℝ) (β : TransverseCell → ℂ) :
    transportedAxialProfile (axialHarmonicProfile m a β) ψ =
      axialHarmonicProfile m a (transportedHarmonicCoefficient m ψ β) := by
  have htrans : TransverseFunction transversePoint := by
    intro x y hy
    exact funext fun j => hy j.succ (Fin.succ_ne_zero j)
  funext x
  have ht := transverse_shear_eq htrans ψ x
  have hax : displacementMap (shearDisplacement ψ) x 0 = x 0 + (ψ x : UnitAddCircle) := by
    simp [displacementMap,shearDisplacement,torusProjection]
  simp only [transportedAxialProfile,Function.comp_apply,axialHarmonicProfile,ht,hax,
    character_add,transportedHarmonicCoefficient,shearValue_eq hp]
  have hmul : β (transversePoint x) * (fourier m (x 0) * fourier m (ψ x : UnitAddCircle)) =
      β (transversePoint x) * fourier m (ψ x : UnitAddCircle) * fourier m (x 0) := by ac_rfl
  rw [hmul]

abbrev transportedFirstHarmonicCoefficient := transportedHarmonicCoefficient 1

@[simp] theorem transportedFirstHarmonicCoefficient_norm (ψ : Cell → ℝ)
    (β : TransverseCell → ℂ) (y : TransverseCell) :
    ‖transportedFirstHarmonicCoefficient ψ β y‖ = ‖β y‖ :=
  transportedHarmonicCoefficient_norm 1 ψ β y

theorem transportedFirstHarmonicCoefficient_continuous {ψ : Cell → ℝ}
    {β : TransverseCell → ℂ} (hψ : Continuous ψ) (hβ : Continuous β) :
    Continuous (transportedFirstHarmonicCoefficient ψ β) :=
  transportedHarmonicCoefficient_continuous 1 hψ hβ

theorem transportedFirstHarmonicCoefficient_continuous_of_smooth {ψ : Cell → ℝ}
    {β : TransverseCell → ℂ} (hψ : ContDiff ℝ ∞ (ψ ∘ torusProjection)) (hβ : Continuous β) :
    Continuous (transportedFirstHarmonicCoefficient ψ β) :=
  transportedFirstHarmonicCoefficient_continuous
    (torusProjection_quotient.continuous_iff.mpr hψ.continuous) hβ

/-- The transported literal first harmonic has the same mean. -/
theorem transportedAxialProfile_firstHarmonicProfile {ψ : Cell → ℝ} (hp : TransverseFunction ψ)
    (a : TransverseCell → ℝ) (β : TransverseCell → ℂ) :
    transportedAxialProfile (axialHarmonicProfile 1 a β) ψ =
      axialHarmonicProfile 1 a (transportedFirstHarmonicCoefficient ψ β) :=
  transportedAxialProfile_axialHarmonicProfile hp 1 a β

/-- Both endpoints of the pointwise axial contrast are preserved under the rotation. -/
theorem transportedFirstHarmonicCoefficient_contrast (ψ : Cell → ℝ)
    (a : TransverseCell → ℝ) (β : TransverseCell → ℂ) (y : TransverseCell) :
    a y - 2*‖transportedFirstHarmonicCoefficient ψ β y‖ = a y - 2*‖β y‖ ∧
      a y + 2*‖transportedFirstHarmonicCoefficient ψ β y‖ = a y + 2*‖β y‖ := by
  simp

/-- The no-flat window transfers exactly to the closed-slope field. -/
theorem closedSlopeField_firstHarmonic_noFlatOn_iff
    (a : TransverseCell → ℝ) (β : TransverseCell → ℂ)
    (G : TransverseCell → Fin 2 → Fin 2 → ℝ) (c : Fin 2 → ℝ)
    {ψ : Cell → ℝ} (hp : TransverseFunction ψ) (hψ : ContDiff ℝ ∞ (ψ ∘ torusProjection))
    (I : Set ℝ) :
    NoFlatOn (closedSlopeField (axialHarmonicProfile 1 a β) G c ψ) I ↔
      NoFlatOn (stationaryField (axialHarmonicProfile 1 a (transportedFirstHarmonicCoefficient ψ β)) G c) I := by
  rw [closedSlopeField_noFlatOn_iff _ G c hp hψ,transportedAxialProfile_firstHarmonicProfile hp]

/-- The example with winding frequency `N` in the first transverse coordinate. -/
def windingProfile (a₁ : TransverseCell → ℝ) (r : ℝ) (N : ℤ) (x : Cell) : ℝ :=
  a₁ (transversePoint x) * ‖1 + (r : ℂ) * fourier 1 (x 0 + N • transversePoint x 0)‖^2

def windingCoefficient (a₁ : TransverseCell → ℝ) (r : ℝ) (N : ℤ) (y : TransverseCell) : ℂ :=
  ((r*a₁ y : ℝ) : ℂ)*fourier N (y 0)

theorem windingCoefficient_continuous {a₁ : TransverseCell → ℝ} (h : Continuous a₁) (r : ℝ) (N : ℤ) :
    Continuous (windingCoefficient a₁ r N) :=
  (Complex.continuous_ofReal.comp (continuous_const.mul h)).mul
    ((fourier N).continuous.comp (continuous_apply 0))

theorem windingCoefficient_norm (a₁ : TransverseCell → ℝ) (r : ℝ) (N : ℤ) (y : TransverseCell) :
    ‖windingCoefficient a₁ r N y‖ = |r*a₁ y| := by
  rw [windingCoefficient,norm_mul,character_norm,mul_one,Complex.norm_real,Real.norm_eq_abs]

private theorem norm_sq_one_add_real_mul_of_unit (r : ℝ) (z : ℂ) (hz : ‖z‖ = 1) :
    ‖1 + (r : ℂ)*z‖^2 = 1+r^2+2*r*z.re := by
  rw [Complex.sq_norm,Complex.normSq_add,map_one,← Complex.sq_norm ((r : ℂ)*z),
    norm_mul,hz,mul_one,Complex.norm_real,Real.norm_eq_abs,sq_abs,one_mul,map_mul,Complex.conj_ofReal]
  simp only [Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,Complex.conj_re,zero_mul,sub_zero]
  ring

/-- The winding formula has exactly the claimed mean and first harmonic. -/
theorem windingProfile_eq_firstHarmonicProfile (a₁ : TransverseCell → ℝ) (r : ℝ) (N : ℤ) :
    windingProfile a₁ r N = axialHarmonicProfile 1 (fun y => (1+r^2)*a₁ y) (windingCoefficient a₁ r N) := by
  funext x
  have hshift : fourier 1 (N • transversePoint x 0) = fourier N (transversePoint x 0) := by
    rw [fourier_apply,fourier_apply,one_zsmul]
  unfold windingProfile axialHarmonicProfile
  rw [norm_sq_one_add_real_mul_of_unit _ _ (character_norm _ _),character_add,hshift]
  simp only [windingCoefficient,Complex.ofReal_mul]
  rw [show (r : ℂ) * (a₁ (transversePoint x) : ℂ) * fourier N (transversePoint x 0) *
        fourier 1 (x 0) =
      ((r*a₁ (transversePoint x) : ℝ) : ℂ) *
        (fourier 1 (x 0)*fourier N (transversePoint x 0)) by push_cast; ac_rfl]
  simp only [Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero]
  ring

/-- Positive margin for each transverse slice, with the exact dependence on the amplitude. -/
theorem windingProfile_margin (a₁ : TransverseCell → ℝ) {r : ℝ} (hr : 0 ≤ r)
    (N : ℤ) (y : TransverseCell) (hy : 0 ≤ a₁ y) :
    (1+r^2)*a₁ y - 2*‖windingCoefficient a₁ r N y‖ = (1-r)^2*a₁ y := by
  rw [windingCoefficient_norm,abs_of_nonneg (mul_nonneg hr hy)]
  ring

private theorem character_half : fourier 1 ((1/2 : ℝ) : UnitAddCircle) = -1 := by
  simpa only [zero_add,fourier_eval_zero,Int.cast_one,div_one,one_mul] using
    fourier_add_half_inv_index (n := 1) (T := 1) one_ne_zero zero_lt_one (0 : UnitAddCircle)

/-- The quoted upper and lower values are attained on each transverse slice. -/
theorem windingProfile_axial_extrema (a₁ : TransverseCell → ℝ) {r : ℝ} (hr : 0 ≤ r)
    (N : ℤ) (y : TransverseCell) (hy : 0 ≤ a₁ y) :
    let U := Set.range fun t : UnitAddCircle => windingProfile a₁ r N (axialPoint t y)
    IsLeast U ((1-r)^2*a₁ y) ∧ IsGreatest U ((1+r)^2*a₁ y) := by
  have hnorm (t : UnitAddCircle) : windingProfile a₁ r N (axialPoint t y) =
      a₁ y * (1+r^2+2*r*(fourier 1 (t + N • y 0)).re) := by
    change a₁ y * ‖1 + (r : ℂ) * fourier 1 (t + N • y 0)‖^2 = _
    rw [norm_sq_one_add_real_mul_of_unit _ _ (character_norm _ _)]
  have hl (t : UnitAddCircle) : (1-r)^2*a₁ y ≤ windingProfile a₁ r N (axialPoint t y) := by
    have hh := abs_le.mp ((Complex.abs_re_le_norm _).trans_eq (character_norm 1 (t + N • y 0)))
    rw [hnorm]
    have hm := mul_le_mul_of_nonneg_left hh.1 (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) hr)
    have hq := mul_le_mul_of_nonneg_left hm hy
    nlinarith only [hq]
  have hu (t : UnitAddCircle) : windingProfile a₁ r N (axialPoint t y) ≤ (1+r)^2*a₁ y := by
    have hh := abs_le.mp ((Complex.abs_re_le_norm _).trans_eq (character_norm 1 (t + N • y 0)))
    rw [hnorm]
    have hm := mul_le_mul_of_nonneg_left hh.2 (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) hr)
    have hq := mul_le_mul_of_nonneg_left hm hy
    nlinarith only [hq]
  refine ⟨⟨?_,?_⟩,⟨?_,?_⟩⟩
  · refine ⟨((1/2 : ℝ) : UnitAddCircle) - N • y 0,?_⟩
    change windingProfile a₁ r N (axialPoint _ y) = _
    rw [hnorm,sub_add_cancel,character_half,Complex.neg_re,Complex.one_re]
    ring
  · rintro _ ⟨t,rfl⟩
    exact hl t
  · refine ⟨-(N • y 0),?_⟩
    change windingProfile a₁ r N (axialPoint _ y) = _
    rw [hnorm,neg_add_cancel,fourier_eval_zero,Complex.one_re]
    ring
  · rintro _ ⟨t,rfl⟩
    exact hu t

/-- For each slice the ratio of the maximum to the minimum is the stated contrast. -/
theorem windingProfile_axial_contrast (a₁ : TransverseCell → ℝ) {r : ℝ}
    (hr : 0 ≤ r) (hr₁ : r < 1) (N : ℤ) (y : TransverseCell) (hy : 0 < a₁ y) :
    let U := Set.range fun t : UnitAddCircle => windingProfile a₁ r N (axialPoint t y)
    0 < sInf U ∧ sSup U / sInf U = ((1+r)/(1-r))^2 := by
  dsimp only
  obtain ⟨hl,hu⟩ := windingProfile_axial_extrema a₁ hr N y hy.le
  rw [hl.csInf_eq,hu.csSup_eq]
  refine ⟨mul_pos (sq_pos_of_pos (sub_pos.mpr hr₁)) hy,?_⟩
  rw [mul_div_mul_right _ _ hy.ne',div_pow]

/-- The winding examples realize ratios above every fixed upper bound. -/
theorem exists_windingProfile_parameter_contrast_gt (B : ℝ) :
    ∃ r : ℝ, 0 < r ∧ r < 1 ∧ B < ((1+r)/(1-r))^2 := by
  let t : ℝ := max 2 (B+2)
  have ht : 1 < t := lt_of_lt_of_le (by norm_num) (le_max_left _ _)
  have hBt : B < t := lt_of_lt_of_le (by linarith) (le_max_right _ _)
  let r := (t-1)/(t+1)
  have hden : 0 < t+1 := by linarith
  have hr : 0 < r := div_pos (sub_pos.mpr ht) hden
  have hr₁ : r < 1 := (div_lt_one hden).mpr (by linarith)
  have he : (1+r)/(1-r) = t := by
    apply (div_eq_iff (sub_ne_zero.mpr hr₁.ne')).mpr
    dsimp only [r]
    field_simp
    ring
  refine ⟨r,hr,hr₁,?_⟩
  rw [he]
  exact hBt.trans (by nlinarith [sq_nonneg (t-1)])

end PeriodicAcoustic.Class35
