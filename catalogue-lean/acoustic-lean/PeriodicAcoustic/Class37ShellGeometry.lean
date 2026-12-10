import PeriodicAcoustic.Class43EllipseCounting

/-! Area bounds for intersections of planar quadratic energy shells.
The bounds distinguish fixed-width high-energy decay from the uniform
bound used when summing many Fourier shifts. -/

noncomputable section

open Filter MeasureTheory Set
open scoped ENNReal Topology

namespace PeriodicAcoustic.Class37

open Class43

/-- The one-dimensional slice of a squared-radius window. -/
def squaredBand (e L : ℝ) : Set ℝ := {y | |y ^ 2 - e| ≤ L}

private def sliceWidth (e L : ℝ) : ℝ :=
  2 * (Real.sqrt (e + L) - Real.sqrt (e - L))

/-- Both signs contribute the length of a square-root interval. This
upper bound also applies if the band is empty below zero. -/
theorem volume_squaredBand_le (e : ℝ) {L : ℝ} (hL : 0 ≤ L) :
    volume (squaredBand e L) ≤ ENNReal.ofReal (sliceWidth e L) := by
  let a := Real.sqrt (e-L)
  let b := Real.sqrt (e+L)
  have hab : a ≤ b := Real.sqrt_le_sqrt (by linarith)
  have hsub : squaredBand e L ⊆ Icc a b ∪ Icc (-b) (-a) := by
    intro y hy
    change |y^2-e| ≤ L at hy
    have hy' := abs_le.mp hy
    have hlow : a ≤ |y| := (Real.sqrt_le_left (abs_nonneg _)).mpr (by rw [sq_abs]; linarith)
    have hupp : |y| ≤ b := Real.abs_le_sqrt (by linarith)
    by_cases h : 0 ≤ y
    · exact Or.inl ⟨by simpa [abs_of_nonneg h] using hlow, by simpa [abs_of_nonneg h] using hupp⟩
    · rw [abs_of_neg (lt_of_not_ge h)] at hlow hupp
      exact Or.inr ⟨by linarith only [hupp],by linarith only [hlow]⟩
  refine (measure_mono hsub).trans ((measure_union_le _ _).trans_eq ?_)
  rw [Real.volume_Icc,Real.volume_Icc,← ENNReal.ofReal_add (sub_nonneg.mpr hab) (by linarith)]
  congr 1
  unfold sliceWidth a b
  ring

private theorem sliceWidth_le_uniform (e : ℝ) {L : ℝ} (hL : 0 ≤ L) :
    sliceWidth e L ≤ 2 * Real.sqrt (2 * L) := by
  let a := Real.sqrt (e-L)
  let b := Real.sqrt (e+L)
  have hs : 0 ≤ 2*L := by positivity
  have hab : a ≤ b := Real.sqrt_le_sqrt (by linarith)
  have ha : 0 ≤ a := Real.sqrt_nonneg _
  have hb : 0 ≤ b := Real.sqrt_nonneg _
  have ha₂ : a^2 = max (e-L) 0 := Real.sq_sqrt'
  have hb₂ : b^2 = max (e+L) 0 := Real.sq_sqrt'
  have hdiff : b^2-a^2 ≤ 2*L := by
    rw [ha₂,hb₂]
    have h₁ : e+L ≤ max (e-L) 0 + 2*L := by
      have h := le_max_left (e-L) 0
      linarith
    have h₂ : 0 ≤ max (e-L) 0 + 2*L := by positivity
    linarith only [max_le h₁ h₂]
  have hsq : (b-a)^2 ≤ 2*L := by
    have hp := mul_nonneg (sub_nonneg.mpr hab) ha
    nlinarith only [hdiff,hp]
  change 2*(b-a) ≤ 2*Real.sqrt (2*L)
  exact mul_le_mul_of_nonneg_left (Real.le_sqrt_of_sq_le hsq) (by norm_num)

private theorem sliceWidth_le_of_lower {e L t : ℝ} (hL : 0 ≤ L) (ht : 0 < t)
    (he : t ≤ e-L) : sliceWidth e L ≤ 2*L / Real.sqrt t := by
  let a := Real.sqrt (e-L)
  let b := Real.sqrt (e+L)
  have hab : a ≤ b := Real.sqrt_le_sqrt (by linarith)
  have ha : Real.sqrt t ≤ a := Real.sqrt_le_sqrt he
  have ha₂ : a^2 = e-L := Real.sq_sqrt (ht.le.trans he)
  have hb₂ : b^2 = e+L := Real.sq_sqrt (by linarith)
  have hp := mul_le_mul_of_nonneg_right (show 2*Real.sqrt t ≤ b+a by linarith) (sub_nonneg.mpr hab)
  change 2*(b-a) ≤ 2*L/Real.sqrt t
  apply (le_div_iff₀ (Real.sqrt_pos.2 ht)).mpr
  nlinarith only [hp,ha₂,hb₂]

/-- Overlap of two squared-radius bands when the displacement is along
the first coordinate and has length `r`. -/
def axisAnnularOverlap (e L r : ℝ) : Set (ℝ × ℝ) :=
  {x | |x.1^2 + x.2^2 - e| ≤ L ∧ |(x.1+r)^2 + x.2^2 - e| ≤ L}

theorem axisAnnularOverlap_measurable (e L r : ℝ) : MeasurableSet (axisAnnularOverlap e L r) := by
  have h₁ : Continuous fun x : ℝ × ℝ => |x.1^2 + x.2^2-e| := by fun_prop
  have h₂ : Continuous fun x : ℝ × ℝ => |(x.1+r)^2 + x.2^2-e| := by fun_prop
  exact (isClosed_le h₁ continuous_const).measurableSet.inter
    (isClosed_le h₂ continuous_const).measurableSet

private def overlapAbscissae (L r : ℝ) : Set ℝ := Icc (-r/2-L/r) (-r/2+L/r)

private theorem mem_overlapAbscissae {e L r : ℝ} (hr : 0 < r) {x : ℝ × ℝ}
    (hx : x ∈ axisAnnularOverlap e L r) : x.1 ∈ overlapAbscissae L r := by
  have h₁ := abs_le.mp hx.1
  have h₂ := abs_le.mp hx.2
  have hl : -(2*L) ≤ 2*r*x.1+r^2 := by nlinarith only [h₁.2,h₂.1]
  have hu : 2*r*x.1+r^2 ≤ 2*L := by nlinarith only [h₁.1,h₂.2]
  have hdiv : (L/r)*r = L := div_mul_cancel₀ _ hr.ne'
  change -r/2-L/r ≤ x.1 ∧ x.1 ≤ -r/2+L/r
  constructor
  · apply le_of_mul_le_mul_right ?_ hr
    nlinarith only [hl,hdiv]
  · apply le_of_mul_le_mul_right ?_ hr
    nlinarith only [hu,hdiv]

private theorem abs_le_of_mem_overlapAbscissae {L r s : ℝ} (hr : 0 < r)
    (hs : s ∈ overlapAbscissae L r) : |s| ≤ r/2+L/r := by
  change -r/2-L/r ≤ s ∧ s ≤ -r/2+L/r at hs
  exact abs_le.mpr ⟨by linarith only [hs.1], by linarith only [hs.2,hr]⟩

/-- Fubini reduces area to the uniform bound for a one-dimensional
slice on the short horizontal interval. -/
theorem volume_axisAnnularOverlap_le_of_sliceBound (e : ℝ) {L r W : ℝ} (hr : 0 < r)
    (hL : 0 ≤ L)
    (hwidth : ∀ s ∈ overlapAbscissae L r, sliceWidth (e-s^2) L ≤ W) :
    volume (axisAnnularOverlap e L r) ≤ ENNReal.ofReal ((2*L/r)*W) := by
  let I := overlapAbscissae L r
  let K := axisAnnularOverlap e L r
  have hI : MeasurableSet I := measurableSet_Icc
  have hK := axisAnnularOverlap_measurable e L r
  have hs (s : ℝ) : volume (Prod.mk s ⁻¹' K) ≤ I.indicator (fun _ => ENNReal.ofReal W) s := by
    by_cases h : s ∈ I
    · rw [indicator_of_mem h]
      have hincl : Prod.mk s ⁻¹' K ⊆ squaredBand (e-s^2) L := by
        intro y hy
        change |y^2-(e-s^2)| ≤ L
        have H : y^2-(e-s^2) = s^2+y^2-e := by ring
        rw [H]
        exact hy.1
      exact (measure_mono hincl).trans ((volume_squaredBand_le _ hL).trans (ENNReal.ofReal_le_ofReal (hwidth s h)))
    · have hempty : Prod.mk s ⁻¹' K = ∅ := by
        apply Set.eq_empty_iff_forall_notMem.mpr
        intro y hy
        exact h (mem_overlapAbscissae hr (x := (s,y)) hy)
      rw [hempty,measure_empty,indicator_of_notMem h]
  change (volume.prod volume) K ≤ _
  rw [Measure.prod_apply hK]
  refine (lintegral_mono hs).trans_eq ?_
  rw [lintegral_indicator hI,lintegral_const,Measure.restrict_apply MeasurableSet.univ,univ_inter]
  have hV : volume I = ENNReal.ofReal (2*L/r) := by
    simp only [I,overlapAbscissae,Real.volume_Icc]
    congr 1
    ring
  rw [hV,mul_comm,← ENNReal.ofReal_mul (by positivity : 0 ≤ 2*L/r)]

/-- Uniform bound of order `L^(3/2)/r` at every energy. -/
theorem volume_axisAnnularOverlap_le (e : ℝ) {L r : ℝ} (hr : 0 < r) (hL : 0 ≤ L) :
    volume (axisAnnularOverlap e L r) ≤ ENNReal.ofReal (4*L*Real.sqrt (2*L)/r) := by
  have h := volume_axisAnnularOverlap_le_of_sliceBound e hr hL (fun s _ => sliceWidth_le_uniform (e-s^2) hL)
  convert h using 2
  ring

/-- For fixed shift and width this sharper bound has decay `e^(-1/2)`. -/
theorem volume_axisAnnularOverlap_le_high {e L r : ℝ} (hr : 0 < r) (hL : 0 ≤ L)
    (he : 0 < e) (hcut : 2*(L+(r/2+L/r)^2) ≤ e) :
    volume (axisAnnularOverlap e L r) ≤ ENNReal.ofReal (4*L^2/(r*Real.sqrt (e/2))) := by
  have ht : 0 < e/2 := by positivity
  have h := volume_axisAnnularOverlap_le_of_sliceBound e hr hL fun s hs => by
      apply sliceWidth_le_of_lower hL ht
      have hAbs := abs_le_of_mem_overlapAbscissae hr hs
      have hn : 0 ≤ r/2+L/r := by positivity
      have hSq := pow_le_pow_left₀ (abs_nonneg s) hAbs 2
      rw [sq_abs] at hSq
      linarith only [hSq,hcut]
  convert h using 2
  ring

end PeriodicAcoustic.Class37
