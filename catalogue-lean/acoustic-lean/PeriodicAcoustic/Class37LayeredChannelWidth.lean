import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Analysis.Real.Sqrt

/-! One-dimensional width estimates for the layered channel with parameter
\(q^2\). They are valid for each sorted eigenvalue of every finite section. -/

noncomputable section

open MeasureTheory Set
open scoped ENNReal

namespace PeriodicAcoustic.Class37

/-- The open energy-window incidence set on one unfolded channel. -/
def squareChannelBad (f : ℝ → ℝ) (E g : ℝ) : Set ℝ :=
  {q | |f (q^2)-E| < g}

private theorem volume_le_twice_of_same_sign_edist (A : Set ℝ) (L : ℝ) (hL : 0 ≤ L)
    (h : ∀ x ∈ A, ∀ y ∈ A, 0 ≤ x*y → |x-y| ≤ L) :
    volume A ≤ ENNReal.ofReal (2*L) := by
  let A₀ := A ∩ Iic 0
  let A₁ := A ∩ Ici 0
  have hcover : A ⊆ A₀ ∪ A₁ := by
    intro x hx
    rcases le_total x 0 with h | h
    · exact Or.inl ⟨hx,h⟩
    · exact Or.inr ⟨hx,h⟩
  have hb₀ : volume A₀ ≤ ENNReal.ofReal L := by
    refine (Real.volume_le_diam A₀).trans (Metric.ediam_le_iff.mpr ?_)
    rintro x ⟨hx,hx₀⟩ y ⟨hy,hy₀⟩
    rw [edist_dist,Real.dist_eq]
    exact ENNReal.ofReal_le_ofReal (h x hx y hy (mul_nonneg_of_nonpos_of_nonpos hx₀ hy₀))
  have hb₁ : volume A₁ ≤ ENNReal.ofReal L := by
    refine (Real.volume_le_diam A₁).trans (Metric.ediam_le_iff.mpr ?_)
    rintro x ⟨hx,hx₀⟩ y ⟨hy,hy₀⟩
    rw [edist_dist,Real.dist_eq]
    exact ENNReal.ofReal_le_ofReal (h x hx y hy (mul_nonneg hx₀ hy₀))
  calc
    volume A ≤ volume (A₀ ∪ A₁) := measure_mono hcover
    _ ≤ volume A₀+volume A₁ := measure_union_le _ _
    _ ≤ ENNReal.ofReal L+ENNReal.ofReal L := add_le_add hb₀ hb₁
    _ = ENNReal.ofReal (2*L) := by rw [← ENNReal.ofReal_add hL hL,two_mul]

private theorem abs_sq_sub_of_squareChannelBad (f : ℝ → ℝ) {a E g : ℝ} (ha : 0 < a)
    (hlo : ∀ s t : ℝ, 0 ≤ s → s ≤ t → a*(t-s) ≤ f t-f s)
    {q r : ℝ} (hq : q ∈ squareChannelBad f E g) (hr : r ∈ squareChannelBad f E g) :
    |q^2-r^2| ≤ 2*g/a := by
  change |f (q^2)-E| < g at hq
  change |f (r^2)-E| < g at hr
  have hq' := abs_lt.mp hq
  have hr' := abs_lt.mp hr
  apply (le_div_iff₀ ha).mpr
  rcases le_total (q^2) (r^2) with h | h
  · rw [abs_of_nonpos (sub_nonpos.mpr h)]
    have hs := hlo (q^2) (r^2) (sq_nonneg _) h
    nlinarith
  · rw [abs_of_nonneg (sub_nonneg.mpr h)]
    have hs := hlo (r^2) (q^2) (sq_nonneg _) h
    nlinarith

private theorem abs_sq_sub_eq_of_mul_nonneg {q r : ℝ} (h : 0 ≤ q*r) :
    |q^2-r^2| = |q-r| * (|q|+|r|) := by
  rw [show q^2-r^2 = (q-r)*(q+r) by ring,abs_mul]
  congr 1
  rcases mul_nonneg_iff.mp h with ⟨h₁,h₂⟩ | ⟨h₁,h₂⟩
  · rw [abs_of_nonneg h₁,abs_of_nonneg h₂,abs_of_nonneg (add_nonneg h₁ h₂)]
  · rw [abs_of_nonpos h₁,abs_of_nonpos h₂,abs_of_nonpos (add_nonpos h₁ h₂),neg_add]

/-- The unfolded channel has length at most \(2\sqrt{2g/a}\), even
without assuming measurability of the scalar eigenvalue function. -/
theorem volume_squareChannelBad_le_sqrt
    (f : ℝ → ℝ) {a E g : ℝ} (ha : 0 < a) (hg : 0 ≤ g)
    (hlo : ∀ s t : ℝ, 0 ≤ s → s ≤ t → a*(t-s) ≤ f t-f s) :
    volume (squareChannelBad f E g) ≤ ENNReal.ofReal (2*Real.sqrt (2*g/a)) := by
  refine volume_le_twice_of_same_sign_edist _ _ (Real.sqrt_nonneg _) ?_
  intro q hq r hr hqr
  have hD := abs_sq_sub_of_squareChannelBad f ha hlo hq hr
  rw [abs_sq_sub_eq_of_mul_nonneg hqr] at hD
  have ht := mul_le_mul_of_nonneg_left (abs_sub q r) (abs_nonneg (q-r))
  apply (sq_le_sq₀ (abs_nonneg _) (Real.sqrt_nonneg _)).mp
  rw [Real.sq_sqrt (div_nonneg (by positivity) ha.le),pow_two]
  exact ht.trans hD

/-- A channel whose comparison energy already exceeds \(E+L+g\) is
empty, where \(L\) bounds the perturbation at \(q=0\). -/
theorem squareChannelBad_eq_empty_of_above
    (f : ℝ → ℝ) {a E g μ L : ℝ} (ha : 0 < a)
    (hlo : ∀ s t : ℝ, 0 ≤ s → s ≤ t → a*(t-s) ≤ f t-f s)
    (hbase : |f 0-μ| ≤ L) (hμ : E+L+g ≤ μ) :
    squareChannelBad f E g = ∅ := by
  apply eq_empty_iff_forall_notMem.mpr
  intro q hq
  have hb := (abs_le.mp hbase).1
  have hh := hlo 0 (q^2) le_rfl (sq_nonneg _)
  change |f (q^2)-E| < g at hq
  have hq' := (abs_lt.mp hq).2
  nlinarith [mul_nonneg ha.le (sq_nonneg q)]

/-- When the comparison energy is below \(E-2(L+g)\), every resonant
point has \(|q|\) bounded below. The resulting width has the stronger
\(g/\sqrt{E-\mu}\) decay used when unfolding the free labels. -/
theorem volume_squareChannelBad_le_div_sqrt_of_below
    (f : ℝ → ℝ) {a b E g μ L : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hg : 0 < g) (hL : 0 ≤ L)
    (hlo : ∀ s t : ℝ, 0 ≤ s → s ≤ t → a*(t-s) ≤ f t-f s)
    (hhi : ∀ t : ℝ, 0 ≤ t → f t-f 0 ≤ b*t)
    (hbase : |f 0-μ| ≤ L) (hμ : μ ≤ E-2*(L+g)) :
    volume (squareChannelBad f E g) ≤
      ENNReal.ofReal (2*(g/(a*Real.sqrt ((E-μ)/(2*b))))) := by
  let d := Real.sqrt ((E-μ)/(2*b))
  have hD : 0 < (E-μ)/(2*b) := div_pos (by linarith) (by positivity)
  have hd : 0 < d := Real.sqrt_pos_of_pos hD
  have hlower (q : ℝ) (hq : q ∈ squareChannelBad f E g) : d ≤ |q| := by
    have hs := hhi (q^2) (sq_nonneg _)
    change |f (q^2)-E| < g at hq
    have ht := (abs_lt.mp hq).1
    have hu := (abs_le.mp hbase).2
    apply (sq_le_sq₀ hd.le (abs_nonneg _)).mp
    rw [show d^2 = (E-μ)/(2*b) by exact Real.sq_sqrt hD.le,sq_abs]
    exact (div_le_iff₀ (by positivity : 0 < 2*b)).mpr (by nlinarith)
  change volume (squareChannelBad f E g) ≤ ENNReal.ofReal (2*(g/(a*d)))
  refine volume_le_twice_of_same_sign_edist _ _ (div_nonneg hg.le (mul_nonneg ha.le hd.le)) ?_
  intro q hq r hr hqr
  have hbound := abs_sq_sub_of_squareChannelBad f ha hlo hq hr
  rw [abs_sq_sub_eq_of_mul_nonneg hqr] at hbound
  have ht := mul_le_mul_of_nonneg_left (add_le_add (hlower q hq) (hlower r hr)) (abs_nonneg (q-r))
  have hu := (le_div_iff₀ ha).mp (ht.trans hbound)
  apply (le_div_iff₀ (mul_pos ha hd)).mpr
  nlinarith

/-- A single positive free square-channel interval supplies a uniform
lower bound for the section of a free annulus. -/
theorem ofReal_div_sqrt_le_volume_free_squareChannelBad
    {E g μ : ℝ} (hg : 0 < g) (hx : g ≤ E-μ) :
    ENNReal.ofReal (g/Real.sqrt (2*(E-μ))) ≤ volume (squareChannelBad (fun t => t+μ) E g) := by
  let x := E-μ
  let lo := Real.sqrt (x-g)
  let hi := Real.sqrt (x+g)
  have hx₀ : 0 < x := hg.trans_le hx
  have hlo : 0 ≤ lo := Real.sqrt_nonneg _
  have hhi : 0 ≤ hi := Real.sqrt_nonneg _
  have hlosq : lo^2 = x-g := Real.sq_sqrt (sub_nonneg.mpr hx)
  have hhisq : hi^2 = x+g := Real.sq_sqrt (by positivity)
  have hlh : lo ≤ hi := (sq_le_sq₀ hlo hhi).mp (by linarith)
  have hsub : Ioo lo hi ⊆ squareChannelBad (fun t => t+μ) E g := by
    intro q hq
    change |q^2+μ-E| < g
    have hq₀ : 0 ≤ q := hlo.trans hq.1.le
    have hqL := (sq_lt_sq₀ hlo hq₀).mpr hq.1
    have hqR := (sq_lt_sq₀ hq₀ hhi).mpr hq.2
    rw [hlosq] at hqL
    rw [hhisq] at hqR
    apply abs_lt.mpr
    dsimp [x] at hqL hqR
    constructor <;> linarith
  have hs : 0 < Real.sqrt (2*x) := Real.sqrt_pos_of_pos (by positivity)
  have hR : hi ≤ Real.sqrt (2*x) := Real.sqrt_le_sqrt (by linarith)
  have hsum : lo+hi ≤ 2*Real.sqrt (2*x) := by linarith
  have hprod := mul_le_mul_of_nonneg_left hsum (sub_nonneg.mpr hlh)
  have hlen : g/Real.sqrt (2*x) ≤ hi-lo := by
    apply (div_le_iff₀ hs).mpr
    nlinarith
  refine (ENNReal.ofReal_le_ofReal hlen).trans ?_
  rw [← Real.volume_Ioo]
  exact measure_mono hsub

/-- The far-below part is dominated by free-ellipse section lengths.
Integrating the free annulus gives the required uniform order-(g) bound
without a separate reciprocal-square-root integration theorem. -/
theorem volume_squareChannelBad_le_free_of_below
    (f : ℝ → ℝ) {a b E g μ L : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hg : 0 < g) (hL : 0 ≤ L)
    (hlo : ∀ s t : ℝ, 0 ≤ s → s ≤ t → a*(t-s) ≤ f t-f s)
    (hhi : ∀ t : ℝ, 0 ≤ t → f t-f 0 ≤ b*t)
    (hbase : |f 0-μ| ≤ L) (hμ : μ ≤ E-2*(L+g)) :
    volume (squareChannelBad f E g) ≤
      ENNReal.ofReal (4*Real.sqrt b/a) * volume (squareChannelBad (fun t => t+μ) E g) := by
  let d := Real.sqrt ((E-μ)/(2*b))
  let D := Real.sqrt (2*(E-μ))
  have hx : 0 < E-μ := by linarith
  have hd : 0 < d := Real.sqrt_pos_of_pos (div_pos hx (by positivity))
  have hD : 0 < D := Real.sqrt_pos_of_pos (by positivity)
  have hb' : 0 < Real.sqrt b := Real.sqrt_pos_of_pos hb
  have hr : d*(2*Real.sqrt b) = D := by
    apply (sq_eq_sq₀ (by positivity) hD.le).mp
    rw [mul_pow,show d^2 = (E-μ)/(2*b) by exact Real.sq_sqrt (by positivity),
      show D^2 = 2*(E-μ) by exact Real.sq_sqrt (by positivity),mul_pow,Real.sq_sqrt hb.le]
    field_simp
  have hr' : 2*(g/(a*d)) = (4*Real.sqrt b/a)*(g/D) := by
    rw [← hr]
    field_simp
    ring
  have hC : 0 ≤ 4*Real.sqrt b/a := by positivity
  have hwidth := volume_squareChannelBad_le_div_sqrt_of_below f ha hb hg hL hlo hhi hbase hμ
  change volume (squareChannelBad f E g) ≤ ENNReal.ofReal (2*(g/(a*d))) at hwidth
  rw [hr',ENNReal.ofReal_mul hC] at hwidth
  refine hwidth.trans ?_
  gcongr
  exact ofReal_div_sqrt_le_volume_free_squareChannelBad hg (by linarith)

end PeriodicAcoustic.Class37

