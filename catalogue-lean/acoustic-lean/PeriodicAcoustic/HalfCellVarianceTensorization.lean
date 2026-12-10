import PeriodicAcoustic.SineSquaredPoincare
import Mathlib.Analysis.InnerProductSpace.LinearMap
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.Prod

/-! Variance tensorization for the coordinate means used in the half-cell
comparison. The norm estimates work also for complex-valued profiles. -/

noncomputable section

open Function MeasureTheory
open scoped InnerProductSpace

namespace PeriodicAcoustic

variable {X Y H : Type*} [MeasurableSpace X] [MeasurableSpace Y]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  [MeasurableSpace H] [BorelSpace H] [SecondCountableTopology H]

/-- Squared distance from the mean in a probability space. -/
def meanVariance (μ : Measure X) (f : X → H) : ℝ :=
  ∫ x, ‖f x - (∫ y, f y ∂μ)‖ ^ 2 ∂μ

omit [InnerProductSpace ℝ H] [CompleteSpace H] in
private theorem integrable_of_uniform_bound {μ : Measure X} [IsFiniteMeasure μ]
    {f : X → H} (hf : Measurable f) {M : ℝ} (hb : ∀ x, ‖f x‖ ≤ M) :
    Integrable f μ :=
  Integrable.of_bound hf.aestronglyMeasurable M (Filter.Eventually.of_forall hb)

omit [InnerProductSpace ℝ H] [CompleteSpace H] [SecondCountableTopology H] in
private theorem integrable_sqNorm_of_uniform_bound {μ : Measure X} [IsFiniteMeasure μ]
    {f : X → H} (hf : Measurable f) {M : ℝ} (hb : ∀ x, ‖f x‖ ≤ M) :
    Integrable (fun x => ‖f x‖ ^ 2) μ := by
  apply Integrable.of_bound (hf.norm.pow_const 2).aestronglyMeasurable (M ^ 2)
  exact Filter.Eventually.of_forall fun x => by
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact pow_le_pow_left₀ (norm_nonneg _) (hb x) 2

private theorem integral_sub_sqNorm_eq {μ : Measure X} [IsProbabilityMeasure μ]
    {f : X → H} (hf : Measurable f) {M : ℝ} (hb : ∀ x, ‖f x‖ ≤ M) (c : H) :
    (∫ x, ‖f x-c‖ ^ 2 ∂μ) = meanVariance μ f + ‖(∫ x, f x ∂μ)-c‖ ^ 2 := by
  let m := ∫ x, f x ∂μ
  let g (x : X) := f x-m
  let L : H →L[ℝ] ℝ := innerSL ℝ (m-c)
  have hgm : Measurable g := hf.sub_const m
  have hfi := integrable_of_uniform_bound (μ := μ) hf hb
  have hgi : Integrable g μ := hfi.sub (integrable_const m)
  have hg2 : Integrable (fun x => ‖g x‖ ^ 2) μ :=
    integrable_sqNorm_of_uniform_bound hgm fun x =>
      (norm_sub_le (f x) m).trans (add_le_add (hb x) le_rfl)
  have hd : (∫ x, g x ∂μ) = 0 := by
    change (∫ x, f x-m ∂μ) = 0
    rw [integral_sub hfi (integrable_const m)]
    simp [m]
  have hcross : (∫ x, L (g x) ∂μ) = 0 := by
    rw [L.integral_comp_comm hgi, hd, map_zero]
  have hLi : Integrable (fun x => 2 * L (g x)) μ := (L.integrable_comp hgi).const_mul 2
  have hsum : Integrable (fun x => ‖m-c‖ ^ 2 + 2*L (g x)) μ :=
    (integrable_const (‖m-c‖ ^ 2)).add hLi
  have hpoint (x : X) : ‖f x-c‖ ^ 2 = ‖m-c‖ ^ 2 + 2*L (g x) + ‖g x‖ ^ 2 := by
    have h : f x-c = (m-c)+g x := by dsimp [g]; abel
    rw [h,norm_add_sq_real]
    rfl
  simp_rw [hpoint]
  rw [integral_add hsum hg2,
    integral_add (integrable_const (‖m-c‖ ^ 2)) hLi,integral_const_mul,hcross]
  simp only [integral_const, probReal_univ, one_smul, mul_zero, add_zero]
  exact add_comm _ _

private theorem normSq_integral_le {μ : Measure X} [IsProbabilityMeasure μ]
    {f : X → H} (hf : Measurable f) {M : ℝ} (hb : ∀ x, ‖f x‖ ≤ M) :
    ‖(∫ x, f x ∂μ)‖ ^ 2 ≤ ∫ x, ‖f x‖ ^ 2 ∂μ := by
  have h := integral_sub_sqNorm_eq (μ := μ) hf hb (0 : H)
  simp only [sub_zero] at h
  rw [h]
  exact le_add_of_nonneg_left (integral_nonneg (fun _ => sq_nonneg _))

/-- The variance is the second moment minus the squared norm of the mean. -/
theorem meanVariance_eq_secondMoment_sub {μ : Measure X} [IsProbabilityMeasure μ]
    {f : X → H} (hf : Measurable f) {M : ℝ} (hb : ∀ x, ‖f x‖ ≤ M) :
    meanVariance μ f = (∫ x, ‖f x‖ ^ 2 ∂μ) - ‖(∫ x, f x ∂μ)‖ ^ 2 := by
  have h := integral_sub_sqNorm_eq (μ := μ) hf hb (0 : H)
  simp only [sub_zero] at h
  linarith only [h]

/-- Product variance is bounded by the sum of the two averaged slice
variances. This form avoids differentiating coordinate averages. -/
theorem meanVariance_prod_le {μ : Measure X} {ν : Measure Y}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (F : X × Y → H) (hF : Measurable F) {M : ℝ} (hM : ∀ z, ‖F z‖ ≤ M) :
    meanVariance (μ.prod ν) F ≤
      (∫ x, meanVariance ν (fun y => F (x,y)) ∂μ) +
      ∫ y, meanVariance μ (fun x => F (x,y)) ∂ν := by
  let A (x : X) := ∫ y, F (x,y) ∂ν
  let B (y : Y) := ∫ x, F (x,y) ∂μ
  let m := ∫ z, F z ∂μ.prod ν
  have hfXi (x : X) : Measurable (fun y => F (x,y)) :=
    hF.comp (measurable_const.prodMk measurable_id)
  have hfYi (y : Y) : Measurable (fun x => F (x,y)) :=
    hF.comp (measurable_id.prodMk measurable_const)
  have hAm : Measurable A := hF.stronglyMeasurable.integral_prod_right'.measurable
  have hBm : Measurable B := hF.stronglyMeasurable.integral_prod_left'.measurable
  have hAb (x : X) : ‖A x‖ ≤ M := by
    simpa only [A,probReal_univ,mul_one] using
      norm_integral_le_of_norm_le_const (μ := ν) (Filter.Eventually.of_forall fun y => hM (x,y))
  have hBb (y : Y) : ‖B y‖ ≤ M := by
    simpa only [B,probReal_univ,mul_one] using
      norm_integral_le_of_norm_le_const (μ := μ) (Filter.Eventually.of_forall fun x => hM (x,y))
  have hFi := integrable_of_uniform_bound (μ := μ.prod ν) hF hM
  have hAi := integrable_of_uniform_bound (μ := μ) hAm hAb
  have hAmass : (∫ x, A x ∂μ) = m := (integral_prod F hFi).symm
  let G (z : X × Y) := ‖F z-B z.2‖ ^ 2
  let J (z : X × Y) := ‖F z-A z.1‖ ^ 2
  have hGi : Integrable G (μ.prod ν) :=
    integrable_sqNorm_of_uniform_bound (hF.sub (hBm.comp measurable_snd)) fun z =>
      (norm_sub_le (F z) (B z.2)).trans (add_le_add (hM z) (hBb z.2))
  have hJi : Integrable J (μ.prod ν) :=
    integrable_sqNorm_of_uniform_bound (hF.sub (hAm.comp measurable_fst)) fun z =>
      (norm_sub_le (F z) (A z.1)).trans (add_le_add (hM z) (hAb z.1))
  have hcenter : Integrable (fun z => ‖F z-m‖ ^ 2) (μ.prod ν) :=
    integrable_sqNorm_of_uniform_bound (hF.sub_const m) fun z =>
      (norm_sub_le (F z) m).trans (add_le_add (hM z) le_rfl)
  have hBi : Integrable (fun y => ‖B y-m‖ ^ 2) ν :=
    integrable_sqNorm_of_uniform_bound (hBm.sub_const m) fun y =>
      (norm_sub_le (B y) m).trans (add_le_add (hBb y) le_rfl)
  have hjensen (y : Y) : ‖B y-m‖ ^ 2 ≤ ∫ x, J (x,y) ∂μ := by
    have hj := normSq_integral_le (μ := μ) ((hfYi y).sub hAm) fun x =>
      (norm_sub_le (F (x,y)) (A x)).trans (add_le_add (hM (x,y)) (hAb x))
    change ‖(∫ x, F (x,y)-A x ∂μ)‖ ^ 2 ≤ ∫ x, J (x,y) ∂μ at hj
    rw [integral_sub (integrable_of_uniform_bound (hfYi y) fun x => hM (x,y)) hAi,
      hAmass] at hj
    exact hj
  have hJmean : (∫ y, ‖B y-m‖ ^ 2 ∂ν) ≤ ∫ x, ∫ y, J (x,y) ∂ν ∂μ := by
    rw [← integral_prod J hJi, integral_prod_symm J hJi]
    exact integral_mono hBi hJi.integral_prod_right hjensen
  calc
    meanVariance (μ.prod ν) F = ∫ y, ∫ x, ‖F (x,y)-m‖ ^ 2 ∂μ ∂ν :=
      integral_prod_symm _ hcenter
    _ = ∫ y, (∫ x, G (x,y) ∂μ) + ‖B y-m‖ ^ 2 ∂ν := by
      apply integral_congr_ae
      filter_upwards [] with y
      exact integral_sub_sqNorm_eq (μ := μ) (hfYi y) (fun x => hM (x,y)) m
    _ = (∫ y, ∫ x, G (x,y) ∂μ ∂ν) + ∫ y, ‖B y-m‖ ^ 2 ∂ν :=
      integral_add hGi.integral_prod_right hBi
    _ ≤ (∫ y, ∫ x, G (x,y) ∂μ ∂ν) + ∫ x, ∫ y, J (x,y) ∂ν ∂μ :=
      add_le_add le_rfl hJmean
    _ = _ := add_comm _ _

/-- The variance seen by varying the `i`-th coordinate alone. -/
def coordinateVariance {n : ℕ} (μ : Fin n → Measure ℝ)
    (F : (Fin n → ℝ) → H) (i : Fin n) (x : Fin n → ℝ) : ℝ :=
  meanVariance (μ i) (fun t => F (update x i t))

omit [CompleteSpace H] in
private theorem measurable_coordinateVariance {n : ℕ} (μ : Fin n → Measure ℝ)
    [∀ i, IsProbabilityMeasure (μ i)]
    {F : (Fin n → ℝ) → H} (hF : Measurable F) (i : Fin n) :
    Measurable (coordinateVariance μ F i) := by
  let U (z : (Fin n → ℝ) × ℝ) := F (update z.1 i z.2)
  have hU : Measurable U := hF.comp measurable_update'
  let C (x : Fin n → ℝ) := ∫ t, U (x,t) ∂μ i
  have hC : Measurable C := hU.stronglyMeasurable.integral_prod_right'.measurable
  have hD : Measurable (fun z => ‖U z-C z.1‖ ^ 2) :=
    (hU.sub (hC.comp measurable_fst)).norm.pow_const 2
  exact hD.stronglyMeasurable.integral_prod_right'.measurable

omit [CompleteSpace H] [MeasurableSpace H] [BorelSpace H] [SecondCountableTopology H] in
private theorem coordinateVariance_bound {n : ℕ} (μ : Fin n → Measure ℝ)
    [∀ i, IsProbabilityMeasure (μ i)]
    {F : (Fin n → ℝ) → H} {M : ℝ} (hM : ∀ x, ‖F x‖ ≤ M)
    (i : Fin n) (x : Fin n → ℝ) : ‖coordinateVariance μ F i x‖ ≤ (2*M)^2 := by
  let m := ∫ s, F (update x i s) ∂μ i
  have hm : ‖m‖ ≤ M := by
    simpa only [m,probReal_univ,mul_one] using
      norm_integral_le_of_norm_le_const (μ := μ i)
        (Filter.Eventually.of_forall fun s => hM (update x i s))
  have hb (t : ℝ) : ‖‖F (update x i t)-m‖ ^ 2‖ ≤ (2*M)^2 := by
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    apply pow_le_pow_left₀ (norm_nonneg _) _ 2
    rw [two_mul]
    exact (norm_sub_le _ _).trans (add_le_add (hM _) hm)
  simpa only [coordinateVariance,meanVariance,m,probReal_univ,mul_one] using
    norm_integral_le_of_norm_le_const (μ := μ i) (Filter.Eventually.of_forall hb)

omit [CompleteSpace H] in
private theorem coordinateVariance_integrable {n : ℕ} (μ : Fin n → Measure ℝ)
    [∀ i, IsProbabilityMeasure (μ i)]
    {F : (Fin n → ℝ) → H} (hF : Measurable F) {M : ℝ} (hM : ∀ x, ‖F x‖ ≤ M)
    (i : Fin n) : Integrable (coordinateVariance μ F i) (Measure.pi μ) :=
  integrable_of_uniform_bound (measurable_coordinateVariance μ hF i)
    (coordinateVariance_bound μ hM i)

/-- The variance of a bounded measurable profile on a finite product is
controlled by the sum of its averaged coordinate variances. -/
theorem meanVariance_pi_le {n : ℕ} (μ : Fin n → Measure ℝ)
    [∀ i, IsProbabilityMeasure (μ i)]
    (F : (Fin n → ℝ) → H) (hF : Measurable F) {M : ℝ} (hM : ∀ x, ‖F x‖ ≤ M) :
    meanVariance (Measure.pi μ) F ≤
      ∑ i, ∫ x, coordinateVariance μ F i x ∂Measure.pi μ := by
  induction n with
  | zero =>
    have hconst : F = fun _ => F 0 := funext fun x =>
      congrArg F (Subsingleton.elim x 0)
    rw [hconst]
    simp [meanVariance]
  | succ n ih =>
    let i : Fin (n+1) := 0
    let ν (j : Fin n) := μ (i.succAbove j)
    let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n+1) => ℝ) i
    let G (z : ℝ × (Fin n → ℝ)) := F (e.symm z)
    let ρ := (μ i).prod (Measure.pi ν)
    have hp : MeasurePreserving e.symm ρ (Measure.pi μ) :=
      (measurePreserving_piFinSuccAbove μ i).symm e
    have hG : Measurable G := hF.comp e.symm.measurable
    have hGm (z : ℝ × (Fin n → ℝ)) : ‖G z‖ ≤ M := hM _
    have hfull : meanVariance ρ G = meanVariance (Measure.pi μ) F := by
      unfold meanVariance
      rw [show (∫ z, G z ∂ρ) = ∫ z,F z ∂Measure.pi μ from hp.integral_comp' F]
      exact hp.integral_comp' (fun z => ‖F z-(∫ x, F x ∂Measure.pi μ)‖ ^ 2)
    have hhead (z : ℝ × (Fin n → ℝ)) (t : ℝ) :
        e.symm (t,z.2) = update (e.symm z) i t := by
      funext j
      by_cases hj : j = i
      · subst j
        simp [e]
      · obtain ⟨j,rfl⟩ := Fin.exists_succAbove_eq hj
        simp [e,Fin.succAbove_ne]
    have htail (z : ℝ × (Fin n → ℝ)) (j : Fin n) (t : ℝ) :
        e.symm (z.1,update z.2 j t) = update (e.symm z) (i.succAbove j) t := by
      funext k
      by_cases hk : k = i
      · subst k
        simp [e,Ne.symm (Fin.succAbove_ne i j)]
      · obtain ⟨k,rfl⟩ := Fin.exists_succAbove_eq hk
        by_cases hj : k = j
        · subst k
          simp [e]
        · simp [e,hj,Fin.succAbove_right_injective.ne hj]
    have hheadVar (z : ℝ × (Fin n → ℝ)) :
        coordinateVariance μ F i (e.symm z) = meanVariance (μ i) (fun t => G (t,z.2)) := by
      unfold coordinateVariance
      congr 1
      funext t
      exact congrArg F (hhead z t).symm
    have htailVar (z : ℝ × (Fin n → ℝ)) (j : Fin n) :
        coordinateVariance μ F (i.succAbove j) (e.symm z) =
          coordinateVariance ν (fun y => G (z.1,y)) j z.2 := by
      unfold coordinateVariance
      congr 1
      funext t
      exact congrArg F (htail z j t).symm
    have hV (j : Fin (n+1)) :
        Integrable (fun z => coordinateVariance μ F j (e.symm z)) ρ :=
      integrable_of_uniform_bound ((measurable_coordinateVariance μ hF j).comp e.symm.measurable)
        (fun z => coordinateVariance_bound μ hM j (e.symm z))
    have hh :
        (∫ y, meanVariance (μ i) (fun t => G (t,y)) ∂Measure.pi ν) =
          ∫ x, coordinateVariance μ F i x ∂Measure.pi μ := by
      rw [← hp.integral_comp' (coordinateVariance μ F i), integral_prod_symm _ (hV i)]
      simp only [hheadVar,integral_const,probReal_univ,one_smul]
    have hj (j : Fin n) :
        (∫ t, ∫ y, coordinateVariance ν (fun y => G (t,y)) j y ∂Measure.pi ν ∂μ i) =
          ∫ x, coordinateVariance μ F (i.succAbove j) x ∂Measure.pi μ := by
      rw [← hp.integral_comp' (coordinateVariance μ F (i.succAbove j)),
        integral_prod _ (hV (i.succAbove j))]
      simp only [htailVar]
    have ht (t : ℝ) :
        meanVariance (Measure.pi ν) (fun y => G (t,y)) ≤
          ∑ j, ∫ y, coordinateVariance ν (fun y => G (t,y)) j y ∂Measure.pi ν :=
      ih ν (fun y => G (t,y)) (hG.comp (measurable_const.prodMk measurable_id))
        (fun y => hGm (t,y))
    have htail_le :
        (∫ t, meanVariance (Measure.pi ν) (fun y => G (t,y)) ∂μ i) ≤
          ∑ j, ∫ x, coordinateVariance μ F (i.succAbove j) x ∂Measure.pi μ := by
      let B (t : ℝ) := ∫ y, G (t,y) ∂Measure.pi ν
      have hB : Measurable B := hG.stronglyMeasurable.integral_prod_right'.measurable
      have hBb (t : ℝ) : ‖B t‖ ≤ M := by
        simpa only [B,probReal_univ,mul_one] using
          norm_integral_le_of_norm_le_const (μ := Measure.pi ν)
            (Filter.Eventually.of_forall fun y => hGm (t,y))
      have hL : Integrable (fun t => meanVariance (Measure.pi ν) (fun y => G (t,y))) (μ i) :=
        (integrable_sqNorm_of_uniform_bound (μ := ρ) (hG.sub (hB.comp measurable_fst))
          (fun z => (norm_sub_le (G z) (B z.1)).trans
            (add_le_add (hGm z) (hBb z.1)))).integral_prod_left
      have hR (j : Fin n) :
          Integrable (fun t => ∫ y, coordinateVariance ν (fun y => G (t,y)) j y ∂Measure.pi ν) (μ i) := by
        simpa only [htailVar] using (hV (i.succAbove j)).integral_prod_left
      calc
        _ ≤ ∫ t, ∑ j, ∫ y, coordinateVariance ν (fun y => G (t,y)) j y ∂Measure.pi ν ∂μ i :=
          integral_mono hL (integrable_finsetSum _ fun j _ => hR j) ht
        _ = _ := by rw [integral_finsetSum _ (fun j _ => hR j)]; simp_rw [hj]
    rw [← hfull, i.sum_univ_succAbove]
    exact (meanVariance_prod_le G hG hGm).trans (by
      rw [hh,add_comm]
      exact add_le_add le_rfl htail_le)

/-- Averaging along one coordinate preserves the integral on a product
probability space. -/
theorem integral_coordinateAverage_eq {n : ℕ} (μ : Fin (n+1) → Measure ℝ)
    [∀ j, IsProbabilityMeasure (μ j)] (i : Fin (n+1))
    (F : (Fin (n+1) → ℝ) → ℝ) (hF : Integrable F (Measure.pi μ)) :
    (∫ x, ∫ t, F (update x i t) ∂μ i ∂Measure.pi μ) =
      ∫ x, F x ∂Measure.pi μ := by
  let ν (j : Fin n) := μ (i.succAbove j)
  let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n+1) => ℝ) i
  let ρ := (μ i).prod (Measure.pi ν)
  have hp : MeasurePreserving e.symm ρ (Measure.pi μ) :=
    (measurePreserving_piFinSuccAbove μ i).symm e
  have hI : Integrable (fun z => F (e.symm z)) ρ := hp.integrable_comp_of_integrable hF
  have he (z : ℝ × (Fin n → ℝ)) (t : ℝ) :
      update (e.symm z) i t = e.symm (t,z.2) := by
    funext j
    by_cases hj : j = i
    · subst j
      simp [e]
    · obtain ⟨j,rfl⟩ := Fin.exists_succAbove_eq hj
      simp [e,Fin.succAbove_ne]
  rw [← hp.integral_comp' (fun x => ∫ t, F (update x i t) ∂μ i),
    ← hp.integral_comp' F]
  simp_rw [he]
  have hR : Integrable (fun z : ℝ × (Fin n → ℝ) => ∫ t, F (e.symm (t,z.2)) ∂μ i) ρ :=
    measurePreserving_snd.integrable_comp_of_integrable hI.integral_prod_right
  rw [integral_prod_symm _ hR, integral_prod_symm _ hI]
  simp only [integral_const,probReal_univ,one_smul]

/-- Normalized Lebesgue measure on a finite interval of positive length. -/
def intervalProbability (a b : ℝ) : Measure ℝ :=
  ENNReal.ofReal (b-a)⁻¹ • volume.restrict (Set.Ioc a b)

theorem intervalProbability_isProbability {a b : ℝ} (hab : a < b) :
    IsProbabilityMeasure (intervalProbability a b) := by
  constructor
  simp only [intervalProbability, Measure.smul_apply,
    Measure.restrict_apply MeasurableSet.univ, Set.univ_inter, Real.volume_Ioc, smul_eq_mul]
  rw [← ENNReal.ofReal_mul (inv_nonneg.mpr (sub_pos.mpr hab).le),
    inv_mul_cancel₀ (sub_ne_zero.mpr hab.ne'), ENNReal.ofReal_one]

omit [CompleteSpace H] [MeasurableSpace H] [BorelSpace H] [SecondCountableTopology H] in
theorem integral_intervalProbability {a b : ℝ} (hab : a < b) (F : ℝ → H) :
    (∫ t, F t ∂intervalProbability a b) = (b-a)⁻¹ • ∫ t in a..b, F t := by
  rw [intervalProbability,integral_smul_measure,
    ENNReal.toReal_ofReal (inv_nonneg.mpr (sub_pos.mpr hab).le),
    intervalIntegral.integral_of_le hab.le]

/-- The quadratic cutoff weight on one interval. -/
def intervalSineWeight (a b t : ℝ) : ℝ :=
  ((b-a)*Real.sin (Real.pi*((t-a)/(b-a))))^2

/-- Weighted Poincaré gap on a box for a bounded smooth complex profile.
The interval averages and the box average use normalized Lebesgue measure. -/
theorem sineSquared_poincare_box {n : ℕ} (l r : Fin (n+1) → ℝ)
    (hlr : ∀ i, l i < r i)
    (F : (Fin (n+1) → ℝ) → ℂ) (D : Fin (n+1) → (Fin (n+1) → ℝ) → ℂ)
    (hF : Measurable F) (hD : ∀ i, Continuous (D i))
    (hder : ∀ i x t, HasDerivAt (fun s => F (update x i s)) (D i (update x i t)) t)
    {M N : ℝ} (hM : ∀ x, ‖F x‖ ≤ M) (hN : ∀ i x, ‖D i x‖ ≤ N) :
    let ρ := Measure.pi fun i => intervalProbability (l i) (r i)
    (Real.pi^2/4)*meanVariance ρ F ≤
      ∑ i, ∫ x, intervalSineWeight (l i) (r i) (x i)*‖D i x‖ ^ 2 ∂ρ := by
  let μ (i : Fin (n+1)) := intervalProbability (l i) (r i)
  let ρ := Measure.pi μ
  let C := Real.pi^2/4
  let _ : ∀ i, IsProbabilityMeasure (μ i) := fun i => intervalProbability_isProbability (hlr i)
  let E (i : Fin (n+1)) (x : Fin (n+1) → ℝ) :=
    intervalSineWeight (l i) (r i) (x i)*‖D i x‖ ^ 2
  have hC : 0 ≤ C := by dsimp [C]; positivity
  have hEcont (i : Fin (n+1)) : Continuous (E i) := by
    dsimp [E,intervalSineWeight]
    fun_prop
  have hEbound (i : Fin (n+1)) (x : Fin (n+1) → ℝ) :
      ‖E i x‖ ≤ (r i-l i)^2*N^2 := by
    let L := r i-l i
    let s := Real.sin (Real.pi*((x i-l i)/L))
    have hL : 0 < L := sub_pos.mpr (hlr i)
    have hs : ‖L*s‖ ≤ L := by
      rw [norm_mul,Real.norm_of_nonneg hL.le]
      exact (mul_le_mul_of_nonneg_left (Real.abs_sin_le_one _) hL.le).trans_eq (mul_one _)
    change ‖(L*s)^2*‖D i x‖^2‖ ≤ L^2*N^2
    rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) (sq_nonneg _))]
    apply mul_le_mul _ (pow_le_pow_left₀ (norm_nonneg _) (hN i x) 2) (sq_nonneg _) (sq_nonneg _)
    have h := pow_le_pow_left₀ (norm_nonneg _) hs 2
    simpa only [Real.norm_eq_abs,sq_abs] using h
  have hEint (i : Fin (n+1)) : Integrable (E i) ρ :=
    integrable_of_uniform_bound (hEcont i).measurable (hEbound i)
  have hSlice (i : Fin (n+1)) (x : Fin (n+1) → ℝ) :
      C*coordinateVariance μ F i x ≤ ∫ t, E i (update x i t) ∂μ i := by
    have hd : Continuous (fun t => D i (update x i t)) :=
      (hD i).comp (continuous_const.update i continuous_id)
    have h := sineSquared_poincare_variance_interval (fun t => F (update x i t))
      (fun t => D i (update x i t)) hd (hder i x) (hlr i)
    have h' := mul_le_mul_of_nonneg_left h (inv_nonneg.mpr (sub_pos.mpr (hlr i)).le)
    simpa only [coordinateVariance,meanVariance,μ,integral_intervalProbability (hlr i),
      smul_eq_mul,E,intervalSineWeight,update_self,C,mul_left_comm] using h'
  have hIntSlice (i : Fin (n+1)) :
      C*(∫ x, coordinateVariance μ F i x ∂ρ) ≤ ∫ x, E i x ∂ρ := by
    have hAmeas : Measurable (fun z : (Fin (n+1) → ℝ) × ℝ => E i (update z.1 i z.2)) :=
      (hEcont i).measurable.comp measurable_update'
    have hA : Integrable (fun x => ∫ t, E i (update x i t) ∂μ i) ρ :=
      integrable_of_uniform_bound hAmeas.stronglyMeasurable.integral_prod_right'.measurable
        (fun x => by
          simpa only [probReal_univ,mul_one] using
            norm_integral_le_of_norm_le_const (μ := μ i)
              (Filter.Eventually.of_forall fun t => hEbound i (update x i t)))
    have hB : Integrable (fun x => C*coordinateVariance μ F i x) ρ :=
      (coordinateVariance_integrable μ hF hM i).const_mul C
    have hI := integral_mono hB hA (hSlice i)
    rw [integral_const_mul,integral_coordinateAverage_eq μ i (E i) (hEint i)] at hI
    exact hI
  change C*meanVariance ρ F ≤ ∑ i, ∫ x, E i x ∂ρ
  apply (mul_le_mul_of_nonneg_left (meanVariance_pi_le μ F hF hM) hC).trans
  rw [Finset.mul_sum]
  exact Finset.sum_le_sum fun i _ => hIntSlice i

end PeriodicAcoustic
