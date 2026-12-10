import PeriodicAcoustic.CutoffCommutator
import PeriodicAcoustic.CutoffGeometry
import Mathlib.Analysis.SpecialFunctions.Exp

/-! Capped exponential weights and finite Fourier form estimates for the
quantitative residual truncation argument. -/

noncomputable section

open Filter
open scoped BigOperators ComplexConjugate Topology

namespace PeriodicAcoustic

/-- The lattice radius of a mode for the cubic truncation in Class 576. -/
def modeCubeRadius (n : Index) : ℝ := ‖fun j : Fin 3 => (n j : ℝ)‖

theorem modeCubeRadius_nonneg (n : Index) : 0 ≤ modeCubeRadius n := norm_nonneg _

theorem modeCubeRadius_sub_bound (m n : Index) :
    |modeCubeRadius m-modeCubeRadius n| ≤ modeCubeRadius (m-n) := by
  unfold modeCubeRadius
  rw [show (fun j : Fin 3 => ((m-n) j : ℝ)) = (fun j => (m j : ℝ))-(fun j => (n j : ℝ)) by
    funext j; simp only [Pi.sub_apply,Int.cast_sub]]
  exact abs_norm_sub_norm_le _ _

/-- The capped distance to the inner cube, independent of the phase. -/
def cappedFourierDistance (K N : ℝ) (n : Index) : ℝ := min N (max (modeCubeRadius n-K) 0)

theorem cappedFourierDistance_nonneg (K : ℝ) {N : ℝ} (hN : 0 ≤ N) (n : Index) :
    0 ≤ cappedFourierDistance K N n := le_min hN (le_max_right _ _)

theorem cappedFourierDistance_le_cap (K N : ℝ) (n : Index) : cappedFourierDistance K N n ≤ N :=
  min_le_left _ _

theorem cappedFourierDistance_lipschitz (K N : ℝ) (m n : Index) :
    |cappedFourierDistance K N m-cappedFourierDistance K N n| ≤ modeCubeRadius (m-n) := by
  let a := max (modeCubeRadius m-K) 0
  let b := max (modeCubeRadius n-K) 0
  have hmin : |min a N-min b N| ≤ |a-b| := by
    simpa only [sub_self,abs_zero,max_eq_left (abs_nonneg (a-b))] using abs_min_sub_min_le_max a N b N
  have hmax := abs_max_sub_max_le_abs (modeCubeRadius m-K) (modeCubeRadius n-K) 0
  rw [show modeCubeRadius m-K-(modeCubeRadius n-K) = modeCubeRadius m-modeCubeRadius n by ring] at hmax
  simpa only [cappedFourierDistance,min_comm N,a,b] using hmin.trans (hmax.trans (modeCubeRadius_sub_bound m n))

/-- The exponential weight stays bounded for every finite cap. -/
def cappedFourierWeight (ε K N : ℝ) (n : Index) : ℝ := Real.exp (ε*cappedFourierDistance K N n)

theorem cappedFourierWeight_pos (ε K N : ℝ) (n : Index) : 0 < cappedFourierWeight ε K N n :=
  Real.exp_pos _

theorem cappedFourierWeight_le_exp_cap {ε : ℝ} (hε : 0 ≤ ε) (K N : ℝ) (n : Index) :
    cappedFourierWeight ε K N n ≤ Real.exp (ε*N) :=
  Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (cappedFourierDistance_le_cap K N n) hε)

theorem cappedFourierWeight_eq_one_of_inner (ε : ℝ) {K N : ℝ} (hN : 0 ≤ N) {n : Index}
    (hn : modeCubeRadius n ≤ K) : cappedFourierWeight ε K N n = 1 := by
  rw [cappedFourierWeight,cappedFourierDistance,max_eq_right (sub_nonpos.mpr hn),
    min_eq_right hN,mul_zero,Real.exp_zero]

private theorem exp_sub_one_abs_le (x t : ℝ) (ht : 0 ≤ t) (hx : |x| ≤ t) :
    |Real.exp x-1| ≤ Real.exp t-1 := by
  apply abs_le.mpr
  constructor
  · have hlow : Real.exp (-t) ≤ Real.exp x := Real.exp_le_exp.mpr (abs_le.mp hx).1
    have hprod : Real.exp t * Real.exp (-t) = 1 := by rw [← Real.exp_add,add_neg_cancel,Real.exp_zero]
    have hs := mul_nonneg (sub_nonneg.mpr (show 1 ≤ Real.exp t from Real.one_le_exp_iff.mpr ht))
      (sub_nonneg.mpr (show Real.exp (-t) ≤ 1 from Real.exp_le_one_iff.mpr (neg_nonpos.mpr ht)))
    nlinarith only [hprod,hs,hlow]
  · exact sub_le_sub_right (Real.exp_le_exp.mpr (abs_le.mp hx).2) _

/-- The normalized error across an arbitrary Fourier hop is controlled by
the hop length, uniformly in both the inner radius and the cap. -/
theorem cappedFourierWeight_ratio_sub_one_le {ε : ℝ} (hε : 0 ≤ ε) (K N : ℝ) (m n : Index) :
    |cappedFourierWeight ε K N m/cappedFourierWeight ε K N n-1| ≤
      Real.exp (ε*modeCubeRadius (m-n))-1 := by
  rw [cappedFourierWeight,cappedFourierWeight,← Real.exp_sub,← mul_sub]
  apply exp_sub_one_abs_le _ _ (mul_nonneg hε (modeCubeRadius_nonneg _))
  rw [abs_mul,abs_of_nonneg hε]
  exact mul_le_mul_of_nonneg_left (cappedFourierDistance_lipschitz K N m n) hε

/-- The squared dimensionless momentum, without any factor of 4π². -/
def normalizedKineticWeight (q : Phase) (n : Index) : ℝ := ∑ j, (normalizedMomentum q n j)^2

theorem normalizedKineticWeight_nonneg (q : Phase) (n : Index) : 0 ≤ normalizedKineticWeight q n :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

theorem modeWeight_physicalPhase_eq (q : Phase) (n : Index) :
    modeWeight (physicalPhase q) n = (4*Real.pi^2)*normalizedKineticWeight q n := by
  simp only [modeWeight,normalizedKineticWeight,momentum_physicalPhase,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  ring

private theorem norm_normalizedMomentum_le_sqrt (q : Phase) (n : Index) (j : Fin 3) :
    ‖(normalizedMomentum q n j : ℂ)‖ ≤ Real.sqrt (normalizedKineticWeight q n) := by
  rw [Complex.norm_real,Real.norm_eq_abs]
  apply (Real.le_sqrt (abs_nonneg _) (normalizedKineticWeight_nonneg q n)).mpr
  rw [sq_abs]
  exact Finset.single_le_sum (fun _ _ => sq_nonneg _) (Finset.mem_univ j)

/-- A coefficient envelope using the sum of absolute matrix entries. -/
def TrigTensor.fourierCoefficientEntrySum (A : TrigTensor) (h : Index) : ℝ :=
  ∑ i, ∑ j, ‖A.coefficient h i j‖

private theorem TrigTensor.fourierCoefficientEntrySum_nonneg (A : TrigTensor) (h : Index) :
    0 ≤ A.fourierCoefficientEntrySum h :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => norm_nonneg _

theorem TrigTensor.normalizedEntry_le_kinetic (A : TrigTensor) (q : Phase) (m n : Index) :
    ‖A.normalizedEntry q m n‖ ≤ A.fourierCoefficientEntrySum (m-n)*
      (Real.sqrt (normalizedKineticWeight q m) * Real.sqrt (normalizedKineticWeight q n)) := by
  unfold TrigTensor.normalizedEntry
  refine (norm_sum_le _ _).trans ?_
  unfold TrigTensor.fourierCoefficientEntrySum
  simp only [Finset.sum_mul]
  refine Finset.sum_le_sum fun i _ => (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => ?_)
  simp only [norm_mul]
  calc
    _ = (‖(normalizedMomentum q m i : ℂ)‖ * ‖(normalizedMomentum q n j : ℂ)‖)*‖A.coefficient (m-n) i j‖ := by ring
    _ ≤ (Real.sqrt (normalizedKineticWeight q m) * Real.sqrt (normalizedKineticWeight q n))*
        ‖A.coefficient (m-n) i j‖ := mul_le_mul_of_nonneg_right (mul_le_mul (norm_normalizedMomentum_le_sqrt q m i)
      (norm_normalizedMomentum_le_sqrt q n j) (norm_nonneg _) (Real.sqrt_nonneg _)) (norm_nonneg _)
    _ = _ := by ring

/-- The finite Fourier coefficient budget for exponential conjugation. -/
def TrigTensor.exponentialConjugationBudget (A : TrigTensor) (ε : ℝ) : ℝ :=
  ∑ h ∈ A.outgoing 0, A.fourierCoefficientEntrySum h * (Real.exp (ε*modeCubeRadius h)-1)

theorem TrigTensor.exists_small_exponentialConjugationBudget (A : TrigTensor) {a : ℝ} (ha : 0 < a) :
    ∃ ε > 0, A.exponentialConjugationBudget ε < a/2 := by
  have hcont : Continuous A.exponentialConjugationBudget := by
    unfold TrigTensor.exponentialConjugationBudget
    fun_prop
  have hzero : A.exponentialConjugationBudget 0 = 0 := by simp [TrigTensor.exponentialConjugationBudget]
  have hnear := hcont.continuousAt.eventually (gt_mem_nhds (show A.exponentialConjugationBudget 0 < a/2 by rw [hzero]; positivity))
  have hnear' : ∀ᶠ t : ℝ in 𝓝[>] (0 : ℝ), A.exponentialConjugationBudget t < a/2 := nhdsWithin_le_nhds hnear
  have hpos : ∀ᶠ t : ℝ in 𝓝[>] (0 : ℝ), t ∈ Set.Ioi (0 : ℝ) := self_mem_nhdsWithin
  obtain ⟨ε,hε,hb⟩ := (hpos.and hnear').exists
  exact ⟨ε,hε,hb⟩

private def hopMajorant (A : TrigTensor) (ε : ℝ) (h : Index) : ℝ :=
  if h ∈ A.outgoing 0 then
    A.fourierCoefficientEntrySum h * (Real.exp (ε*modeCubeRadius h)-1) else 0

private theorem hopMajorant_nonneg (A : TrigTensor) {ε : ℝ} (hε : 0 ≤ ε) (h : Index) :
    0 ≤ hopMajorant A ε h := by
  unfold hopMajorant
  split
  · exact mul_nonneg (A.fourierCoefficientEntrySum_nonneg h)
      (sub_nonneg.mpr (Real.one_le_exp_iff.mpr (mul_nonneg hε (modeCubeRadius_nonneg h))))
  · exact le_rfl

private theorem sum_hopMajorant_le (A : TrigTensor) {ε : ℝ} (hε : 0 ≤ ε)
    (S : Finset Index) (f : Index → Index) (hf : Function.Injective f) :
    ∑ n ∈ S, hopMajorant A ε (f n) ≤ A.exponentialConjugationBudget ε := by
  classical
  rw [← Finset.sum_image (fun a _ b _ h => hf h)]
  unfold hopMajorant TrigTensor.exponentialConjugationBudget
  rw [← Finset.sum_filter]
  exact Finset.sum_le_sum_of_subset_of_nonneg (fun h hh => (Finset.mem_filter.mp hh).2)
    (fun h _ _ => mul_nonneg (A.fourierCoefficientEntrySum_nonneg h)
      (sub_nonneg.mpr (Real.one_le_exp_iff.mpr (mul_nonneg hε (modeCubeRadius_nonneg h)))))

/-- A two-sided finite sum bound for a nonnegative kernel. -/
private theorem finite_schur_quadratic {ι : Type*} (S : Finset ι) (D : ι → ι → ℝ) (t : ι → ℝ)
    (d : ℝ) (hD : ∀ m n, 0 ≤ D m n)
    (hr : ∀ m, ∑ n ∈ S, D m n ≤ d) (hc : ∀ n, ∑ m ∈ S, D m n ≤ d) :
    ∑ m ∈ S, ∑ n ∈ S, D m n * (t m*t n) ≤ d * ∑ n ∈ S, (t n)^2 := by
  have hrow : ∑ m ∈ S, ∑ n ∈ S, D m n * (t m)^2 ≤ d * ∑ m ∈ S, (t m)^2 := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun m _ => ?_
    rw [← Finset.sum_mul]
    exact mul_le_mul_of_nonneg_right (hr m) (sq_nonneg _)
  have hcol : ∑ m ∈ S, ∑ n ∈ S, D m n * (t n)^2 ≤ d * ∑ n ∈ S, (t n)^2 := by
    rw [Finset.sum_comm,Finset.mul_sum]
    refine Finset.sum_le_sum fun n _ => ?_
    rw [← Finset.sum_mul]
    exact mul_le_mul_of_nonneg_right (hc n) (sq_nonneg _)
  have htwo : (∑ m ∈ S, ∑ n ∈ S, D m n * (t m*t n))*2 ≤
      (∑ m ∈ S, ∑ n ∈ S, D m n * (t m)^2) + (∑ m ∈ S, ∑ n ∈ S, D m n * (t n)^2) := by
    simp only [Finset.sum_mul,← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun m _ => Finset.sum_le_sum fun n _ => ?_
    have hp : (t m*t n)*2 ≤ (t m)^2+(t n)^2 := by nlinarith only [sq_nonneg (t m-t n)]
    rw [mul_assoc,← mul_add]
    exact mul_le_mul_of_nonneg_left hp (hD m n)
  linarith only [htwo,hrow,hcol]

/-- The real part of the finite Fourier form after conjugation by the capped
exponential. It uses the full normalized coefficients on the retained indices. -/
def TrigTensor.cappedConjugatedForm (A : TrigTensor) (q : Phase) (S : Finset Index)
    (c : Index → ℂ) (ε K N : ℝ) : ℝ :=
  ∑ m ∈ S, ∑ n ∈ S, (cappedFourierWeight ε K N m/cappedFourierWeight ε K N n) *
    FourierCutoff.formEntry (A.normalizedEntry q) c m n

/-- The capped conjugation changes the real Fourier form by at most the
finite coefficient budget times the normalized kinetic energy. The bound
is uniform over both the retained cube and the cap. -/
theorem TrigTensor.cappedConjugatedForm_diff_le (A : TrigTensor) (q : Phase) (S : Finset Index)
    (c : Index → ℂ) {ε : ℝ} (hε : 0 ≤ ε) (K N : ℝ) :
    |A.cappedConjugatedForm q S c ε K N-FourierCutoff.energy S (A.normalizedEntry q) c 1| ≤
      A.exponentialConjugationBudget ε * ∑ n ∈ S, normalizedKineticWeight q n*‖c n‖^2 := by
  let D (m n : Index) := hopMajorant A ε (m-n)
  let t (n : Index) := Real.sqrt (normalizedKineticWeight q n)*‖c n‖
  have ht (n : Index) : t n^2 = normalizedKineticWeight q n * ‖c n‖^2 := by
    dsimp only [t]
    rw [mul_pow,Real.sq_sqrt (normalizedKineticWeight_nonneg q n)]
  have hr (m : Index) : ∑ n ∈ S, D m n ≤ A.exponentialConjugationBudget ε :=
    sum_hopMajorant_le A hε S (m-·) (fun _ _ h => sub_right_inj.mp h)
  have hc (n : Index) : ∑ m ∈ S, D m n ≤ A.exponentialConjugationBudget ε :=
    sum_hopMajorant_le A hε S (·-n) (fun _ _ h => sub_left_inj.mp h)
  have hschur := finite_schur_quadratic S D t (A.exponentialConjugationBudget ε)
    (fun m n => hopMajorant_nonneg _ hε _) hr hc
  simp only [TrigTensor.cappedConjugatedForm,FourierCutoff.energy, Pi.one_apply,one_mul,← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun m _ =>
    Finset.abs_sum_le_sum_abs _ _).trans ?_)
  have hsum : (∑ n ∈ S, t n^2) = ∑ n ∈ S, normalizedKineticWeight q n*‖c n‖^2 :=
    Finset.sum_congr rfl (fun n _ => ht n)
  rw [← hsum]
  refine le_trans (Finset.sum_le_sum fun m _ => Finset.sum_le_sum fun n _ => ?_) hschur
  let r := cappedFourierWeight ε K N m/cappedFourierWeight ε K N n
  let f := FourierCutoff.formEntry (A.normalizedEntry q) c m n
  change |r*f-f| ≤ _
  rw [show r*f-f = (r-1)*f by ring,abs_mul]
  by_cases hmn : m-n ∈ A.outgoing 0
  · have hterm : |FourierCutoff.formEntry (A.normalizedEntry q) c m n| ≤
        A.fourierCoefficientEntrySum (m-n)*(t m*t n) := by
      unfold FourierCutoff.formEntry
      refine (Complex.abs_re_le_norm _).trans ?_
      simp only [norm_mul,Complex.norm_conj]
      calc
        _ ≤ ‖c m‖ * (A.fourierCoefficientEntrySum (m-n)*
              (Real.sqrt (normalizedKineticWeight q m)*Real.sqrt (normalizedKineticWeight q n))*‖c n‖) := by
          gcongr
          exact A.normalizedEntry_le_kinetic q m n
        _ = _ := by dsimp [t]; ring
    have hratio := cappedFourierWeight_ratio_sub_one_le hε K N m n
    have hnn := sub_nonneg.mpr (Real.one_le_exp_iff.mpr (mul_nonneg hε (modeCubeRadius_nonneg (m-n))))
    exact (mul_le_mul hratio hterm (abs_nonneg _) hnn).trans_eq (by dsimp [D,hopMajorant]; rw [ite_eq_left hmn]; ring)
  · have hz := A.normalizedEntry_zero_outside q (fun h => hmn ((mem_outgoing_iff_sub A m n).mp h))
    simp [f,FourierCutoff.formEntry,hz,D,hopMajorant,hmn]

/-- A single small exponential rate gives half the original ellipticity
for the finite conjugated Fourier form, uniformly in the radii and cap. -/
theorem TrigTensor.exists_cappedConjugatedForm_floor (A : TrigTensor) {a : ℝ}
    (ha : 0 < a) (hell : RealElliptic A.field a) :
    ∃ ε > 0, ∀ (q : Phase) (S : Finset Index) (c : Index → ℂ) (K N : ℝ),
      (a/2)*(∑ n ∈ S, normalizedKineticWeight q n*‖c n‖^2) ≤ A.cappedConjugatedForm q S c ε K N := by
  obtain ⟨ε,hε,hb⟩ := A.exists_small_exponentialConjugationBudget ha
  refine ⟨ε,hε,fun q S c K N => ?_⟩
  let T := ∑ n ∈ S, normalizedKineticWeight q n*‖c n‖^2
  have hT : 0 ≤ T := Finset.sum_nonneg fun n _ => mul_nonneg (normalizedKineticWeight_nonneg q n) (sq_nonneg _)
  have hp : 0 < 4*Real.pi^2 := by positivity
  have hfloor := A.finite_cutoff_floor q S c 1 hell
  simp only [Pi.one_apply,one_pow,mul_one,modeWeight_physicalPhase_eq,mul_assoc,← Finset.mul_sum] at hfloor
  have hraw : a*T ≤ FourierCutoff.energy S (A.normalizedEntry q) c 1 := by
    apply (mul_le_mul_iff_right₀ hp).mp
    simpa only [T,mul_assoc,mul_left_comm a] using hfloor
  have hdiff := (abs_le.mp (A.cappedConjugatedForm_diff_le q S c hε.le K N)).1
  have hsmall := mul_le_mul_of_nonneg_right hb.le hT
  change -(A.exponentialConjugationBudget ε*T) ≤ _ at hdiff
  linarith only [hraw,hdiff,hsmall]

/-- Membership in the finite Fourier cube agrees with the real supremum radius. -/
theorem mem_modeCube_iff_radius_le (K : ℕ) (n : Index) :
    n ∈ modeCube K ↔ modeCubeRadius n ≤ K := by
  simp only [modeCube,Fintype.mem_piFinset,Finset.mem_Icc,modeCubeRadius,pi_norm_le_iff_of_nonempty,
    Real.norm_eq_abs,abs_le]
  exact forall_congr' fun j => by exact_mod_cast (Iff.rfl : (-(K : ℤ) ≤ n j ∧ n j ≤ K) ↔ _)

/-- Leaving the cube gives the paper's normalized exterior energy floor. -/
theorem outside_modeCube_normalized_floor (K : ℕ) (q : Phase) (hq : ∀ j, |q j| ≤ 1/2)
    (n : Index) (hn : n ∉ modeCube K) : ((K : ℝ)+1/2)^2 ≤ normalizedKineticWeight q n := by
  have hk (j : Fin 3) : |physicalPhase q j| ≤ Real.pi := by
    rw [physicalPhase,abs_mul,abs_of_nonneg (by positivity : 0 ≤ 2*Real.pi)]
    have hq' := mul_le_mul_of_nonneg_left (hq j) (by positivity : 0 ≤ 2*Real.pi)
    linarith only [hq']
  have h := outside_modeCube_floor K (physicalPhase q) hk n hn
  rw [modeWeight_physicalPhase_eq] at h
  rw [show (2*Real.pi*((K : ℝ)+1/2))^2 = (4*Real.pi^2)*((K : ℝ)+1/2)^2 by ring] at h
  exact (mul_le_mul_iff_right₀ (by positivity : 0 < 4*Real.pi^2)).mp h

/-- Weighted finite forcing is obtained by applying the same diagonal
weight to the unknown and right-hand side. -/
theorem TrigTensor.cappedConjugatedForm_of_forced_rows (A : TrigTensor) (q : Phase) (S : Finset Index)
    (ε K N s : ℝ) (c f : Index → ℂ)
    (hrow : ∀ m ∈ S, ∑ n ∈ S, A.normalizedEntry q m n*c n = (s : ℂ)*c m+f m) :
    let W := cappedFourierWeight ε K N
    let w (n : Index) := (W n : ℂ)*c n
    let g (n : Index) := (W n : ℂ)*f n
    A.cappedConjugatedForm q S w ε K N = s*(∑ n ∈ S, ‖w n‖^2) +
      ∑ n ∈ S, (conj (w n)*g n).re := by
  dsimp only
  let W := cappedFourierWeight ε K N
  let w (n : Index) := (W n : ℂ)*c n
  let g (n : Index) := (W n : ℂ)*f n
  change A.cappedConjugatedForm q S w ε K N = s*(∑ n ∈ S, ‖w n‖^2) +
      ∑ n ∈ S, (conj (w n)*g n).re
  unfold TrigTensor.cappedConjugatedForm
  have hterm (m n : Index) : (W m/W n)*FourierCutoff.formEntry (A.normalizedEntry q) w m n =
      (W m)^2*FourierCutoff.formEntry (A.normalizedEntry q) c m n := by
    have hf : FourierCutoff.formEntry (A.normalizedEntry q) w m n =
        W m*W n*FourierCutoff.formEntry (A.normalizedEntry q) c m n := by
      unfold FourierCutoff.formEntry
      have he : conj (w m)*(A.normalizedEntry q m n*w n) =
          (((W m*W n : ℝ) : ℂ))*(conj (c m)*(A.normalizedEntry q m n*c n)) := by
        simp only [w,map_mul,Complex.conj_ofReal,Complex.ofReal_mul]
        ring
      rw [he,Complex.re_ofReal_mul]
    rw [hf,← mul_assoc]
    have hW : W n ≠ 0 := (cappedFourierWeight_pos ε K N n).ne'
    congr 1
    field_simp
  change (∑ m ∈ S, ∑ n ∈ S, (W m/W n) * FourierCutoff.formEntry (A.normalizedEntry q) w m n) = _
  simp_rw [hterm,← Finset.mul_sum]
  rw [Finset.mul_sum,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro m hm
  have he : (∑ n ∈ S, FourierCutoff.formEntry (A.normalizedEntry q) c m n) =
      (conj (c m)*((s : ℂ)*c m+f m)).re := by
    rw [← hrow m hm,Finset.mul_sum,Complex.re_sum]
    rfl
  have hmass : (conj (c m)*c m).re = ‖c m‖^2 := by
    rw [← Complex.normSq_eq_conj_mul_self,Complex.ofReal_re,Complex.normSq_eq_norm_sq]
  have hshift : (conj (c m)*((s : ℂ)*c m+f m)).re = s*‖c m‖^2+(conj (c m)*f m).re := by
    rw [mul_add,Complex.add_re,show conj (c m)*((s : ℂ)*c m) = (s : ℂ)*(conj (c m)*c m) by ring,
      Complex.re_ofReal_mul,hmass]
  have hforce : (conj (w m)*g m).re = (W m)^2*(conj (c m)*f m).re := by
    have h : conj (w m)*g m = ((W m : ℂ)^2)*(conj (c m)*f m) := by
      simp only [w,g,map_mul,Complex.conj_ofReal]
      ring
    rw [h,← Complex.ofReal_pow,Complex.re_ofReal_mul]
  have hW : 0 ≤ W m := (cappedFourierWeight_pos ε K N m).le
  rw [he,hshift,hforce]
  simp only [w,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hW,mul_pow]
  ring

/-- Scalar absorption used after the weighted Fourier form equation. The
exterior weighted mass is bounded by the interior weighted mass plus one. -/
theorem weightedExteriorMass_le_of_energy {B I O : ℝ}
    (hB : 0 ≤ B) (hI : 0 ≤ I) (hO : 0 ≤ O)
    (henergy : (2*B+2)*O ≤ B*(I+O) + Real.sqrt (I+O)) : O ≤ I+1 := by
  have hk : (Real.sqrt (I+O))^2 = I+O := Real.sq_sqrt (add_nonneg hI hO)
  have hs : 2*Real.sqrt (I+O) ≤ I+O+1 := by
    nlinarith only [sq_nonneg (Real.sqrt (I+O)-1),hk]
  by_contra! h
  have hb := mul_nonneg hB (sub_nonneg.mpr (show I ≤ O by linarith [h]))
  nlinarith only [henergy,hs,h,hI,hb]

/-- The total weighted norm is bounded uniformly in the cap if the interior
norm is bounded and the exterior is above the absorption threshold. -/
theorem weightedTotalNorm_le_of_energy {B I O M : ℝ}
    (hB : 0 ≤ B) (hI : 0 ≤ I) (hO : 0 ≤ O) (hM : 0 ≤ M) (hIM : I ≤ M^2)
    (henergy : (2*B+2)*O ≤ B*(I+O) + Real.sqrt (I+O)) :
    Real.sqrt (I+O) ≤ 2*(1+M) := by
  have ho := weightedExteriorMass_le_of_energy hB hI hO henergy
  apply (Real.sqrt_le_left (by positivity : 0 ≤ 2*(1+M))).mpr
  nlinarith only [ho,hIM,hM,sq_nonneg M]

end PeriodicAcoustic
