import PeriodicAcoustic.AxialGenericityUnconditional
import PeriodicAcoustic.ComplexPhysicalPersistence
import Mathlib.Analysis.Normed.Algebra.Spectrum

/-! The deterministic rank-one window from the normalized frozen estimate
of the supplement. The limiting inverse and perturbation bounds are inputs. -/

noncomputable section

open Set Filter Module
open scoped BigOperators Topology

namespace PeriodicAcoustic.S05

def axialCore (a₀ : ℝ) : Field := fun x i j => a₀*axialStiffnessField 0 x i j

def remainder (A : Field) (a₀ : ℝ) : Field := affineField A (axialStiffnessField 0) (-a₀)

def normalizedField (A : Field) (a₀ δ : ℝ) : Field := affineField (axialCore a₀) (remainder A a₀) δ

def scale (a₀ s : ℝ) : ℝ := a₀/(s+a₀)

theorem normalization_identity (A : Field) {a₀ s : ℝ} (h : s+a₀ ≠ 0) (x : Cell) (i j : Fin 3) :
    scale a₀ s * affineField A (axialStiffnessField 0) s x i j =
      normalizedField A a₀ (scale a₀ s) x i j := by
  unfold scale normalizedField remainder axialCore affineField
  field_simp
  ring

theorem remainder_elliptic (A : Field) {a a₀ : ℝ} (hell : RealElliptic A a)
    (h₀ : 0 ≤ a₀) : RealElliptic (remainder A a₀) (a-a₀) := by
  intro x v
  have hj : v 0 ^ 2 ≤ ∑ i, v i ^ 2 :=
    Finset.single_le_sum (fun i _ => sq_nonneg (v i)) (Finset.mem_univ 0)
  have hb := mul_le_mul_of_nonneg_left hj h₀
  simp only [remainder, affineField, add_mul, mul_assoc, Finset.sum_add_distrib, ← Finset.mul_sum,
    axialStiffnessField_real_pairing]
  linarith only [hell x v,hb]

private theorem axialCore_bounded (a₀ : ℝ) : BoundedField (axialCore a₀) := by
  have hP := axialStiffnessField_bounded (0 : Fin 3)
  obtain ⟨b,hb⟩ := hP.bound
  refine ⟨fun i j => (hP.measurable i j).const_mul a₀,⟨|a₀| * b,fun i j => ?_⟩⟩
  filter_upwards [hb i j] with x hx
  simpa only [axialCore,abs_mul] using mul_le_mul_of_nonneg_left hx (abs_nonneg a₀)

theorem normalizedField_bounded (A : Field) (hA : BoundedField A) (a₀ δ : ℝ) :
    BoundedField (normalizedField A a₀ δ) :=
  affineField_bounded _ _ (axialCore_bounded a₀)
    (affineField_bounded A _ hA (axialStiffnessField_bounded 0) (-a₀)) δ

theorem normalizedField_elliptic (A : Field) {a₀ δ a : ℝ}
    (ha₀ : 0 ≤ a₀) (hδ : 0 ≤ δ) (hell : RealElliptic (remainder A a₀) a) :
    RealElliptic (normalizedField A a₀ δ) (δ*a) := by
  intro x v
  simp only [normalizedField,affineField,axialCore,add_mul,mul_assoc,Finset.sum_add_distrib,
    ← Finset.mul_sum,axialStiffnessField_real_pairing]
  have hh := mul_le_mul_of_nonneg_left (hell x v) hδ
  linarith only [hh, mul_nonneg ha₀ (sq_nonneg (v 0))]

/-- Exact ordinary-mass rescaling of each physical weak fibre. -/
theorem physical_present_iff_normalized (A : Field) (hA : BoundedField A)
    {a₀ s : ℝ} (ha₀ : 0 < a₀) (hs : 0 ≤ s) (k : Phase) (E : ℝ) :
    Present (affineField A (axialStiffnessField 0) s) k E ↔
      Present (normalizedField A a₀ (scale a₀ s)) k (scale a₀ s*E) := by
  let t := (s+a₀)/a₀
  have ht : 0 < t := div_pos (by positivity) ha₀
  have hRest : affineField (remainder A a₀) (axialCore a₀) t =
      affineField A (axialStiffnessField 0) s := by
    funext x i j
    simp only [t,affineField,remainder,axialCore]
    field_simp
    ring
  have hInv : t⁻¹ = scale a₀ s := inv_div _ _
  rw [← hRest]
  simpa only [normalizedField,hInv] using
    (present_reciprocal_affine (remainder A a₀) (axialCore a₀)
      (affineField_bounded A _ hA (axialStiffnessField_bounded 0) (-a₀))
      (axialCore_bounded a₀) k ht.ne' E)

/-- The smallness product obtained by multiplying the frozen inverse
bound and the perturbation bound. -/
def perturbationProduct (M C δ μ : ℝ) : ℝ :=
  M * Real.sqrt δ * Real.exp (C*Real.sqrt (1+μ))

theorem perturbationProduct_lt_one_of_log_window {M C δ μ : ℝ}
    (hM : 0 < M) (hC : 0 < C) (hδ : 0 < δ)
    (hL : 8*(C+M+1) ≤ Real.log δ⁻¹)
    (hμ : μ ≤ ((8*C)^2)⁻¹ * (Real.log δ⁻¹)^2) :
    perturbationProduct M C δ μ < 1 := by
  let L := Real.log δ⁻¹
  let q := L/(8*C)
  have hL₀ : 0 ≤ L := by linarith only [hM,hC,hL]
  have hq : 0 ≤ q := by dsimp [q]; positivity
  have hμq : μ ≤ q^2 := by
    rw [show q^2 = ((8*C)^2)⁻¹ * L^2 by dsimp only [q]; rw [div_pow,div_eq_mul_inv,mul_comm]]
    exact hμ
  have hroot : Real.sqrt (1+μ) ≤ 1+q := calc
    _ ≤ Real.sqrt ((1+q)^2) := Real.sqrt_le_sqrt (by nlinarith only [hμq,hq,sq_nonneg q])
    _ = _ := Real.sqrt_sq (by linarith only [hq])
  have hExp : C*Real.sqrt (1+μ) ≤ L/4 := by
    calc
      _ ≤ C*(1+q) := mul_le_mul_of_nonneg_left hroot hC.le
      _ = C+L/8 := by dsimp [q]; field_simp
      _ ≤ _ := by linarith only [hL,hM]
  have he : Real.exp (-L) = δ := by
    rw [Real.exp_neg,Real.exp_log (inv_pos.mpr hδ),inv_inv]
  have hsqrt : Real.sqrt δ = Real.exp (-L/2) := by
    have hsq : Real.exp (-L/2)^2 = δ := by
      rw [pow_two,← Real.exp_add,show -L/2 + -L/2 = -L by ring,he]
    rw [← hsq,Real.sqrt_sq (Real.exp_pos _).le]
  unfold perturbationProduct
  rw [hsqrt]
  calc
    _ ≤ M*Real.exp (-L/2)*Real.exp (L/4) :=
      mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hExp) (by positivity)
    _ = M*Real.exp (-L/4) := by
      rw [mul_assoc,← Real.exp_add,show -L/2+L/4 = -L/4 by ring]
    _ < 1 := by
      rw [show -L/4 = -(L/4) by ring,Real.exp_neg,← div_eq_mul_inv,div_lt_iff₀ (Real.exp_pos _),one_mul]
      exact (show M < L/4+1 by linarith only [hL,hC,hM]).trans_le (Real.add_one_le_exp _)

/-- The Banach algebra step in the normalized frozen comparison,
independently of the Hilbert norm used for its two estimates. -/
theorem frozen_additive_isUnit {R : Type*} [NormedRing R] [CompleteSpace R]
    (T : Rˣ) (V : R) {M C δ μ : ℝ}
    (hT : ‖((T⁻¹ : Rˣ) : R)‖ ≤ Real.exp (C*Real.sqrt (1+μ)))
    (hV : ‖V‖ ≤ M*Real.sqrt δ) (hsmall : perturbationProduct M C δ μ < 1) :
    IsUnit ((T : R)+V) := by
  have hB : ‖((T⁻¹ : Rˣ) : R)*V‖ < 1 := by
    refine ((norm_mul_le _ _).trans (mul_le_mul hT hV (norm_nonneg V) (Real.exp_pos _).le)).trans_lt ?_
    simpa only [perturbationProduct,mul_comm (Real.exp _)] using hsmall
  have hU := isUnit_one_sub_of_norm_lt_one (x := -(((T⁻¹ : Rˣ) : R)*V)) (by rwa [norm_neg])
  have hplus : IsUnit (1+((T⁻¹ : Rˣ) : R)*V) := by simpa only [sub_neg_eq_add] using hU
  have hinv : (T : R)*((T⁻¹ : Rˣ) : R) = 1 := by simp
  simpa only [mul_add,mul_one,← mul_assoc,hinv,one_mul] using T.isUnit.mul hplus

/-- For a fixed positive splitting, the normalized smallness test of the
supplement gives a physical log-squared window at every large parameter.
The input supplies the actual complex-fibre omission after the frozen
inverse and perturbation comparison. -/
theorem deterministic_rankOne_window (A : Field) (hA : BoundedField A)
    {a₀ b M C ε : ℝ} (ha₀ : 0 < a₀) (hb : 0 < b)
    (hell : RealElliptic (remainder A a₀) b)
    (hM : 0 < M) (hC : 0 < C) (hε : 0 < ε)
    (hfrozen : ∀ δ ∈ Ioc 0 ε, ∀ μ ≥ 0, perturbationProduct M C δ μ < 1 →
      ∃ z, ¬ ComplexPresent (normalizedField A a₀ δ) (normalizedField_bounded A hA a₀ δ) μ z) :
    ∃ c > 0, ∃ s₀ > 1, ∀ s ≥ s₀,
      NoFlatOn (affineField A (axialStiffnessField 0) s) (Icc 0 (c*s*(Real.log s)^2)) := by
  let B : ℝ := ((8*C)^2)⁻¹
  let L₀ := 8*(C+M+1)
  let c := B/(4*a₀)
  let s₀ := max 2 (max (a₀^2) (max (a₀/ε) (a₀*Real.exp L₀)))
  have hc : 0 < c := by dsimp [c,B]; positivity
  refine ⟨c,hc,s₀,(by norm_num : (1 : ℝ) < 2).trans_le (le_max_left _ _),?_⟩
  intro s hs E hE
  let δ := scale a₀ s
  let L := Real.log δ⁻¹
  have hs₂ : 2 ≤ s := (le_max_left _ _).trans hs
  have hs₀ : 0 < s := (by norm_num : (0 : ℝ) < 2).trans_le hs₂
  have hsa : a₀^2 ≤ s := (le_max_left _ _).trans ((le_max_right _ _).trans hs)
  have hsε : a₀/ε ≤ s :=
    (le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans hs))
  have hsExp : a₀*Real.exp L₀ ≤ s :=
    (le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans hs))
  have hδ : 0 < δ := div_pos ha₀ (by positivity)
  have hdε : δ ≤ ε := by
    apply (div_le_iff₀ (add_pos hs₀ ha₀)).2
    have htemp := (div_le_iff₀ hε).mp hsε
    nlinarith only [htemp,mul_nonneg hε.le ha₀.le]
  have hInv : δ⁻¹ = (s+a₀)/a₀ := inv_div _ _
  have hL₀ : L₀ ≤ L := by
    rw [← Real.log_exp L₀]
    apply Real.log_le_log (Real.exp_pos _)
    rw [hInv]
    apply (le_div_iff₀ ha₀).2
    nlinarith only [hsExp,ha₀]
  have hlog : 0 ≤ Real.log s := Real.log_nonneg ((by norm_num : (1 : ℝ) ≤ 2).trans hs₂)
  have hlogA : 2*Real.log a₀ ≤ Real.log s := by
    simpa only [Real.log_pow,Nat.cast_ofNat] using Real.log_le_log (sq_pos_of_pos ha₀) hsa
  have hL : Real.log s/2 ≤ L := by
    dsimp only [L]
    rw [hInv,Real.log_div (add_pos hs₀ ha₀).ne' ha₀.ne']
    have hlogS := Real.log_le_log hs₀ (le_add_of_nonneg_right ha₀.le)
    linarith only [hlogA,hlogS]
  have hdS : δ*s ≤ a₀ := by
    change a₀/(s+a₀)*s ≤ a₀
    rw [div_mul_eq_mul_div]
    exact (div_le_iff₀ (add_pos hs₀ ha₀)).2 (by nlinarith only [sq_nonneg a₀])
  have hμ : δ*E ≤ B*L^2 := calc
    _ ≤ δ*(c*s*(Real.log s)^2) := mul_le_mul_of_nonneg_left hE.2 hδ.le
    _ = c*(δ*s)*(Real.log s)^2 := by ring
    _ ≤ c*a₀*(Real.log s)^2 :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hdS hc.le) (sq_nonneg _)
    _ = B*(Real.log s/2)^2 := by dsimp [c]; field_simp; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (div_nonneg hlog (by norm_num)) hL 2) (by dsimp [B]; positivity)
  have hsmall := perturbationProduct_lt_one_of_log_window hM hC hδ hL₀ hμ
  obtain ⟨z,hz⟩ := hfrozen δ ⟨hδ,hdε⟩ (δ*E) (mul_nonneg hδ.le hE.1) hsmall
  classical
  apply not_forall.mp
  intro hFlat
  have hf : Flat (normalizedField A a₀ δ) (δ*E) :=
    fun k => (physical_present_iff_normalized A hA ha₀ hs₀.le k E).mp (hFlat k)
  exact hz ((flat_iff_complex_persistence _ _ (δ*b) (mul_pos hδ hb)
    (normalizedField_elliptic A ha₀.le hδ.le hell) _).mp hf z)

/-- The all-energy countable statement applies to every positive scale
independently of the deterministic estimate. -/
theorem positive_rankOne_exceptions_countable (A : Field) (hA : BoundedField A)
    (hSym : ∀ x i j, A x i j = A x j i) {a : ℝ} (ha : 0 < a) (hell : RealElliptic A a) :
    {s ∈ Ioi (0 : ℝ) | ¬ NoFlatOn (affineField A (axialStiffnessField 0) s) univ}.Countable := by
  apply (axialAdjustment_flat_parameters_countable A hA hSym 0).mono
  rintro s ⟨hs,hbad⟩
  exact ⟨⟨a,ha,axial_add_nonneg_elliptic A hell 0 hs.le⟩,hbad⟩

end PeriodicAcoustic.S05
