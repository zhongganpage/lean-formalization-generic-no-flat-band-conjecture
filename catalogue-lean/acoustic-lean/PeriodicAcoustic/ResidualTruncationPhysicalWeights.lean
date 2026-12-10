import PeriodicAcoustic.ResidualQuantitativeTruncation
import PeriodicAcoustic.FieldMultiplier
import PeriodicAcoustic.FourierDomain

/-! Bounded Fourier multipliers and approximation of physical weak forms
for a fixed cap in the quantitative truncation argument. -/

noncomputable section

open UnitAddTorus Filter
open scoped Topology InnerProductSpace ComplexConjugate

namespace PeriodicAcoustic

attribute [local instance] circleHaarMeasureSpace

/-- Any bounded diagonal Fourier multiplier preserves the physical form
domain at every phase. Its shifted gradients are multiplied by the same
Fourier symbol. -/
theorem exists_formVector_bounded_fourierMultiplier (k : Phase) (u : FormVector k)
    (W : Index → ℂ) {M : ℝ} (hM : 0 ≤ M) (hW : ∀ n, ‖W n‖ ≤ M) :
    ∃ v : FormVector k, (∀ n, mFourierCoeff v.val n = W n*mFourierCoeff u.val n) ∧
      ∀ j n, mFourierCoeff (v.grad j) n = W n*mFourierCoeff (u.grad j) n := by
  let c (n : Index) := W n*mFourierCoeff u.val n
  have hsq (n : Index) : ‖c n‖^2 ≤ M^2*‖mFourierCoeff u.val n‖^2 := by
    dsimp only [c]
    rw [norm_mul,mul_pow]
    exact mul_le_mul_of_nonneg_right ((sq_le_sq₀ (norm_nonneg _) hM).mpr (hW n)) (sq_nonneg _)
  have hm : Summable fun n => ‖c n‖^2 :=
    Summable.of_nonneg_of_le (fun _ => sq_nonneg _) hsq ((hasSum_sq_mFourierCoeff u.val).summable.mul_left _)
  have hg : Summable fun n => modeWeight k n*‖c n‖^2 := by
    apply Summable.of_nonneg_of_le (fun n => mul_nonneg (modeWeight_nonneg k n) (sq_nonneg _)) _
      ((gradient_parseval k u.val u.grad u.grad_coeff).summable.mul_left (M^2))
    intro n
    have h := mul_le_mul_of_nonneg_left (hsq n) (modeWeight_nonneg k n)
    simpa only [mul_left_comm (modeWeight k n),mul_assoc] using h
  obtain ⟨v,hv⟩ := (exists_formVector_iff k c).mpr ⟨hm,hg⟩
  refine ⟨v,hv,fun j n => ?_⟩
  rw [v.grad_coeff,hv,u.grad_coeff]
  dsimp [c]
  ring

/-- At any fixed cap the weighted solution and the twice-weighted test
function both lie in the same physical form domain. -/
theorem exists_formVector_capped_fourierWeights (k : Phase) (u : FormVector k) {ε : ℝ} (hε : 0 ≤ ε)
    (K N : ℝ) :
    let W n := (cappedFourierWeight ε K N n : ℂ)
    ∃ w v : FormVector k,
      (∀ n, mFourierCoeff w.val n = W n*mFourierCoeff u.val n) ∧
      (∀ n, mFourierCoeff v.val n = (W n)^2*mFourierCoeff u.val n) := by
  dsimp only
  let W n := (cappedFourierWeight ε K N n : ℂ)
  have hW (n : Index) : ‖W n‖ ≤ Real.exp (ε*N) := by
    dsimp only [W]
    rw [Complex.norm_real,Real.norm_eq_abs,abs_of_pos (cappedFourierWeight_pos _ _ _ _)]
    exact cappedFourierWeight_le_exp_cap hε K N n
  obtain ⟨w,hw, _⟩ := exists_formVector_bounded_fourierMultiplier k u W (Real.exp_pos _).le hW
  obtain ⟨v,hv, _⟩ := exists_formVector_bounded_fourierMultiplier k w W (Real.exp_pos _).le hW
  exact ⟨w,v,hw,fun n => by rw [hv,hw,pow_two,mul_assoc]⟩

/-- Approximating both physical form arguments by Fourier sections recovers
the full weak form by norm continuity of each coefficient multiplication. -/
theorem tendsto_weakForm_truncateBoth (A : Field) (hA : BoundedField A) (k : Phase) (v u : FormVector k) :
    Tendsto (fun S => weakForm A (truncateFormVector k S v) (truncateFormVector k S u))
      atTop (𝓝 (weakForm A v u)) := by
  simp_rw [weakForm_eq_fieldEntryCLM A hA]
  refine tendsto_finsetSum _ (fun i _ => tendsto_finsetSum _ (fun j _ => ?_))
  exact (tendsto_truncate_grad k v i).inner (𝕜 := ℂ)
    ((fieldEntryCLM A hA i j).continuous.continuousAt.tendsto.comp (tendsto_truncate_grad k u j))

/-- The weak pairing of two truncated physical form vectors is exactly the
finite normalized matrix pairing times 4π². -/
theorem TrigTensor.weakForm_truncateBoth_eq_normalized_matrix (A : TrigTensor) (q : Phase)
    (S : Finset Index) (v u : FormVector (physicalPhase q)) :
    weakForm A.field (truncateFormVector (physicalPhase q) S v) (truncateFormVector (physicalPhase q) S u) =
      ((4*Real.pi^2 : ℝ) : ℂ) * ∑ m ∈ S, conj (mFourierCoeff v.val m) *
        (∑ n ∈ S, A.normalizedEntry q m n*mFourierCoeff u.val n) := by
  classical
  let k := physicalPhase q
  let vS := truncateFormVector k S v
  let uS := truncateFormVector k S u
  have hv (n : Index) : mFourierCoeff vS.val n = if n ∈ S then mFourierCoeff v.val n else 0 :=
    fourierCoeff_polynomial S _ n
  have hu (n : Index) : mFourierCoeff uS.val n = if n ∈ S then mFourierCoeff u.val n else 0 :=
    fourierCoeff_polynomial S _ n
  have hout (n : Index) (hn : n ∉ S) : mFourierCoeff vS.val n = 0 := by simp only [hv,ite_eq_right hn]
  have hrow (m : Index) : weakForm A.field (modeVector k m) uS =
      ∑ n ∈ S, A.blochEntry k m n*mFourierCoeff u.val n := by
    rw [weakForm_outgoing]
    simp only [hu,← A.blochEntry_hermitian,mul_ite,mul_zero]
    rw [← Finset.sum_filter,
      show (A.outgoing m).filter (· ∈ S) = S ∩ A.outgoing m by ext; simp [and_comm]]
    apply Finset.sum_subset Finset.inter_subset_left
    intro n hn hno
    have hno' : n ∉ A.outgoing m := by simpa only [Finset.mem_inter,hn,true_and] using hno
    have hz := shifted_blochEntry_zero_outside A k 0 hno'
    simp only [Complex.ofReal_zero,ite_self,sub_zero] at hz
    rw [A.blochEntry_hermitian k m n,hz,map_zero,zero_mul]
  have hscaled (m n : Index) : A.blochEntry k m n = ((4*Real.pi^2 : ℝ) : ℂ)*A.normalizedEntry q m n :=
    A.physical_entry_eq_scaled q m n
  change weakForm A.field vS uS = _
  rw [weakForm_eq_sum_of_fourier_support A.boundedField vS uS S hout,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro m hm
  rw [hrow,hv,ite_eq_left hm]
  simp_rw [hscaled,mul_assoc,← Finset.mul_sum]
  ring

/-- The finite coefficient estimate passes through physical form-domain
truncation. Here `w` and `v` are `Wu` and `W²u` for a fixed cap. -/
theorem TrigTensor.cappedFourier_weakForm_diff_le (A : TrigTensor) (q : Phase)
    (u w v : FormVector (physicalPhase q)) {ε : ℝ} (hε : 0 ≤ ε) (K N : ℝ)
    (hw : ∀ n, mFourierCoeff w.val n = (cappedFourierWeight ε K N n : ℂ)*mFourierCoeff u.val n)
    (hv : ∀ n, mFourierCoeff v.val n = (cappedFourierWeight ε K N n : ℂ)^2*mFourierCoeff u.val n) :
    |(weakForm A.field v u).re-(weakForm A.field w w).re| ≤
      A.exponentialConjugationBudget ε*kinetic (physicalPhase q) (mFourierCoeff w.val) := by
  let k := physicalPhase q
  let c := mFourierCoeff u.val
  let d := mFourierCoeff w.val
  let P := 4*Real.pi^2
  have hP : 0 < P := by dsimp [P]; positivity
  have hfinite (S : Finset Index) :
      |(weakForm A.field (truncateFormVector k S v) (truncateFormVector k S u)).re -
        (weakForm A.field (truncateFormVector k S w) (truncateFormVector k S w)).re| ≤
          A.exponentialConjugationBudget ε*(∑ n ∈ S, modeWeight k n*‖d n‖^2) := by
    let f (m : Index) := ∑ n ∈ S, A.normalizedEntry q m n*c n
    have heqF := A.cappedConjugatedForm_of_forced_rows q S ε K N 0 c f (by intro; simp [f])
    simp only [zero_mul,zero_add] at heqF
    have hconj : A.cappedConjugatedForm q S d ε K N =
        ∑ n ∈ S, (conj (mFourierCoeff v.val n)*f n).re := by
      have hd : d = fun n => (cappedFourierWeight ε K N n : ℂ)*c n := funext hw
      rw [hd,heqF]
      apply Finset.sum_congr rfl
      intro n _
      rw [hv]
      congr 1
      simp only [map_mul,map_pow,Complex.conj_ofReal]
      ring
    have hvu : (weakForm A.field (truncateFormVector k S v) (truncateFormVector k S u)).re =
        P*A.cappedConjugatedForm q S d ε K N := by
      rw [A.weakForm_truncateBoth_eq_normalized_matrix,Complex.re_ofReal_mul,hconj,Complex.re_sum]
    have hww : (weakForm A.field (truncateFormVector k S w) (truncateFormVector k S w)).re =
        P*FourierCutoff.energy S (A.normalizedEntry q) d 1 := by
      rw [A.weakForm_truncateBoth_eq_normalized_matrix,Complex.re_ofReal_mul]
      simp only [FourierCutoff.energy,FourierCutoff.formEntry,Pi.one_apply,one_mul,Finset.mul_sum,Complex.re_sum,d,P]
    have hkin : (∑ n ∈ S, modeWeight k n*‖d n‖^2) =
        P*∑ n ∈ S, normalizedKineticWeight q n*‖d n‖^2 := by
      simp_rw [k,modeWeight_physicalPhase_eq,P,mul_assoc,Finset.mul_sum]
    rw [hvu,hww,← mul_sub,abs_mul,abs_of_pos hP,hkin,mul_left_comm (A.exponentialConjugationBudget ε)]
    exact mul_le_mul_of_nonneg_left (A.cappedConjugatedForm_diff_le q S d hε K N) hP.le
  have huv := Complex.continuous_re.continuousAt.tendsto.comp (tendsto_weakForm_truncateBoth A.field A.boundedField k v u)
  have hww := Complex.continuous_re.continuousAt.tendsto.comp (tendsto_weakForm_truncateBoth A.field A.boundedField k w w)
  have hkin : Tendsto (fun S : Finset Index => ∑ n ∈ S, modeWeight k n*‖d n‖^2) atTop
      (𝓝 (kinetic k d)) := (gradient_parseval k w.val w.grad w.grad_coeff).summable.hasSum
  exact le_of_tendsto_of_tendsto' (huv.sub hww).abs (tendsto_const_nhds.mul hkin) hfinite

/-- A uniform small rate gives the paper's physical weighted coercivity
before applying the exact forced weak equation. -/
theorem TrigTensor.exists_cappedFourier_weakForm_floor (A : TrigTensor) {a : ℝ}
    (ha : 0 < a) (hell : RealElliptic A.field a) :
    ∃ ε > 0, ∀ (q : Phase) (u : FormVector (physicalPhase q)) (K N : ℝ),
      let W n := (cappedFourierWeight ε K N n : ℂ)
      ∃ w v : FormVector (physicalPhase q),
        (∀ n, mFourierCoeff w.val n = W n*mFourierCoeff u.val n) ∧
        (∀ n, mFourierCoeff v.val n = (W n)^2*mFourierCoeff u.val n) ∧
        (a/2)*kinetic (physicalPhase q) (mFourierCoeff w.val) ≤ (weakForm A.field v u).re := by
  obtain ⟨ε,hε,hδ⟩ := A.exists_small_exponentialConjugationBudget ha
  refine ⟨ε,hε,fun q u K N => ?_⟩
  obtain ⟨w,v,hw,hv⟩ := exists_formVector_capped_fourierWeights (physicalPhase q) u hε.le K N
  refine ⟨w,v,hw,hv,?_⟩
  have hnorm : 0 ≤ kinetic (physicalPhase q) (mFourierCoeff w.val) :=
    tsum_nonneg fun n => mul_nonneg (modeWeight_nonneg _ _) (sq_nonneg _)
  have hsmall := mul_le_mul_of_nonneg_right hδ.le hnorm
  have hdiff := (abs_le.mp (A.cappedFourier_weakForm_diff_le q u w v hε.le K N hw hv)).1
  have hfloor := weakForm_floor A.boundedField hell w
  linarith only [hsmall,hdiff,hfloor]

end PeriodicAcoustic
