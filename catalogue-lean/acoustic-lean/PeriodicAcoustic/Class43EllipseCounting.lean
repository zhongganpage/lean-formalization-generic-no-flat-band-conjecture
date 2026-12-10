import PeriodicAcoustic.Class43TransversePhaseControl
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls

/-! The unfolded volume comparison for constant transverse matrices in Class 43. -/

noncomputable section

open Filter Set MeasureTheory UnitAddTorus
open scoped BigOperators ENNReal Topology InnerProductSpace ComplexConjugate

namespace PeriodicAcoustic.Class43

attribute [local instance] circleHaarMeasureSpace

abbrev TransversePhase := Fin 2 → ℝ
abbrev TransverseIndex := Fin 2 → ℤ

/-- A square representing one period of each transverse quasimomentum. -/
def transversePhaseBox (p : ℝ) : Set TransversePhase := {x | ∀ i, x i ∈ Ioc 0 p}

/-- The reciprocal lattice shift for transverse integer label `m`. -/
def transverseLatticeShift (p : ℝ) (m : TransverseIndex) : TransversePhase :=
  fun i => p*(m i : ℝ)

theorem transversePhaseBox_measurable (p : ℝ) : MeasurableSet (transversePhaseBox p) :=
  MeasurableSet.univ_pi' fun _ => measurableSet_Ioc

theorem transversePhaseBox_volume {p : ℝ} (hp : 0 ≤ p) :
    volume (transversePhaseBox p) = ENNReal.ofReal (p^2) := by
  have he : transversePhaseBox p = Set.pi univ (fun _ : Fin 2 => Ioc (0 : ℝ) p) := by
    ext x
    simp [transversePhaseBox]
  rw [he,volume_pi_pi]
  simp only [Real.volume_Ioc,sub_zero,Finset.prod_const,Finset.card_univ,Fintype.card_fin]
  rw [ENNReal.ofReal_pow hp]

private def unfoldPhaseBox (p : ℝ) (s : TransversePhase) (m : TransverseIndex) : Set TransversePhase :=
  (fun x => x-(s+transverseLatticeShift p m)) ⁻¹' transversePhaseBox p

private theorem unfoldPhaseBox_pairwise {p : ℝ} (hp : 0 < p) (s : TransversePhase) :
    Pairwise (fun m n => Disjoint (unfoldPhaseBox p s m) (unfoldPhaseBox p s n)) := by
  intro m n hmn
  apply Set.disjoint_left.mpr
  intro x hm hn
  apply hmn
  funext j
  have hmj : x j-(s j+p*(m j : ℝ)) ∈ Ioc (0 : ℝ) p := hm j
  have hnj : x j-(s j+p*(n j : ℝ)) ∈ Ioc (0 : ℝ) p := hn j
  rcases lt_trichotomy (m j) (n j) with hj | hj | hj
  · have hZ : m j+1 ≤ n j := by omega
    have hR : (m j : ℝ)+1 ≤ (n j : ℝ) := by exact_mod_cast hZ
    have hd := mul_le_mul_of_nonneg_left hR hp.le
    exfalso
    linarith only [hmj.2, hnj.1, hd]
  · exact hj
  · have hZ : n j+1 ≤ m j := by omega
    have hR : (n j : ℝ)+1 ≤ (m j : ℝ) := by exact_mod_cast hZ
    have hd := mul_le_mul_of_nonneg_left hR hp.le
    exfalso
    linarith only [hnj.2, hmj.1, hd]

/-- Phases in a single period whose translated reciprocal lattice
intersects the measurable test set. -/
def transversePeriodizedSet (p : ℝ) (s : TransversePhase) (K : Set TransversePhase) :
    Set TransversePhase :=
  transversePhaseBox p ∩ ⋃ m : TransverseIndex,
    (fun b => b+(s+transverseLatticeShift p m)) ⁻¹' K

/-- Unfolding one phase square sends the test sets for distinct lattice
labels into disjoint parts of the original set. This bound counts each
lattice label separately before unfolding. -/
theorem transversePeriodizedSet_tsum_volume_le {p : ℝ} (hp : 0 < p) (s : TransversePhase)
    {K : Set TransversePhase} (hK : MeasurableSet K) :
    (∑' m : TransverseIndex,
      volume (transversePhaseBox p ∩ (fun b => b+(s+transverseLatticeShift p m)) ⁻¹' K)) ≤ volume K := by
  let B := transversePhaseBox p
  let T (m : TransverseIndex) (x : TransversePhase) := x+(s+transverseLatticeShift p m)
  let U (m : TransverseIndex) := K ∩ unfoldPhaseBox p s m
  have hpre (m : TransverseIndex) : B ∩ T m ⁻¹' K = T m ⁻¹' U m := by
    ext b
    simp only [U,unfoldPhaseBox,T,mem_inter_iff,mem_preimage,add_sub_cancel_right]
    exact and_comm
  have hU (m : TransverseIndex) : MeasurableSet (U m) :=
    hK.inter ((transversePhaseBox_measurable p).preimage (continuous_id.sub continuous_const).measurable)
  have hdisj : Pairwise (fun m n => Disjoint (U m) (U n)) := by
    intro m n hmn
    exact (unfoldPhaseBox_pairwise hp s hmn).mono inter_subset_right inter_subset_right
  change (∑' m, volume (B ∩ T m ⁻¹' K)) ≤ volume K
  simp_rw [hpre]
  calc
    _ = ∑' m, volume (U m) := by
      apply tsum_congr
      intro m
      exact (measurePreserving_add_right (volume : Measure TransversePhase)
        (s+transverseLatticeShift p m)).measure_preimage (hU m).nullMeasurableSet
    _ = volume (⋃ m, U m) := (measure_iUnion hdisj hU).symm
    _ ≤ volume K := measure_mono (iUnion_subset fun _ => inter_subset_left)

/-- The union of bad phases has measure at most the unfolded test set. -/
theorem transversePeriodizedSet_volume_le {p : ℝ} (hp : 0 < p) (s : TransversePhase)
    {K : Set TransversePhase} (hK : MeasurableSet K) :
    volume (transversePeriodizedSet p s K) ≤ volume K := by
  rw [transversePeriodizedSet,inter_iUnion]
  exact (measure_iUnion_le _).trans (transversePeriodizedSet_tsum_volume_le hp s hK)

/-- Quadratic energy of a free transverse momentum. -/
def transverseQuadratic (M : Matrix (Fin 2) (Fin 2) ℝ) (v : TransversePhase) : ℝ :=
  ∑ i, ∑ j, M i j*(v i*v j)

theorem transverseQuadratic_continuous (M : Matrix (Fin 2) (Fin 2) ℝ) :
    Continuous (transverseQuadratic M) := by
  unfold transverseQuadratic
  fun_prop

/-- The ellipse, possibly empty or degenerate at nonpositive energy. -/
def transverseEllipse (M : Matrix (Fin 2) (Fin 2) ℝ) (e : ℝ) : Set TransversePhase :=
  {v | transverseQuadratic M v ≤ e}

theorem transverseEllipse_measurable (M : Matrix (Fin 2) (Fin 2) ℝ) (e : ℝ) :
    MeasurableSet (transverseEllipse M e) :=
  (isClosed_le (transverseQuadratic_continuous M) continuous_const).measurableSet

/-- A square root of the positive transverse quadratic form with the
determinant normalization used in Lebesgue change of variables. -/
def ellipseCholesky (M : Matrix (Fin 2) (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![Real.sqrt (M 0 0), M 0 1 / Real.sqrt (M 0 0); 0, Real.sqrt M.det / Real.sqrt (M 0 0)]

theorem ellipseCholesky_det (M : Matrix (Fin 2) (Fin 2) ℝ) (hM : 0 < M 0 0) :
    LinearMap.det (Matrix.toLin' (ellipseCholesky M)) = Real.sqrt M.det := by
  rw [← LinearMap.det_toMatrix',LinearMap.toMatrix'_toLin',Matrix.det_fin_two]
  simp [ellipseCholesky]
  field_simp [(Real.sqrt_pos.2 hM).ne']

theorem ellipseCholesky_norm_sq (M : Matrix (Fin 2) (Fin 2) ℝ)
    (hsym : ∀ i j, M i j = M j i) (hM : 0 < M 0 0) (hdet : 0 ≤ M.det)
    (v : TransversePhase) :
    ‖(WithLp.toLp 2 (Matrix.toLin' (ellipseCholesky M) v) : EuclideanSpace ℝ (Fin 2))‖^2 =
      transverseQuadratic M v := by
  let a := Real.sqrt (M 0 0)
  let b := M 0 1/a
  let d := Real.sqrt M.det/a
  have ha : a^2 = M 0 0 := Real.sq_sqrt hM.le
  have ha' : a ≠ 0 := (Real.sqrt_pos.2 hM).ne'
  have hab : a*b = M 0 1 := by dsimp [b]; field_simp [ha']
  have hbd : b^2+d^2 = M 1 1 := by
    dsimp [b,d]
    rw [div_pow,div_pow,ha,Real.sq_sqrt hdet,← add_div]
    apply (div_eq_iff hM.ne').mpr
    rw [Matrix.det_fin_two,hsym 1 0]
    ring
  rw [EuclideanSpace.real_norm_sq_eq]
  have h₀₀ : ellipseCholesky M 0 0 = a := rfl
  have h₀₁ : ellipseCholesky M 0 1 = b := rfl
  have h₁₀ : ellipseCholesky M 1 0 = 0 := rfl
  have h₁₁ : ellipseCholesky M 1 1 = d := rfl
  simp only [Fin.sum_univ_two,transverseQuadratic,Matrix.toLin'_apply,Matrix.mulVec,dotProduct,
    h₀₀,h₀₁,h₁₀,h₁₁,zero_mul,zero_add]
  change (a*v 0+b*v 1)^2+(d*v 1)^2 = _
  calc
    _ = a^2*(v 0)^2+2*(a*b)*v 0*v 1+(b^2+d^2)*(v 1)^2 := by ring
    _ = _ := by rw [ha,hab,hbd,hsym 1 0]; ring

/-- Exact planar Lebesgue area of the transverse momentum ellipse. -/
theorem transverseEllipse_volume (M : Matrix (Fin 2) (Fin 2) ℝ)
    (hsym : ∀ i j, M i j = M j i) (hM : 0 < M 0 0) (hdet : 0 < M.det) (e : ℝ) :
    volume (transverseEllipse M e) = ENNReal.ofReal (Real.pi * max e 0 / Real.sqrt M.det) := by
  let T := Matrix.toLin' (ellipseCholesky M)
  have hT : LinearMap.det T = Real.sqrt M.det := ellipseCholesky_det M hM
  have hs : 0 < Real.sqrt M.det := Real.sqrt_pos.2 hdet
  by_cases he : 0 ≤ e
  · let disk := Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) (Real.sqrt e)
    let B := (WithLp.toLp 2 : TransversePhase → EuclideanSpace ℝ (Fin 2)) ⁻¹' disk
    have heq : transverseEllipse M e = T ⁻¹' B := by
      ext v
      simp only [transverseEllipse,mem_ofPred_eq,mem_preimage,B,disk,Metric.mem_closedBall,dist_zero_right]
      rw [← ellipseCholesky_norm_sq M hsym hM hdet.le v]
      rw [← sq_le_sq₀ (norm_nonneg _) (Real.sqrt_nonneg e),Real.sq_sqrt he]
    have hB : volume B = ENNReal.ofReal e * ENNReal.ofReal Real.pi := by
      rw [(PiLp.volume_preserving_toLp (Fin 2)).measure_preimage
        (Metric.isClosed_closedBall.measurableSet.nullMeasurableSet : NullMeasurableSet disk volume)]
      rw [EuclideanSpace.volume_closedBall_fin_two,← ENNReal.ofReal_pow (Real.sqrt_nonneg e),Real.sq_sqrt he]
    rw [heq,Measure.addHaar_preimage_linearMap volume (hT.trans_ne hs.ne'),hB,hT,
      abs_of_nonneg (inv_nonneg.mpr hs.le),max_eq_left he,← mul_assoc,
      ← ENNReal.ofReal_mul (inv_nonneg.mpr hs.le), ← ENNReal.ofReal_mul (mul_nonneg (inv_nonneg.mpr hs.le) he)]
    congr 1
    ring
  · have hzero : transverseEllipse M e = ∅ := by
      apply Set.eq_empty_iff_forall_notMem.mpr
      intro v hv
      change transverseQuadratic M v ≤ e at hv
      rw [← ellipseCholesky_norm_sq M hsym hM hdet.le v] at hv
      exact he (le_trans (sq_nonneg _) hv)
    rw [hzero,measure_empty,max_eq_right (le_of_not_ge he),mul_zero,zero_div,ENNReal.ofReal_zero]

abbrev NonzeroAxialLabel := {r : ℤ // r ≠ 0}

/-- The finite sum of the active energy allowances for nonzero axial labels. -/
def axialEllipseAreaSum (a E : ℝ) : ℝ :=
  ∑' r : NonzeroAxialLabel, max (E-a*(2*Real.pi*(r : ℤ))^2) 0

private theorem axialEllipse_cutoff {a : ℝ} (ha : 0 < a) (H : ℝ) :
    ∃ S : Finset NonzeroAxialLabel, ∀ E ≤ H, ∀ r ∉ S,
      max (E-a*(2*Real.pi*(r : ℤ))^2) 0 = 0 := by
  classical
  let C := a*(2*Real.pi)^2
  have hC : 0 < C := by dsimp [C]; positivity
  obtain ⟨K,hK⟩ := exists_int_gt (max 1 (H/C))
  let J := (fun r : NonzeroAxialLabel => (r : ℤ)) ⁻¹' Icc (-K) K
  have hJ : J.Finite := (Set.finite_Icc (-K) K).preimage Subtype.coe_injective.injOn
  refine ⟨hJ.toFinset, ?_⟩
  intro E hE r hr
  have hKr : K ≤ |(r : ℤ)| := by
    by_contra! hlt
    exact hr (hJ.mem_toFinset.mpr (abs_le.mp hlt.le))
  have hKr' : (K : ℝ) ≤ |((r : ℤ) : ℝ)| := by exact_mod_cast hKr
  have h1 : 1 ≤ |((r : ℤ) : ℝ)| := (le_max_left _ _).trans (hK.le.trans hKr')
  have hn : |((r : ℤ) : ℝ)| ≤ ((r : ℤ) : ℝ)^2 := by
    rw [← sq_abs]
    nlinarith [mul_nonneg (sub_nonneg.mpr h1) (abs_nonneg ((r : ℤ) : ℝ))]
  have hHC : H ≤ C*((r : ℤ) : ℝ)^2 := by
    have hC' := (le_max_right (1 : ℝ) (H/C)).trans (hK.le.trans (hKr'.trans hn))
    exact ((div_le_iff₀ hC).mp hC').trans_eq (mul_comm _ _)
  have he : C*((r : ℤ) : ℝ)^2 = a*(2*Real.pi*(r : ℤ))^2 := by dsimp [C]; ring
  exact max_eq_right (sub_nonpos.mpr (hE.trans (hHC.trans_eq he)))

theorem axialEllipseAreaSum_summable {a : ℝ} (ha : 0 < a) (E : ℝ) :
    Summable (fun r : NonzeroAxialLabel => max (E-a*(2*Real.pi*(r : ℤ))^2) 0) := by
  obtain ⟨S,hS⟩ := axialEllipse_cutoff ha E
  exact summable_of_ne_finset_zero (hS E le_rfl)

/-- Only finitely many labels contribute on any bounded-above energy
interval, so the sum is continuous and a strict test has energy slack. -/
theorem axialEllipseAreaSum_continuous {a : ℝ} (ha : 0 < a) : Continuous (axialEllipseAreaSum a) := by
  apply continuous_iff_continuousAt.mpr
  intro E
  obtain ⟨S,hS⟩ := axialEllipse_cutoff ha (E+1)
  let F := fun e => ∑ r ∈ S, max (e-a*(2*Real.pi*(r : ℤ))^2) 0
  have hF : Continuous F := by unfold F; fun_prop
  apply hF.continuousAt.congr
  filter_upwards [Iic_mem_nhds (lt_add_one E)] with e he
  exact (tsum_eq_sum (hS e he)).symm

/-- A strict measure estimate leaves a phase at which every nonzero axial
label and every transverse reciprocal momentum has energy above the test. -/
theorem exists_phase_of_axialEllipseAreaSum (M : Matrix (Fin 2) (Fin 2) ℝ)
    (hsym : ∀ i j, M i j = M j i) (hM : 0 < M 0 0) (hdet : 0 < M.det)
    {a : ℝ} (ha : 0 < a) (E : ℝ) (c : TransversePhase)
    (hsize : axialEllipseAreaSum a E < 4*Real.pi*Real.sqrt M.det) :
    ∃ b ∈ transversePhaseBox (2*Real.pi), ∀ (r : ℤ), r ≠ 0 → ∀ m : TransverseIndex,
      E-a*(2*Real.pi*r)^2 <
        transverseQuadratic M (shiftedTransversePhase b c r+transverseLatticeShift (2*Real.pi) m) := by
  let p := 2*Real.pi
  let B := transversePhaseBox p
  let W (r : NonzeroAxialLabel) := E-a*(2*Real.pi*(r : ℤ))^2
  let V (r : NonzeroAxialLabel) :=
    transversePeriodizedSet p (shiftedTransversePhase 0 c r) (transverseEllipse M (W r))
  let Bad := ⋃ r, V r
  let F := fun r => max (W r) (0 : ℝ)
  let C := Real.pi/Real.sqrt M.det
  have hp : 0 < p := by dsimp [p]; positivity
  have hC : 0 < C := by dsimp [C]; positivity
  have hfs : Summable F := axialEllipseAreaSum_summable ha E
  have hbd (r : NonzeroAxialLabel) : volume (V r) ≤ ENNReal.ofReal (C*F r) := by
    refine (transversePeriodizedSet_volume_le hp _ (transverseEllipse_measurable M _)).trans_eq ?_
    rw [transverseEllipse_volume M hsym hM hdet]
    dsimp [C,F]
    ring_nf
  have hvol : volume Bad < volume B := calc
    _ ≤ ∑' r, volume (V r) := measure_iUnion_le _
    _ ≤ ∑' r, ENNReal.ofReal (C*F r) := ENNReal.tsum_le_tsum hbd
    _ = ENNReal.ofReal (C*axialEllipseAreaSum a E) := by
      rw [← ENNReal.ofReal_tsum_of_nonneg (fun r => mul_nonneg hC.le (le_max_right _ _)) (hfs.mul_left C)]
      rw [hfs.tsum_mul_left]
      rfl
    _ < _ := by
      rw [transversePhaseBox_volume hp.le]
      apply (ENNReal.ofReal_lt_ofReal_iff (sq_pos_of_pos hp)).mpr
      have h := mul_lt_mul_of_pos_left hsize hC
      calc
        C*axialEllipseAreaSum a E < C*(4*Real.pi*Real.sqrt M.det) := h
        _ = p^2 := by
          dsimp [C,p]
          field_simp [(Real.sqrt_pos.2 hdet).ne']
          ring
  have hn : ¬ B ⊆ Bad := fun h => (not_le_of_gt hvol) (measure_mono h)
  obtain ⟨b,hb,hbad⟩ := Set.not_subset.mp hn
  refine ⟨b,hb,?_⟩
  intro r hr m
  apply lt_of_not_ge
  intro h
  apply hbad
  apply mem_iUnion.mpr
  let r' : NonzeroAxialLabel := ⟨r,hr⟩
  refine ⟨r',hb,mem_iUnion.mpr ⟨m,?_⟩⟩
  have he : b+(shiftedTransversePhase 0 c r'+transverseLatticeShift p m) =
      shiftedTransversePhase b c r+transverseLatticeShift (2*Real.pi) m := by
    funext j
    simp [shiftedTransversePhase,p,r',add_assoc]
  change transverseQuadratic M (b+(shiftedTransversePhase 0 c r'+transverseLatticeShift p m)) ≤ W r'
  rw [he]
  exact h

def constantTransversePadded (M : Matrix (Fin 2) (Fin 2) ℝ) : Fin 3 → Fin 3 → ℝ :=
  fun i j => Fin.cases 0 (fun l => Fin.cases 0 (fun q => M l q) j) i

theorem constantTransversePadded_field (M : Matrix (Fin 2) (Fin 2) ℝ) :
    stationaryField (fun _ => 0) (fun _ => M) 0 = fun _ => constantTransversePadded M := by
  funext x i j
  refine Fin.cases ?_ (fun l => ?_) i <;> refine Fin.cases ?_ (fun q => ?_) j <;>
    simp [constantTransversePadded,stationaryField,horizontalLift,ite_mul,mul_ite]

theorem constantTransversePadded_energy (M : Matrix (Fin 2) (Fin 2) ℝ)
    (b : TransversePhase) (n : Index) :
    constantModeEnergy (constantTransversePadded M) (linkedPhase b 0 0) n =
      transverseQuadratic M (b+transverseLatticeShift (2*Real.pi) (fun j => n j.succ)) := by
  have h₁ : (1 : Fin 3) = (0 : Fin 2).succ := rfl
  have h₂ : (2 : Fin 3) = (1 : Fin 2).succ := rfl
  simp only [constantModeEnergy,constantTransversePadded,transverseQuadratic,transverseLatticeShift,
    Fin.sum_univ_three,Fin.sum_univ_two,h₁,h₂,Fin.cases_zero,Fin.cases_succ,linkedPhase,momentum,Pi.add_apply]
  simp only [Pi.zero_apply,zero_mul,sub_zero,zero_add]
  ring

/-- Summing the real plane-wave energies gives the quadratic form of a
constant transverse matrix on the full periodic Sobolev domain. -/
theorem constantTransverseWeakForm_hasSum (M : Matrix (Fin 2) (Fin 2) ℝ)
    (hsym : ∀ i j, M i j = M j i) (b : TransversePhase) (u : FormVector (linkedPhase b 0 0)) :
    HasSum (fun n : Index => transverseQuadratic M
      (b+transverseLatticeShift (2*Real.pi) (fun j => n j.succ))*‖mFourierCoeff u.val n‖^2)
      (weakForm (stationaryField (fun _ => 0) (fun _ => M) 0) u u).re := by
  let A := constantTransversePadded M
  have hA (i j : Fin 3) : A i j = A j i := by
    have h := stationaryField_symmetric (fun _ => 0) (fun _ => M) 0 (fun _ => hsym) 0 i j
    rw [constantTransversePadded_field] at h
    exact h
  let T := constantTensor A hA
  have hT : T.field = stationaryField (fun _ => 0) (fun _ => M) 0 := by
    rw [constantTransversePadded_field]
    funext x i j
    exact constantTensor_field A hA x i j
  rw [← hT]
  have hv := RCLike.hasSum_re ℂ (weakForm_mode_hasSum T.boundedField u u)
  change HasSum (fun n => (conj (mFourierCoeff u.val n) * weakForm T.field (modeVector (linkedPhase b 0 0) n) u).re)
    (weakForm T.field u u).re at hv
  apply hv.congr_fun
  intro n
  rw [constantTensor_mode_test]
  have hm : inner ℂ (modeVector (linkedPhase b 0 0) n).val u.val = mFourierCoeff u.val n := by
    change inner ℂ (mFourierBasis n) u.val = _
    rw [← HilbertBasis.repr_apply_apply,mFourierBasis_repr]
  rw [hm]
  change _ = (conj (mFourierCoeff u.val n) *
    ((constantModeEnergy A (linkedPhase b 0 0) n : ℂ)*mFourierCoeff u.val n)).re
  rw [constantTransversePadded_energy M b n]
  rw [show ∀ (q : ℝ) (z : ℂ), conj z*((q : ℂ)*z) = (q : ℂ)*(conj z*z) by intros; ring]
  rw [← Complex.normSq_eq_conj_mul_self,← Complex.sq_norm]
  simp only [Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero]

/-- A uniform free-mode lower bound at a prescribed phase controls the
whole transverse weak form there. -/
theorem constantTransverseWeakForm_lower (M : Matrix (Fin 2) (Fin 2) ℝ)
    (hsym : ∀ i j, M i j = M j i) (b : TransversePhase) (R : ℝ)
    (hR : ∀ m : TransverseIndex, R ≤ transverseQuadratic M (b+transverseLatticeShift (2*Real.pi) m))
    (u : FormVector (linkedPhase b 0 0)) :
    R*‖u.val‖^2 ≤ (weakForm (stationaryField (fun _ => 0) (fun _ => M) 0) u u).re := by
  have hform := constantTransverseWeakForm_hasSum M hsym b u
  have hm : HasSum (fun n : Index => ‖mFourierCoeff u.val n‖^2) (‖u.val‖^2) := by
    rw [← mass_eq_norm,mass_fourierCoeff]
    exact hasSum_sq_mFourierCoeff u.val
  have hmass := hm.mul_left R
  rw [← hmass.tsum_eq,← hform.tsum_eq]
  exact hmass.summable.tsum_le_tsum (fun n => mul_le_mul_of_nonneg_right (hR _) (sq_nonneg _)) hform.summable

/-- For a positive definite constant transverse matrix, the ellipse-area
sum strictly below the phase-cell area certifies absence of a flat band.
The axial profile is arbitrary continuous and uniformly positive. -/
theorem stationaryField_not_flat_of_axialEllipseAreaSum (α : Cell → ℝ)
    (M : Matrix (Fin 2) (Fin 2) ℝ) (c : TransversePhase) (hα : Continuous α)
    (hMsym : ∀ i j, M i j = M j i) (hM : 0 < M 0 0) (hdet : 0 < M.det)
    {a E : ℝ} (ha : 0 < a) (hαa : ∀ x, a ≤ α x)
    (hsize : axialEllipseAreaSum a E < 4*Real.pi*Real.sqrt M.det) :
    ¬ Flat (stationaryField α (fun _ => M) c) E := by
  let Miss := {e | axialEllipseAreaSum a e < 4*Real.pi*Real.sqrt M.det}
  have ho : IsOpen Miss := isOpen_lt (axialEllipseAreaSum_continuous ha) continuous_const
  obtain ⟨s,hs,hm⟩ := Metric.mem_nhds_iff.mp (ho.mem_nhds hsize)
  let R := E+s/2
  have hR : E < R := by dsimp [R]; linarith
  have hR' : R ∈ Miss := by
    apply hm
    rw [Metric.mem_ball,Real.dist_eq,show R-E = s/2 by dsimp [R]; ring]
    rw [abs_of_nonneg (by positivity)]
    linarith
  obtain ⟨b,_,hb⟩ := exists_phase_of_axialEllipseAreaSum M hMsym hM hdet ha R c hR'
  have hM₀ (v : TransversePhase) : 0 ≤ ∑ i, ∑ j, M i j*(v i*v j) := by
    change 0 ≤ transverseQuadratic M v
    rw [← ellipseCholesky_norm_sq M hMsym hM hdet.le v]
    positivity
  have hbottom : R ≤ shiftedSectorBottom α (fun _ => M) hα (fun x => ha.le.trans (hαa x)) a 1 b c := by
    unfold shiftedSectorBottom
    apply le_csInf
    · exact ⟨_, mem_range_self (⟨1,one_ne_zero⟩ : NonzeroAxialLabel)⟩
    · rintro _ ⟨r,rfl⟩
      let q := shiftedTransversePhase b c r
      have hrq : R-a*(2*Real.pi*(r : ℤ))^2 ≤
          transverseRayleighBottom α (fun _ => M) hα (fun x => ha.le.trans (hαa x)) 1 q := by
        unfold transverseRayleighBottom
        apply le_csInf
        · refine ⟨_,modeVector (linkedPhase q 0 0) 0,mFourierBasis.orthonormal.ne_zero 0,?_,rfl⟩
          intro n hn
          have hn₀ : n ≠ 0 := fun he => hn (by rw [he]; rfl)
          change mFourierCoeff (mFourierBasis (d := Fin 3) (0 : Index)) n = 0
          rw [← mFourierBasis_repr,HilbertBasis.repr_self,lp.single_apply,Pi.single_eq_of_ne hn₀]
        · rintro _ ⟨u,hu,_,rfl⟩
          simp only [sub_self,zero_mul,add_zero]
          apply (le_div_iff₀ (sq_pos_of_pos (norm_pos_iff.mpr hu))).mpr
          exact constantTransverseWeakForm_lower M hMsym q _ (fun m => (hb r r.property m).le) u
      linarith only [hrq]
  exact stationaryField_not_flat_constantTransverse_below_shiftedSectorBottom α M b c
    hα hMsym hM₀ hM ha.le hαa zero_le_one le_rfl (hR.trans_le hbottom)

/-- No flat energy lies in the open window certified by the ellipse-area test. -/
theorem stationaryField_noFlatOn_axialEllipseAreaWindow (α : Cell → ℝ)
    (M : Matrix (Fin 2) (Fin 2) ℝ) (c : TransversePhase) (hα : Continuous α)
    (hMsym : ∀ i j, M i j = M j i) (hM : 0 < M 0 0) (hdet : 0 < M.det)
    {a : ℝ} (ha : 0 < a) (hαa : ∀ x, a ≤ α x) :
    NoFlatOn (stationaryField α (fun _ => M) c)
      {E | axialEllipseAreaSum a E < 4*Real.pi*Real.sqrt M.det} := by
  apply (noFlatOn_iff_not_flat _ _).mpr
  intro E hE
  exact stationaryField_not_flat_of_axialEllipseAreaSum α M c hα hMsym hM hdet ha hαa hE

end PeriodicAcoustic.Class43
