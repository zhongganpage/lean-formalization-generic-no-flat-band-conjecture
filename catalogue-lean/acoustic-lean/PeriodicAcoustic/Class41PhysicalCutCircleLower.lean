import PeriodicAcoustic.Class41CircleGaugedGluing
import PeriodicAcoustic.Class41CirclePartitionEnergy
import PeriodicAcoustic.Class41CutCircleBracketing
import PeriodicAcoustic.Class41CircleIntegralForm

/-! Lower trial spaces from cut-cell Fourier polynomials. One trace
condition on each cell permits extension by zero in the shifted graph. -/

noncomputable section

open Filter MeasureTheory Module Set UnitAddTorus
open scoped BigOperators ComplexConjugate ENNReal InnerProductSpace Interval

namespace PeriodicAcoustic.Class41

open Class37

attribute [local instance] circleHaarMeasureSpace
local instance circleOnePosLower : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

private def cutPolynomial (T : ℝ) (M : Finset ℤ) :
    (M → ℂ) →ₗ[ℂ] C(AddCircle T,ℂ) where
  toFun c := ∑ n : M, c n • fourier n
  map_add' c d := by
    ext z
    simp only [Pi.add_apply,ContinuousMap.sum_apply,ContinuousMap.smul_apply,
      ContinuousMap.add_apply,smul_eq_mul,add_mul,Finset.sum_add_distrib]
  map_smul' x c := by
    simp only [Pi.smul_apply,smul_eq_mul,mul_smul,Finset.smul_sum,RingHom.id_apply]

private def cutMomentumScale (T : ℝ) (M : Finset ℤ) : (M → ℂ) →ₗ[ℂ] (M → ℂ) where
  toFun c n := ((2*Real.pi*(n.val:ℝ)/T:ℝ):ℂ)*c n
  map_add' c d := by ext n; simp only [Pi.add_apply,mul_add]
  map_smul' x c := by ext n; simp only [Pi.smul_apply,smul_eq_mul,RingHom.id_apply,mul_left_comm]

private theorem cutPolynomial_hasDerivAt (T : ℝ) (M : Finset ℤ) (c : M → ℂ) (t : ℝ) :
    HasDerivAt (fun s : ℝ => cutPolynomial T M c (s : AddCircle T))
      (Complex.I*cutPolynomial T M (cutMomentumScale T M c) (t : AddCircle T)) t := by
  have hd (n : M) := (hasDerivAt_fourier T n.val t).const_mul (c n)
  have h := HasDerivAt.fun_sum (u := Finset.univ) (fun n _ => hd n)
  simp only [cutPolynomial,LinearMap.coe_mk,AddHom.coe_mk,ContinuousMap.sum_apply,
    ContinuousMap.smul_apply,smul_eq_mul] at h ⊢
  have hEq : Complex.I * (∑ n : M, cutMomentumScale T M c n * fourier n (t : AddCircle T)) =
      ∑ n : M, c n * (2*(Real.pi:ℂ)*Complex.I*(n.val:ℂ)/(T:ℂ)*fourier n (t : AddCircle T)) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro n _
    change Complex.I*(((2*Real.pi*(n.val:ℝ)/T:ℝ):ℂ)*c n*fourier n (t : AddCircle T)) = _
    push_cast
    ring
  rwa [hEq]
private theorem cutPolynomial_norm_sq_integral {T : ℝ} [hT : Fact (0 < T)]
    (M : Finset ℤ) (c : M → ℂ) :
    (∫ z, ‖cutPolynomial T M c z‖^2 ∂(@AddCircle.haarAddCircle T hT)) =
      ∑ n : M, ‖c n‖^2 := by
  let P : C(AddCircle T,ℂ) →L[ℂ] Lp ℂ 2 (@AddCircle.haarAddCircle T hT) :=
    ContinuousMap.toLp 2 (@AddCircle.haarAddCircle T hT) ℂ
  have hOrtho := (orthonormal_fourier (T := T) (hT := hT)).comp
    (Subtype.val : M → ℤ) Subtype.val_injective
  have hInner := hOrtho.inner_sum c c Finset.univ
  have hP : P (cutPolynomial T M c) = ∑ n : M, c n • fourierLp 2 n.val := by
    simp only [P,cutPolynomial,LinearMap.coe_mk,AddHom.coe_mk,map_sum,map_smul]
  simp only [Function.comp_apply] at hInner
  rw [← hP] at hInner
  have he := congrArg Complex.re hInner
  simp only [Complex.re_sum,Complex.conj_mul',← Complex.ofReal_pow,Complex.ofReal_re] at he
  have hNorm : ‖P (cutPolynomial T M c)‖^2 = ∑ n : M, ‖c n‖^2 :=
    (norm_sq_eq_re_inner (𝕜 := ℂ) _).trans he
  rw [← hNorm,norm_sq_eq_re_inner (𝕜 := ℂ),L2.inner_def,← integral_re (L2.integrable_inner (P _) (P _))]
  apply integral_congr_ae
  filter_upwards [ContinuousMap.coeFn_toLp (μ := @AddCircle.haarAddCircle T hT)
    (p := 2) (𝕜 := ℂ) (cutPolynomial T M c)] with z hz
  change ‖cutPolynomial T M c z‖^2 = (inner ℂ (P (cutPolynomial T M c) z)
    (P (cutPolynomial T M c) z)).re
  rw [hz]
  exact norm_sq_eq_re_inner (𝕜 := ℂ) _

private theorem cutPolynomial_interval_mass {T : ℝ} [hT : Fact (0 < T)]
    (a : ℝ) (M : Finset ℤ) (c : M → ℂ) :
    (∫ t in a..a+T, ‖cutPolynomial T M c (t : AddCircle T)‖^2) =
      T*∑ n : M, ‖c n‖^2 := by
  rw [AddCircle.intervalIntegral_preimage T a (fun z : AddCircle T => ‖cutPolynomial T M c z‖^2),
    AddCircle.volume_eq_smul_haarAddCircle,
    integral_smul_measure,ENNReal.toReal_ofReal hT.out.le,smul_eq_mul,
    cutPolynomial_norm_sq_integral]

private def gaugedCutLift {T : ℝ} (a β : ℝ) (U : C(AddCircle T,ℂ)) :
    AddCircle (1 : ℝ) → ℂ :=
  circleZeroLift a (a+T) (fun t => circleLocalGauge (-β) t*U (t : AddCircle T))

private theorem gaugedCutLift_memLp {T : ℝ} [Fact (0 < T)] (a β : ℝ) (U : C(AddCircle T,ℂ)) :
    MemLp (gaugedCutLift a β U) 2 AddCircle.haarAddCircle := by
  apply circleZeroLift_memLp
    ((circleLocalGauge_continuous (-β)).mul ((map_continuous U).comp (AddCircle.continuous_mk' T)))
    (M := ‖U‖)
  intro t
  change ‖circleLocalGauge (-β) t*U (t : AddCircle T)‖ ≤ ‖U‖
  simpa only [norm_mul,circleLocalGauge_norm,one_mul] using U.norm_coe_le_norm (t : AddCircle T)

private def gaugedCutExtend {T : ℝ} [Fact (0 < T)] (a β : ℝ) :
    C(AddCircle T,ℂ) →ₗ[ℂ] CircleFourierL2 where
  toFun U := (gaugedCutLift_memLp a β U).toLp _
  map_add' U V := by
    apply Lp.ext
    filter_upwards [(gaugedCutLift_memLp a β (U+V)).coeFn_toLp,
      (gaugedCutLift_memLp a β U).coeFn_toLp, (gaugedCutLift_memLp a β V).coeFn_toLp,
      Lp.coeFn_add ((gaugedCutLift_memLp a β U).toLp _) ((gaugedCutLift_memLp a β V).toLp _)] with z hUV hU hV hsum
    rw [hUV,hsum,Pi.add_apply,hU,hV]
    let t := (AddCircle.equivIoc (1:ℝ) 0 z : ℝ)
    change (Ioc a (a+T)).indicator (fun t => circleLocalGauge (-β) t*(U+V) (t : AddCircle T)) t = _
    change _ = (Ioc a (a+T)).indicator (fun t => circleLocalGauge (-β) t*U (t : AddCircle T)) t +
      (Ioc a (a+T)).indicator (fun t => circleLocalGauge (-β) t*V (t : AddCircle T)) t
    by_cases ht : t ∈ Ioc a (a+T)
    · simp only [indicator_of_mem ht,ContinuousMap.add_apply,mul_add]
    · simp only [indicator_of_notMem ht,add_zero]
  map_smul' d U := by
    apply Lp.ext
    filter_upwards [(gaugedCutLift_memLp a β (d • U)).coeFn_toLp,
      (gaugedCutLift_memLp a β U).coeFn_toLp,
      Lp.coeFn_smul d ((gaugedCutLift_memLp a β U).toLp _)] with z hdU hU hsmul
    rw [RingHom.id_apply,hdU,hsmul,Pi.smul_apply,hU]
    let t := (AddCircle.equivIoc (1:ℝ) 0 z : ℝ)
    change (Ioc a (a+T)).indicator (fun t => circleLocalGauge (-β) t*(d • U) (t : AddCircle T)) t =
      d • (Ioc a (a+T)).indicator (fun t => circleLocalGauge (-β) t*U (t : AddCircle T)) t
    by_cases ht : t ∈ Ioc a (a+T)
    · simp only [indicator_of_mem ht,ContinuousMap.smul_apply,smul_eq_mul,mul_left_comm]
    · simp only [indicator_of_notMem ht,smul_zero]

private theorem gaugedCutExtend_ae {T : ℝ} [Fact (0 < T)] (a β : ℝ) (U : C(AddCircle T,ℂ)) :
    ∀ᵐ z ∂(@AddCircle.haarAddCircle 1 circleOnePosLower),
      gaugedCutExtend a β U z = gaugedCutLift a β U z :=
  (gaugedCutLift_memLp a β U).coeFn_toLp

private theorem cutPolynomial_extension_mem_graph {T : ℝ} [hT : Fact (0 < T)] {a β : ℝ}
    (ha : 0 ≤ a) (hEnd : a+T ≤ 1) (M : Finset ℤ) (c : M → ℂ)
    (hNode : cutPolynomial T M c (a : AddCircle T) = 0) :
    (gaugedCutExtend a β (cutPolynomial T M c),
      gaugedCutExtend a β (cutPolynomial T M (cutMomentumScale T M c))) ∈ ShiftedCircleGraph β := by
  obtain ⟨_,_,hCoeff⟩ := circleFourier_zeroLift_gauged a β ha hEnd
    (cutPolynomial T M c) (cutPolynomial T M (cutMomentumScale T M c)) hNode
    (fun t _ => cutPolynomial_hasDerivAt T M c t)
  rw [mem_shiftedCircleGraph_iff]
  intro n
  rw [fourierCoeff_congr_ae (gaugedCutExtend_ae a β _),
    fourierCoeff_congr_ae (gaugedCutExtend_ae a β _)]
  exact hCoeff n


private theorem gaugedCutSum_restrict_ae {T : ℝ} [Fact (0 < T)] {J : ℕ}
    (a : Fin J → ℝ) (β : ℝ) (U : Fin J → C(AddCircle T,ℂ))
    (ha : ∀ i, 0 ≤ a i) (hEnd : ∀ i, a i+T ≤ 1)
    (hDisjoint : ∀ {i j}, i ≠ j → Disjoint (Ioc (a i) (a i+T)) (Ioc (a j) (a j+T)))
    (i : Fin J) :
    ∀ᵐ (t : ℝ) ∂volume.restrict (Ioc (a i) (a i+T)),
      (∑ j, gaugedCutExtend (a j) β (U j)) (t : AddCircle (1 : ℝ)) =
        circleLocalGauge (-β) t*U i (t : AddCircle T) := by
  let G (j : Fin J) := gaugedCutExtend (a j) β (U j)
  have hp : MeasurePreserving (fun t : ℝ => (t : AddCircle (1 : ℝ)))
      CircleCellMeasure (@AddCircle.haarAddCircle 1 circleOnePosLower) := by
    simpa only [CircleCellMeasure,zero_add,AddCircle.volume_eq_smul_haarAddCircle,
      ENNReal.ofReal_one,one_smul] using AddCircle.measurePreserving_mk (1 : ℝ) 0
  have hSum := hp.quasiMeasurePreserving.ae (Lp.coeFn_finsetSum Finset.univ G)
  have hVal (j : Fin J) := hp.quasiMeasurePreserving.ae (gaugedCutExtend_ae (a j) β (U j))
  have hSub := Ioc_subset_Ioc (ha i) (hEnd i)
  filter_upwards [ae_restrict_of_ae_restrict_of_subset hSub hSum,
    ae_all_iff.mpr (fun j => ae_restrict_of_ae_restrict_of_subset hSub (hVal j)),
    ae_restrict_mem (μ := volume) measurableSet_Ioc] with t htSum htVal ht
  have htCell : t ∈ Ioc (0 : ℝ) (0+1) := by simpa only [zero_add] using hSub ht
  change (∑ j, G j) (t : AddCircle (1 : ℝ)) = _
  rw [htSum]
  simp only [Finset.sum_apply]
  change (∑ j : Fin J, gaugedCutExtend (a j) β (U j) (t : AddCircle (1:ℝ))) = _
  simp_rw [htVal,gaugedCutLift,circleZeroLift,AddCircle.liftIoc_coe_apply htCell]
  rw [Fintype.sum_eq_single i]
  · rw [indicator_of_mem ht]
  · intro j hji
    exact indicator_of_notMem (fun hj => (Set.disjoint_left.mp (hDisjoint hji) hj ht)) _

private theorem cutPolynomial_interval_kinetic {T κ : ℝ} [hT : Fact (0 < T)] (hκ : 0 < κ)
    (a cutoff : ℝ) :
    let scale := T/(2*Real.pi*Real.sqrt κ)
    let M := cutCircleModes scale cutoff
    ∀ c : M → ℂ,
      κ*(∫ t in a..a+T, ‖cutPolynomial T M (cutMomentumScale T M c) (t : AddCircle T)‖^2) ≤
        cutoff*(∫ t in a..a+T, ‖cutPolynomial T M c (t : AddCircle T)‖^2) := by
  dsimp only
  intro c
  let scale := T/(2*Real.pi*Real.sqrt κ)
  let M := cutCircleModes scale cutoff
  change κ*(∫ t in a..a+T, ‖cutPolynomial T M (cutMomentumScale T M c) (t : AddCircle T)‖^2) ≤
    cutoff*(∫ t in a..a+T, ‖cutPolynomial T M c (t : AddCircle T)‖^2)
  rw [cutPolynomial_interval_mass,cutPolynomial_interval_mass]
  have hS : 0 < scale := by dsimp only [scale]; positivity [hT.out]
  have hterm (n : M) : κ*‖cutMomentumScale T M c n‖^2 ≤ cutoff*‖c n‖^2 := by
    have hm := (mem_cutCircleModes_iff_div_sq hS n.val).mp n.property
    have hEq : ((n.val:ℝ)/scale)^2 = κ*(2*Real.pi*(n.val:ℝ)/T)^2 := by
      rw [← Real.sq_sqrt hκ.le]
      dsimp only [scale]
      rw [div_div_eq_mul_div]
      ring
    rw [hEq] at hm
    change κ*‖((2*Real.pi*(n.val:ℝ)/T:ℝ):ℂ)*c n‖^2 ≤ cutoff*‖c n‖^2
    rw [norm_mul,mul_pow,Complex.norm_real,Real.norm_eq_abs,sq_abs,← mul_assoc]
    exact mul_le_mul_of_nonneg_right hm (sq_nonneg _)
  calc
    _ = T*∑ n : M, κ*‖cutMomentumScale T M c n‖^2 := by rw [← Finset.mul_sum]; ring
    _ ≤ T*∑ n : M, cutoff*‖c n‖^2 :=
      mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun n _ => hterm n) hT.out.le
    _ = _ := by rw [← Finset.mul_sum]; ring


set_option maxHeartbeats 2000000 in
/-- Gluing one nodally constrained Fourier space per interval gives a
lower trial space for the physical shifted circle form. A strict margin
between the two cutoffs includes comparison modes at their endpoints. -/
theorem shiftedCircle_exists_lower_cut_observe
    {β κ comparison lo : ℝ} (hκ : 0 < κ) (hStrict : comparison < lo)
    (V : UnitAddCircle → ℝ) (hV : Continuous V) {J : ℕ} (hJ : 0 < J)
    (vmax : Fin J → ℝ)
    (hvmax : ∀ (j : Fin J) (t : ℝ),
      t ∈ Icc ((j.val:ℝ)/(J:ℝ)) (((j.val:ℝ)+1)/(J:ℝ)) → V (t : UnitAddCircle) ≤ vmax j) :
    let A := CutCircleCoefficientSpace ((1/(J:ℝ))/(2*Real.pi*Real.sqrt κ))
      (fun j => comparison-vmax j)
    ∃ cut : Submodule ℂ A, finrank ℂ A ≤ finrank ℂ cut+J ∧
      ∃ observe : cut →ₗ[ℂ] ShiftedCircleGraph β, Function.Injective observe ∧
        ∀ u, u ≠ 0 → shiftedCircleQuadratic κ 0 V 0 hV continuous_const (observe u) <
          lo*shiftedCircleMass (observe u) := by
  classical
  dsimp only
  have hJr : 0 < (J:ℝ) := by exact_mod_cast hJ
  let T := 1/(J:ℝ)
  let hT : Fact (0 < T) := ⟨div_pos zero_lt_one hJr⟩
  let a (j : ℕ) := (j:ℝ)/(J:ℝ)
  let scale := T/(2*Real.pi*Real.sqrt κ)
  let A := CutCircleCoefficientSpace scale (fun j : Fin J => comparison-vmax j)
  let modes (j : Fin J) := cutCircleModes scale (comparison-vmax j)
  have haStep (j : ℕ) : a j+T = a (j+1) := by
    simp only [a,T,Nat.cast_add,Nat.cast_one,add_div]
  have haMono : Monotone a := fun _ _ h => div_le_div_of_nonneg_right (by exact_mod_cast h) hJr.le
  have haFloor (j : Fin J) : 0 ≤ a j := by dsimp only [a]; positivity
  have haEnd (j : Fin J) : a j+T ≤ 1 := by
    rw [haStep,← div_self hJr.ne']
    exact haMono (Nat.succ_le_of_lt j.isLt)
  have haDisjoint {i j : Fin J} (hij : i ≠ j) :
      Disjoint (Ioc (a i) (a i+T)) (Ioc (a j) (a j+T)) := by
    apply Set.disjoint_left.mpr
    intro t hi hj
    rcases lt_or_gt_of_ne hij with h | h
    · have hstep := haMono (Nat.succ_le_of_lt h)
      rw [← haStep] at hstep
      exact (hj.1.not_ge (hi.2.trans hstep))
    · have hstep := haMono (Nat.succ_le_of_lt h)
      rw [← haStep] at hstep
      exact (hi.1.not_ge (hj.2.trans hstep))
  let value (j : Fin J) : A →ₗ[ℂ] C(AddCircle T,ℂ) :=
    (cutPolynomial T (modes j)).comp (LinearMap.proj j)
  let momentum (j : Fin J) : A →ₗ[ℂ] C(AddCircle T,ℂ) :=
    (cutPolynomial T (modes j)).comp ((cutMomentumScale T (modes j)).comp (LinearMap.proj j))
  let trace : A →ₗ[ℂ] (Fin J → ℂ) := LinearMap.pi fun j =>
    (ContinuousMap.evalCLM ℂ (a j : AddCircle T)).toLinearMap.comp (value j)
  have hTraceRank : finrank ℂ (Fin J → ℂ) = J := by simp
  have hDim : finrank ℂ A ≤ finrank ℂ trace.ker+J := by
    simpa only [hTraceRank] using finrank_le_traceKer_add_target trace
  let parts (j : Fin J) : A →ₗ[ℂ] LayeredCircleL2×LayeredCircleL2 :=
    ((gaugedCutExtend (a j) β).comp (value j)).prod
      ((gaugedCutExtend (a j) β).comp (momentum j))
  let glued : A →ₗ[ℂ] LayeredCircleL2×LayeredCircleL2 := ∑ j, parts j
  let observe : trace.ker →ₗ[ℂ] ShiftedCircleGraph β :=
    (glued.comp trace.ker.subtype).codRestrict (ShiftedCircleGraph β) (fun c => by
      change glued c.val ∈ ShiftedCircleGraph β
      simp only [glued,LinearMap.sum_apply]
      apply Submodule.sum_mem
      intro j _
      have hTr : trace c.val = 0 := c.property
      have hn : value j c.val (a j : AddCircle T) = 0 := congrFun hTr j
      exact cutPolynomial_extension_mem_graph (haFloor j) (haEnd j) (modes j) (c.val j) hn)
  let coeffMass (c : trace.ker) (j : Fin J) : ℝ := ∑ n : modes j, ‖c.val j n‖^2
  have hValue (c : trace.ker) :
      shiftedCircleValue β (observe c) = ∑ j : Fin J, gaugedCutExtend (a j) β (value j c.val) := by
    change (glued c.val).1 = _
    simp only [glued,LinearMap.sum_apply,Prod.fst_sum]
    rfl
  have hMomentum (c : trace.ker) :
      shiftedCircleMomentum β (observe c) = ∑ j : Fin J, gaugedCutExtend (a j) β (momentum j c.val) := by
    change (glued c.val).2 = _
    simp only [glued,LinearMap.sum_apply,Prod.snd_sum]
    rfl
  have hPartitionEnd : a J = a 0+1 := by simp [a,div_self hJr.ne']
  have hPartRange (j : ℕ) (hj : j < J) : 0 ≤ a j ∧ a (j+1) ≤ 1 := by
    exact ⟨haFloor ⟨j,hj⟩, (haStep j).symm ▸ haEnd ⟨j,hj⟩⟩
  have hfAE (c : trace.ker) (j : Fin J) :
      ∀ᵐ (t : ℝ) ∂volume.restrict (Ioc (a j) (a j+T)),
        shiftedCircleValue β (observe c) (t : UnitAddCircle) =
          circleLocalGauge (-β) t*value j c.val (t : AddCircle T) := by
    rw [hValue]
    exact gaugedCutSum_restrict_ae (fun i : Fin J => a i) β (fun i => value i c.val)
      haFloor haEnd (fun h => haDisjoint h) j
  have hgAE (c : trace.ker) (j : Fin J) :
      ∀ᵐ (t : ℝ) ∂volume.restrict (Ioc (a j) (a j+T)),
        shiftedCircleMomentum β (observe c) (t : UnitAddCircle) =
          circleLocalGauge (-β) t*momentum j c.val (t : AddCircle T) := by
    rw [hMomentum]
    exact gaugedCutSum_restrict_ae (fun i : Fin J => a i) β (fun i => momentum i c.val)
      haFloor haEnd (fun h => haDisjoint h) j
  have hMassCell (c : trace.ker) (j : Fin J) :
      (∫ t in a j..a j+T, ‖shiftedCircleValue β (observe c) (t : UnitAddCircle)‖^2) =
        T*coeffMass c j := by
    change _ = T*∑ n : modes j, ‖c.val j n‖^2
    rw [← cutPolynomial_interval_mass (a j) (modes j) (c.val j)]
    apply intervalIntegral.integral_congr_ae_restrict
    rw [uIoc_of_le (le_add_of_nonneg_right hT.out.le)]
    filter_upwards [hfAE c j] with t ht
    simp only [ht,norm_mul,circleLocalGauge_norm,one_mul]
    rfl
  have hMass (c : trace.ker) : shiftedCircleMass (observe c) = ∑ j, T*coeffMass c j := by
    have h := circleFourier_partition_energy (0 : CircleFourierL2)
      (shiftedCircleValue β (observe c)) 1 (fun _ => 0) measurable_const
      (B := 0) (by simp) a J hPartitionEnd (fun j _ => haMono (Nat.le_succ _)) hPartRange
    simp only [one_mul,zero_mul,add_zero,integral_zero] at h
    unfold shiftedCircleMass
    rw [← h,← Fin.sum_univ_eq_sum_range]
    exact Finset.sum_congr rfl (fun j _ => by rw [← haStep]; exact hMassCell c j)
  have hZero (c : trace.ker) (hc : observe c = 0) : c = 0 := by
    have hSum := hMass c
    rw [hc,shiftedCircleMass_zero] at hSum
    have hZeroCell (j : Fin J) : coeffMass c j = 0 := by
      have hz := (Finset.sum_eq_zero_iff_of_nonneg
        (fun (i : Fin J) _ => mul_nonneg hT.out.le (Finset.sum_nonneg fun _ _ => sq_nonneg _))).mp
          hSum.symm j (Finset.mem_univ _)
      exact (mul_eq_zero.mp hz).resolve_left hT.out.ne'
    apply Subtype.ext
    funext j n
    have hz := (Finset.sum_eq_zero_iff_of_nonneg (fun (m : modes j) _ => sq_nonneg ‖c.val j m‖)).mp
      (hZeroCell j) n (Finset.mem_univ _)
    exact norm_eq_zero.mp (sq_eq_zero_iff.mp hz)
  have hInject : Function.Injective observe := by
    intro c d hcd
    apply sub_eq_zero.mp
    apply hZero
    rw [map_sub,hcd,sub_self]
  refine ⟨trace.ker,hDim,observe,hInject,fun c hc => ?_⟩
  let f := shiftedCircleValue β (observe c)
  let g := shiftedCircleMomentum β (observe c)
  have hECell (j : Fin J) :
      (∫ t in a j..a j+T, κ*‖g (t : UnitAddCircle)‖^2+V (t : UnitAddCircle)*‖f (t : UnitAddCircle)‖^2) ≤
        comparison*(T*coeffMass c j) := by
    let F (t : ℝ) := ‖value j c.val (t : AddCircle T)‖^2
    let G (t : ℝ) := ‖momentum j c.val (t : AddCircle T)‖^2
    have hF : Continuous F := ((map_continuous (value j c.val)).comp (AddCircle.continuous_mk' T)).norm.pow _
    have hG : Continuous G := ((map_continuous (momentum j c.val)).comp (AddCircle.continuous_mk' T)).norm.pow _
    have hV' : Continuous (fun t : ℝ => V (t : UnitAddCircle)) := hV.comp (AddCircle.continuous_mk' 1)
    have hDom : a j ≤ a j+T := le_add_of_nonneg_right hT.out.le
    have hIntF : (∫ t in a j..a j+T, F t) = T*coeffMass c j :=
      cutPolynomial_interval_mass (a j) (modes j) (c.val j)
    have hKin : κ*(∫ t in a j..a j+T, G t) ≤
        (comparison-vmax j)*(∫ t in a j..a j+T, F t) :=
      cutPolynomial_interval_kinetic hκ (a j) (comparison-vmax j) (c.val j)
    calc
      _ = ∫ t in a j..a j+T, κ*G t+V (t : UnitAddCircle)*F t := by
        apply intervalIntegral.integral_congr_ae_restrict
        rw [uIoc_of_le hDom]
        filter_upwards [hfAE c j,hgAE c j] with t hft hgt
        change f (t : UnitAddCircle) = _ at hft
        change g (t : UnitAddCircle) = _ at hgt
        simp only [hft,hgt,F,G,norm_mul,circleLocalGauge_norm,one_mul]
      _ ≤ ∫ t in a j..a j+T, κ*G t+vmax j*F t := by
        apply intervalIntegral.integral_mono_on hDom
          (((continuous_const.mul hG).add (hV'.mul hF)).intervalIntegrable _ _)
          (((continuous_const.mul hG).add (continuous_const.mul hF)).intervalIntegrable _ _)
        intro t ht
        have htv : t ∈ Icc ((j.val:ℝ)/(J:ℝ)) (((j.val:ℝ)+1)/(J:ℝ)) := by
          rw [haStep] at ht
          simpa only [a,Nat.cast_add,Nat.cast_one] using ht
        change κ*G t+V (t : UnitAddCircle)*F t ≤ κ*G t+vmax j*F t
        exact add_le_add_right (mul_le_mul_of_nonneg_right (hvmax j t htv) (sq_nonneg _)) _
      _ = κ*(∫ t in a j..a j+T, G t)+vmax j*(∫ t in a j..a j+T, F t) := by
        have hkg : IntervalIntegrable (fun t : ℝ => κ*G t) volume (a j) (a j+T) :=
          (continuous_const.mul hG).intervalIntegrable _ _
        have hmf : IntervalIntegrable (fun t : ℝ => vmax j*F t) volume (a j) (a j+T) :=
          (continuous_const.mul hF).intervalIntegrable _ _
        rw [intervalIntegral.integral_add hkg hmf,
          intervalIntegral.integral_const_mul,intervalIntegral.integral_const_mul]
      _ ≤ comparison*(T*coeffMass c j) := by rw [← hIntF]; linarith only [hKin]
  let Vc : C(UnitAddCircle,ℝ) := ⟨V,hV⟩
  have hPart := circleFourier_partition_energy f g κ V hV.measurable
    (B := ‖Vc‖) (fun z => Vc.norm_coe_le_norm z) a J hPartitionEnd
      (fun j _ => haMono (Nat.le_succ _)) hPartRange
  have hClosed : shiftedCircleQuadratic κ 0 V 0 hV continuous_const (observe c) ≤
      comparison*shiftedCircleMass (observe c) := by
    rw [shiftedCircleQuadratic_eq_kinetic_add_integral]
    simp only [zero_mul,add_zero]
    change κ*‖g‖^2+(∫ z : AddCircle (1:ℝ), V z*‖f z‖^2
      ∂(@AddCircle.haarAddCircle 1 circleOnePosLower)) ≤ _
    rw [← hPart,← Fin.sum_univ_eq_sum_range,hMass,Finset.mul_sum]
    apply Finset.sum_le_sum
    intro j _
    rw [← haStep]
    exact hECell j
  have hPositive := shiftedCircleMass_pos (show observe c ≠ 0 from fun h => hc (hZero c h))
  exact hClosed.trans_lt (mul_lt_mul_of_pos_right hStrict hPositive)

end PeriodicAcoustic.Class41
