import PeriodicAcoustic.LiteralPassiveSchurWindow
import PeriodicAcoustic.FourierCompactness
import Mathlib.Analysis.InnerProductSpace.Rayleigh

/-! Compactness and the first variational eigenstate on a passive torus. -/

noncomputable section

open Filter MeasureTheory Metric Set UnitAddTorus
open scoped BigOperators ComplexConjugate ENNReal InnerProductSpace Matrix Topology
namespace PeriodicAcoustic

attribute [local instance] circleHaarMeasureSpace
local instance : IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (IsProbabilityMeasure AddCircle.haarAddCircle)

/-- The passive form norm is the joint L² norm of the value and gradient. -/
abbrev PassiveFormAmbient (P : Finset (Fin 3)) :=
  PiLp 2 (fun _ : Option (PassiveCoordinate P) => PassiveL2 P)

private def passiveCoefficientCLM {P : Finset (Fin 3)} (n : PassiveIndex P) : PassiveL2 P →L[ℂ] ℂ :=
  (lp.evalCLM ℂ (fun _ : PassiveIndex P => ℂ) 2 n).comp
    mFourierBasis.repr.toContinuousLinearEquiv.toContinuousLinearMap

@[simp] private theorem passiveCoefficientCLM_apply {P : Finset (Fin 3)} (n : PassiveIndex P) (f : PassiveL2 P) :
    passiveCoefficientCLM n f = mFourierCoeff f n := by
  rw [← mFourierBasis_repr]
  rfl

private def passiveDerivativeConstraint {P : Finset (Fin 3)} (i : PassiveCoordinate P) (n : PassiveIndex P) :
    PassiveFormAmbient P →L[ℂ] ℂ :=
  (passiveCoefficientCLM n).comp (PiLp.proj 2 _ (some i)) -
    (passiveMomentum n i : ℂ) • (passiveCoefficientCLM n).comp (PiLp.proj 2 _ none)

def passiveFormGraph (P : Finset (Fin 3)) : Submodule ℂ (PassiveFormAmbient P) :=
  ⨅ i, ⨅ n, (passiveDerivativeConstraint (P := P) i n).ker

theorem mem_passiveFormGraph (P : Finset (Fin 3)) (u : PassiveFormAmbient P) :
    u ∈ passiveFormGraph P ↔ ∀ i n, mFourierCoeff (u (some i)) n =
      (passiveMomentum n i : ℂ)*mFourierCoeff (u none) n := by
  simp [passiveFormGraph,passiveDerivativeConstraint,LinearMap.mem_ker,sub_eq_zero]

theorem isClosed_passiveFormGraph (P : Finset (Fin 3)) : IsClosed (passiveFormGraph P : Set (PassiveFormAmbient P)) := by
  simp only [passiveFormGraph,Submodule.coe_iInf]
  exact isClosed_iInter fun i => isClosed_iInter fun n => (passiveDerivativeConstraint (P := P) i n).isClosed_ker

instance (P : Finset (Fin 3)) : CompleteSpace (passiveFormGraph P) :=
  (isClosed_passiveFormGraph P).completeSpace_coe

def passiveFormGraphEquiv (P : Finset (Fin 3)) : passiveFormGraph P ≃ PassiveSobolevVector P where
  toFun u := ⟨u.1 none,fun i => u.1 (some i),(mem_passiveFormGraph P u.1).mp u.2⟩
  invFun u := ⟨WithLp.toLp 2 (fun i : Option (PassiveCoordinate P) => i.elim u.val u.grad),
    (mem_passiveFormGraph P _).mpr u.grad_coeff⟩
  left_inv u := by
    apply Subtype.ext
    ext i
    cases i <;> rfl
  right_inv u := rfl

def passiveFormValue (P : Finset (Fin 3)) : passiveFormGraph P →L[ℂ] PassiveL2 P :=
  (PiLp.proj 2 _ none).comp (passiveFormGraph P).subtypeL

def passiveFormGrad (P : Finset (Fin 3)) (i : PassiveCoordinate P) : passiveFormGraph P →L[ℂ] PassiveL2 P :=
  (PiLp.proj 2 _ (some i)).comp (passiveFormGraph P).subtypeL

theorem passiveFormGraph_norm_sq {P : Finset (Fin 3)} (u : passiveFormGraph P) :
    ‖u‖^2 = ‖passiveFormValue P u‖^2 + ∑ i, ‖passiveFormGrad P i u‖^2 := by
  change ‖u.1‖^2 = ‖u.1 none‖^2 + ∑ i : PassiveCoordinate P, ‖u.1 (some i)‖^2
  rw [PiLp.norm_eq_sum (show 0 < (2 : ℝ≥0∞).toReal by norm_num)]
  simp only [ENNReal.toReal_ofNat,← Real.sqrt_eq_rpow,Real.rpow_two,Fintype.sum_option]
  exact Real.sq_sqrt (add_nonneg (sq_nonneg _) (Finset.sum_nonneg fun _ _ => sq_nonneg _))

private theorem passiveFormGraph_zero_of_value_zero {P : Finset (Fin 3)} (u : passiveFormGraph P)
    (h : passiveFormValue P u = 0) : u = 0 := by
  have hvalue : u.1 none = 0 := h
  apply Subtype.ext
  apply PiLp.ext
  intro i
  cases i with
  | none => exact hvalue
  | some j =>
    apply mFourierBasis.repr.injective
    apply lp.ext
    funext n
    change mFourierBasis.repr (u.1 (some j)) n = mFourierBasis.repr 0 n
    rw [mFourierBasis_repr,(mem_passiveFormGraph P u.1).mp u.2 j n,hvalue,← mFourierBasis_repr]
    simp

private def passiveModeEnergy {P : Finset (Fin 3)} (n : PassiveIndex P) : ℝ :=
  ∑ j, passiveMomentum n j ^ 2

private theorem passiveModeEnergy_nonneg {P : Finset (Fin 3)} (n : PassiveIndex P) :
    0 ≤ passiveModeEnergy n := Finset.sum_nonneg (fun _ _ => sq_nonneg _)

private theorem passive_kinetic_hasSum {P : Finset (Fin 3)} (u : PassiveSobolevVector P) :
    HasSum (fun n => passiveModeEnergy n*‖mFourierCoeff u.val n‖^2) (∑ j, ‖u.grad j‖^2) := by
  have h : HasSum (fun n : PassiveIndex P => ∑ j, ‖mFourierCoeff (u.grad j) n‖^2)
      (∑ j, ‖u.grad j‖^2) := by
    simp only [← passiveL2_integral_norm_sq]
    exact hasSum_sum fun j _ => hasSum_sq_mFourierCoeff (u.grad j)
  simpa only [u.grad_coeff,norm_mul,Complex.norm_real,Real.norm_eq_abs,mul_pow,sq_abs,
    passiveModeEnergy,Finset.sum_mul] using h

private def passiveModeCube (P : Finset (Fin 3)) (K : ℕ) : Finset (PassiveIndex P) :=
  Fintype.piFinset fun _ => Finset.Icc (-(K : ℤ)) (K : ℤ)

private theorem outside_passiveModeCube_floor {P : Finset (Fin 3)} {K : ℕ}
    (hK : 1 ≤ (K : ℝ)) (n : PassiveIndex P) (hn : n ∉ passiveModeCube P K) : (K : ℝ) ≤ passiveModeEnergy n := by
  have hex : ∃ j, n j ∉ Finset.Icc (-(K : ℤ)) (K : ℤ) := by
    simpa only [passiveModeCube,Fintype.mem_piFinset,not_forall] using hn
  obtain ⟨j,hj⟩ := hex
  have hsize : (K : ℤ) ≤ |n j| := by
    simp only [Finset.mem_Icc] at hj
    rcases le_or_gt 0 (n j) with h | h
    · rw [abs_of_nonneg h]
      omega
    · rw [abs_of_neg h]
      omega
  have hreal : (K : ℝ) ≤ |(n j : ℝ)| := by exact_mod_cast hsize
  have hπ : (1 : ℝ) ≤ 2*Real.pi := by linarith [Real.two_le_pi]
  have hmoment : (K : ℝ) ≤ |passiveMomentum n j| := by
    rw [passiveMomentum,abs_mul,abs_of_nonneg (by positivity : 0 ≤ 2*Real.pi)]
    exact hreal.trans (by simpa only [one_mul] using mul_le_mul_of_nonneg_right hπ (abs_nonneg _))
  calc
    _ ≤ (K : ℝ)^2 := by nlinarith [mul_nonneg (Nat.cast_nonneg K : (0 : ℝ) ≤ K) (sub_nonneg.mpr hK)]
    _ ≤ |passiveMomentum n j|^2 := pow_le_pow_left₀ (by positivity) hmoment 2
    _ ≤ _ := by
      rw [sq_abs]
      exact Finset.single_le_sum (fun i _ => sq_nonneg (passiveMomentum n i)) (Finset.mem_univ j)

private def passivePartialSum {P : Finset (Fin 3)} (S : Finset (PassiveIndex P)) (f : PassiveL2 P) : PassiveL2 P :=
  ∑ n ∈ S, mFourierCoeff f n • mFourierBasis n

private theorem passivePartialSum_coeff {P : Finset (Fin 3)} (S : Finset (PassiveIndex P)) (f : PassiveL2 P)
    (n : PassiveIndex P) : mFourierCoeff (passivePartialSum S f) n = if n ∈ S then mFourierCoeff f n else 0 := by
  rw [← mFourierBasis_repr,HilbertBasis.repr_apply_apply]
  simp only [passivePartialSum,inner_sum,inner_smul_right,
    orthonormal_iff_ite.mp mFourierBasis.orthonormal,mul_ite]
  simp

private theorem passivePartialSum_error {P : Finset (Fin 3)} (S : Finset (PassiveIndex P)) (f : PassiveL2 P) :
    ‖f-passivePartialSum S f‖^2 = ∑' n : ↑(S : Set (PassiveIndex P))ᶜ, ‖mFourierCoeff f n‖^2 := by
  let g := f-passivePartialSum S f
  have hg (n : PassiveIndex P) : mFourierCoeff g n = if n ∈ S then 0 else mFourierCoeff f n := by
    dsimp only [g]
    rw [← mFourierBasis_repr,map_sub,lp.coeFn_sub,Pi.sub_apply,mFourierBasis_repr,
      mFourierBasis_repr,passivePartialSum_coeff]
    split_ifs <;> simp
  have hsplit := (hasSum_sq_mFourierCoeff g).summable.sum_add_tsum_compl (s := S)
  have hz : (∑ n ∈ S, ‖mFourierCoeff g n‖^2) = 0 := Finset.sum_eq_zero fun n hn => by simp [hg n,hn]
  have he : (∑' n : ↑(S : Set (PassiveIndex P))ᶜ, ‖mFourierCoeff g n‖^2) =
      ∑' n : ↑(S : Set (PassiveIndex P))ᶜ, ‖mFourierCoeff f n‖^2 :=
    tsum_congr fun n => by rw [hg,ite_eq_right (show (n : PassiveIndex P) ∉ S from n.property)]
  rw [hz,zero_add,he, (hasSum_sq_mFourierCoeff g).tsum_eq,passiveL2_integral_norm_sq] at hsplit
  exact hsplit.symm

private theorem passivePartialSum_compact_model {P : Finset (Fin 3)} (M : ℝ) (S : Finset (PassiveIndex P)) :
    ∃ K : Set (PassiveL2 P), IsCompact K ∧ ∀ f : PassiveL2 P, ‖f‖^2 ≤ M → passivePartialSum S f ∈ K := by
  let synth (z : S → ℂ) : PassiveL2 P := ∑ n : S, z n • mFourierBasis n.val
  let box := univ.pi (fun _ : S => closedBall (0 : ℂ) (Real.sqrt M))
  have hc : Continuous synth := by unfold synth; fun_prop
  refine ⟨synth '' box,(isCompact_univ_pi (fun _ => isCompact_closedBall _ _)).image hc,?_⟩
  intro f hf
  refine ⟨fun n => mFourierCoeff f n.val,?_,?_⟩
  · intro n _
    have h := (hasSum_sq_mFourierCoeff f).summable.le_tsum n.val (fun i _ => sq_nonneg _)
    rw [(hasSum_sq_mFourierCoeff f).tsum_eq,passiveL2_integral_norm_sq] at h
    simpa [dist_zero_right] using (Real.le_sqrt (norm_nonneg _) (by linarith [sq_nonneg ‖f‖])).mpr (h.trans hf)
  · exact S.sum_attach (fun n => mFourierCoeff f n • mFourierBasis n)

private theorem bounded_tsum_complement {ι : Type*} (S : Finset ι) (c q : ι → ℝ) (b : ℝ)
    (hc : Summable c) (hq : Summable q) (hn : ∀ n, 0 ≤ q n) (hcmp : ∀ n ∉ S, b*c n ≤ q n) :
    b*(∑' n : ↑(S : Set ι)ᶜ, c n) ≤ ∑' n, q n := by
  rw [← tsum_mul_left]
  calc
    _ ≤ ∑' n : ↑(S : Set ι)ᶜ, q n :=
      ((hc.subtype _).mul_left b).tsum_le_tsum (fun n => hcmp n n.property) (hq.subtype _)
    _ ≤ _ := (le_add_of_nonneg_left (Finset.sum_nonneg fun n _ => hn n)).trans (hq.sum_add_tsum_compl (s := S)).le

private theorem passivePartialSum_tail {P : Finset (Fin 3)} (u : PassiveSobolevVector P)
    (K : ℕ) (hk : 1 ≤ (K : ℝ)) :
    (K : ℝ)*‖u.val-passivePartialSum (passiveModeCube P K) u.val‖^2 ≤ ∑ i, ‖u.grad i‖^2 := by
  have hw := passive_kinetic_hasSum u
  rw [passivePartialSum_error,← hw.tsum_eq]
  exact bounded_tsum_complement (passiveModeCube P K) (fun n => ‖mFourierCoeff u.val n‖^2)
    (fun n => passiveModeEnergy n*‖mFourierCoeff u.val n‖^2) K
    (hasSum_sq_mFourierCoeff u.val).summable hw.summable
    (fun n => mul_nonneg (passiveModeEnergy_nonneg n) (sq_nonneg _))
    (fun n hn => mul_le_mul_of_nonneg_right (outside_passiveModeCube_floor hk n hn) (sq_nonneg _))

private theorem totallyBounded_of_compact_models {X : Type*} [MetricSpace X] {s : Set X}
    (happrox : ∀ ε > 0, ∃ K : Set X, IsCompact K ∧ ∀ x ∈ s, ∃ y ∈ K, dist x y < ε) : TotallyBounded s := by
  apply Metric.totallyBounded_iff.mpr
  intro ε hε
  obtain ⟨K,hK,happrox'⟩ := happrox (ε/2) (half_pos hε)
  obtain ⟨T,hT,hnet⟩ := Metric.totallyBounded_iff.mp hK.totallyBounded (ε/2) (half_pos hε)
  refine ⟨T,hT,fun f hf => ?_⟩
  obtain ⟨x,hx,hfx⟩ := happrox' f hf
  have hcov := hnet hx
  simp only [mem_iUnion,mem_ball] at hcov ⊢
  obtain ⟨y,hy,hxy⟩ := hcov
  exact ⟨y,hy,(dist_triangle f x y).trans_lt (by linarith only [hfx,hxy])⟩

/-- Uniformly bounded passive values and derivatives have precompact
physical L² values. -/
theorem totallyBounded_passiveSobolev_values (P : Finset (Fin 3)) (M B : ℝ) :
    TotallyBounded {f : PassiveL2 P | ∃ u : PassiveSobolevVector P, f = u.val ∧
      ‖u.val‖^2 ≤ M ∧ (∑ i, ‖u.grad i‖^2) ≤ B} := by
  apply totallyBounded_of_compact_models
  intro ε hε
  obtain ⟨K,hK⟩ := exists_nat_gt (max 1 (B/ε^2))
  have hk : 1 ≤ (K : ℝ) := (le_max_left _ _).trans hK.le
  have hbig : B < (K : ℝ)*ε^2 := (div_lt_iff₀ (sq_pos_of_pos hε)).mp ((le_max_right _ _).trans_lt hK)
  let S := passiveModeCube P K
  obtain ⟨F,hF,hmodel⟩ := passivePartialSum_compact_model M S
  refine ⟨F,hF,fun f hf => ?_⟩
  obtain ⟨u,hf',hv,hg⟩ := hf
  refine ⟨passivePartialSum S u.val,hmodel u.val hv,?_⟩
  have ht := (passivePartialSum_tail u K hk).trans hg
  rw [hf',dist_eq_norm]
  by_contra! hn
  exact (not_lt_of_ge ((mul_le_mul_of_nonneg_left ((sq_le_sq₀ hε.le (norm_nonneg _)).mpr hn)
    (Nat.cast_nonneg K)).trans ht)) hbig

private theorem passiveSlice_symbol_bound {P : Finset (Fin 3)} {g : PassiveCell P → ℂ}
    (hg : Continuous g) : ∃ b : ℝ, ∀ y, ‖g y‖ ≤ b := by
  obtain ⟨b,hb⟩ := (isCompact_range hg.norm).bddAbove
  exact ⟨b,fun y => hb (mem_range_self y)⟩

private theorem passiveL2_mul_mem {P : Finset (Fin 3)} {g : PassiveCell P → ℂ}
    (hg : Continuous g) (f : PassiveL2 P) : MemLp (fun y => g y*f y) 2 volume :=
  (Lp.memLp f).mul' (memLp_top_of_bound hg.aestronglyMeasurable (passiveSlice_symbol_bound hg).choose
    (Eventually.of_forall (passiveSlice_symbol_bound hg).choose_spec))

private def passiveL2_multiply {P : Finset (Fin 3)} {g : PassiveCell P → ℂ}
    (hg : Continuous g) (f : PassiveL2 P) : PassiveL2 P := (passiveL2_mul_mem hg f).toLp _

private theorem passiveL2_multiply_ae {P : Finset (Fin 3)} {g : PassiveCell P → ℂ}
    (hg : Continuous g) (f : PassiveL2 P) :
    ∀ᵐ y ∂(volume : Measure (PassiveCell P)), passiveL2_multiply hg f y = g y*f y :=
  (passiveL2_mul_mem hg f).coeFn_toLp

private def passiveL2_multiply_linear {P : Finset (Fin 3)} {g : PassiveCell P → ℂ}
    (hg : Continuous g) : PassiveL2 P →ₗ[ℂ] PassiveL2 P where
  toFun := passiveL2_multiply hg
  map_add' f h := by
    apply Lp.ext
    filter_upwards [passiveL2_multiply_ae hg (f+h),passiveL2_multiply_ae hg f,passiveL2_multiply_ae hg h,
      Lp.coeFn_add f h,Lp.coeFn_add (passiveL2_multiply hg f) (passiveL2_multiply hg h)] with y hy hf hh hi ho
    simpa only [Pi.add_apply,hy,hf,hh,hi,mul_add] using ho.symm
  map_smul' z f := by
    apply Lp.ext
    filter_upwards [passiveL2_multiply_ae hg (z • f),passiveL2_multiply_ae hg f,Lp.coeFn_smul z f,
      Lp.coeFn_smul z (passiveL2_multiply hg f)] with y hy hf hi ho
    change passiveL2_multiply hg (z • f) y = (z • passiveL2_multiply hg f : PassiveL2 P) y
    rw [hy,ho,hi,Pi.smul_apply,Pi.smul_apply,hf,smul_eq_mul,smul_eq_mul]
    ring

private def passiveL2_multiplyCLM {P : Finset (Fin 3)} {g : PassiveCell P → ℂ}
    (hg : Continuous g) : PassiveL2 P →L[ℂ] PassiveL2 P :=
  (passiveL2_multiply_linear hg).mkContinuous (passiveSlice_symbol_bound hg).choose fun f => by
    apply Lp.norm_le_mul_norm_of_ae_le_mul
    filter_upwards [passiveL2_multiply_ae hg f] with y hy
    change ‖passiveL2_multiply hg f y‖ ≤ _
    rw [hy,norm_mul]
    exact mul_le_mul_of_nonneg_right ((passiveSlice_symbol_bound hg).choose_spec y) (norm_nonneg _)

private def passiveFormExtendedGrad (P : Finset (Fin 3)) (i : Fin 3) : passiveFormGraph P →L[ℂ] PassiveL2 P :=
  if h : i ∈ P then passiveFormGrad P ⟨i,h⟩ else 0

private theorem passiveFormExtendedGrad_apply {P : Finset (Fin 3)} (w : passiveFormGraph P) (i : Fin 3) :
    passiveFormExtendedGrad P i w = if h : i ∈ P then (passiveFormGraphEquiv P w).grad ⟨i,h⟩ else 0 := by
  unfold passiveFormExtendedGrad
  split <;> rfl

private theorem passiveSlice_matrix_entry_cont {P : Finset (Fin 3)} {C : Field}
    (hC : ∀ i j, Continuous fun x => C x i j) (t : ActiveCell P) (i j : Fin 3) :
    Continuous (fun y : PassiveCell P => (C ((passiveSliceChart P).symm (y,t)) i j : ℂ)) :=
  Complex.continuous_ofReal.comp ((hC i j).comp
    ((Homeomorph.piEquivPiSubtypeProd (· ∈ P) (fun _ : Fin 3 => UnitAddCircle)).symm.continuous.comp
      (continuous_id.prodMk continuous_const)))

private def passiveSlice_entryCLM {P : Finset (Fin 3)} {C : Field}
    (hC : ∀ i j, Continuous fun x => C x i j) (t : ActiveCell P) (i j : Fin 3) : PassiveL2 P →L[ℂ] PassiveL2 P :=
  passiveL2_multiplyCLM (passiveSlice_matrix_entry_cont hC t i j)

private theorem passiveSlice_entryCLM_ae {P : Finset (Fin 3)} {C : Field}
    (hC : ∀ i j, Continuous fun x => C x i j) (t : ActiveCell P) (i j : Fin 3) (f : PassiveL2 P) :
    ∀ᵐ y ∂(volume : Measure (PassiveCell P)), passiveSlice_entryCLM hC t i j f y =
      (C ((passiveSliceChart P).symm (y,t)) i j : ℂ)*f y :=
  passiveL2_multiply_ae (passiveSlice_matrix_entry_cont hC t i j) f

private theorem passive_graph_pairing_integrable {P : Finset (Fin 3)} {C : Field}
    (hC : ∀ i j, Continuous fun x => C x i j) (t : ActiveCell P) (v u : passiveFormGraph P) :
    Integrable (fun y => pairing C ((passiveSliceChart P).symm (y,t))
      (fun i => passiveFormExtendedGrad P i v y) (fun i => passiveFormExtendedGrad P i u y)) := by
  have hterm (i j : Fin 3) : Integrable (fun y : PassiveCell P =>
      (C ((passiveSliceChart P).symm (y,t)) i j : ℂ)*
        inner ℂ (passiveFormExtendedGrad P i v y) (passiveFormExtendedGrad P j u y)) := by
    apply (L2.integrable_inner (𝕜 := ℂ) (passiveFormExtendedGrad P i v)
      (passiveSlice_entryCLM hC t i j (passiveFormExtendedGrad P j u))).congr
    filter_upwards [passiveSlice_entryCLM_ae hC t i j (passiveFormExtendedGrad P j u)] with y hy
    rw [hy,RCLike.inner_apply,RCLike.inner_apply,mul_assoc]
  unfold pairing
  exact integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => hterm i j

/-- The weak pencil represented in the Hilbert graph of the passive domain. -/
def passiveGraphPencil {P : Finset (Fin 3)} {C : Field} (hC : ∀ i j, Continuous fun x => C x i j)
    (t : ActiveCell P) (E : ℝ) : passiveFormGraph P →L[ℂ] passiveFormGraph P :=
  (∑ i, ∑ j, (passiveFormExtendedGrad P i).adjoint.comp
      ((passiveSlice_entryCLM hC t i j).comp (passiveFormExtendedGrad P j))) -
    (E : ℂ) • (passiveFormValue P).adjoint.comp (passiveFormValue P)

set_option backward.isDefEq.respectTransparency false in
private theorem passiveGraphPencil_inner {P : Finset (Fin 3)} {C : Field}
    (hC : ∀ i j, Continuous fun x => C x i j) (t : ActiveCell P) (E : ℝ) (v u : passiveFormGraph P) :
    inner ℂ v (passiveGraphPencil hC t E u) =
      passiveSobolevWeakForm C t (passiveFormGraphEquiv P v) (passiveFormGraphEquiv P u) -
        (E : ℂ)*inner ℂ (passiveFormValue P v) (passiveFormValue P u) := by
  simp only [passiveGraphPencil,sub_apply,smul_apply,inner_sub_right,inner_smul_right,inner_sum,
    sum_apply,ContinuousLinearMap.comp_apply,ContinuousLinearMap.adjoint_inner_right]
  congr 1
  change _ = ∫ y, pairing C ((passiveSliceChart P).symm (y,t))
    (fun i => (if h : i ∈ P then (passiveFormGraphEquiv P v).grad ⟨i,h⟩ else 0 : PassiveL2 P) y)
    (fun i => (if h : i ∈ P then (passiveFormGraphEquiv P u).grad ⟨i,h⟩ else 0 : PassiveL2 P) y)
  simp_rw [← passiveFormExtendedGrad_apply]
  let G i j := passiveSlice_entryCLM hC t i j (passiveFormExtendedGrad P j u)
  have hG : ∀ᵐ y ∂(volume : Measure (PassiveCell P)), ∀ i j,
      G i j y = (C ((passiveSliceChart P).symm (y,t)) i j : ℂ)*passiveFormExtendedGrad P j u y :=
    ae_all_iff.mpr fun i => ae_all_iff.mpr fun j => passiveSlice_entryCLM_ae hC t i j (passiveFormExtendedGrad P j u)
  have hi (i j : Fin 3) := L2.integrable_inner (𝕜 := ℂ) (passiveFormExtendedGrad P i v) (G i j)
  calc
    _ = ∫ y, ∑ i, ∑ j, inner ℂ (passiveFormExtendedGrad P i v y) (G i j y) := by
      rw [integral_finsetSum _ (fun i _ => integrable_finsetSum _ (fun j _ => hi i j))]
      apply Finset.sum_congr rfl
      intro i _
      rw [integral_finsetSum _ (fun j _ => hi i j)]
      simp only [L2.inner_def,G]
    _ = _ := by
      apply integral_congr_ae
      filter_upwards [hG] with y hy
      simp only [pairing,hy,RCLike.inner_apply,mul_assoc]

private def passiveGraphEnergy {P : Finset (Fin 3)} {C : Field} (hC : ∀ i j, Continuous fun x => C x i j)
    (t : ActiveCell P) (u : passiveFormGraph P) : ℝ := (inner ℂ u (passiveGraphPencil hC t 0 u)).re

private theorem passiveGraphEnergy_eq {P : Finset (Fin 3)} {C : Field}
    (hC : ∀ i j, Continuous fun x => C x i j) (t : ActiveCell P) (u : passiveFormGraph P) :
    passiveGraphEnergy hC t u = (passiveSobolevWeakForm C t (passiveFormGraphEquiv P u) (passiveFormGraphEquiv P u)).re := by
  simp only [passiveGraphEnergy,passiveGraphPencil_inner,Complex.ofReal_zero,zero_mul,sub_zero]

set_option backward.isDefEq.respectTransparency false in
private theorem passiveGraphEnergy_coercive {P : Finset (Fin 3)} {C : Field}
    (hC : ∀ i j, Continuous fun x => C x i j) {a : ℝ}
    (hfloor : ∀ x (z : Fin 3 → ℂ), a*∑ i : PassiveCoordinate P, ‖z i‖^2 ≤ (pairing C x z z).re)
    (t : ActiveCell P) (u : passiveFormGraph P) : a*∑ i, ‖passiveFormGrad P i u‖^2 ≤ passiveGraphEnergy hC t u := by
  rw [passiveGraphEnergy_eq]
  change _ ≤ RCLike.re (∫ y, pairing C ((passiveSliceChart P).symm (y,t))
    (fun i => (if h : i ∈ P then (passiveFormGraphEquiv P u).grad ⟨i,h⟩ else 0 : PassiveL2 P) y)
    (fun i => (if h : i ∈ P then (passiveFormGraphEquiv P u).grad ⟨i,h⟩ else 0 : PassiveL2 P) y))
  simp_rw [← passiveFormExtendedGrad_apply]
  have hi := passive_graph_pairing_integrable hC t u u
  have hg (i : PassiveCoordinate P) : Integrable (fun y => ‖passiveFormGrad P i u y‖^2) :=
    (Lp.memLp (passiveFormGrad P i u)).integrable_norm_pow (by decide : 2 ≠ 0)
  have hn (i : PassiveCoordinate P) : ‖passiveFormGrad P i u‖^2 = ∫ y, ‖passiveFormGrad P i u y‖^2 :=
    (passiveL2_integral_norm_sq _).symm
  simp_rw [hn]
  rw [← integral_re hi,← integral_finsetSum _ (fun i _ => hg i),← integral_const_mul]
  apply integral_mono ((integrable_finsetSum _ (fun i _ => hg i)).const_mul a) hi.re
  intro y
  have hb := hfloor ((passiveSliceChart P).symm (y,t)) (fun i => passiveFormExtendedGrad P i u y)
  have he (i : PassiveCoordinate P) : passiveFormExtendedGrad P i u = passiveFormGrad P i u := by
    rw [passiveFormExtendedGrad,dite_eq_left i.property]
  change a*∑ i : PassiveCoordinate P, ‖passiveFormGrad P i u y‖^2 ≤
    (pairing C ((passiveSliceChart P).symm (y,t)) (fun i => passiveFormExtendedGrad P i u y)
      (fun i => passiveFormExtendedGrad P i u y)).re
  simpa only [he] using hb

private theorem passiveGraphEnergy_smul {P : Finset (Fin 3)} {C : Field}
    (hC : ∀ i j, Continuous fun x => C x i j) (t : ActiveCell P) (c : ℝ) (u : passiveFormGraph P) :
    passiveGraphEnergy hC t ((c : ℂ) • u) = c^2*passiveGraphEnergy hC t u := by
  unfold passiveGraphEnergy
  rw [map_smul,inner_smul_left u _ (c : ℂ),inner_smul_right u _ (c : ℂ),Complex.conj_ofReal]
  simp only [Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero,sq,mul_assoc]

private theorem passiveGraphEnergy_nonneg {P : Finset (Fin 3)} {C : Field}
    (hC : ∀ i j, Continuous fun x => C x i j) {a : ℝ} (ha : 0 ≤ a)
    (hfloor : ∀ x (z : Fin 3 → ℂ), a*∑ i : PassiveCoordinate P, ‖z i‖^2 ≤ (pairing C x z z).re)
    (t : ActiveCell P) (u : passiveFormGraph P) : 0 ≤ passiveGraphEnergy hC t u :=
  (mul_nonneg ha (Finset.sum_nonneg fun _ _ => sq_nonneg _)).trans (passiveGraphEnergy_coercive hC hfloor t u)

private theorem passiveSobolevRayleighSet_nonempty {P : Finset (Fin 3)} {C : Field}
    (hP : P.Nonempty) (t : ActiveCell P) : (passiveSobolevRayleighSet P C t).Nonempty := by
  let s : PassiveRayleighTrial P := Classical.choice (passiveRayleighTrial_nonempty hP)
  let u := passiveTrialSobolev P s.1
  have hmass : ‖u.val‖^2 = passiveTrialMass P s.1 := passiveTrialSobolev_mass P s.1
  have hv : u.val ≠ 0 := by
    intro h
    simpa only [← hmass,h,norm_zero,zero_pow two_ne_zero,lt_irrefl] using s.2.2
  exact ⟨_,u,hv,passiveTrialSobolev_zero_mean P s,rfl⟩

private theorem passiveSobolevRayleighSet_bddBelow {P : Finset (Fin 3)} {C : Field}
    (hC : ∀ i j, Continuous fun x => C x i j) {a : ℝ} (ha : 0 ≤ a)
    (hfloor : ∀ x (z : Fin 3 → ℂ), a*∑ i : PassiveCoordinate P, ‖z i‖^2 ≤ (pairing C x z z).re)
    (t : ActiveCell P) : BddBelow (passiveSobolevRayleighSet P C t) := by
  refine ⟨0,?_⟩
  rintro _ ⟨u,_,_,rfl⟩
  apply div_nonneg _ (sq_nonneg _)
  have h := passiveGraphEnergy_nonneg hC ha hfloor t ((passiveFormGraphEquiv P).symm u)
  rw [passiveGraphEnergy_eq,(passiveFormGraphEquiv P).apply_symm_apply] at h
  exact h

private theorem passiveGraphEnergy_rayleigh_bound {P : Finset (Fin 3)} {C : Field}
    (hC : ∀ i j, Continuous fun x => C x i j) {a : ℝ} (ha : 0 ≤ a)
    (hfloor : ∀ x (z : Fin 3 → ℂ), a*∑ i : PassiveCoordinate P, ‖z i‖^2 ≤ (pairing C x z z).re)
    (t : ActiveCell P) (u : passiveFormGraph P) (hm : mFourierCoeff (passiveFormValue P u) 0 = 0) :
    sInf (passiveSobolevRayleighSet P C t)*‖passiveFormValue P u‖^2 ≤ passiveGraphEnergy hC t u := by
  by_cases hz : passiveFormValue P u = 0
  · have h := passiveFormGraph_zero_of_value_zero u hz
    simp [h,passiveGraphEnergy]
  · apply (le_div_iff₀ (sq_pos_of_pos (norm_pos_iff.mpr hz))).mp
    rw [passiveGraphEnergy_eq]
    exact csInf_le (passiveSobolevRayleighSet_bddBelow hC ha hfloor t) ⟨passiveFormGraphEquiv P u,hz,hm,rfl⟩

private theorem passiveGraphEnergy_minimizingSequence {P : Finset (Fin 3)} {C : Field} (hP : P.Nonempty)
    (hC : ∀ i j, Continuous fun x => C x i j) {a : ℝ} (ha : 0 ≤ a)
    (hfloor : ∀ x (z : Fin 3 → ℂ), a*∑ i : PassiveCoordinate P, ‖z i‖^2 ≤ (pairing C x z z).re)
    (t : ActiveCell P) : ∃ u : ℕ → passiveFormGraph P,
      (∀ n, ‖passiveFormValue P (u n)‖ = 1 ∧ mFourierCoeff (passiveFormValue P (u n)) 0 = 0) ∧
      Antitone (fun n => passiveGraphEnergy hC t (u n)) ∧
      Tendsto (fun n => passiveGraphEnergy hC t (u n)) atTop (𝓝 (sInf (passiveSobolevRayleighSet P C t))) := by
  obtain ⟨q,hm,ht,hq⟩ := exists_seq_tendsto_sInf (passiveSobolevRayleighSet_nonempty (C := C) hP t)
    (passiveSobolevRayleighSet_bddBelow hC ha hfloor t)
  change ∀ n, ∃ v : PassiveSobolevVector P, v.val ≠ 0 ∧ mFourierCoeff v.val 0 = 0 ∧
    (passiveSobolevWeakForm C t v v).re/‖v.val‖^2 = q n at hq
  choose v hv hvm hvq using hq
  let g (n : ℕ) := (passiveFormGraphEquiv P).symm (v n)
  let u (n : ℕ) := ((‖(v n).val‖⁻¹ : ℝ) : ℂ) • g n
  have hg (n : ℕ) : passiveFormValue P (g n) = (v n).val := rfl
  have hvpos (n : ℕ) : 0 < ‖(v n).val‖ := norm_pos_iff.mpr (hv n)
  have he (n : ℕ) : passiveGraphEnergy hC t (u n) = q n := by
    dsimp only [u]
    rw [passiveGraphEnergy_smul,passiveGraphEnergy_eq,inv_pow]
    change (‖(v n).val‖^2)⁻¹ * (passiveSobolevWeakForm C t (v n) (v n)).re = q n
    simpa only [div_eq_inv_mul] using hvq n
  refine ⟨u,fun n => ⟨?_,?_⟩,?_,?_⟩
  · simp [u,hg,norm_smul,(hvpos n).ne']
  · dsimp only [u]
    rw [map_smul,hg,← passiveCoefficientCLM_apply,map_smul,passiveCoefficientCLM_apply,hvm n,smul_zero]
  · simpa only [he] using hm
  · simpa only [he] using ht

private theorem passiveGraphEnergy_compact_subsequence {P : Finset (Fin 3)} {C : Field} (hP : P.Nonempty)
    (hC : ∀ i j, Continuous fun x => C x i j) {a : ℝ} (ha : 0 < a)
    (hfloor : ∀ x (z : Fin 3 → ℂ), a*∑ i : PassiveCoordinate P, ‖z i‖^2 ≤ (pairing C x z z).re)
    (t : ActiveCell P) : ∃ (v : ℕ → passiveFormGraph P) (f : PassiveL2 P),
      (∀ n, ‖passiveFormValue P (v n)‖ = 1 ∧ mFourierCoeff (passiveFormValue P (v n)) 0 = 0) ∧
      Tendsto (fun n => passiveGraphEnergy hC t (v n)) atTop (𝓝 (sInf (passiveSobolevRayleighSet P C t))) ∧
      Tendsto (fun n => passiveFormValue P (v n)) atTop (𝓝 f) := by
  obtain ⟨u,hu,hm,ht⟩ := passiveGraphEnergy_minimizingSequence hP hC ha.le hfloor t
  let B := passiveGraphEnergy hC t (u 0)/a
  let D : Set (PassiveL2 P) := {f | ∃ w : PassiveSobolevVector P, f = w.val ∧ ‖w.val‖^2 ≤ 1 ∧ (∑ i, ‖w.grad i‖^2) ≤ B}
  have hmem (n : ℕ) : passiveFormValue P (u n) ∈ D := by
    refine ⟨passiveFormGraphEquiv P (u n),rfl,?_,?_⟩
    · change ‖passiveFormValue P (u n)‖^2 ≤ 1
      rw [(hu n).1,one_pow]
    · change (∑ i, ‖passiveFormGrad P i (u n)‖^2) ≤ passiveGraphEnergy hC t (u 0)/a
      apply (le_div_iff₀ ha).mpr
      rw [mul_comm]
      exact (passiveGraphEnergy_coercive hC hfloor t (u n)).trans (hm (Nat.zero_le n))
  have hcomp : IsCompact (closure D) :=
    (totallyBounded_closure.mpr (totallyBounded_passiveSobolev_values P 1 B)).isCompact_of_isClosed isClosed_closure
  obtain ⟨f,_,φ,hφ,hlim⟩ := hcomp.tendsto_subseq (fun n => subset_closure (hmem n))
  exact ⟨u ∘ φ,f,fun n => hu (φ n),ht.comp hφ.tendsto_atTop,hlim⟩

private theorem passiveGraphEnergy_parallelogram {P : Finset (Fin 3)} {C : Field}
    (hC : ∀ i j, Continuous fun x => C x i j) (t : ActiveCell P) (u v : passiveFormGraph P) :
    passiveGraphEnergy hC t (u+v)+passiveGraphEnergy hC t (u-v) =
      2*passiveGraphEnergy hC t u+2*passiveGraphEnergy hC t v := by
  simp only [passiveGraphEnergy,map_add,map_sub,inner_add_left,inner_add_right,
    inner_sub_left,inner_sub_right,Complex.add_re,Complex.sub_re]
  ring

private theorem passiveGraphEnergy_cauchy {P : Finset (Fin 3)} {C : Field}
    (hC : ∀ i j, Continuous fun x => C x i j) {a : ℝ} (ha : 0 < a)
    (hfloor : ∀ x (z : Fin 3 → ℂ), a*∑ i : PassiveCoordinate P, ‖z i‖^2 ≤ (pairing C x z z).re)
    (t : ActiveCell P) (u : ℕ → passiveFormGraph P) (f : PassiveL2 P)
    (hn : ∀ n, ‖passiveFormValue P (u n)‖ = 1 ∧ mFourierCoeff (passiveFormValue P (u n)) 0 = 0)
    (hq : Tendsto (fun n => passiveGraphEnergy hC t (u n)) atTop (𝓝 (sInf (passiveSobolevRayleighSet P C t))))
    (hv : Tendsto (fun n => passiveFormValue P (u n)) atTop (𝓝 f)) : CauchySeq u := by
  let V := passiveFormValue P
  let e := sInf (passiveSobolevRayleighSet P C t)
  let Q := passiveGraphEnergy hC t
  have hf : ‖f‖ = 1 := tendsto_nhds_unique hv.norm (by simpa only [fun n => (hn n).1] using
    (tendsto_const_nhds : Tendsto (fun _ : ℕ => (1 : ℝ)) atTop (𝓝 1)))
  have hf2 : ‖f+f‖ = 2 := by
    rw [← two_smul ℝ f,norm_smul,hf,mul_one]
    norm_num
  let b (p : ℕ × ℕ) := (a*‖V (u p.1)-V (u p.2)‖^2
    + (2*Q (u p.1)+2*Q (u p.2)-e*‖V (u p.1)+V (u p.2)‖^2))/a
  have hfst : Tendsto (Prod.fst : ℕ × ℕ → ℕ) atTop atTop :=
    tendsto_atTop_atTop.mpr fun n => ⟨(n,n),fun _ h => h.1⟩
  have hsnd : Tendsto (Prod.snd : ℕ × ℕ → ℕ) atTop atTop :=
    tendsto_atTop_atTop.mpr fun n => ⟨(n,n),fun _ h => h.2⟩
  have ht₁ : Tendsto (fun p : ℕ × ℕ => V (u p.1)) atTop (𝓝 f) := hv.comp hfst
  have ht₂ : Tendsto (fun p : ℕ × ℕ => V (u p.2)) atTop (𝓝 f) := hv.comp hsnd
  have hq₁ : Tendsto (fun p : ℕ × ℕ => Q (u p.1)) atTop (𝓝 e) := hq.comp hfst
  have hq₂ : Tendsto (fun p : ℕ × ℕ => Q (u p.2)) atTop (𝓝 e) := hq.comp hsnd
  have ht : Tendsto b atTop (𝓝 0) := by
    have h := (((ht₁.sub ht₂).norm.pow 2).const_mul a).add
      (((hq₁.const_mul 2).add (hq₂.const_mul 2)).sub (((ht₁.add ht₂).norm.pow 2).const_mul e))
    convert (h.div_const a) using 1
    simp [hf2]
    ring
  have hbound (p : ℕ × ℕ) : ‖u p.1-u p.2‖^2 ≤ b p := by
    have hm : mFourierCoeff (V (u p.1+u p.2)) 0 = 0 := by
      rw [map_add,← passiveCoefficientCLM_apply,map_add,passiveCoefficientCLM_apply,passiveCoefficientCLM_apply,
        (hn _).2,(hn _).2,add_zero]
    have hs := passiveGraphEnergy_rayleigh_bound hC ha.le hfloor t _ hm
    rw [map_add] at hs
    have hg := passiveGraphEnergy_coercive hC hfloor t (u p.1-u p.2)
    apply (le_div_iff₀ ha).mpr
    rw [mul_comm _ a,passiveFormGraph_norm_sq,mul_add,map_sub]
    dsimp only [V,b,Q,e]
    linarith only [hg,hs,passiveGraphEnergy_parallelogram hC t (u p.1) (u p.2)]
  have ht' : Tendsto (fun p : ℕ × ℕ => ‖u p.1-u p.2‖^2) atTop (𝓝 0) :=
    squeeze_zero (fun _ => sq_nonneg _) hbound ht
  rw [cauchySeq_iff_tendsto_dist_atTop_0]
  simpa only [Real.sqrt_sq (norm_nonneg _),Real.sqrt_zero,dist_eq_norm] using ht'.sqrt

/-- The mean-zero passive Sobolev Rayleigh infimum is attained by a vector
of unit physical L² mass. -/
theorem passiveSobolevRayleighThreshold_attained {P : Finset (Fin 3)} {C : Field} (hP : P.Nonempty)
    (hC : ∀ i j, Continuous fun x => C x i j) {a : ℝ} (ha : 0 < a)
    (hfloor : ∀ x (z : Fin 3 → ℂ), a*∑ i : PassiveCoordinate P, ‖z i‖^2 ≤ (pairing C x z z).re)
    (t : ActiveCell P) : ∃ u : PassiveSobolevVector P, ‖u.val‖ = 1 ∧ mFourierCoeff u.val 0 = 0 ∧
      (passiveSobolevWeakForm C t u u).re = sInf (passiveSobolevRayleighSet P C t) := by
  obtain ⟨u,f,hu,hq,hv⟩ := passiveGraphEnergy_compact_subsequence hP hC ha hfloor t
  obtain ⟨g,hg⟩ := cauchySeq_tendsto_of_complete (passiveGraphEnergy_cauchy hC ha hfloor t u f hu hq hv)
  have hv' := ((passiveFormValue P).continuous.tendsto g).comp hg
  have hn : ‖passiveFormValue P g‖ = 1 := tendsto_nhds_unique hv'.norm (by
    change Tendsto (fun n => ‖passiveFormValue P (u n)‖) atTop (𝓝 1)
    simpa only [fun n => (hu n).1] using (tendsto_const_nhds : Tendsto (fun _ : ℕ => (1 : ℝ)) atTop (𝓝 1)))
  have hm := ((passiveCoefficientCLM (0 : PassiveIndex P)).continuous.tendsto _).comp hv'
  have hc : passiveCoefficientCLM (0 : PassiveIndex P) (passiveFormValue P g) = 0 := tendsto_nhds_unique hm (by
    change Tendsto (fun n => passiveCoefficientCLM (0 : PassiveIndex P) (passiveFormValue P (u n))) atTop (𝓝 0)
    simpa only [passiveCoefficientCLM_apply,fun n => (hu n).2] using
      (tendsto_const_nhds : Tendsto (fun _ : ℕ => (0 : ℂ)) atTop (𝓝 0)))
  have hQc : Continuous (passiveGraphEnergy hC t) := by unfold passiveGraphEnergy; fun_prop
  have heq := tendsto_nhds_unique ((hQc.tendsto g).comp hg) hq
  refine ⟨passiveFormGraphEquiv P g,hn,?_,?_⟩
  · change mFourierCoeff (passiveFormValue P g) 0 = 0
    simpa only [passiveCoefficientCLM_apply] using hc
  · rwa [← passiveGraphEnergy_eq]

private theorem passiveWeakForm_conj {P : Finset (Fin 3)} {C : Field}
    (hs : ∀ x i j, C x i j = C x j i) (t : ActiveCell P) (v u : PassiveSobolevVector P) :
    conj (passiveSobolevWeakForm C t v u) = passiveSobolevWeakForm C t u v := by
  unfold passiveSobolevWeakForm
  rw [← integral_conj]
  apply integral_congr_ae
  apply Eventually.of_forall
  intro y
  simp only [pairing,map_sum,map_mul,Complex.conj_ofReal,inner_conj_symm]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  rw [hs _ j i]

private theorem passiveGraphPencil_symmetric {P : Finset (Fin 3)} {C : Field}
    (hC : ∀ i j, Continuous fun x => C x i j) (hs : ∀ x i j, C x i j = C x j i)
    (t : ActiveCell P) (E : ℝ) (v u : passiveFormGraph P) :
    inner ℂ (passiveGraphPencil hC t E v) u = inner ℂ v (passiveGraphPencil hC t E u) := by
  rw [← inner_conj_symm,passiveGraphPencil_inner,passiveGraphPencil_inner,map_sub,
    passiveWeakForm_conj hs,map_mul,Complex.conj_ofReal,inner_conj_symm]

private theorem passiveGraphPencil_re {P : Finset (Fin 3)} {C : Field}
    (hC : ∀ i j, Continuous fun x => C x i j) (t : ActiveCell P) (E : ℝ) (u : passiveFormGraph P) :
    (inner ℂ u (passiveGraphPencil hC t E u)).re = passiveGraphEnergy hC t u - E*‖passiveFormValue P u‖^2 := by
  have hnorm : (inner ℂ (passiveFormValue P u) (passiveFormValue P u)).re = ‖passiveFormValue P u‖^2 :=
    (norm_sq_eq_re_inner (𝕜 := ℂ) _).symm
  rw [passiveGraphPencil_inner,passiveGraphEnergy_eq,Complex.sub_re,Complex.mul_re,Complex.ofReal_re,
    Complex.ofReal_im,zero_mul,sub_zero,hnorm]

private def passiveMeanZeroGraph (P : Finset (Fin 3)) : Submodule ℂ (passiveFormGraph P) :=
  ((passiveCoefficientCLM (0 : PassiveIndex P)).comp (passiveFormValue P)).ker

private theorem mem_passiveMeanZeroGraph {P : Finset (Fin 3)} (u : passiveFormGraph P) :
    u ∈ passiveMeanZeroGraph P ↔ mFourierCoeff (passiveFormValue P u) 0 = 0 := by
  simp [passiveMeanZeroGraph,LinearMap.mem_ker]

private instance (P : Finset (Fin 3)) : CompleteSpace (passiveMeanZeroGraph P) :=
  ((passiveCoefficientCLM (0 : PassiveIndex P)).comp (passiveFormValue P)).isClosed_ker.completeSpace_coe

private theorem eq_zero_of_positive_quadratic_min {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (T : H →L[ℂ] H) (hs : ∀ v u : H, inner ℂ (T v) u = inner ℂ v (T u))
    (hpos : ∀ u : H, 0 ≤ (inner ℂ u (T u)).re) (v : H) (hv : (inner ℂ v (T v)).re = 0) : T v = 0 := by
  have hT : IsSelfAdjoint T := ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mpr hs
  have hq (u : H) : T.reApplyInnerSelf u = (inner ℂ u (T u)).re := congrArg Complex.re (hs u u)
  have hx := (hq v).trans hv
  have hmin : IsMinOn T.reApplyInnerSelf (Metric.sphere 0 ‖v‖) v :=
    isMinOn_iff.mpr fun z _ => by rw [hx,hq]; exact hpos z
  have h := hT.eq_smul_self_of_isLocalExtrOn (Or.inl hmin.localize)
  simpa [ContinuousLinearMap.rayleighQuotient,hx] using h

set_option backward.isDefEq.respectTransparency false in
private theorem zero_pairing_on_passiveMeanZeroGraph {P : Finset (Fin 3)} (T : passiveFormGraph P →L[ℂ] passiveFormGraph P)
    (hs : ∀ v u, inner ℂ (T v) u = inner ℂ v (T u))
    (hpos : ∀ v ∈ passiveMeanZeroGraph P, 0 ≤ (inner ℂ v (T v)).re)
    {u : passiveFormGraph P} (hu : u ∈ passiveMeanZeroGraph P) (hq : (inner ℂ u (T u)).re = 0)
    {v : passiveFormGraph P} (hv : v ∈ passiveMeanZeroGraph P) : inner ℂ v (T u) = 0 := by
  let S := passiveMeanZeroGraph P
  let Q : S →L[ℂ] S := S.orthogonalProjectionOnto.comp (T.comp S.subtypeL)
  have hr (x y : S) : inner ℂ x (Q y) = inner ℂ x.1 (T y.1) := S.inner_orthogonalProjectionOnto_eq_of_mem_left x _
  have hl (x y : S) : inner ℂ (Q x) y = inner ℂ (T x.1) y.1 := S.inner_orthogonalProjectionOnto_eq_of_mem_right y _
  have hsQ (x y : S) : inner ℂ (Q x) y = inner ℂ x (Q y) := by rw [hr,hl,hs]
  let x : S := ⟨u,hu⟩
  have hker : Q x = 0 := eq_zero_of_positive_quadratic_min Q hsQ
    (fun y => by rw [hr]; exact hpos y.1 y.2) x (by rw [hr]; exact hq)
  have h := hr (⟨v,hv⟩ : S) x
  rw [hker,inner_zero_right] at h
  exact h.symm

private def passiveConstantGraph (P : Finset (Fin 3)) : passiveFormGraph P :=
  (passiveFormGraphEquiv P).symm (passiveTrialSobolev P ({0},fun _ => 1))

@[simp] private theorem passiveConstantGraph_value (P : Finset (Fin 3)) :
    passiveFormValue P (passiveConstantGraph P) = mFourierBasis (0 : PassiveIndex P) := by
  change (passiveTrialSobolev P ({0},fun _ => 1)).val = _
  simp [passiveTrialSobolev,passiveFourierPolynomial]
  rfl

@[simp] private theorem passiveConstantGraph_grad (P : Finset (Fin 3)) (i : PassiveCoordinate P) :
    passiveFormGrad P i (passiveConstantGraph P) = 0 := by
  change (passiveTrialSobolev P ({0},fun _ => 1)).grad i = _
  simp [passiveTrialSobolev,passiveFourierPolynomial,passiveMomentum,restrictedPassiveIndex]

private theorem passiveConstantGraph_coefficient (P : Finset (Fin 3)) :
    mFourierCoeff (passiveFormValue P (passiveConstantGraph P)) 0 = 1 := by
  rw [passiveConstantGraph_value,← mFourierBasis_repr,HilbertBasis.repr_self,lp.single_apply,Pi.single_eq_same]

set_option backward.isDefEq.respectTransparency false in
private theorem passiveGraphPencil_constant_test {P : Finset (Fin 3)} {C : Field}
    (hC : ∀ i j, Continuous fun x => C x i j) (t : ActiveCell P) (E : ℝ) (u : passiveFormGraph P) :
    inner ℂ (passiveConstantGraph P) (passiveGraphPencil hC t E u) =
      -(E : ℂ)*mFourierCoeff (passiveFormValue P u) 0 := by
  have hg (i : Fin 3) : passiveFormExtendedGrad P i (passiveConstantGraph P) = 0 := by
    by_cases hi : i ∈ P <;> simp [passiveFormExtendedGrad,hi]
  simp only [passiveGraphPencil,sub_apply,smul_apply,inner_sub_right,inner_smul_right,inner_sum,
    sum_apply,ContinuousLinearMap.comp_apply,ContinuousLinearMap.adjoint_inner_right,hg,
    inner_zero_left,Finset.sum_const_zero,passiveConstantGraph_value,zero_sub]
  rw [← HilbertBasis.repr_apply_apply,mFourierBasis_repr,neg_mul]

/-- Weak eigenvalue presence on the passive periodic torus. -/
def PassiveSobolevPresent {P : Finset (Fin 3)} (C : Field) (t : ActiveCell P) (E : ℝ) : Prop :=
  ∃ u : PassiveSobolevVector P, u.val ≠ 0 ∧ ∀ v : PassiveSobolevVector P,
    passiveSobolevWeakForm C t v u = (E : ℂ)*inner ℂ v.val u.val

private theorem passiveSobolevPresent_iff_kernel {P : Finset (Fin 3)} {C : Field}
    (hC : ∀ i j, Continuous fun x => C x i j) (t : ActiveCell P) (E : ℝ) :
    PassiveSobolevPresent C t E ↔ ∃ u : passiveFormGraph P, u ≠ 0 ∧ passiveGraphPencil hC t E u = 0 := by
  apply kernel_under_chart (passiveFormGraphEquiv P) (passiveGraphPencil hC t E) PassiveSobolevVector.val
    (passiveSobolevWeakForm C t) (fun v u => (E : ℂ)*inner ℂ v.val u.val)
  · intro u
    change passiveFormValue P u = 0 ↔ u = 0
    exact ⟨passiveFormGraph_zero_of_value_zero u,fun h => h ▸ (passiveFormValue P).map_zero⟩
  · intro v u
    exact passiveGraphPencil_inner hC t E v u

set_option backward.isDefEq.respectTransparency false in
/-- A minimizer at the mean-zero passive Sobolev threshold satisfies the
weak equation against every periodic passive form vector. -/
theorem passiveSobolevRayleighThreshold_present {P : Finset (Fin 3)} {C : Field} (hP : P.Nonempty)
    (hC : ∀ i j, Continuous fun x => C x i j) (hs : ∀ x i j, C x i j = C x j i) {a : ℝ} (ha : 0 < a)
    (hfloor : ∀ x (z : Fin 3 → ℂ), a*∑ i : PassiveCoordinate P, ‖z i‖^2 ≤ (pairing C x z z).re)
    (t : ActiveCell P) : PassiveSobolevPresent C t (sInf (passiveSobolevRayleighSet P C t)) := by
  obtain ⟨w,hw,hm,hq⟩ := passiveSobolevRayleighThreshold_attained hP hC ha hfloor t
  let e := sInf (passiveSobolevRayleighSet P C t)
  let T := passiveGraphPencil hC t e
  let u := (passiveFormGraphEquiv P).symm w
  have hw' : ‖passiveFormValue P u‖ = 1 := hw
  have hu : u ≠ 0 := by
    intro h
    simp only [h,map_zero,norm_zero] at hw'
    exact zero_ne_one hw'
  have hmu : mFourierCoeff (passiveFormValue P u) 0 = 0 := hm
  have henergy : passiveGraphEnergy hC t u = e := by
    rw [passiveGraphEnergy_eq,(passiveFormGraphEquiv P).apply_symm_apply]
    exact hq
  have hpos (v : passiveFormGraph P) (hv : v ∈ passiveMeanZeroGraph P) : 0 ≤ (inner ℂ v (T v)).re := by
    change 0 ≤ (inner ℂ v (passiveGraphPencil hC t e v)).re
    rw [passiveGraphPencil_re,sub_nonneg]
    exact passiveGraphEnergy_rayleigh_bound hC ha.le hfloor t v ((mem_passiveMeanZeroGraph v).mp hv)
  have hmin : (inner ℂ u (T u)).re = 0 := by
    change (inner ℂ u (passiveGraphPencil hC t e u)).re = 0
    rw [passiveGraphPencil_re,henergy,hw',one_pow,mul_one,sub_self]
  have hc : inner ℂ (passiveConstantGraph P) (T u) = 0 := by
    change inner ℂ (passiveConstantGraph P) (passiveGraphPencil hC t e u) = 0
    rw [passiveGraphPencil_constant_test,hmu,mul_zero]
  apply (passiveSobolevPresent_iff_kernel hC t e).mpr
  refine ⟨u,hu,?_⟩
  apply ext_inner_left ℂ
  intro v
  let z := v-mFourierCoeff (passiveFormValue P v) 0 • passiveConstantGraph P
  have hz : z ∈ passiveMeanZeroGraph P := by
    rw [mem_passiveMeanZeroGraph]
    dsimp only [z]
    rw [← passiveCoefficientCLM_apply,map_sub,map_smul,map_sub,map_smul,passiveCoefficientCLM_apply,
      passiveCoefficientCLM_apply,passiveConstantGraph_coefficient,smul_eq_mul,mul_one,sub_self]
  have hk := zero_pairing_on_passiveMeanZeroGraph T (passiveGraphPencil_symmetric hC hs t e) hpos
    ((mem_passiveMeanZeroGraph u).mpr hmu) hmin hz
  dsimp only [z] at hk
  rw [inner_sub_left,inner_smul_left,hc,mul_zero,sub_zero] at hk
  rw [inner_zero_right]
  exact hk

/-- The canonical passive Rayleigh floor is the least strictly positive
periodic weak eigenvalue of the passive tensor. -/
theorem passiveRayleighFloor_isLeast_positive_present {P : Finset (Fin 3)} {C : Field} (hP : P.Nonempty)
    (hC : ∀ i j, Continuous fun x => C x i j) (hs : ∀ x i j, C x i j = C x j i)
    (hzero : ∀ x i j, i ∉ P ∨ j ∉ P → C x i j = 0) {a : ℝ} (ha : 0 < a)
    (hfloor : ∀ x (z : Fin 3 → ℂ), a*∑ i : PassiveCoordinate P, ‖z i‖^2 ≤ (pairing C x z z).re)
    (t : ActiveCell P) : IsLeast {E | 0 < E ∧ PassiveSobolevPresent C t E} (passiveRayleighFloor P C t) := by
  have hpos (x : Cell) (z : Fin 3 → ℂ) : 0 ≤ (pairing C x z z).re :=
    (mul_nonneg ha.le (Finset.sum_nonneg fun _ _ => sq_nonneg _)).trans (hfloor x z)
  have he := passiveRayleighFloor_eq_sInf_sobolev hP hC hpos hzero t
  refine ⟨⟨lt_of_lt_of_le (by positivity) (passiveRayleighFloor_ge_poincare hP hC ha.le hfloor t),?_⟩,?_⟩
  · rw [he]
    exact passiveSobolevRayleighThreshold_present hP hC hs ha hfloor t
  · rintro E ⟨hE,hw⟩
    obtain ⟨u,hu,hker⟩ := (passiveSobolevPresent_iff_kernel hC t E).mp hw
    have huv : passiveFormValue P u ≠ 0 := fun h => hu (passiveFormGraph_zero_of_value_zero u h)
    have hm : mFourierCoeff (passiveFormValue P u) 0 = 0 := by
      have h := passiveGraphPencil_constant_test hC t E u
      rw [hker,inner_zero_right] at h
      exact (mul_eq_zero.mp h.symm).resolve_left (neg_ne_zero.mpr (Complex.ofReal_ne_zero.mpr hE.ne'))
    have hq : passiveGraphEnergy hC t u = E*‖passiveFormValue P u‖^2 := by
      have h := passiveGraphPencil_re hC t E u
      rw [hker,inner_zero_right,Complex.zero_re] at h
      exact sub_eq_zero.mp h.symm
    rw [he]
    apply csInf_le (passiveSobolevRayleighSet_bddBelow hC ha.le hfloor t)
    refine ⟨passiveFormGraphEquiv P u,huv,hm,?_⟩
    change (passiveSobolevWeakForm C t (passiveFormGraphEquiv P u) (passiveFormGraphEquiv P u)).re /
      ‖passiveFormValue P u‖^2 = E
    apply (div_eq_iff (pow_ne_zero _ (norm_ne_zero_iff.mpr huv))).mpr
    rwa [← passiveGraphEnergy_eq]

theorem literalPassiveSchurField_symmetric (A : Field) (P : Finset (Fin 3))
    (hs : ∀ x i j, A x i j = A x j i) (x : Cell) (i j : Fin 3) :
    literalPassiveSchurField A P x i j = literalPassiveSchurField A P x j i := by
  have hA : (literalActiveBlock A P x).IsSymm := by
    ext i j
    exact hs x j i
  have hG : (literalPassiveBlock A P x).IsSymm := by
    ext i j
    exact hs x j i
  have hT : ((literalActiveBlock A P x)⁻¹)ᵀ = (literalActiveBlock A P x)⁻¹ := hA.inv
  have hGt : (literalPassiveBlock A P x)ᵀ = literalPassiveBlock A P x := hG
  have hS : (literalPassiveSchur A P x)ᵀ = literalPassiveSchur A P x := by
    simp only [literalPassiveSchur,passiveSchurComplement,Matrix.transpose_sub,Matrix.transpose_mul,
      Matrix.transpose_transpose,hT,hGt,Matrix.mul_assoc]
  by_cases hi : i ∈ P
  · by_cases hj : j ∈ P
    · simp only [literalPassiveSchurField,dite_eq_left hi,dite_eq_left hj]
      exact congrArg (fun M => M ⟨j,hj⟩ ⟨i,hi⟩) hS
    · rw [literalPassiveSchurField_zero A P x i j (Or.inr hj),literalPassiveSchurField_zero A P x j i (Or.inl hj)]
  · rw [literalPassiveSchurField_zero A P x i j (Or.inl hi),literalPassiveSchurField_zero A P x j i (Or.inr hi)]

/-- The variable cutoff in the literal Schur window uses the actual first
positive weak eigenvalue on each passive periodic slice. -/
theorem TrigTensor.literalPassiveSchurRayleighFloor_isLeast_positive_present (A : TrigTensor)
    {P : Finset (Fin 3)} (hP : P.Nonempty) {a : ℝ} (ha : 0 < a) (hell : RealElliptic A.field a)
    (t : ActiveCell P) : IsLeast {E | 0 < E ∧ PassiveSobolevPresent (literalPassiveSchurField A.field P) t E}
      (literalPassiveSchurRayleighFloor A.field P t) :=
  passiveRayleighFloor_isLeast_positive_present hP
    (literalPassiveSchurField_continuous A.field P A.field_continuous A.field_symmetric ha hell)
    (literalPassiveSchurField_symmetric A.field P A.field_symmetric)
    (literalPassiveSchurField_zero A.field P) ha
    (literalPassiveSchurField_floor A.field P A.field_symmetric ha hell) t

end PeriodicAcoustic
