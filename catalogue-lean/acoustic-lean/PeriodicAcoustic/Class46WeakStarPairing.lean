import PeriodicAcoustic.Class38LayeredPhysicalCross
import PeriodicAcoustic.Class43ShiftedSectors
import PeriodicAcoustic.FibreResolvent
import PeriodicAcoustic.UniformBoundedPotentialAxial

/-! Weak-star convergence is uniform in pairings between two bounded
form-domain factors. A common reciprocal character puts both factors
in one compact physical value set without changing their pairing. -/

noncomputable section

open Filter MeasureTheory Metric Set UnitAddTorus
open scoped BigOperators Topology InnerProductSpace ComplexConjugate

namespace PeriodicAcoustic.Class46

open Class38 Class43

attribute [local instance] circleHaarMeasureSpace

private theorem eventually_pairing_le_on_compact_unitBall
    {ι : Type*} (l : Filter ι) (K : Set CellL2) (hK : IsCompact K)
    (hK₁ : K ⊆ closedBall 0 1) (T : ι → CellL2 →L[ℂ] CellL2)
    {B : ℝ} (hB : 0 ≤ B) (hT : ∀ i, ‖T i‖ ≤ B)
    (hWeak : ∀ v u : CellL2, Tendsto (fun i => inner ℂ v (T i u)) l (𝓝 0))
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ i in l, ∀ v ∈ K, ∀ u ∈ K, ‖inner ℂ v (T i u)‖ ≤ ε := by
  classical
  let C := 3*B+1
  have hC : 0 < C := by dsimp only [C]; positivity
  let δ := min 1 (ε/(2*C))
  have hδ : 0 < δ := lt_min zero_lt_one (div_pos hε (by positivity))
  have hδ₁ : δ ≤ 1 := min_le_left _ _
  have hδC : δ*C ≤ ε/2 := by
    refine (mul_le_mul_of_nonneg_right (min_le_right (1:ℝ) (ε/(2*C))) hC.le).trans_eq ?_
    field_simp
  obtain ⟨S,hS,hNet⟩ := Metric.totallyBounded_iff.mp hK.totallyBounded δ hδ
  let F := hS.toFinset
  have hSmall : ∀ᶠ i in l, ∀ v ∈ F, ∀ u ∈ F, ‖inner ℂ v (T i u)‖ ≤ ε/2 := by
    rw [eventually_all_finset]
    intro v _
    rw [eventually_all_finset]
    intro u _
    have h := Metric.tendsto_nhds.mp (hWeak v u) (ε/2) (half_pos hε)
    filter_upwards [h] with i hi
    simpa only [dist_eq_norm,sub_zero] using hi.le
  filter_upwards [hSmall] with i hi
  intro v hv u hu
  obtain ⟨v₀,hv₀,hvNear⟩ := mem_iUnion₂.mp (hNet hv)
  obtain ⟨u₀,hu₀,huNear⟩ := mem_iUnion₂.mp (hNet hu)
  have hvδ : ‖v-v₀‖ ≤ δ := by simpa only [dist_eq_norm] using (mem_ball.mp hvNear).le
  have huδ : ‖u-u₀‖ ≤ δ := by simpa only [dist_eq_norm] using (mem_ball.mp huNear).le
  have hvNorm : ‖v‖ ≤ 1 := by simpa only [mem_closedBall,dist_zero_right] using hK₁ hv
  have huNorm : ‖u‖ ≤ 1 := by simpa only [mem_closedBall,dist_zero_right] using hK₁ hu
  have hv₀Norm : ‖v₀‖ ≤ 2 := by
    have h := norm_sub_rev v v₀
    have hn := norm_add_le (v₀-v) v
    rw [sub_add_cancel] at hn
    linarith only [hn,h,hvδ,hvNorm,hδ₁]
  have hCenter := hi v₀ (hS.mem_toFinset.mpr hv₀) u₀ (hS.mem_toFinset.mpr hu₀)
  have hTu (y : CellL2) : ‖T i y‖ ≤ B*‖y‖ :=
    ((T i).le_opNorm y).trans (mul_le_mul_of_nonneg_right (hT i) (norm_nonneg _))
  have hvError : ‖inner ℂ (v-v₀) (T i u)‖ ≤ δ*B := by
    refine (norm_inner_le_norm _ _).trans (mul_le_mul hvδ ?_ (norm_nonneg _) hδ.le)
    exact (hTu u).trans (by simpa only [mul_one] using mul_le_mul_of_nonneg_left huNorm hB)
  have huError : ‖inner ℂ v₀ (T i (u-u₀))‖ ≤ 2*(B*δ) := by
    refine (norm_inner_le_norm _ _).trans (mul_le_mul hv₀Norm ?_ (norm_nonneg _) (by norm_num))
    exact (hTu (u-u₀)).trans (mul_le_mul_of_nonneg_left huδ hB)
  have hsplit : inner ℂ v (T i u) = inner ℂ v₀ (T i u₀) +
      (inner ℂ (v-v₀) (T i u)+inner ℂ v₀ (T i (u-u₀))) := by
    simp only [inner_sub_left,map_sub,inner_sub_right]
    ring
  rw [hsplit]
  refine ((norm_add_le _ _).trans (add_le_add hCenter ((norm_add_le _ _).trans
    (add_le_add hvError huError)))).trans ?_
  have hc : 0 ≤ δ := hδ.le
  dsimp only [C] at hδC
  nlinarith only [hδC,hc]

private def reciprocalCenter (k : Phase) : Index :=
  fun j => round (k j/(2*Real.pi))

private theorem reciprocalCenter_distance_le (k : Phase) (j : Fin 3) :
    |2*Real.pi*(reciprocalCenter k j:ℝ)-k j| ≤ Real.pi := by
  have hp : 0 < 2*Real.pi := by positivity
  let r := reciprocalCenter k j
  have hRound : |k j/(2*Real.pi)-(r:ℝ)| ≤ 1/2 := abs_sub_round _
  calc
    _ = |(2*Real.pi)*(k j/(2*Real.pi)-(r:ℝ))| := by
      rw [abs_sub_comm (2*Real.pi*(r:ℝ)) (k j)]
      congr 1
      field_simp
    _ ≤ (2*Real.pi)*(1/2) := by
      rw [abs_mul,abs_of_pos hp]
      exact mul_le_mul_of_nonneg_left hRound hp.le
    _ = _ := by ring

private def centeredFormGraph {k : Phase} (u : FormVector k) : formGraph 0 :=
  formGraphShift k 0 (characterGraphMul k (reciprocalCenter k) ((formGraphEquiv k).symm u))

private theorem centeredFormGraph_value {k : Phase} (u : FormVector k) :
    formGraphValue 0 (centeredFormGraph u) = characterL2Mul (reciprocalCenter k) u.val := by
  rw [centeredFormGraph,formGraphValue_shift,characterGraphMul_value]
  rfl

private theorem centeredFormGraph_grad {k : Phase} (u : FormVector k) (j : Fin 3) :
    formGraphGrad 0 j (centeredFormGraph u) =
      characterL2Mul (reciprocalCenter k) (u.grad j) +
        ((2*Real.pi*(reciprocalCenter k j:ℝ)-k j : ℝ):ℂ) • characterL2Mul (reciprocalCenter k) u.val := by
  rw [centeredFormGraph,formGraphGrad_shift,characterGraphMul_grad,characterGraphMul_value]
  simp only [Pi.zero_apply,zero_sub,add_assoc,← add_smul,← Complex.ofReal_add,← sub_eq_add_neg]
  rfl

private theorem centeredFormGraph_norm_le {k : Phase} (u : FormVector k) {V : ℝ}
    (hV : ‖u.val‖ ≤ V) (hGrad : ∀ j, ‖u.grad j‖ ≤ V) :
    ‖centeredFormGraph u‖ ≤ (2*(1+Real.pi))*V := by
  have h₀ : 0 ≤ V := (norm_nonneg _).trans hV
  have hScale : V ≤ (1+Real.pi)*V := by nlinarith only [mul_nonneg Real.pi_pos.le h₀]
  have hVal : ‖formGraphValue 0 (centeredFormGraph u)‖ ≤ (1+Real.pi)*V := by
    rw [centeredFormGraph_value,characterL2Mul_norm_eq]
    exact hV.trans hScale
  have hGr (j : Fin 3) : ‖formGraphGrad 0 j (centeredFormGraph u)‖ ≤ (1+Real.pi)*V := by
    rw [centeredFormGraph_grad]
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul,Complex.norm_real,Real.norm_eq_abs,characterL2Mul_norm_eq,characterL2Mul_norm_eq]
    exact (add_le_add (hGrad j)
      (mul_le_mul (reciprocalCenter_distance_le k j) hV (norm_nonneg _) Real.pi_pos.le)).trans_eq
      (by ring)
  have hB : 0 ≤ (1+Real.pi)*V := by positivity
  apply (sq_le_sq₀ (norm_nonneg _) (show 0 ≤ (2*(1+Real.pi))*V by positivity)).mp
  rw [formGraph_norm_sq]
  have hVQ : ‖(formGraphEquiv 0 (centeredFormGraph u)).val‖^2 ≤ ((1+Real.pi)*V)^2 :=
    pow_le_pow_left₀ (norm_nonneg _) hVal 2
  have hQ : (∑ j, ‖(formGraphEquiv 0 (centeredFormGraph u)).grad j‖^2) ≤
      3*((1+Real.pi)*V)^2 := by
    calc
      _ ≤ ∑ _ : Fin 3, ((1+Real.pi)*V)^2 :=
        Finset.sum_le_sum (fun j _ => pow_le_pow_left₀ (norm_nonneg _) (hGr j) 2)
      _ = _ := by simp [nsmul_eq_mul]
  nlinarith only [hVQ,hQ]

private theorem potentialPairing_char (d : Cell → ℝ) (hd : BoundedPotential d)
    (r : Index) (v u : CellL2) :
    inner ℂ (characterL2Mul r v) (potentialOperator d hd (characterL2Mul r u)) =
      inner ℂ v (potentialOperator d hd u) := by
  have hComm : potentialOperator d hd (characterL2Mul r u) =
      characterL2Mul r (potentialOperator d hd u) := by
    apply Lp.ext
    filter_upwards [potentialOperator_ae d hd (characterL2Mul r u),
      characterL2Mul_ae r u,potentialOperator_ae d hd u,
      characterL2Mul_ae r (potentialOperator d hd u)] with x h₁ h₂ h₃ h₄
    rw [h₁,h₂,h₄,h₃]
    ring
  rw [hComm]
  exact axialGauge_charMul_inner r v (potentialOperator d hd u)

private theorem potentialPairing_eq_integral (d : Cell → ℝ) (hd : BoundedPotential d)
    (v u : CellL2) :
    inner ℂ v (potentialOperator d hd u) = ∫ x, (d x : ℂ)*(conj (v x)*u x) := by
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [potentialOperator_ae d hd u] with x hx
  simp only [RCLike.inner_apply,hx]
  ring

set_option maxHeartbeats 900000 in
/-- Weak-star convergence tested against integrable functions gives a
vanishing multiplier pairing uniformly over the real phase and the
normalized form-domain factors. -/
theorem eventually_weakStarPairing_le
    {ι : Type*} (l : Filter ι) (d : ι → Cell → ℝ) (hd : ∀ i, BoundedPotential (d i))
    {B : ℝ} (hB : 0 ≤ B) (hBound : ∀ i, ∀ᵐ x ∂(volume : Measure Cell), |d i x| ≤ B)
    (hWeak : ∀ φ : Cell → ℂ, Integrable φ volume →
      Tendsto (fun i => ∫ x, (d i x : ℂ)*φ x) l (𝓝 0))
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ i in l, ∀ (k : Phase) (v u : FormVector k) (V U : ℝ),
      ‖v.val‖ ≤ V → (∀ j, ‖v.grad j‖ ≤ V) →
      ‖u.val‖ ≤ U → (∀ j, ‖u.grad j‖ ≤ U) →
      ‖inner ℂ v.val (potentialOperator (d i) (hd i) u.val)‖ ≤ ε*V*U := by
  let C := 2*(1+Real.pi)
  let K := closure (formGraphValue 0 '' closedBall 0 C) ∩ closedBall (0 : CellL2) 1
  have hK : IsCompact K :=
    (isCompactOperator_formGraphValue.isCompact_closure_image_closedBall C).inter_right isClosed_closedBall
  let T (i : ι) := potentialOperator (d i) (hd i)
  have hTw (v u : CellL2) : Tendsto (fun i => inner ℂ v (T i u)) l (𝓝 0) := by
    simp_rw [T,potentialPairing_eq_integral]
    apply hWeak
    simpa only [RCLike.inner_apply,mul_comm] using L2.integrable_inner (𝕜 := ℂ) v u
  filter_upwards [eventually_pairing_le_on_compact_unitBall l K hK inter_subset_right T hB
    (fun i => potentialOperator_norm_le_of_ae_bound (d i) (hd i) hB (hBound i)) hTw hε]
      with i hi
  intro k v u V U hv hvg hu hug
  have hV : 0 ≤ V := (norm_nonneg _).trans hv
  have hU : 0 ≤ U := (norm_nonneg _).trans hu
  by_cases hv₀ : V = 0
  · have hz : v.val = 0 := norm_eq_zero.mp (by linarith only [hv,hv₀,norm_nonneg v.val])
    simp [hz,hv₀]
  by_cases hu₀ : U = 0
  · have hz : u.val = 0 := norm_eq_zero.mp (by linarith only [hu,hu₀,norm_nonneg u.val])
    simp [hz,hu₀]
  have hvp : 0 < V := lt_of_le_of_ne hV (Ne.symm hv₀)
  have hup : 0 < U := lt_of_le_of_ne hU (Ne.symm hu₀)
  let normalize (r : ℝ) (w : FormVector k) :=
    formGraphValue 0 ((r:ℂ)⁻¹ • centeredFormGraph w)
  have hMem (r : ℝ) (hr : 0 < r) (w : FormVector k) (hw : ‖w.val‖ ≤ r)
      (hwg : ∀ j, ‖w.grad j‖ ≤ r) : normalize r w ∈ K := by
    have hGraph : (r:ℂ)⁻¹ • centeredFormGraph w ∈ closedBall (0 : formGraph 0) C := by
      rw [mem_closedBall,dist_zero_right,norm_smul,norm_inv,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hr]
      refine (mul_le_mul_of_nonneg_left (centeredFormGraph_norm_le w hw hwg) (inv_nonneg.mpr hr.le)).trans_eq ?_
      linear_combination C * (inv_mul_cancel₀ hr.ne')
    refine ⟨subset_closure ⟨_,hGraph,rfl⟩,?_⟩
    rw [mem_closedBall,dist_zero_right]
    simp only [normalize,map_smul,centeredFormGraph_value,norm_smul,norm_inv,Complex.norm_real,
      Real.norm_eq_abs,abs_of_pos hr,characterL2Mul_norm_eq]
    exact (mul_le_mul_of_nonneg_left hw (inv_nonneg.mpr hr.le)).trans_eq (inv_mul_cancel₀ hr.ne')
  have hPair := hi (normalize V v) (hMem V hvp v hv hvg)
    (normalize U u) (hMem U hup u hu hug)
  have hUndo (r : ℝ) (hr : 0 < r) (w : FormVector k) :
      (r:ℂ) • normalize r w = characterL2Mul (reciprocalCenter k) w.val := by
    simp only [normalize,map_smul,centeredFormGraph_value,smul_smul,
      mul_inv_cancel₀ (Complex.ofReal_ne_zero.mpr hr.ne'),one_smul]
  rw [← potentialPairing_char (d i) (hd i) (reciprocalCenter k),← hUndo V hvp v,← hUndo U hup u]
  rw [map_smul,inner_smul_left,inner_smul_right,Complex.conj_ofReal,norm_mul,norm_mul,
    Complex.norm_real,Complex.norm_real,Real.norm_eq_abs,Real.norm_eq_abs,abs_of_pos hvp,abs_of_pos hup]
  exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hPair hU) hV).trans_eq (by ring)

end PeriodicAcoustic.Class46
