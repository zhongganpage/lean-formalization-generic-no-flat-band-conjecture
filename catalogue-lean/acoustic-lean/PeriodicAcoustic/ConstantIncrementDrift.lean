import PeriodicAcoustic.AxialCollisionDrift
import PeriodicAcoustic.ConstantTensor

/-! Fourier sign and local spectral drift for a constant matrix increment. -/

noncomputable section
open Set Filter UnitAddTorus MeasureTheory
open scoped Topology InnerProductSpace ComplexConjugate
namespace PeriodicAcoustic
attribute [local instance] circleHaarMeasureSpace

private theorem signed_mode_product (a m : ℝ) (z : ℂ) :
    let w := if a < m then -z else z
    (conj w*((a:ℂ)*z) - (m:ℂ)*(conj w*z)).re = |a-m| * ‖z‖^2 := by
  have term (w : ℂ) : conj w*((a:ℂ)*z) - (m:ℂ)*(conj w*z) =
      ((a-m : ℝ):ℂ)*(conj w*z) := by push_cast; ring
  dsimp only
  rw [term,Complex.re_ofReal_mul,Complex.sq_norm]
  by_cases h : a<m
  · simp only [h,ite_true]
    rw [map_neg, neg_mul,← Complex.normSq_eq_conj_mul_self,Complex.neg_re,Complex.ofReal_re,
      abs_of_neg (sub_neg.mpr h)]
    ring
  · simp only [h,ite_false]
    rw [← Complex.normSq_eq_conj_mul_self,Complex.ofReal_re,abs_of_nonneg (sub_nonneg.mpr (le_of_not_gt h))]

/-- The signed weak energy is exactly the sum of mode masses weighted by their
distance from μ in the constant quadratic dispersion relation. -/
theorem constantModeEnergy_signed_hasSum (K : Fin 3 → Fin 3 → ℝ) (hK : ∀ i j, K i j = K j i)
    (k : Phase) (μ : ℝ) (u : formGraph k) :
    let s := fun n => decide (constantModeEnergy K k n < μ)
    let v := fourierSignGraph k s u
    HasSum (fun n => |constantModeEnergy K k n-μ| * ‖mFourierCoeff (formGraphValue k u) n‖^2)
      ((weakForm (constantTensor K hK).field (formGraphEquiv k v) (formGraphEquiv k u)).re -
        μ*(inner ℂ (formGraphValue k v) (formGraphValue k u)).re) := by
  let s := fun n => decide (constantModeEnergy K k n < μ)
  let v := fourierSignGraph k s u
  let U := formGraphEquiv k u
  let V := formGraphEquiv k v
  have hform := weakForm_mode_hasSum (constantTensor K hK).boundedField V U
  have hmass : HasSum (fun n => conj (mFourierCoeff V.val n) * mFourierCoeff U.val n)
      (inner ℂ V.val U.val) := by
    simpa only [L2.inner_def,RCLike.inner_apply'] using hasSum_prod_mFourierCoeff V.val U.val
  have hinner (n : Index) : inner ℂ (modeVector k n).val U.val = mFourierCoeff U.val n := by
    change inner ℂ (mFourierBasis n) U.val = _
    rw [← HilbertBasis.repr_apply_apply,mFourierBasis_repr]
  have hh := Complex.hasSum_re (hform.sub (hmass.mul_left (μ:ℂ)))
  simp only [Complex.sub_re,Complex.re_ofReal_mul] at hh
  refine hh.congr_fun fun n => ?_
  rw [constantTensor_mode_test,hinner]
  symm
  change (conj (mFourierCoeff (formGraphValue k v) n)*(_*_)).re -
      μ*(conj (mFourierCoeff (formGraphValue k v) n)*_).re = _
  rw [fourierSignGraph_value_coeff]
  have hU : U.val = formGraphValue k u := rfl
  simpa only [s,hU,decide_eq_true_eq,Complex.sub_re,Complex.re_ofReal_mul] using
    signed_mode_product (constantModeEnergy K k n) μ (mFourierCoeff (formGraphValue k u) n)

/-- A pointwise gap in the constant dispersion gives a lower bound for every
normalized weak eigenvector of the rescaled pencil K+rH. -/
theorem constantMode_gap_le_rescaled_energy (K : Fin 3 → Fin 3 → ℝ)
    (hK : ∀ i j, K i j = K j i) (k : Phase) {μ δ r c : ℝ} (hr : 0 ≤ r) (hc : 0 < c)
    (H : formGraph k →L[ℂ] formGraph k) (hH : ComplexCoercive H c)
    (hgap : ∀ n : Index, δ ≤ |constantModeEnergy K k n-μ|)
    (u : formGraph k) (hu : ‖formGraphValue k u‖ = 1)
    (heq : ∀ v : formGraph k, weakForm (constantTensor K hK).field (formGraphEquiv k v) (formGraphEquiv k u) +
      (r : ℂ) * inner ℂ v (H u) = (μ : ℂ) * inner ℂ (formGraphValue k v) (formGraphValue k u)) :
    δ ≤ r*(‖H‖/c)*(inner ℂ u (H u)).re := by
  let s := fun n => decide (constantModeEnergy K k n < μ)
  let v := fourierSignGraph k s u
  have hl : HasSum (fun n => δ*‖mFourierCoeff (formGraphValue k u) n‖^2) δ := by
    have hh : HasSum (fun n => ‖mFourierCoeff (formGraphValue k u) n‖^2) (‖formGraphValue k u‖^2) := by
      rw [← mass_eq_norm]; exact (hasSum_sq_mFourierCoeff _).summable.hasSum
    simpa only [hu,one_pow,mul_one] using hh.mul_left δ
  have hg := hasSum_le (fun n => mul_le_mul_of_nonneg_right (hgap n) (sq_nonneg _)) hl
    (constantModeEnergy_signed_hasSum K hK k μ u)
  change δ ≤ (weakForm (constantTensor K hK).field (formGraphEquiv k v) (formGraphEquiv k u)).re -
    μ*(inner ℂ (formGraphValue k v) (formGraphValue k u)).re at hg
  have he := congrArg Complex.re (heq v)
  simp only [Complex.add_re,Complex.re_ofReal_mul] at he
  have hm : -(inner ℂ v (H u)).re ≤ ‖H‖*‖u‖^2 := calc
    _ ≤ ‖inner ℂ v (H u)‖ := (neg_le_abs _).trans (Complex.abs_re_le_norm _)
    _ ≤ ‖v‖*‖H u‖ := norm_inner_le_norm _ _
    _ ≤ ‖v‖*(‖H‖*‖u‖) := mul_le_mul_of_nonneg_left (H.le_opNorm u) (norm_nonneg _)
    _ = _ := by rw [fourierSignGraph_norm]; ring
  have hc' : ‖u‖^2 ≤ (inner ℂ u (H u)).re/c := (le_div_iff₀ hc).mpr (by simpa [mul_comm] using hH u)
  calc δ ≤ r * -(inner ℂ v (H u)).re := by linarith
    _ ≤ r*(‖H‖*((inner ℂ u (H u)).re/c)) := mul_le_mul_of_nonneg_left
      (hm.trans (mul_le_mul_of_nonneg_left hc' (norm_nonneg H))) hr
    _ = _ := by ring

/-- The rescaled weak form written in the common graph pairing. -/
theorem rescaled_form_equation (P A : Field) (hP : BoundedField P) (hA : BoundedField A)
    (k : Phase) (r μ : ℝ) (u : formGraph k)
    (he : ∀ w : FormVector k, weakForm (affineField P A r) w (formGraphEquiv k u) =
      ((μ-r : ℝ) : ℂ)*inner ℂ w.val (formGraphValue k u)) (v : formGraph k) :
    weakForm P (formGraphEquiv k v) (formGraphEquiv k u) +
      (r:ℂ)*inner ℂ v (axialBackgroundOperator A hA (ContinuousLinearMap.id ℂ CellL2) k u) =
      (μ:ℂ)*inner ℂ (formGraphValue k v) (formGraphValue k u) := by
  have h := he (formGraphEquiv k v)
  rw [affineField_weakForm _ _ hP hA] at h
  change _ + _ = ((μ-r : ℝ):ℂ) * inner ℂ (formGraphValue k v) (formGraphValue k u) at h
  rw [inner_axialBackgroundOperator,ContinuousLinearMap.id_apply,mul_add,← add_assoc,h]
  push_cast; ring

/-- A positive-semidefinite field plus a positive fraction of an elliptic
field has a common positive floor throughout a parameter neighborhood. -/
theorem rescaled_field_elliptic_near (P A : Field) (hP : RealElliptic P 0) {a r : ℝ}
    (ha : 0 < a) (hell : RealElliptic A a) (hr : 0 < r) :
    ∀ᶠ t in 𝓝 r, RealElliptic (affineField P A t) ((r/2)*a) := by
  filter_upwards [lt_mem_nhds (show r/2 < r by linarith)] with t ht
  intro x v
  have hbase := hP x v
  rw [zero_mul] at hbase
  have hm := mul_le_mul_of_nonneg_left (hell x v) (by linarith : 0 ≤ t)
  have hh := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ht.le ha.le)
    (Finset.sum_nonneg (s := Finset.univ) (f := fun i => v i^2) (fun _ _ => sq_nonneg _))
  simp only [affineField,add_mul,mul_assoc,Finset.sum_add_distrib,← Finset.mul_sum]
  nlinarith only [hbase,hm,hh]

/-- A lower estimate on all normalized central eigenvectors gives a local
drift estimate on the nearby energies. The test supplying that estimate
can depend on the chosen phase and the central energy. -/
theorem rescaled_local_drift_of_central_lower (P A : Field) (hP : BoundedField P) (hA : BoundedField A)
    (hPsym : ∀ x i j, P x i j = P x j i) (hsym : ∀ x i j, A x i j = A x j i)
    (hpsd : RealElliptic P 0) {a : ℝ} (ha : 0 < a) (hell : RealElliptic A a) (k : Phase)
    (H : formGraph k →L[ℂ] formGraph k)
    (hHeq : H = axialBackgroundOperator A hA (ContinuousLinearMap.id ℂ CellL2) k)
    {c r μ δ : ℝ} (hc : 0 < c) (hH : ComplexCoercive H c)
    (hr : 0 < r) (hμ : r ≤ μ) (hδ : 0 < δ)
    (hcentral : ∀ v : formGraph k, ‖formGraphValue k v‖ = 1 →
      (∀ w : formGraph k, weakForm P (formGraphEquiv k w) (formGraphEquiv k v) +
        (r : ℂ) * inner ℂ w (H v) = (μ : ℂ) * inner ℂ (formGraphValue k w) (formGraphValue k v)) →
      δ ≤ r*(‖H‖/c)*(inner ℂ v (H v)).re) :
    ∀ᶠ p : ℝ × ℝ in 𝓝 (r,μ), p.1 ≤ r → Present (affineField P A p.1) k (p.2-p.1) →
      (δ/(2*max 1 (‖H‖/c)))/r*(r-p.1) ≤ μ-p.2 := by
  let ε := min (1/2) (c/(2*(‖H‖+1)))
  have hε : 0 < ε := lt_min (by norm_num) (by positivity)
  let b := (r/2)*a
  have hb : 0 < b := by dsimp only [b]; positivity
  have hnear := rescaled_field_elliptic_near P A hpsd ha hell hr
  have hs (x : Cell) (i j : Fin 3) : affineField P A r x i j = affineField P A r x j i := by
    simp only [affineField,hPsym x i j,hsym x i j]
  have hpair := affine_normalized_weak_eigenvectors_graph_close P A hP hA k r (μ-r) (sub_nonneg.mpr hμ)
    hb hnear.self_of_nhds hs ε hε
  have hmap : ContinuousAt (fun p : ℝ × ℝ => (p.1,p.2-p.1)) (r,μ) :=
    continuousAt_fst.prodMk (continuousAt_snd.sub continuousAt_fst)
  filter_upwards [hmap.tendsto.eventually hpair,continuousAt_fst.tendsto.eventually hnear] with p hp hfloor
  intro ht hpres
  obtain ⟨u,v,hu,hv,heu,hev,hclose⟩ := hp b hb hfloor hpres
  have eqc : ∀ w : formGraph k, weakForm P (formGraphEquiv k w) (formGraphEquiv k v) +
      (r : ℂ) * inner ℂ w (H v) = (μ : ℂ) * inner ℂ (formGraphValue k w) (formGraphValue k v) := by
    simpa only [hHeq] using rescaled_form_equation P A hP hA k r μ v hev
  have eqt := rescaled_form_equation P A hP hA k p.1 p.2 u heu v
  refine drift_of_graph_secant k H hc hH hr ht hδ hv hu (hcentral v hv eqc) ?_ hclose
  have hconj := congrArg (conj : ℂ → ℂ) (eqc u)
  simp only [map_add,map_mul,Complex.conj_ofReal,Inertia.weakForm_conjugate hPsym,inner_conj_symm] at hconj
  change _ + (r:ℂ)*inner ℂ (H v) u = _ at hconj
  rw [show inner ℂ (H v) u = inner ℂ v (H u) from by rw [hHeq]; exact axialBackground_symmetric A hA hsym k v u] at hconj
  have h₀ := congrArg Complex.re hconj
  have h₁ := congrArg Complex.re eqt
  simp only [Complex.add_re,Complex.re_ofReal_mul] at h₀ h₁
  rw [← hHeq] at h₁
  change _ + p.1 * (inner ℂ v (H u)).re = _ at h₁
  nlinarith only [h₀,h₁]

/-- For a constant nonnegative increment, its Fourier dispersion supplies
the required central lower estimate. -/
theorem constantIncrement_rescaled_local_collision_drift (K : Fin 3 → Fin 3 → ℝ)
    (hK : ∀ i j, K i j = K j i) (hpsd : RealElliptic (constantTensor K hK).field 0)
    (A : Field) (hA : BoundedField A) (hsym : ∀ x i j, A x i j = A x j i) {a : ℝ}
    (ha : 0 < a) (hell : RealElliptic A a) (k : Phase) :
    ∃ C > 0, ∀ (r μ δ : ℝ), 0 < r → r ≤ μ → 0 < δ →
      (∀ n : Index, δ ≤ |constantModeEnergy K k n-μ|) →
      ∀ᶠ p : ℝ × ℝ in 𝓝 (r,μ), p.1 ≤ r →
        Present (affineField (constantTensor K hK).field A p.1) k (p.2-p.1) →
        (δ/C)/r*(r-p.1) ≤ μ-p.2 := by
  let P := (constantTensor K hK).field
  let H := axialBackgroundOperator A hA (ContinuousLinearMap.id ℂ CellL2) k
  let c := min a 1
  have hc : 0 < c := lt_min ha zero_lt_one
  have hId : ComplexCoercive (ContinuousLinearMap.id ℂ CellL2) 1 := by
    intro x
    change 1 * ‖x‖^2 ≤ RCLike.re (inner ℂ x x)
    rw [one_mul,norm_sq_eq_re_inner (𝕜 := ℂ)]
  have hH : ComplexCoercive H c := axialBackgroundOperator_coercive A hA _ hell hId k
  have hp (x : Cell) (i j : Fin 3) : P x i j = P x j i := by
    simp only [P,constantTensor_field,hK i j]
  refine ⟨2*max 1 (‖H‖/c),mul_pos (by norm_num) (lt_of_lt_of_le zero_lt_one (le_max_left ..)),?_⟩
  intro r μ δ hr hμ hδ hg
  exact rescaled_local_drift_of_central_lower P A (constantTensor K hK).boundedField hA hp hsym hpsd
    ha hell k H rfl hc hH hr hμ hδ
    (constantMode_gap_le_rescaled_energy K hK k hr.le hc H hH hg)

end PeriodicAcoustic
