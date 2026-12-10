import PeriodicAcoustic.AxialSlopeSign
import PeriodicAcoustic.ClusterEnergySpeed
import PeriodicAcoustic.AffineGraphEigenvectors

/-! Comparison of neighboring weak eigenpairs of the rescaled axial pencil.
No differentiable choice of eigenvectors is used. -/

noncomputable section

open Filter Set
open scoped Topology InnerProductSpace ComplexConjugate

namespace PeriodicAcoustic

/-- The rescaled equation with mass given by the physical L² inner product. -/
def AxialGraphEquation (k : Phase) (j : Fin 3) (H : formGraph k →L[ℂ] formGraph k)
    (r μ : ℝ) (u : formGraph k) : Prop :=
  ∀ v : formGraph k, inner ℂ (formGraphGrad k j v) (formGraphGrad k j u) +
    (r : ℂ) * inner ℂ v (H u) = (μ : ℂ) * inner ℂ (formGraphValue k v) (formGraphValue k u)

private theorem value_norm_le_graph (k : Phase) (w : formGraph k) : ‖formGraphValue k w‖ ≤ ‖w‖ := by
  have hs := Finset.sum_nonneg (s := Finset.univ) (f := fun j => ‖(formGraphEquiv k w).grad j‖^2)
    fun j _ => sq_nonneg _
  have h := formGraph_norm_sq k w
  change ‖w‖^2 = ‖formGraphValue k w‖^2 + _ at h
  nlinarith [norm_nonneg w, norm_nonneg (formGraphValue k w)]

/-- For close normalized graph vectors, the off-diagonal background energy retains
at least half the central diagonal energy and the mass overlap has positive real part. -/
private theorem cross_bounds_of_graph_close (k : Phase) (H : formGraph k →L[ℂ] formGraph k)
    {c : ℝ} (hc : 0 < c) (hH : ComplexCoercive H c) {v u : formGraph k}
    (hv : ‖formGraphValue k v‖ = 1) (hu : ‖formGraphValue k u‖ = 1)
    (hclose : ‖u-v‖ < min (1/2) (c/(2*(‖H‖+1)))) :
    0 < (inner ℂ (formGraphValue k v) (formGraphValue k u)).re ∧
    (inner ℂ (formGraphValue k v) (formGraphValue k u)).re ≤ 1 ∧
    (inner ℂ v (H v)).re/2 ≤ (inner ℂ v (H u)).re := by
  let V := formGraphValue k
  have hnorm : 1 ≤ ‖v‖ := hv ▸ value_norm_le_graph k v
  have hsmall := lt_of_lt_of_le hclose (min_le_left ..)
  have heps := (lt_div_iff₀ (by positivity : 0 < 2*(‖H‖+1))).mp
    (lt_of_lt_of_le hclose (min_le_right ..))
  have hm : ‖inner ℂ (V v) (V (u-v))‖ ≤ ‖u-v‖ := by
    exact (norm_inner_le_norm _ _).trans (by simpa only [V,hv,one_mul] using value_norm_le_graph k (u-v))
  have hmid : (inner ℂ (V v) (V v)).re = 1 := by
    change RCLike.re (inner ℂ (formGraphValue k v) (formGraphValue k v)) = 1
    rw [← norm_sq_eq_re_inner,hv,one_pow]
  have hmass : |(inner ℂ (V v) (V u)).re - 1| ≤ ‖u-v‖ := by
    have h := (Complex.abs_re_le_norm (inner ℂ (V v) (V (u-v)))).trans hm
    simpa only [map_sub,inner_sub_right,Complex.sub_re,hmid] using h
  have hle : (inner ℂ (V v) (V u)).re ≤ 1 := by
    apply (Complex.re_le_norm _).trans ((norm_inner_le_norm _ _).trans ?_)
    simp [V,hv,hu]
  have hinner : ‖inner ℂ v (H (u-v))‖ ≤ ‖v‖ * (‖H‖ * ‖u-v‖) :=
    (norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left (H.le_opNorm _) (norm_nonneg _))
  have hx : ‖H‖ * ‖u-v‖ ≤ c/2 := by nlinarith only [heps,norm_nonneg (u-v)]
  have hb : ‖v‖ * (‖H‖ * ‖u-v‖) ≤ (inner ℂ v (H v)).re/2 := calc
    _ ≤ ‖v‖*(c/2) := mul_le_mul_of_nonneg_left hx (norm_nonneg _)
    _ ≤ c*‖v‖^2/2 := by nlinarith only [mul_nonneg hc.le (mul_nonneg (norm_nonneg v) (sub_nonneg.mpr hnorm))]
    _ ≤ _ := by linarith only [hH v]
  have herr := (Complex.abs_re_le_norm (inner ℂ v (H (u-v)))).trans (hinner.trans hb)
  simp only [map_sub,inner_sub_right,Complex.sub_re] at herr
  exact ⟨by linarith only [(abs_le.mp hmass).1,hsmall],hle,by linarith only [(abs_le.mp herr).1]⟩

/-- The signed estimate enters only at the central vector. The two-point identity
then transfers a lower energy speed to a nearby eigenvector. -/
theorem drift_of_graph_secant (k : Phase) (H : formGraph k →L[ℂ] formGraph k)
    {c r t μ ν δ : ℝ} (hc : 0 < c) (hH : ComplexCoercive H c)
    (hr : 0 < r) (ht : t ≤ r) (hδ : 0 < δ)
    {v u : formGraph k} (hv : ‖formGraphValue k v‖ = 1) (hu : ‖formGraphValue k u‖ = 1)
    (hsign : δ ≤ r*(‖H‖/c)*(inner ℂ v (H v)).re)
    (hsec : (μ-ν)*(inner ℂ (formGraphValue k v) (formGraphValue k u)).re =
      (r-t)*(inner ℂ v (H u)).re)
    (hclose : ‖u-v‖ < min (1/2) (c/(2*(‖H‖+1)))) :
    (δ / (2 * max 1 (‖H‖/c))) / r * (r-t) ≤ μ-ν := by
  let C := max 1 (‖H‖/c)
  have hC : 0 < C := lt_of_lt_of_le zero_lt_one (le_max_left ..)
  obtain ⟨hm,hM,hcross⟩ := cross_bounds_of_graph_close k H hc hH hv hu hclose
  let m := (inner ℂ (formGraphValue k v) (formGraphValue k u)).re
  let h := (inner ℂ v (H u)).re
  change (μ-ν)*m = (r-t)*h at hsec
  have hdiag : 0 ≤ (inner ℂ v (H v)).re := (mul_nonneg hc.le (sq_nonneg _)).trans (hH v)
  have hsign' : δ ≤ r*C*(inner ℂ v (H v)).re := hsign.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (le_max_right ..) hr.le) hdiag)
  have hlow : δ/(2*C)/r ≤ h := by
    apply (div_le_iff₀ hr).mpr
    apply (div_le_iff₀ (by positivity : 0 < 2*C)).mpr
    have hp := mul_le_mul_of_nonneg_left hcross (mul_nonneg hr.le hC.le)
    dsimp only [h]; nlinarith only [hsign',hp]
  have hh : 0 ≤ h := (by positivity : 0 ≤ δ/(2*C)/r).trans hlow
  have hd : 0 ≤ μ-ν := by
    apply nonneg_of_mul_nonneg_left (b := m) _ hm
    rw [hsec]; exact mul_nonneg (sub_nonneg.mpr ht) hh
  calc δ/(2*C)/r*(r-t) ≤ h*(r-t) := mul_le_mul_of_nonneg_right hlow (sub_nonneg.mpr ht)
    _ = (μ-ν)*m := (mul_comm ..).trans hsec.symm
    _ ≤ μ-ν := mul_le_of_le_one_right hd hM

/-- A central axial gap gives a signed lower bound for the difference quotient of
any close pair, including pairs in a multiple eigenspace. -/
theorem axial_drift_of_close_graphs (k : Phase) (j : Fin 3) (H : formGraph k →L[ℂ] formGraph k)
    {c r t μ ν δ : ℝ} (hc : 0 < c) (hH : ComplexCoercive H c) (hsym : H.toLinearMap.IsSymmetric)
    (hr : 0 < r) (ht : t ≤ r) (hδ : 0 < δ)
    (hgap : ∀ n : Index, δ ≤ |momentum k n j^2 - μ|)
    {v u : formGraph k} (hv : ‖formGraphValue k v‖ = 1) (hu : ‖formGraphValue k u‖ = 1)
    (he : AxialGraphEquation k j H r μ v) (hf : AxialGraphEquation k j H t ν u)
    (hclose : ‖u-v‖ < min (1/2) (c/(2*(‖H‖+1)))) :
    (δ / (2 * max 1 (‖H‖/c))) / r * (r-t) ≤ μ-ν := by
  refine drift_of_graph_secant k H hc hH hr ht hδ hv hu
    (axial_gap_le_rescaled_energy k j hr.le hc H hH hgap v hv he) ?_ hclose
  have hconj := congrArg (conj : ℂ → ℂ) (he u)
  simp only [map_add,map_mul,Complex.conj_ofReal,inner_conj_symm] at hconj
  rw [show inner ℂ (H v) u = inner ℂ v (H u) from hsym v u] at hconj
  have eq := congrArg Complex.re (hf v)
  have eq' := congrArg Complex.re hconj
  simp only [Complex.add_re,Complex.re_ofReal_mul] at eq eq'
  nlinarith only [eq,eq']

/-- At positive r the axial kinetic energy and r times the acoustic field
have ellipticity floor r a. -/
theorem rescaledAxialField_elliptic (A : Field) {a r : ℝ} (hell : RealElliptic A a)
    (hr : 0 ≤ r) (j : Fin 3) : RealElliptic (affineField (axialStiffnessField j) A r) (r*a) := by
  intro x v
  simp only [affineField,add_mul,mul_assoc,Finset.sum_add_distrib,← Finset.mul_sum,axialStiffnessField_real_pairing]
  have hh := mul_le_mul_of_nonneg_left (hell x v) hr
  linarith only [hh,sq_nonneg (v j)]

theorem axialBackground_symmetric (A : Field) (hA : BoundedField A)
    (hsym : ∀ x i j, A x i j = A x j i) (k : Phase) :
    (axialBackgroundOperator A hA (ContinuousLinearMap.id ℂ CellL2) k).toLinearMap.IsSymmetric := by
  intro x y
  let H := axialBackgroundOperator A hA (ContinuousLinearMap.id ℂ CellL2) k
  change inner ℂ (H x) y = inner ℂ x (H y)
  rw [← inner_conj_symm (H x) y]
  simp only [H,inner_axialBackgroundOperator,ContinuousLinearMap.id_apply,
    map_add,Inertia.weakForm_conjugate hsym,inner_conj_symm]

/-- The acoustic weak equation at energy μ−r is exactly the normalized
equation for K+r(L_A+1) at energy μ. -/
theorem axialGraphEquation_of_affine_weak (A : Field) (hA : BoundedField A)
    (k : Phase) (j : Fin 3) (r μ : ℝ) (u : formGraph k)
    (he : ∀ w : FormVector k, weakForm (affineField (axialStiffnessField j) A r) w (formGraphEquiv k u) =
      ((μ-r : ℝ) : ℂ) * inner ℂ w.val (formGraphValue k u)) :
    AxialGraphEquation k j (axialBackgroundOperator A hA (ContinuousLinearMap.id ℂ CellL2) k) r μ u := by
  intro v
  have h := he (formGraphEquiv k v)
  rw [affineField_weakForm _ _ (axialStiffnessField_bounded j) hA,weakForm_axialStiffnessField] at h
  change inner ℂ (formGraphGrad k j v) (formGraphGrad k j u) +
    (r : ℂ) * weakForm A (formGraphEquiv k v) (formGraphEquiv k u) =
    ((μ-r : ℝ) : ℂ) * inner ℂ (formGraphValue k v) (formGraphValue k u) at h
  rw [inner_axialBackgroundOperator,ContinuousLinearMap.id_apply, mul_add, ← add_assoc,h]
  push_cast; ring

/-- Exchanging the two coefficient fields and taking the reciprocal parameter
rescales every weak energy by the same reciprocal. -/
theorem present_reciprocal_affine (A B : Field) (hA : BoundedField A) (hB : BoundedField B)
    (k : Phase) {s : ℝ} (hs : s ≠ 0) (E : ℝ) :
    Present (affineField A B s) k E ↔ Present (affineField B A s⁻¹) k (s⁻¹*E) := by
  have hc : (s : ℂ) ≠ 0 := by exact_mod_cast hs
  have hform (v u : FormVector k) : weakForm (affineField B A s⁻¹) v u =
      ((s : ℂ)⁻¹) * weakForm (affineField A B s) v u := by
    rw [affineField_weakForm _ _ hB hA,affineField_weakForm _ _ hA hB,Complex.ofReal_inv]
    field_simp; ring
  constructor
  · rintro ⟨u,hn,hu⟩
    refine ⟨u,hn,fun v => ?_⟩
    rw [hform,hu]
    push_cast; ring
  · rintro ⟨u,hn,hu⟩
    refine ⟨u,hn,fun v => ?_⟩
    have he := hu v
    rw [hform,Complex.ofReal_mul,Complex.ofReal_inv,mul_assoc] at he
    exact mul_left_cancel₀ (inv_ne_zero hc) he

/-- Constants controlling all close pairs for one background and one phase.
They are independent of r, μ and the axial Fourier gap. -/
theorem axial_affine_weak_pair_drift (A : Field) (hA : BoundedField A)
    (hsym : ∀ x i j, A x i j = A x j i) {a : ℝ} (ha : 0 < a) (hell : RealElliptic A a)
    (k : Phase) (j : Fin 3) :
    ∃ C > 0, ∃ ε > 0, ∀ (r t μ ν δ : ℝ), 0 < r → t ≤ r → 0 < δ →
      (∀ n : Index, δ ≤ |momentum k n j^2-μ|) → ∀ v u : formGraph k,
      ‖formGraphValue k v‖ = 1 → ‖formGraphValue k u‖ = 1 → ‖u-v‖ < ε →
      (∀ w : FormVector k, weakForm (affineField (axialStiffnessField j) A r) w (formGraphEquiv k v) =
        ((μ-r : ℝ) : ℂ)*inner ℂ w.val (formGraphValue k v)) →
      (∀ w : FormVector k, weakForm (affineField (axialStiffnessField j) A t) w (formGraphEquiv k u) =
        ((ν-t : ℝ) : ℂ)*inner ℂ w.val (formGraphValue k u)) →
      (δ/C)/r*(r-t) ≤ μ-ν := by
  let H := axialBackgroundOperator A hA (ContinuousLinearMap.id ℂ CellL2) k
  let c := min a 1
  have hc : 0 < c := lt_min ha zero_lt_one
  have hId : ComplexCoercive (ContinuousLinearMap.id ℂ CellL2) 1 := by
    intro x
    change 1 * ‖x‖^2 ≤ RCLike.re (inner ℂ x x)
    rw [one_mul,norm_sq_eq_re_inner (𝕜 := ℂ)]
  have hH := axialBackgroundOperator_coercive A hA (ContinuousLinearMap.id ℂ CellL2) hell hId k
  refine ⟨2*max 1 (‖H‖/c), mul_pos (by norm_num) (lt_of_lt_of_le zero_lt_one (le_max_left ..)),
    min (1/2) (c/(2*(‖H‖+1))),lt_min (by norm_num) (by positivity),?_⟩
  intro r t μ ν δ hr ht hδ hg v u hv hu hclose he hf
  exact axial_drift_of_close_graphs k j H hc hH (axialBackground_symmetric A hA hsym k)
    hr ht hδ hg hv hu (axialGraphEquation_of_affine_weak A hA k j r μ v he)
    (axialGraphEquation_of_affine_weak A hA k j t ν u hf) hclose

private theorem axial_floor_near (A : Field) {a r : ℝ} (ha : 0 < a)
    (hell : RealElliptic A a) (hr : 0 < r) (j : Fin 3) :
    ∀ᶠ t in 𝓝 r, RealElliptic (affineField (axialStiffnessField j) A t) ((r/2)*a) := by
  filter_upwards [lt_mem_nhds (show r/2 < r by linarith)] with t ht
  intro x v
  apply le_trans _ (rescaledAxialField_elliptic A hell (by linarith : 0 ≤ t) j x v)
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ht.le ha.le)
    (Finset.sum_nonneg (fun i _ => sq_nonneg _))

private theorem rescaled_axial_symmetric (A : Field) (hsym : ∀ x i j, A x i j = A x j i)
    (j : Fin 3) (r : ℝ) (x : Cell) (i l : Fin 3) :
    affineField (axialStiffnessField j) A r x i l = affineField (axialStiffnessField j) A r x l i := by
  simp only [affineField, axialStiffnessField_symmetric j x i l,hsym x i l]

/-- Branch-free local drift of every physical eigenvalue in a gapped axial cluster.
The constant is uniform in both the parameter and the energy. -/
theorem axial_rescaled_local_collision_drift (A : Field) (hA : BoundedField A)
    (hsym : ∀ x i j, A x i j = A x j i) {a : ℝ} (ha : 0 < a) (hell : RealElliptic A a)
    (k : Phase) (j : Fin 3) :
    ∃ C > 0, ∀ (r μ δ : ℝ), 0 < r → r ≤ μ → 0 < δ →
      (∀ n : Index, δ ≤ |momentum k n j^2-μ|) →
      ∀ᶠ p : ℝ × ℝ in 𝓝 (r,μ), p.1 ≤ r →
        Present (affineField (axialStiffnessField j) A p.1) k (p.2-p.1) →
        (δ/C)/r*(r-p.1) ≤ μ-p.2 := by
  obtain ⟨C,hC,ε,hε,hdr⟩ := axial_affine_weak_pair_drift A hA hsym ha hell k j
  refine ⟨C,hC,?_⟩
  intro r μ δ hr hμ hδ hg
  let b := (r/2)*a
  have hb : 0 < b := by dsimp only [b]; positivity
  have hnear := axial_floor_near A ha hell hr j
  have hpair := affine_normalized_weak_eigenvectors_graph_close (axialStiffnessField j) A
    (axialStiffnessField_bounded j) hA k r (μ-r) (sub_nonneg.mpr hμ) hb hnear.self_of_nhds
    (rescaled_axial_symmetric A hsym j r) ε hε
  have hmap : ContinuousAt (fun p : ℝ × ℝ => (p.1,p.2-p.1)) (r,μ) :=
    continuousAt_fst.prodMk (continuousAt_snd.sub continuousAt_fst)
  filter_upwards [hmap.tendsto.eventually hpair,continuousAt_fst.tendsto.eventually hnear] with p hp hfloor
  intro ht hpres
  obtain ⟨u,v,hu,hv,heu,hev,hclose⟩ := hp b hb hfloor hpres
  exact hdr r p.1 μ p.2 δ hr ht hδ hg v u hv hu hclose hev heu

end PeriodicAcoustic
