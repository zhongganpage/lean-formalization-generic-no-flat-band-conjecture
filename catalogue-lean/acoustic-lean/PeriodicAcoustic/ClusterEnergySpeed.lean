import PeriodicAcoustic.PhysicalAffineCluster

/-! Speed of actual eigenvalues on an affine material path. The estimate uses
two eigenfunctions with nonzero overlap and remains valid at a multiple eigenvalue. -/

noncomputable section

open MeasureTheory UnitAddTorus
open scoped InnerProductSpace ComplexConjugate Topology

namespace PeriodicAcoustic

attribute [local instance] circleHaarMeasureSpace

private def gradSquare {k : Phase} (u : FormVector k) : ℝ := ∑ i, ‖u.grad i‖ ^ 2

private theorem cross_energy_bound (B : Field) (hB : BoundedField B) {k : Phase} (v u : FormVector k) :
    ‖weakForm B v u‖ ≤ tensorNormSum B hB * ((gradSquare v + gradSquare u)/2) := by
  have hv (i : Fin 3) : ‖v.grad i‖ ^ 2 ≤ gradSquare v :=
    Finset.single_le_sum (fun j _ => sq_nonneg ‖v.grad j‖) (Finset.mem_univ i)
  have hu (j : Fin 3) : ‖u.grad j‖ ^ 2 ≤ gradSquare u :=
    Finset.single_le_sum (fun i _ => sq_nonneg ‖u.grad i‖) (Finset.mem_univ j)
  have hpair (i j : Fin 3) : ‖v.grad i‖ * ‖u.grad j‖ ≤ (gradSquare v + gradSquare u)/2 := by
    nlinarith only [hv i, hu j, sq_nonneg (‖v.grad i‖ - ‖u.grad j‖)]
  rw [weakForm_eq_fieldEntryCLM B hB, tensorNormSum, Finset.sum_mul]
  apply (norm_sum_le ..).trans
  apply Finset.sum_le_sum
  intro i _
  rw [Finset.sum_mul]
  apply (norm_sum_le ..).trans
  apply Finset.sum_le_sum
  intro j _
  let M := fieldEntryCLM B hB i j
  calc ‖inner ℂ (v.grad i) (M (u.grad j))‖ ≤ ‖v.grad i‖ * ‖M (u.grad j)‖ := norm_inner_le_norm _ _
    _ ≤ ‖v.grad i‖ * (‖M‖ * ‖u.grad j‖) := mul_le_mul_of_nonneg_left (M.le_opNorm _) (norm_nonneg _)
    _ = ‖M‖ * (‖v.grad i‖ * ‖u.grad j‖) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (hpair i j) (norm_nonneg _)

private theorem gradSquare_le_of_normalized_eigen (A : Field) (hA : BoundedField A)
    {k : Phase} {a E : ℝ} (ha : 0 < a) (hell : RealElliptic A a) (u : FormVector k) (h1 : ‖u.val‖ = 1)
    (he : ∀ w, weakForm A w u = (E : ℂ) * inner ℂ w.val u.val) : gradSquare u ≤ E/a := by
  have h := weakForm_floor hA hell u
  rw [kinetic, (gradient_parseval k u.val u.grad u.grad_coeff).tsum_eq, he u] at h
  simp_rw [← mass_fourierCoeff, mass_eq_norm] at h
  have hnorm : (inner ℂ u.val u.val).re = ‖u.val‖ ^ 2 := (norm_sq_eq_re_inner (𝕜 := ℂ) _).symm
  rw [Complex.re_ofReal_mul, hnorm, h1, one_pow, mul_one] at h
  exact (le_div_iff₀ ha).mpr (by simpa only [gradSquare, mul_comm] using h)

/-- A normalized eigenvector at s and one at t with overlap at least 1/2
give a relative speed bound, independently of either multiplicity. -/
theorem eigenEnergy_speed_of_overlap (A B : Field) (hA : BoundedField A) (hB : BoundedField B)
    {s t a E F : ℝ} (ha : 0 < a)
    (hs : RealElliptic (affineField A B s) a) (ht : RealElliptic (affineField A B t) a)
    (hsym : ∀ x i j, affineField A B s x i j = affineField A B s x j i) {k : Phase}
    (v u : FormVector k) (hv : ‖v.val‖ = 1) (hu : ‖u.val‖ = 1)
    (he : ∀ w, weakForm (affineField A B s) w v = (E : ℂ) * inner ℂ w.val v.val)
    (hf : ∀ w, weakForm (affineField A B t) w u = (F : ℂ) * inner ℂ w.val u.val)
    (hover : 1/2 ≤ ‖inner ℂ v.val u.val‖) :
    |F-E| ≤ |t-s| * (tensorNormSum B hB/a) * (F+E) := by
  have he' := congrArg (conj : ℂ → ℂ) (he u)
  rw [Inertia.weakForm_conjugate hsym, map_mul, Complex.conj_ofReal, inner_conj_symm] at he'
  have heq : (((F-E : ℝ) : ℂ) * inner ℂ v.val u.val) = ((t-s : ℝ) : ℂ) * weakForm B v u := calc
    _ = weakForm (affineField A B t) v u - weakForm (affineField A B s) v u := by rw [hf v, he']; push_cast; ring
    _ = _ := by simp only [affineField_weakForm _ _ hA hB, Complex.ofReal_sub]; ring
  have eqn := congrArg norm heq
  simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs] at eqn
  have hK := add_le_add (gradSquare_le_of_normalized_eigen _ (affineField_bounded A B hA hB s) ha hs v hv he)
    (gradSquare_le_of_normalized_eigen _ (affineField_bounded A B hA hB t) ha ht u hu hf)
  have hN : 0 ≤ tensorNormSum B hB := Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => norm_nonneg _
  have hbound : |F-E| * (1/2) ≤ |t-s| * (tensorNormSum B hB * ((E/a + F/a)/2)) := calc
    _ ≤ |F-E| * ‖inner ℂ v.val u.val‖ := mul_le_mul_of_nonneg_left hover (abs_nonneg _)
    _ = _ := eqn
    _ ≤ _ := mul_le_mul_of_nonneg_left ((cross_energy_bound B hB v u).trans
      (mul_le_mul_of_nonneg_left (by linarith only [hK]) hN)) (abs_nonneg _)
  calc |F-E| = (|F-E| * (1/2))*2 := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right hbound (by norm_num : (0 : ℝ) ≤ 2)
    _ = _ := by ring

/-- Conversion to an exponential energy envelope for continuation over many charts. -/
theorem eigenEnergy_exponential_bound {E F r : ℝ} (hE : 0 ≤ E) (hr : 0 ≤ r) (hr' : r ≤ 1/2)
    (h : |F-E| ≤ r * (F+E)) : F ≤ E * Real.exp (4*r) := by
  have hraw := le_trans (le_abs_self (F-E)) h
  have h₁ : (1-r)*F ≤ (1+r)*E := by linarith only [hraw]
  have h₂ : 1+r ≤ (1-r)*(1+4*r) := by nlinarith only [mul_nonneg hr (sub_nonneg.mpr hr')]
  have h₃ := h₁.trans (mul_le_mul_of_nonneg_right h₂ hE)
  rw [mul_assoc] at h₃
  have h₄ : F ≤ (1+4*r)*E := le_of_mul_le_mul_left h₃ (show 0 < 1-r by linarith)
  calc F ≤ (1+4*r)*E := h₄
    _ ≤ Real.exp (4*r)*E := mul_le_mul_of_nonneg_right (by linarith only [Real.add_one_le_exp (4*r)]) hE
    _ = _ := mul_comm _ _

private theorem weakVector_of_resolvent_vector (A : Field) (hA : BoundedField A)
    (a : ℝ) (ha : 0 < a) (hell : RealElliptic A a) (k : Phase) (E : ℝ) (hE : (E : ℂ)+1 ≠ 0)
    (x : CellL2) (hx : fibreResolvent A hA a ha hell k x = ((E : ℂ)+1)⁻¹ • x) :
    ∃ u : FormVector k, u.val = x ∧ ∀ w, weakForm A w u = (E : ℂ)*inner ℂ w.val u.val := by
  let R := fibreResolvent A hA a ha hell k
  have hgraph : (x, (E : ℂ) • x) ∈ (realFibreOperator A hA a ha hell k).graph := by
    apply (mem_shiftedInversePMap_graph R _ _ _).mpr
    refine ⟨((E : ℂ)+1) • x, ?_, ?_⟩
    · rw [map_smul, show R x = _ from hx, smul_inv_smul₀ hE]
    · rw [add_smul, one_smul, add_sub_cancel_right]
  obtain ⟨u,hu,hw⟩ := (realFibreOperator_mem_graph_iff_weak A hA a ha hell k _ _).mp hgraph
  exact ⟨u,hu,fun w => by rw [hw, inner_smul_right, hu]⟩

private theorem normalized_eigenvector (T : CellL2 →L[ℂ] CellL2) {e : ℂ}
    (he : Module.End.HasEigenvalue T.toLinearMap e) :
    ∃ x : CellL2, ‖x‖ = 1 ∧ T x = e • x := by
  obtain ⟨v, hv, hn⟩ := he.exists_hasEigenvector
  have hv' : T v = e • v := Module.End.mem_eigenspace_iff.mp hv
  have hpos : 0 < ‖v‖ := norm_pos_iff.mpr hn
  refine ⟨((‖v‖ : ℂ)⁻¹) • v, ?_, ?_⟩
  · simp [norm_smul, hpos.ne']
  · rw [map_smul, hv', smul_comm]

/-- All actual weak energies near (s,E) satisfy the same slope bound, including at
multiple eigenvalues. At the nearby parameter only the stated ellipticity floor is needed. -/
theorem affine_local_eigenEnergy_speed (A B : Field) (hA : BoundedField A) (hB : BoundedField B)
    (k : Phase) (s E : ℝ) (hE : 0 ≤ E) {a : ℝ} (ha : 0 < a)
    (hell : RealElliptic (affineField A B s) a) (hs : ∀ x i j, affineField A B s x i j = affineField A B s x j i) :
    ∀ᶠ p : ℝ × ℝ in 𝓝 (s,E), RealElliptic (affineField A B p.1) a → Present (affineField A B p.1) k p.2 →
      |p.2-E| ≤ |p.1-s| * (tensorNormSum B hB/a) * (p.2+E) := by
  let T := complexAffineResolvent A B hA hB k
  have hE' : (E : ℂ) + 1 ≠ 0 := by exact_mod_cast (show E + 1 ≠ 0 by linarith)
  have hphys := complexAffineResolvent_real A B hA hB k s ha hell
  have hc : IsCompactOperator (T (s : ℂ)) := by
    change IsCompactOperator (complexAffineResolvent A B hA hB k (s : ℂ))
    rw [hphys]; exact isCompactOperator_fibreResolvent _ _ _ _ _ _
  have hsym : IsSelfAdjoint (T (s : ℂ)) := by
    change IsSelfAdjoint (complexAffineResolvent A B hA hB k (s : ℂ))
    rw [hphys]; exact fibreResolvent_isSelfAdjoint _ _ hs _ _ _ _
  obtain ⟨_,_,_,_,_,hov⟩ := exists_matrix_cluster_and_overlap T (s : ℂ) ((E : ℂ)+1)⁻¹ (inv_ne_zero hE')
    (analyticAt_complexAffineResolvent A B hA hB k s ha hell) hc hsym
  let f (p : ℝ × ℝ) : ℂ × ℂ := ((p.1 : ℂ), ((p.2 : ℂ)+1)⁻¹)
  have hf : ContinuousAt f (s,E) := (Complex.continuous_ofReal.continuousAt.comp continuousAt_fst).prodMk
    (((Complex.continuous_ofReal.continuousAt.comp continuousAt_snd).add continuousAt_const).inv₀ hE')
  have hnear := hf.tendsto.eventually hov
  have hpos : ∀ᶠ p : ℝ × ℝ in 𝓝 (s,E), -1 < p.2 := continuousAt_snd.tendsto.eventually
    (lt_mem_nhds (show (-1 : ℝ) < E by linarith))
  filter_upwards [hnear, hpos] with p hp hgt
  intro ht hpres
  have he' : (p.2 : ℂ) + 1 ≠ 0 := by exact_mod_cast (show p.2 + 1 ≠ 0 by linarith)
  let hb := affineField_bounded A B hA hB p.1
  obtain ⟨x,hx₁,hx⟩ := normalized_eigenvector _
    ((present_iff_fibreResolvent_eigenvalue _ hb a ha ht k _ he').mp hpres)
  have hTp := complexAffineResolvent_real A B hA hB k p.1 ha ht
  obtain ⟨y,hy₁,hy,hxy⟩ := hp x hx₁ (by change complexAffineResolvent A B hA hB k (p.1 : ℂ) x = _; rwa [hTp])
  change complexAffineResolvent A B hA hB k (s : ℂ) y = _ at hy
  rw [hphys] at hy
  obtain ⟨u,hu,hw⟩ := weakVector_of_resolvent_vector _ hb a ha ht k p.2 he' x hx
  obtain ⟨v,hv,hw'⟩ := weakVector_of_resolvent_vector _ (affineField_bounded A B hA hB s) a ha hell k E hE' y hy
  exact eigenEnergy_speed_of_overlap A B hA hB ha hell ht hs v u (hv ▸ hy₁) (hu ▸ hx₁)
    hw' hw (by simpa only [hv,hu] using hxy)

/-- One phase-independent and energy-independent constant controls the exponential
growth envelope of every nearby spectral cluster along any path with floor a. -/
theorem affine_local_eigenEnergy_exponential (A B : Field) (hA : BoundedField A) (hB : BoundedField B)
    (k : Phase) (s E : ℝ) (hE : 0 ≤ E) {a : ℝ} (ha : 0 < a)
    (hell : RealElliptic (affineField A B s) a) (hs : ∀ x i j, affineField A B s x i j = affineField A B s x j i) :
    ∀ᶠ p : ℝ × ℝ in 𝓝 (s,E), RealElliptic (affineField A B p.1) a → Present (affineField A B p.1) k p.2 →
      p.2 ≤ E * Real.exp ((4*tensorNormSum B hB/a) * |p.1-s|) := by
  let c := tensorNormSum B hB/a
  have hc : 0 ≤ c := div_nonneg (Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => norm_nonneg _) ha.le
  have hcon : ContinuousAt (fun p : ℝ × ℝ => |p.1-s| * c) (s,E) :=
    ((continuousAt_fst.sub continuousAt_const).abs).mul continuousAt_const
  have hsmall : ∀ᶠ p : ℝ × ℝ in 𝓝 (s,E), |p.1-s| * c < 1/2 := hcon.tendsto
    (gt_mem_nhds (by simp))
  filter_upwards [hsmall, affine_local_eigenEnergy_speed A B hA hB k s E hE ha hell hs] with p hp h
  intro ht hpres
  have hx := eigenEnergy_exponential_bound hE (mul_nonneg (abs_nonneg (p.1-s)) hc) hp.le (h ht hpres)
  convert hx using 3
  dsimp only [c]
  ring

end PeriodicAcoustic
