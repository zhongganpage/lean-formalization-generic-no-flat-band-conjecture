import FlatBands.LocalComparison
import FlatBands.WeakBranches

open Filter Set
open scoped InnerProductSpace Topology

namespace FlatBands

/-- The affine derivative bounds force a finite limit of the branch divided
by the parameter at positive infinity. -/
theorem exists_tendsto_div_atTop_of_affine_bounds {a : ℝ} {f : ℝ → ℝ}
    (hf : AnalyticOnNhd ℝ f (Ioi a))
    (hd : ∀ s ∈ Ioi a, 0 ≤ deriv f s ∧ (s - a) * deriv f s ≤ f s) :
    ∃ l : ℝ, Tendsto (fun s => f s / s) atTop (𝓝 l) := by
  let g (s : ℝ) := f s / (s - a)
  have hanti : Antitone (fun s : Ioi a => g s) := by
    intro x y hxy
    let b := (y : ℝ) + 1
    have hyb : (y : ℝ) < b := by dsimp [b]; linarith
    have hxa : (x : ℝ) ∈ Ioo a b := ⟨x.property, lt_of_le_of_lt hxy hyb⟩
    have hya : (y : ℝ) ∈ Ioo a b := ⟨y.property, hyb⟩
    have hmono := branch_monotone_and_ratio_antitone (a := a) (b := b) le_rfl
      (fun x hx => (hf x hx.1).differentiableAt.hasDerivAt)
      (fun x hx => (hd x hx.1).1) (fun x hx => (hd x hx.1).2)
    exact hmono.2 hxa hya hxy
  have hbounded : BddBelow (range (fun s : Ioi a => g s)) := by
    refine ⟨0, ?_⟩
    rintro _ ⟨s, rfl⟩
    have hs : 0 < (s : ℝ) - a := sub_pos.mpr s.property
    exact div_nonneg ((mul_nonneg hs.le (hd s s.property).1).trans (hd s s.property).2) hs.le
  obtain ⟨l, hl⟩ : ∃ l, Tendsto g atTop (𝓝 l) :=
    ⟨_, tendsto_comp_val_Ioi_atTop.mp (tendsto_atTop_ciInf hanti hbounded)⟩
  have hone : Tendsto (fun s : ℝ => 1 - a / s) atTop (𝓝 1) := by
    simpa only [mul_zero, sub_zero, div_eq_mul_inv] using
      (tendsto_const_nhds (x := (1 : ℝ))).sub (tendsto_inv_atTop_zero.const_mul a)
  refine ⟨l, ?_⟩
  have hlim := hl.mul hone
  rw [mul_one] at hlim
  apply hlim.congr'
  filter_upwards [eventually_gt_atTop (max a 0)] with s hs
  have hs0 := (le_max_right a 0).trans_lt hs
  have hsa := (le_max_left a 0).trans_lt hs
  dsimp [g]
  field_simp [hs0.ne', (sub_pos.mpr hsa).ne']

open FourierTorus

/-- Continue a local weak eigenvalue branch of a positive affine pencil
along the full ray to its right and obtain its normalized limit. -/
theorem HasLocalAnalyticWeakClusters.continue_with_ratio_limit
    {n : ℕ} {P Q : H1Torus n →L⋆[ℂ] H1Torus n →L[ℂ] ℂ}
    {energy : ℝ → Set ℝ} {I : Set ℝ} (h : HasLocalAnalyticWeakClusters P Q energy I)
    (hI : IsOpen I) (hupper : IsUpperSet I)
    (hP : ∀ v u, P v u = star (P u v)) (hQ : ∀ v u, Q v u = star (Q u v))
    (hpos : ∀ s ∈ I, ∀ u, 0 ≤ (P u u + (s : ℂ) * Q u u).re)
    (hQpos : ∀ u, 0 ≤ (Q u u).re)
    (hgraph : IsClosed {p : I × ℝ | p.2 ∈ energy p.1.val})
    {a b : ℝ} (hab : a < b) (hsub : Ioo a b ⊆ I) {f : ℝ → ℝ}
    (hf : IsAnalyticBranchOn energy (Ioo a b) f) :
    ∃ F, IsAnalyticBranchOn energy (Ioi a) F ∧ EqOn F f (Ioo a b) ∧
      ∃ l : ℝ, Tendsto (fun s => F s / s) atTop (𝓝 l) := by
  have htail : Ioi a ⊆ I := by
    intro s hs
    obtain ⟨t, hat, ht⟩ := exists_between (lt_min hs hab)
    exact hupper (ht.trans_le (min_le_left _ _)).le (hsub ⟨hat, ht.trans_le (min_le_right _ _)⟩)
  have hbase (u : H1Torus n) : 0 ≤ (P u u + (a : ℂ) * Q u u).re := by
    have hclosed : IsClosed {s : ℝ | 0 ≤ (P u u + (s : ℂ) * Q u u).re} :=
      isClosed_le continuous_const (Complex.continuous_re.comp (continuous_const.add
        (Complex.continuous_ofReal.mul continuous_const)))
    have hsub' : Ioo a b ⊆ {s : ℝ | 0 ≤ (P u u + (s : ℂ) * Q u u).re} :=
      fun s hs => hpos s (hsub hs) u
    apply closure_minimal hsub' hclosed
    rw [closure_Ioo hab.ne]
    exact ⟨le_rfl, hab.le⟩
  have hder {J : Set ℝ} (hJ : IsOpen J) (hJI : J ⊆ I) {F : ℝ → ℝ}
      (hF : IsAnalyticBranchOn energy J F) (s : ℝ) (hs : s ∈ J) :
      0 ≤ deriv F s ∧ (s - a) * deriv F s ≤ F s := by
    obtain ⟨u, hu, hd⟩ := h.derivative_weak_vector hJ hJI hP hQ hF hs
    exact affine_branch_derivative_bounds hbase hQpos hu hd
  obtain ⟨F, hF, hFf⟩ := analyticBranch_continue_right (base := a) le_rfl hab
    (h.toClusters.restrict isOpen_Ioi htail)
    (fun s hs g E hl he => mem_energy_of_tendsto_left hI hgraph (htail hs) hl he)
    (fun _ _ hF s hs => hder isOpen_Ioo (fun _ ht => htail ht.1) hF s hs) hf
  exact ⟨F, hF, hFf, exists_tendsto_div_atTop_of_affine_bounds hF.1
    (hder isOpen_Ioi htail hF)⟩

/-- The closed graph of the rescaled pencil contains the limit of its
parameter and energy curves. -/
theorem mem_energy_of_tendsto_atTop {I : Set ℝ} {energy : ℝ → Set ℝ}
    (hI : IsOpen I) (hgraph : IsClosed {p : I × ℝ | p.2 ∈ energy p.1.val})
    {p e : ℝ → ℝ} {r E : ℝ} (hr : r ∈ I)
    (hp : Tendsto p atTop (𝓝 r)) (he : Tendsto e atTop (𝓝 E))
    (hmem : ∀ᶠ s in atTop, e s ∈ energy (p s)) : E ∈ energy r := by
  by_contra hn
  have hlim := hp.prodMk_nhds he
  have hfalse : ∀ᶠ _s : ℝ in atTop, False := by
    filter_upwards [hmem, hlim.eventually (absent_energy_mem_nhds hI hgraph hr hn)] with s hs hns
    exact hns hs
  obtain ⟨_, h⟩ := hfalse.exists
  exact h

/-- Continuation to the right also identifies the limit in any rescaled
pencil with a closed energy graph at its limiting parameter. -/
theorem HasLocalAnalyticWeakClusters.continue_with_endpoint_limit
    {n : ℕ} {P Q : H1Torus n →L⋆[ℂ] H1Torus n →L[ℂ] ℂ}
    {energy endpointEnergy : ℝ → Set ℝ} {I J : Set ℝ}
    (h : HasLocalAnalyticWeakClusters P Q energy I)
    (hI : IsOpen I) (hupper : IsUpperSet I)
    (hP : ∀ v u, P v u = star (P u v)) (hQ : ∀ v u, Q v u = star (Q u v))
    (hpos : ∀ s ∈ I, ∀ u, 0 ≤ (P u u + (s : ℂ) * Q u u).re)
    (hQpos : ∀ u, 0 ≤ (Q u u).re)
    (hgraph : IsClosed {p : I × ℝ | p.2 ∈ energy p.1.val})
    (hJ : IsOpen J) (hEndpoint : IsClosed {p : J × ℝ | p.2 ∈ endpointEnergy p.1.val})
    {p mult : ℝ → ℝ} {r : ℝ} (hr : r ∈ J) (hp : Tendsto p atTop (𝓝 r))
    (hmult : Tendsto mult atTop (𝓝 1))
    (hscale : ∀ᶠ s in atTop, ∀ E ∈ energy s, (E / s) * mult s ∈ endpointEnergy (p s))
    {a b : ℝ} (hab : a < b) (hsub : Ioo a b ⊆ I) {f : ℝ → ℝ}
    (hf : IsAnalyticBranchOn energy (Ioo a b) f) :
    ∃ F, IsAnalyticBranchOn energy (Ioi a) F ∧ EqOn F f (Ioo a b) ∧
      ∃ l ∈ endpointEnergy r, Tendsto (fun s => F s / s) atTop (𝓝 l) := by
  obtain ⟨F, hF, hFf, l, hl⟩ :=
    h.continue_with_ratio_limit hI hupper hP hQ hpos hQpos hgraph hab hsub hf
  refine ⟨F, hF, hFf, l, ?_, hl⟩
  have hlim : Tendsto (fun s => (F s / s) * mult s) atTop (𝓝 l) := by
    simpa only [mul_one] using hl.mul hmult
  apply mem_energy_of_tendsto_atTop hJ hEndpoint hr hp hlim
  filter_upwards [hscale, eventually_gt_atTop a] with s hs ha
  exact hs (F s) (hF.2 s ha)

/-- The rescaling `s / (1 + s)` sends positive infinity to the free endpoint
of the interpolated pencil. -/
theorem tendsto_identity_rescaling_atTop :
    Tendsto (fun s : ℝ => s / (1 + s)) atTop (𝓝 1) := by
  have hshift : Tendsto (fun s : ℝ => 1 + s) atTop atTop := by
    simpa only [add_comm, id] using
      (tendsto_atTop_add_const_right _ (1 : ℝ) tendsto_id :
        Tendsto (fun s : ℝ => id s + 1) atTop atTop)
  have hInv := (tendsto_inv_atTop_zero : Tendsto (fun s : ℝ => s⁻¹) atTop (𝓝 0)).comp hshift
  have hlim : Tendsto (fun s : ℝ => 1 - (1 + s)⁻¹) atTop (𝓝 1) := by
    simpa only [sub_zero, Function.comp_def] using (tendsto_const_nhds (x := (1 : ℝ))).sub hInv
  apply hlim.congr'
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with s hs
  field_simp [show (1 : ℝ) + s ≠ 0 by positivity]
  ring

/-- Dividing a normalized weak eigenpair of `P + s Q` by `s` puts it in the
rescaled pencil `Q + s⁻¹ P`, with the same normalized eigenvector. -/
theorem NormalizedWeakVector.rescale_inverse {n : ℕ}
    {P Q : H1Torus n →L⋆[ℂ] H1Torus n →L[ℂ] ℂ} {s E : ℝ} {u : H1Torus n}
    (h : NormalizedWeakVector P Q s E u) (hs : s ≠ 0) :
    NormalizedWeakVector Q P s⁻¹ (E / s) u := by
  refine ⟨h.1, fun v => ?_⟩
  have hs' : (s : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hs
  rw [Complex.ofReal_inv, Complex.ofReal_div]
  calc
    _ = (P v u + (s : ℂ) * Q v u) / (s : ℂ) := by field_simp; ring
    _ = _ := by rw [h.2 v]; ring

/-- If the two rescaled endpoint spectra are disjoint, their analytic branch
germs cannot agree on a nonempty interval. -/
theorem distinctLocalBranches_of_disjoint_endpoint_limits
    {I S T : Set ℝ} {left right : ℝ → Set ℝ} (hST : Disjoint S T)
    (hL : ∀ ⦃a b : ℝ⦄, a < b → Ioo a b ⊆ I → ∀ f,
      IsAnalyticBranchOn left (Ioo a b) f →
        ∃ F, IsAnalyticBranchOn left (Ioi a) F ∧ EqOn F f (Ioo a b) ∧
          ∃ l ∈ S, Tendsto (fun s => F s / s) atTop (𝓝 l))
    (hR : ∀ ⦃a b : ℝ⦄, a < b → Ioo a b ⊆ I → ∀ g,
      IsAnalyticBranchOn right (Ioo a b) g →
        ∃ G, IsAnalyticBranchOn right (Ioi a) G ∧ EqOn G g (Ioo a b) ∧
          ∃ l ∈ T, Tendsto (fun s => G s / s) atTop (𝓝 l)) :
    HaveDistinctLocalBranches I left right := by
  intro a b hab hsub f g hf hg
  obtain ⟨F, hF, hFf, l, hl, hlim⟩ := hL hab hsub f hf
  obtain ⟨G, hG, hGg, q, hq, hlim'⟩ := hR hab hsub g hg
  by_contra! heq
  obtain ⟨s, hs⟩ := nonempty_Ioo.mpr hab
  have hFG : EqOn F G (Ioi a) := by
    apply hF.1.eqOn_of_preconnected_of_eventuallyEq hG.1 isPreconnected_Ioi hs.1
    filter_upwards [isOpen_Ioo.mem_nhds hs] with t ht
    exact (hFf ht).trans ((heq t ht).trans (hGg ht).symm)
  have hevent : (fun s => F s / s) =ᶠ[atTop] (fun s => G s / s) := by
    filter_upwards [eventually_gt_atTop a] with t ht
    rw [hFG ht]
  have hlq : l = q := tendsto_nhds_unique (hlim.congr' hevent) hlim'
  exact Set.disjoint_left.mp hST hl (hlq.symm ▸ hq)

end FlatBands
