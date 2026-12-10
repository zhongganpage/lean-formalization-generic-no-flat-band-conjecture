import PeriodicAcoustic.Class20FiniteShiftAlgebra
import PeriodicAcoustic.Class70OpticalStripPrimitive
import Mathlib.Analysis.Complex.RemovableSingularity
import Mathlib.Analysis.Calculus.MeanValue

/-! Root division on a strip about the entire real axial momentum line.
The right factor has an analytic extension through the selected root,
and the displacement cancels out of its norm bound. -/

noncomputable section

open Set Filter Metric
open scoped Topology

namespace PeriodicAcoustic

open Class70

/-- Arbitrary real axial displacements preserve the whole axial strip. -/
theorem wholeAxialStrip_sub_real {w : ℝ} {z : ℂ} (hz : z ∈ opticalStrip w) (t : ℝ) :
    z-(t : ℂ) ∈ opticalStrip w := by
  simpa only [opticalStrip,mem_ofPred_eq,Complex.sub_im,Complex.ofReal_im,sub_zero] using hz

theorem wholeAxialStrip_analytic_difference (w t : ℝ) (f g : ℂ → ℂ)
    (hf : AnalyticOnNhd ℂ f (opticalStrip w)) (hg : AnalyticOnNhd ℂ g (opticalStrip w)) :
    AnalyticOnNhd ℂ (fun z => f z-g (z-(t : ℂ))) (opticalStrip w) := by
  intro z hz
  have hTranslate : AnalyticAt ℂ (fun x : ℂ => x-(t : ℂ)) z :=
    analyticAt_id.fun_sub analyticAt_const
  exact (hf z hz).fun_sub ((hg _ (wholeAxialStrip_sub_real hz t)).comp_of_eq hTranslate rfl)

private theorem dslope_ratio_sub {f : ℂ → ℂ} {e z : ℂ} (h : z ≠ e) :
    dslope f e z = (f z-f e)/(z-e) := by rw [dslope_of_ne f h,slope_def_field]

private theorem dslope_norm_le_of_deriv {f : ℂ → ℂ} {e : ℂ} {r M : ℝ} (hr : 0 ≤ r)
    (hf : ∀ z ∈ closedBall e r, DifferentiableAt ℂ f z) (hD : ∀ z ∈ closedBall e r, ‖deriv f z‖ ≤ M)
    {z : ℂ} (hz : z ∈ closedBall e r) : ‖dslope f e z‖ ≤ M := by
  have he : e ∈ closedBall e r := mem_closedBall_self hr
  by_cases hze : z = e
  · subst z
    rw [dslope_same]
    exact hD e he
  · have hLip := (convex_closedBall e r).norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun x hx => (hf x hx).hasDerivAt.hasDerivWithinAt) hD he hz
    rw [dslope_ratio_sub hze,norm_div]
    exact (div_le_iff₀ (norm_pos_iff.mpr (sub_ne_zero.mpr hze))).mpr hLip

/-- Root division with separate local derivative and exterior bounds.
The commutator divisor is allowed to be an axially shifted diagonal
difference, so its exterior and derivative bounds include the actual
step length. The solved generator is independent of axial momentum. -/
theorem exists_wholeAxialRootDivision (w : ℝ) (f U D : ℂ → ℂ) (e : ℂ)
    {r m c step M C : ℝ} (hr : 0 ≤ r) (hm : 0 < m) (hc : 0 < c) (hs : 0 < step) (hC : 0 ≤ C)
    (hf : AnalyticOnNhd ℂ f (opticalStrip w)) (hU : AnalyticOnNhd ℂ U (opticalStrip w))
    (hD : AnalyticOnNhd ℂ D (opticalStrip w)) (hRoot : f e = 0) (hrStrip : closedBall e r ⊆ opticalStrip w)
    (hSlope : ∀ z ∈ closedBall e r, m ≤ ‖dslope f e z‖)
    (hFar : ∀ z ∈ opticalStrip w, z ∉ closedBall e r → m ≤ ‖f z‖)
    (hDroot : c*step ≤ ‖D e‖) (hUroot : ‖U e‖ ≤ M)
    (hNear : ∀ z ∈ closedBall e r, ‖deriv U z‖ ≤ M ∧ ‖deriv D z‖ ≤ C*step)
    (hOuter : ∀ z ∈ opticalStrip w, z ∉ closedBall e r → ‖U z‖ ≤ M ∧ ‖D z‖ ≤ C*step) :
    ∃ (S : ℂ) (T : ℂ → ℂ), AnalyticOnNhd ℂ T (opticalStrip w) ∧ ‖S‖ ≤ M/(c*step) ∧
      ∀ z ∈ opticalStrip w, D z*S = -U z+f z*T z ∧ ‖T z‖ ≤ (M+C*(M/c))/m := by
  let S := -U e / D e
  let N (z : ℂ) := U z+D z*S
  let T (z : ℂ) := dslope N e z / dslope f e z
  have he : e ∈ opticalStrip w := hrStrip (mem_closedBall_self hr)
  have hM : 0 ≤ M := (norm_nonneg _).trans hUroot
  have hDpos : 0 < ‖D e‖ := (mul_pos hc hs).trans_le hDroot
  have hDne := norm_pos_iff.mp hDpos
  have hS : ‖S‖ ≤ M/(c*step) := by
    dsimp only [S]
    rw [norm_div,norm_neg]
    exact div_le_div₀ hM hUroot (mul_pos hc hs) hDroot
  have hprod : (C*step)*‖S‖ ≤ C*(M/c) := calc
    _ ≤ (C*step)*(M/(c*step)) := mul_le_mul_of_nonneg_left hS (mul_nonneg hC hs.le)
    _ = _ := by field_simp [hs.ne',hc.ne']
  have hNroot : N e = 0 := by
    change U e+D e*(-U e/D e) = 0
    field_simp [hDne]
    ring
  have hN : AnalyticOnNhd ℂ N (opticalStrip w) := fun z hz =>
    (hU z hz).fun_add ((hD z hz).fun_mul analyticAt_const)
  have hSlopeF := (Complex.differentiableOn_dslope ((isOpen_opticalStrip w).mem_nhds he)).mpr hf.differentiableOn
  have hSlopeN := (Complex.differentiableOn_dslope ((isOpen_opticalStrip w).mem_nhds he)).mpr hN.differentiableOn
  have hSlopeNe (z : ℂ) (hz : z ∈ opticalStrip w) : dslope f e z ≠ 0 := by
    by_cases h : z ∈ closedBall e r
    · exact norm_pos_iff.mp (hm.trans_le (hSlope z h))
    · have hne : z ≠ e := fun eq => h (eq ▸ mem_closedBall_self hr)
      rw [dslope_ratio_sub hne,hRoot,sub_zero]
      exact div_ne_zero (norm_pos_iff.mp (hm.trans_le (hFar z hz h))) (sub_ne_zero.mpr hne)
  have hTa : AnalyticOnNhd ℂ T (opticalStrip w) :=
    (hSlopeN.div hSlopeF hSlopeNe).analyticOnNhd (isOpen_opticalStrip w)
  have hTN (z : ℂ) (hz : z ∈ opticalStrip w) (h : z ≠ e) : T z = N z / f z := by
    change dslope N e z / dslope f e z = _
    rw [dslope_ratio_sub h,dslope_ratio_sub h,hNroot,hRoot,sub_zero,sub_zero]
    have hf₀ : f z ≠ 0 := by
      intro hzero
      exact hSlopeNe z hz (by rw [dslope_ratio_sub h,hRoot,hzero,sub_self,zero_div])
    field_simp [sub_ne_zero.mpr h,hf₀]
  have hNder (z : ℂ) (hz : z ∈ closedBall e r) : ‖deriv N z‖ ≤ M+C*(M/c) := by
    have hDer : HasDerivAt N (deriv U z+deriv D z*S) z :=
      ((hU z (hrStrip hz)).differentiableAt.hasDerivAt).add
        (((hD z (hrStrip hz)).differentiableAt.hasDerivAt).mul_const S)
    rw [hDer.deriv]
    refine (norm_add_le _ _).trans (add_le_add (hNear z hz).1 ?_)
    rw [norm_mul]
    exact (mul_le_mul_of_nonneg_right (hNear z hz).2 (norm_nonneg _)).trans hprod
  refine ⟨S,T,hTa,hS,fun z hz => ⟨?_,?_⟩⟩
  · by_cases h : z = e
    · subst z
      rw [hRoot,zero_mul,add_zero]
      exact eq_neg_of_add_eq_zero_right (show U e+D e*S = 0 from hNroot)
    · have hf₀ : f z ≠ 0 := by
        intro hzero
        exact hSlopeNe z hz (by rw [dslope_ratio_sub h,hRoot,hzero,sub_self,zero_div])
      rw [hTN z hz h, mul_div_cancel₀ _ hf₀]
      dsimp only [N]
      ring
  · by_cases h : z ∈ closedBall e r
    · change ‖dslope N e z / dslope f e z‖ ≤ _
      rw [norm_div]
      have hnum := dslope_norm_le_of_deriv hr (fun x hx => (hN x (hrStrip hx)).differentiableAt) hNder h
      exact div_le_div₀ ((norm_nonneg _).trans hnum) hnum hm (hSlope z h)
    · have hne : z ≠ e := fun eq => h (eq ▸ mem_closedBall_self hr)
      rw [hTN z hz hne,norm_div]
      have hnum : ‖N z‖ ≤ M+C*(M/c) := by
        refine (norm_add_le _ _).trans (add_le_add (hOuter z hz h).1 ?_)
        rw [norm_mul]
        exact (mul_le_mul_of_nonneg_right (hOuter z hz h).2 (norm_nonneg _)).trans hprod
      exact div_le_div₀ ((norm_nonneg _).trans hnum) hnum hm (hFar z hz h)

/-- Exact scale reduction at the square-root carrier. The three losses
in the preliminary requirement are then ε, ε, and ε². -/
theorem squareRootCarrier_division_losses (d κ ε : ℝ) (hκ : 0 < κ) (hd : d = κ^2) :
    κ*(ε*κ)/d = ε ∧ (ε*κ)/κ = ε ∧ (ε*κ)^2/d = ε^2 := by
  rw [hd]
  constructor
  · field_simp [hκ.ne']
  · constructor <;> field_simp [hκ.ne']

/-- The exponent available from an angular-only protected tube is at
least the full-scale exponent once κ times the logarithmic loss is
at most one. -/
theorem angularOnlyTransfer_exponent_comparison (c h κ P : ℝ)
    (hc : 0 ≤ c) (hh : 0 < h) (hκP : 0 < κ*P) (hwidth : κ*P ≤ 1) :
    Real.exp (-c/(h*(κ*P))) ≤ Real.exp (-c/h) := by
  apply Real.exp_le_exp.mpr
  rw [neg_div,neg_div,neg_le_neg_iff]
  exact div_le_div_of_nonneg_left hc (mul_pos hh hκP) (by simpa using mul_le_mul_of_nonneg_left hwidth hh.le)

/-- Within the genuine fast angular subgroup no nonzero two-component
tag can have a scaled displacement smaller than the smaller carrier. -/
theorem fastAngularSubgroup_shift_floor (κ ν nx nz : ℝ) (hκ : 0 ≤ κ) (hν : 0 ≤ ν)
    (hx : κ*ν ≤ nx) (hz : κ ≤ nz) (j l : ℤ) (h : j ≠ 0 ∨ l ≠ 0) :
    κ*min ν 1 ≤ max |nx*(j : ℝ)| |nz*(l : ℝ)| := by
  have hx' : 0 ≤ nx := (mul_nonneg hκ hν).trans hx
  have hz' : 0 ≤ nz := hκ.trans hz
  rcases h with hj | hl
  · have hJ : (1 : ℤ) ≤ |j| := by have := abs_pos.mpr hj; omega
    have hJ' : (1 : ℝ) ≤ |(j : ℝ)| := by exact_mod_cast hJ
    apply le_trans _ (le_max_left _ _)
    rw [abs_mul,abs_of_nonneg hx']
    exact (mul_le_mul_of_nonneg_left (min_le_left ν 1) hκ).trans
      (hx.trans (by simpa only [mul_one] using mul_le_mul_of_nonneg_left hJ' hx'))
  · have hL : (1 : ℤ) ≤ |l| := by have := abs_pos.mpr hl; omega
    have hL' : (1 : ℝ) ≤ |(l : ℝ)| := by exact_mod_cast hL
    apply le_trans _ (le_max_right _ _)
    rw [abs_mul,abs_of_nonneg hz']
    have hK : κ*min ν 1 ≤ κ := by simpa only [mul_one] using mul_le_mul_of_nonneg_left (min_le_right ν 1) hκ
    exact hK.trans (hz.trans (by simpa only [mul_one] using mul_le_mul_of_nonneg_left hL' hz'))

/-- The normalized diagonal difference for a shift with an arbitrary
integer axial tag and an angular tag. -/
def wholeAxialLatticeDivisor {G : Type*} [AddCommGroup G] (h q : ℝ)
    (weight : ℤ × G → ℝ) (F : G → ℂ → ℂ) (a : G) (g : ℤ × G) (z : ℂ) : ℂ :=
  (F a z-F (a-g.2) (z-((q*(g.1 : ℝ) : ℝ) : ℂ)))/((h : ℂ)*(weight g : ℂ))

theorem wholeAxialLatticeDivisor_analytic {G : Type*} [AddCommGroup G] (w h q : ℝ)
    (weight : ℤ × G → ℝ) (F : G → ℂ → ℂ) (a : G) (g : ℤ × G)
    (hF : ∀ j, AnalyticOnNhd ℂ (F j) (opticalStrip w)) :
    AnalyticOnNhd ℂ (wholeAxialLatticeDivisor h q weight F a g) (opticalStrip w) := by
  have hDiff := wholeAxialStrip_analytic_difference w (q*(g.1 : ℝ)) (F a) (F (a-g.2))
    (hF a) (hF (a-g.2))
  intro z hz
  change AnalyticAt ℂ (fun x => wholeAxialLatticeDivisor h q weight F a g x) z
  simp only [wholeAxialLatticeDivisor, div_eq_mul_inv]
  exact (hDiff z hz).fun_mul analyticAt_const

/-- Sampling the holomorphic row identities at real axial momenta
gives the finite-shift operator identity on every integer axial row.
The generator depends on the angular row and shift label alone. -/
theorem wholeAxialLattice_homologicalIdentity {G : Type*} [AddCommGroup G]
    (support : Finset (ℤ × G)) {w h : ℝ} (hw : 0 < w) (hh : 0 < h) (p q : ℝ)
    (weight : ℤ × G → ℝ) (hWeight : ∀ g ∈ support, 0 < weight g)
    (F : G → ℂ → ℂ) (U T : G → (ℤ × G) → ℂ → ℂ) (S : G → (ℤ × G) → ℂ)
    (hLocal : ∀ a, ∀ g ∈ support, ∀ z ∈ opticalStrip w,
      wholeAxialLatticeDivisor h q weight F a g z*S a g = -U a g z+F a z*T a g z)
    (u : ℤ × G → ℂ) (n : ℤ × G) :
    let axial (j : ℤ) : ℂ := ((p+q*(j : ℝ) : ℝ) : ℂ)
    let f (j : ℤ × G) := F j.2 (axial j.1)
    let s (j g : ℤ × G) := (S j.2 g/(weight g : ℂ))/(h : ℂ)
    f n * Class20.finiteShiftApply support s u n -
      Class20.finiteShiftApply support s (fun j => f j*u j) n =
      -Class20.finiteShiftApply support (fun j g => U j.2 g (axial j.1)) u n +
        f n*Class20.finiteShiftApply support (fun j g => T j.2 g (axial j.1)) u n := by
  intro axial f s
  apply Class20.finiteShift_homologicalIdentity support hh weight hWeight f
    (fun j g => U j.2 g (axial j.1)) (fun j g => S j.2 g) (fun j g => T j.2 g (axial j.1))
  intro j g hg
  have hShift : axial (j.1-g.1) = axial j.1-((q*(g.1 : ℝ) : ℝ) : ℂ) := by
    dsimp only [axial]
    push_cast
    ring
  have hz : axial j.1 ∈ opticalStrip w := ofReal_mem_opticalStrip hw _
  change (F j.2 (axial j.1)-F (j.2-g.2) (axial (j.1-g.1)))/
    ((h : ℂ)*(weight g : ℂ))*S j.2 g =
    -U j.2 g (axial j.1)+F j.2 (axial j.1)*T j.2 g (axial j.1)
  rw [hShift]
  exact hLocal j.2 g hg _ hz


end PeriodicAcoustic
