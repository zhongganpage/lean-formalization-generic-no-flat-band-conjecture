import PeriodicAcoustic.ConstantIncrementDrift
import PeriodicAcoustic.PositiveIncrementCollision

/-! A bounded lift of the negative increment resolvent to the full form
domain gives the signed estimate without a Fourier diagonalization. -/

noncomputable section

open Set Filter
open scoped Topology BigOperators InnerProductSpace

namespace PeriodicAcoustic

/-- The increment solution operator at energy `-b`, with compatible
bounded realizations on the mass space and the full elliptic form graph. -/
structure IncrementGraphResolvent (K : Field) (k : Phase) (b : ℝ) where
  physical : CellL2 →L[ℂ] CellL2
  graph : formGraph k →L[ℂ] formGraph k
  value_graph : ∀ u, formGraphValue k (graph u) = physical (formGraphValue k u)
  weak_equation : ∀ v u : formGraph k,
    weakForm K (formGraphEquiv k v) (formGraphEquiv k (graph u)) +
      (b : ℂ) * inner ℂ (formGraphValue k v) (formGraphValue k (graph u)) =
        inner ℂ (formGraphValue k v) (formGraphValue k u)

/-- The bounded resolvent test `I - (μ+b)R` converts the signed pairing
into the nonnegative shifted increment form evaluated on its test vector. -/
theorem incrementResolvent_test_identity (K : Field) (hK : BoundedField K) (k : Phase)
    {b : ℝ} (R : IncrementGraphResolvent K k b) (μ : ℝ) (u : formGraph k) :
    let w := u - ((μ+b : ℝ) : ℂ) • R.graph u
    weakForm K (formGraphEquiv k w) (formGraphEquiv k u) -
        (μ : ℂ) * inner ℂ (formGraphValue k w) (formGraphValue k u) =
      weakForm K (formGraphEquiv k w) (formGraphEquiv k w) +
        (b : ℂ) * inner ℂ (formGraphValue k w) (formGraphValue k w) := by
  let w := u - ((μ+b : ℝ) : ℂ) • R.graph u
  let B := axialBackgroundOperator K hK (0 : CellL2 →L[ℂ] CellL2) k
  have hb (v x : formGraph k) : inner ℂ v (B x) = weakForm K (formGraphEquiv k v) (formGraphEquiv k x) := by
    change inner ℂ v (axialBackgroundOperator K hK 0 k x) = _
    rw [inner_axialBackgroundOperator,zero_apply,inner_zero_right,add_zero]
  have h_eq := R.weak_equation w u
  rw [← hb] at h_eq
  have hB : inner ℂ w (B w) = inner ℂ w (B u) - ((μ+b : ℝ) : ℂ)*inner ℂ w (B (R.graph u)) := by
    change inner ℂ w (B (u - ((μ+b : ℝ) : ℂ) • R.graph u)) = _
    rw [map_sub,map_smul,inner_sub_right]
    exact congrArg (inner ℂ w (B u) - ·) (inner_smul_right (𝕜 := ℂ) w (B (R.graph u)) _)
  have hV : inner ℂ (formGraphValue k w) (formGraphValue k w) =
      inner ℂ (formGraphValue k w) (formGraphValue k u) -
        ((μ+b : ℝ) : ℂ)*inner ℂ (formGraphValue k w) (formGraphValue k (R.graph u)) := by
    change inner ℂ (formGraphValue k w) (formGraphValue k (u - ((μ+b : ℝ) : ℂ) • R.graph u)) = _
    rw [map_sub,map_smul,inner_sub_right,inner_smul_right]
  change weakForm K (formGraphEquiv k w) (formGraphEquiv k u) - _ =
    weakForm K (formGraphEquiv k w) (formGraphEquiv k w) + _
  rw [← hb, ← hb]
  rw [hB,hV]
  change inner ℂ w (B u) - (μ : ℂ)*inner ℂ (formGraphValue k w) (formGraphValue k u) =
    inner ℂ w (B u) - ((μ+b : ℝ) : ℂ)*inner ℂ w (B (R.graph u)) + (b : ℂ)*
      (inner ℂ (formGraphValue k w) (formGraphValue k u) -
        ((μ+b : ℝ) : ℂ)*inner ℂ (formGraphValue k w) (formGraphValue k (R.graph u)))
  rw [Complex.ofReal_add]
  linear_combination ((μ : ℂ)+(b : ℂ)) * h_eq

/-- A lower mass-space bound for the resolvent test is sufficient for a
positive central energy estimate in the rescaled form equation. -/
theorem incrementResolvent_gap_le_rescaled_energy (K : Field) (hK : BoundedField K)
    (hpsd : RealElliptic K 0) (k : Phase) {b : ℝ} (hb : 0 < b) (R : IncrementGraphResolvent K k b)
    {r μ c ε L : ℝ} (hr : 0 ≤ r) (hc : 0 < c) (hε : 0 < ε) (hL : 0 < L)
    (hgap : ∀ f : CellL2, ε * ‖f‖ ≤ ‖(1 - ((μ+b : ℝ) : ℂ) • R.physical) f‖)
    (hgraph : 1 + |μ+b| * ‖R.graph‖ ≤ L)
    (H : formGraph k →L[ℂ] formGraph k) (hH : ComplexCoercive H c)
    (u : formGraph k) (hu : ‖formGraphValue k u‖ = 1)
    (heq : ∀ v : formGraph k, weakForm K (formGraphEquiv k v) (formGraphEquiv k u) +
      (r : ℂ) * inner ℂ v (H u) = (μ : ℂ) * inner ℂ (formGraphValue k v) (formGraphValue k u)) :
    b*ε^2/L ≤ r*(‖H‖/c)*(inner ℂ u (H u)).re := by
  let w := u - ((μ+b : ℝ) : ℂ) • R.graph u
  have hwval : formGraphValue k w = (1 - ((μ+b : ℝ) : ℂ) • R.physical) (formGraphValue k u) := by
    simp only [w,map_sub,map_smul,R.value_graph,sub_apply,one_apply_eq_self,smul_apply]
  have hw : ε ≤ ‖formGraphValue k w‖ := by
    simpa only [hu, mul_one, ← hwval] using hgap (formGraphValue k u)
  have hnorm : ‖w‖ ≤ L*‖u‖ := calc
    _ ≤ ‖u‖ + ‖((μ+b : ℝ) : ℂ) • R.graph u‖ := norm_sub_le _ _
    _ ≤ ‖u‖ + |μ+b| * (‖R.graph‖ * ‖u‖) := by
      rw [norm_smul,Complex.norm_real,Real.norm_eq_abs]
      exact add_le_add_right (mul_le_mul_of_nonneg_left (R.graph.le_opNorm u) (abs_nonneg _)) _
    _ = (1 + |μ+b| * ‖R.graph‖) * ‖u‖ := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right hgraph (norm_nonneg _)
  have hpos : 0 ≤ (weakForm K (formGraphEquiv k w) (formGraphEquiv k w)).re := by
    simpa only [zero_mul] using weakForm_floor hK hpsd (formGraphEquiv k w)
  have hiden := congrArg Complex.re (incrementResolvent_test_identity K hK k R μ u)
  have hpair := congrArg Complex.re (heq w)
  simp only [Complex.add_re, Complex.sub_re,Complex.re_ofReal_mul] at hiden hpair
  have hmass : (inner ℂ (formGraphValue k w) (formGraphValue k w)).re = ‖formGraphValue k w‖^2 :=
    (norm_sq_eq_re_inner (𝕜 := ℂ) _).symm
  have hbelow := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hε.le hw 2) hb.le
  rw [← hmass] at hbelow
  have htest : b*ε^2 ≤ r * -(inner ℂ w (H u)).re := by linarith only [hpos,hiden,hpair,hbelow]
  have him : -(inner ℂ w (H u)).re ≤ L * ‖H‖ * ‖u‖^2 := calc
    _ ≤ ‖inner ℂ w (H u)‖ := (neg_le_abs _).trans (Complex.abs_re_le_norm _)
    _ ≤ ‖w‖*‖H u‖ := norm_inner_le_norm _ _
    _ ≤ (L*‖u‖)*(‖H‖*‖u‖) := mul_le_mul hnorm (H.le_opNorm u) (norm_nonneg _) (by positivity)
    _ = _ := by ring
  have hcoer : ‖u‖^2 ≤ (inner ℂ u (H u)).re/c := (le_div_iff₀ hc).mpr (by simpa [mul_comm] using hH u)
  apply (div_le_iff₀ hL).mpr
  calc
    _ ≤ r * -(inner ℂ w (H u)).re := htest
    _ ≤ r * (L * ‖H‖ * ‖u‖^2) := mul_le_mul_of_nonneg_left him hr
    _ ≤ r * (L * ‖H‖ * ((inner ℂ u (H u)).re/c)) := by gcongr
    _ = _ := by ring

end PeriodicAcoustic
