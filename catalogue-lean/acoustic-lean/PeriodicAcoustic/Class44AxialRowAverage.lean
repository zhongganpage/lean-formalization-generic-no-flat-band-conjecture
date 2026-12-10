import PeriodicAcoustic.Class44RowFourierBlock
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.MeasureTheory.Integral.Prod

/-! A weighted axial circle average commutes with a first transverse
Fourier mode and with vertical differentiation. -/

noncomputable section

open Filter MeasureTheory Set UnitAddTorus
open scoped Topology

namespace PeriodicAcoustic.Class44

attribute [local instance] circleHaarMeasureSpace
local notation "μc" => (AddCircle.haarAddCircle : Measure UnitAddCircle)

/-- The fixed first transverse mode before taking an axial slice.
The two arguments in `p` are the axial and last circle coordinates. -/
def firstTransverseMode (f : Cell → ℂ) (h : ℤ) (p : UnitAddCircle × UnitAddCircle) : ℂ :=
  fourierCoeff (fun X : UnitAddCircle => f ![p.1,X,p.2]) h

private theorem axialAverageSection_continuous :
    Continuous (fun z : (UnitAddCircle × UnitAddCircle) × UnitAddCircle =>
      (![z.2,z.1.1,z.1.2] : Cell)) := by
  apply continuous_pi
  intro i
  fin_cases i
  · exact continuous_snd
  · exact continuous_fst.comp continuous_fst
  · exact continuous_snd.comp continuous_fst

/-- Integrate the axial circle against a fixed weight. The two
remaining coordinates are in their physical order. -/
def axialWeightedRow (w : C(UnitAddCircle, ℂ)) (f : C(Cell, ℂ)) :
    C(UnitAddCircle × UnitAddCircle, ℂ) := by
  let G (y : UnitAddCircle × UnitAddCircle) (t : UnitAddCircle) := w t*f ![t,y.1,y.2]
  have hG : Continuous G.uncurry :=
    (w.continuous.comp continuous_snd).mul (f.continuous.comp axialAverageSection_continuous)
  refine ⟨fun y => ∫ t : UnitAddCircle, G y t ∂μc,?_⟩
  simpa only [Measure.restrict_univ] using continuous_parametric_integral_of_continuous hG isCompact_univ

/-- Fubini expresses each first mode of a weighted axial row as the
same weighted average of the unaveraged first modes. -/
theorem rowFourierCoefficient_axialWeightedRow (w : C(UnitAddCircle, ℂ)) (f : C(Cell, ℂ))
    (h : ℤ) (z : UnitAddCircle) :
    rowFourierCoefficient (axialWeightedRow w f) h z =
      ∫ t : UnitAddCircle, w t*firstTransverseMode f h (t,z) ∂μc := by
  let G (X t : UnitAddCircle) := fourier (-h) X * (w t*f ![t,X,z])
  have hchart : Continuous (fun p : UnitAddCircle × UnitAddCircle => (![p.2,p.1,z] : Cell)) := by
    apply continuous_pi
    intro i
    fin_cases i
    · exact continuous_snd
    · exact continuous_fst
    · exact continuous_const
  have hG : Continuous G.uncurry := ((fourier (-h)).continuous.comp continuous_fst).mul
    ((w.continuous.comp continuous_snd).mul (f.continuous.comp hchart))
  have hGi : Integrable G.uncurry (Measure.prod μc μc) :=
    hG.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  rw [rowFourierCoefficient_apply, fourierCoeff]
  change (∫ X : UnitAddCircle, fourier (-h) X • (∫ t : UnitAddCircle, w t*f ![t,X,z] ∂μc) ∂μc) = _
  simp only [smul_eq_mul, ← integral_const_mul]
  change (∫ X : UnitAddCircle, ∫ t : UnitAddCircle, G X t ∂μc ∂μc) = _
  rw [integral_integral_swap hGi]
  apply integral_congr_ae
  apply Eventually.of_forall
  intro t
  have he (X : UnitAddCircle) : G X t = w t*(fourier (-h) X*f ![t,X,z]) := by
    simp only [G]
    ring
  simp_rw [he, integral_const_mul]
  rfl

/-- Pointwise uniform bounds pass through the weighted axial average. -/
theorem norm_axialWeightedRow_le (w : C(UnitAddCircle, ℂ)) (f : C(Cell, ℂ))
    {B : ℝ} (hB : ∀ x, ‖f x‖ ≤ B) (z : UnitAddCircle × UnitAddCircle) :
    ‖axialWeightedRow w f z‖ ≤ ‖w‖*B := by
  have hP (t : UnitAddCircle) : ‖w t*f ![t,z.1,z.2]‖ ≤ ‖w‖*B := by
    rw [norm_mul]
    exact mul_le_mul (w.norm_coe_le_norm _) (hB _) (norm_nonneg _) (norm_nonneg _)
  change ‖∫ t : UnitAddCircle, w t*f ![t,z.1,z.2] ∂μc‖ ≤ ‖w‖*B
  simpa only [probReal_univ, mul_one] using norm_integral_le_of_norm_le_const (μ := μc)
    (Eventually.of_forall hP)

/-- Uniform decay of a fixed optical Fourier mode survives the axial
average, with the same filter and no requirement on the other modes. -/
theorem tendstoUniformly_rowFourierCoefficient_axialWeightedRow {ι : Type*} (l : Filter ι)
    (w : C(UnitAddCircle, ℂ)) (f : ι → C(Cell, ℂ)) (h : ℤ)
    (hVan : TendstoUniformly (fun j p => firstTransverseMode (f j) h p) 0 l) :
    TendstoUniformly (fun j z => rowFourierCoefficient (axialWeightedRow w (f j)) h z) 0 l := by
  rw [Metric.tendstoUniformly_iff] at hVan ⊢
  intro ε hε
  let A := ‖w‖+1
  have hA : 0 < A := by dsimp only [A]; positivity
  let δ := ε/(2*A)
  have hδ : 0 < δ := div_pos hε (by positivity)
  filter_upwards [hVan δ hδ] with j hj
  intro z
  rw [Pi.zero_apply, dist_zero_left, rowFourierCoefficient_axialWeightedRow]
  have hb (t : UnitAddCircle) : ‖w t*firstTransverseMode (f j) h (t,z)‖ ≤ A*δ := by
    rw [norm_mul]
    have ha : ‖w t‖ ≤ A := (w.norm_coe_le_norm _).trans (by dsimp only [A]; linarith)
    have hm : ‖firstTransverseMode (f j) h (t,z)‖ ≤ δ := by
      simpa only [Pi.zero_apply, dist_zero_left] using (hj (t,z)).le
    exact mul_le_mul ha hm (norm_nonneg _) hA.le
  have hI : ‖∫ t : UnitAddCircle, w t*firstTransverseMode (f j) h (t,z) ∂μc‖ ≤ A*δ := by
    simpa only [probReal_univ, mul_one] using norm_integral_le_of_norm_le_const (μ := μc)
      (Eventually.of_forall hb)
  have he : A*δ = ε/2 := by dsimp only [δ]; field_simp
  exact hI.trans_lt (he.trans_lt (half_lt_self hε))

/-- The vertical derivative is the same weighted axial average of the
vertical derivative in each section. -/
theorem axialWeightedRow_hasDerivAt (w : C(UnitAddCircle, ℂ)) (f g : C(Cell, ℂ))
    (hfg : ∀ (u X : UnitAddCircle) (t : ℝ),
      HasDerivAt (fun s : ℝ => f ![u,X,(s : UnitAddCircle)]) (g ![u,X,(t : UnitAddCircle)]) t)
    (X : UnitAddCircle) (t : ℝ) :
    HasDerivAt (fun s : ℝ => axialWeightedRow w f (X,(s : UnitAddCircle)))
      (axialWeightedRow w g (X,(t : UnitAddCircle))) t := by
  let F (s : ℝ) (u : UnitAddCircle) := w u*f ![u,X,(s : UnitAddCircle)]
  let G (s : ℝ) (u : UnitAddCircle) := w u*g ![u,X,(s : UnitAddCircle)]
  have hc (s : ℝ) : Continuous (fun u : UnitAddCircle => (![u,X,(s : UnitAddCircle)] : Cell)) := by
    apply continuous_pi
    intro i
    fin_cases i
    · exact continuous_id
    · exact continuous_const
    · exact continuous_const
  have hF (s : ℝ) : Continuous (F s) := w.continuous.mul (f.continuous.comp (hc s))
  have hG (s : ℝ) : Continuous (G s) := w.continuous.mul (g.continuous.comp (hc s))
  have hdom (u : UnitAddCircle) (s : ℝ) : ‖G s u‖ ≤ ‖w‖*‖g‖ := by
    simp only [G, norm_mul]
    exact mul_le_mul (w.norm_coe_le_norm _) (g.norm_coe_le_norm _) (norm_nonneg _) (norm_nonneg _)
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ := μc) (F := F) (F' := G) (x₀ := t) (s := univ) univ_mem
    (Eventually.of_forall fun s => (hF s).aestronglyMeasurable)
    ((hF t).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
    (hG t).aestronglyMeasurable (Eventually.of_forall fun u s _ => hdom u s)
    (integrable_const _) (Eventually.of_forall fun u s _ => (hfg u X s).const_mul (w u))).2

end PeriodicAcoustic.Class44
