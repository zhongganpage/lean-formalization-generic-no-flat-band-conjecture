import PeriodicAcoustic.Class39ConstantTransverseSmallError
import PeriodicAcoustic.Class37StrongTransverse

/-! Smooth reference profiles give common derivative bounds on a
neighborhood using exactly the derivatives needed by the matched family. -/

noncomputable section

open UnitAddTorus Set
open scoped BigOperators

namespace PeriodicAcoustic.Class66

open Class39

/-- Bounds the coordinate derivatives used by the matched analysis:
all first and second derivatives and the axial derivatives through order four. -/
def MatchedProfileCloseness (d : ℝ) (r : Cell → ℝ) : Prop :=
  AxialDerivativesBounded 4 d r ∧
    (∀ i x, |realCoordinateDeriv i r x| ≤ d) ∧
    (∀ i j x, |realCoordinateDeriv i (realCoordinateDeriv j r) x| ≤ d)

theorem MatchedProfileCloseness.mono {d d' : ℝ} {r : Cell → ℝ}
    (h : MatchedProfileCloseness d r) (hd : d ≤ d') : MatchedProfileCloseness d' r :=
  ⟨fun k hk x => (h.1 k hk x).trans hd, fun i x => (h.2.1 i x).trans hd,
    fun i j x => (h.2.2 i j x).trans hd⟩

private theorem coordinate_realSmooth {r : Cell → ℝ}
    (hr : SmoothPeriodicScalar (fun x => (r x : ℂ))) (i : Fin 3) :
    SmoothPeriodicScalar (fun x => (realCoordinateDeriv i r x : ℂ)) :=
  coordinateDeriv_ofReal r hr i ▸ hr.coordinateDerivative i

private theorem coord_realLine_hasDerivAt {r : Cell → ℝ}
    (hr : SmoothPeriodicScalar (fun x => (r x : ℂ))) (i : Fin 3) (x : Cell) :
    HasDerivAt (fun t : ℝ => r (x+coordinateShift i t)) (realCoordinateDeriv i r x) 0 := by
  have h := hr.hasDerivAt_translate x i 0
  rw [coordinateShift_zero,add_zero,coordinateDeriv_ofReal r hr i] at h
  simpa only [Function.comp_def,Complex.reCLM_apply,Complex.ofReal_re] using
    Complex.reCLM.hasFDerivAt.comp_hasDerivAt 0 h

private theorem coord_realDeriv_sub {r s : Cell → ℝ}
    (hr : SmoothPeriodicScalar (fun x => (r x : ℂ)))
    (hs : SmoothPeriodicScalar (fun x => (s x : ℂ))) (i : Fin 3) :
    realCoordinateDeriv i (r-s) = realCoordinateDeriv i r-realCoordinateDeriv i s := by
  funext x
  exact ((coord_realLine_hasDerivAt hr i x).sub (coord_realLine_hasDerivAt hs i x)).deriv

private theorem exists_common_abs_le {ι : Type*} [Fintype ι]
    (f : ι → Cell → ℝ) (hf : ∀ i, Continuous (f i)) :
    ∃ B ≥ 0, ∀ i x, |f i x| ≤ B := by
  classical
  have hi (i : ι) : ∃ b > 0, ∀ x, |f i x| ≤ b := by
    obtain ⟨b,hb,h⟩ := (isCompact_univ.image (hf i)).isBounded.exists_pos_norm_le
    exact ⟨b,hb,fun x => by
      simpa only [Real.norm_eq_abs] using h _ (mem_image_of_mem _ (mem_univ x))⟩
  choose b hb hBound using hi
  refine ⟨∑ i, b i,Finset.sum_nonneg (fun i _ => (hb i).le),fun i x => ?_⟩
  exact (hBound i x).trans (Finset.single_le_sum (fun j _ => (hb j).le) (Finset.mem_univ i))

theorem exists_matchedProfile_reference_bounds (r : Cell → ℝ)
    (hr : SmoothPeriodicScalar (fun x => (r x : ℂ))) :
    ∃ B ≥ 0, MatchedProfileCloseness B r := by
  obtain ⟨A,hA,hAx⟩ := exists_axialDerivativesBounded_of_smooth hr 4
  obtain ⟨D,hD,hGrad⟩ := exists_common_abs_le (fun i => realCoordinateDeriv i r) (fun i =>
    Complex.continuous_re.comp (coordinate_realSmooth hr i).continuous)
  obtain ⟨H,hH,hHess⟩ := exists_common_abs_le
    (fun ij : Fin 3 × Fin 3 => realCoordinateDeriv ij.1 (realCoordinateDeriv ij.2 r))
    (fun ij => Complex.continuous_re.comp (coordinate_realSmooth (coordinate_realSmooth hr ij.2) ij.1).continuous)
  refine ⟨A+D+H,by positivity,fun k hk x => (hAx k hk x).trans ?_,fun i x => (hGrad i x).trans ?_,
    fun i j x => (hHess (i,j) x).trans ?_⟩ <;> linarith only [hA,hD,hH]

theorem MatchedProfileCloseness.of_sub {r s : Cell → ℝ} {B d : ℝ}
    (hr : SmoothPeriodicScalar (fun x => (r x : ℂ)))
    (hs : SmoothPeriodicScalar (fun x => (s x : ℂ)))
    (hB : MatchedProfileCloseness B s) (hd : MatchedProfileCloseness d (r-s)) :
    MatchedProfileCloseness (d+B) r := by
  have hDiff : SmoothPeriodicScalar (fun x => ((r-s) x : ℂ)) := by
    simp only [Pi.sub_apply,Complex.ofReal_sub]
    exact hr.sub hs
  have hsum : r-s+s = r := sub_add_cancel r s
  have hAx : AxialDerivativesBounded 4 (d+B) (r-s+s) := hd.1.add hB.1 hDiff hs
  rw [hsum] at hAx
  refine ⟨hAx,fun i x => ?_,fun i j x => ?_⟩
  · have h := hd.2.1 i x
    rw [coord_realDeriv_sub hr hs,Pi.sub_apply] at h
    have he : realCoordinateDeriv i r x =
        (realCoordinateDeriv i r x-realCoordinateDeriv i s x) + realCoordinateDeriv i s x := by ring
    rw [he]
    exact (abs_add_le _ _).trans (add_le_add h (hB.2.1 i x))
  · have h := hd.2.2 i j x
    rw [coord_realDeriv_sub hr hs j,
      coord_realDeriv_sub (coordinate_realSmooth hr j) (coordinate_realSmooth hs j) i,Pi.sub_apply] at h
    have he : realCoordinateDeriv i (realCoordinateDeriv j r) x =
        (realCoordinateDeriv i (realCoordinateDeriv j r) x-
          realCoordinateDeriv i (realCoordinateDeriv j s) x)+
          realCoordinateDeriv i (realCoordinateDeriv j s) x := by ring
    rw [he]
    exact (abs_add_le _ _).trans (add_le_add h (hB.2.2 i j x))

/-- The unit neighborhood of any fixed smooth reference admits one
common bound for the size and all derivatives used in the energy argument. -/
theorem exists_matchedProfile_neighborhood_caps (r : Cell → ℝ)
    (hr : SmoothPeriodicScalar (fun x => (r x : ℂ))) :
    ∃ B ≥ 1, ∀ (α : Cell → ℝ), SmoothPeriodicScalar (fun x => (α x : ℂ)) →
      MatchedProfileCloseness 1 (α-r) →
      (∀ x, |α x| ≤ B) ∧ MatchedProfileCloseness B α := by
  obtain ⟨B,hB,hrB⟩ := exists_matchedProfile_reference_bounds r hr
  refine ⟨1+B,le_add_of_nonneg_right hB,fun α hα hDiff => ?_⟩
  have h := MatchedProfileCloseness.of_sub hα hr hrB hDiff
  exact ⟨fun x => by simpa only [Function.iterate_zero,id_eq] using h.1 0 (by decide) x,h⟩

end PeriodicAcoustic.Class66
