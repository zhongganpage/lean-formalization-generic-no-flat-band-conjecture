import PeriodicAcoustic.Class65FiniteTraceLower
import PeriodicAcoustic.Class65FiniteSignedIntegrals
import PeriodicAcoustic.Class59ReflectedSupport
import PeriodicAcoustic.Class37AxialBandDensity

/-! Full physical graph trace lower bound for the literal Class 65
pencil at both heights, with its two removed signed center couplings. -/

noncomputable section

open Filter MeasureTheory UnitAddTorus
open scoped BigOperators ComplexConjugate InnerProductSpace

namespace PeriodicAcoustic.Class65.DetuningRegime

open Class59 (TransversePhase rowAmplitude axialMaterialSlicePair outerLabel
  finiteReflectedAxialRows mem_finiteReflectedAxialRows retainedPositiveLabels
  exists_finiteReflectedAxialRows_superset axialSign)
open Class37

attribute [local instance] circleHaarMeasureSpace

def physicalTraceDiagonal (p : DetuningRegime) (f : CellL2) : ℝ :=
  ∑ s : Bool, ∑ n : Fin 5, p.diagonal n*‖axialL2Projection (outerLabel s n.val) f‖^2

theorem physicalTraceDiagonal_continuous (p : DetuningRegime) : Continuous p.physicalTraceDiagonal := by
  exact continuous_finsetSum _ (fun s _ => continuous_finsetSum _ (fun n _ =>
    continuous_const.mul ((axialL2Projection (outerLabel s n.val)).continuous.norm.pow 2)))

def physicalRemovedCenter (p : DetuningRegime) (u : formGraph 0) : ℝ :=
  2*((p.signedMomentumFactor 0 (-2)*axialMaterialSlicePair 0 (-2) u u).re+
      (p.signedMomentumFactor 1 (-1)*axialMaterialSlicePair 1 (-1) u u).re)

theorem signedAxialMaterialPair_continuous (p : DetuningRegime) (n m : ℤ) :
    Continuous (fun u : formGraph 0 => p.signedMomentumFactor n m*axialMaterialSlicePair n m u u) := by
  have hP (n k : ℤ) : Continuous (fun u : formGraph 0 =>
      inner ℂ (axialProjection n u) (p.normalizedPencil 0 0 (axialProjection k u))) :=
    (axialProjection n).continuous.inner ((p.normalizedPencil 0 0).continuous.comp (axialProjection k).continuous)
  simp_rw [← p.normalizedPencil_signed_projectedPair_eq 0 0 n m]
  exact ((continuous_const.mul (hP n m)).sub
    (continuous_const.mul (Complex.continuous_conj.comp (hP m n)))).div_const _

theorem physicalRemovedCenter_continuous (p : DetuningRegime) : Continuous p.physicalRemovedCenter := by
  exact continuous_const.mul ((Complex.continuous_re.comp (p.signedAxialMaterialPair_continuous 0 (-2))).add
    (Complex.continuous_re.comp (p.signedAxialMaterialPair_continuous 1 (-1))))

private theorem rowAmplitude_sq_integrable (n : ℤ) (f : CellL2) :
    Integrable (fun y : Class43.TransverseCell => ‖rowAmplitude f y n‖^2) volume := by
  simpa only [rowAmplitude, ← norm_sq_eq_re_inner (𝕜 := ℂ)] using
    (L2.integrable_inner (𝕜 := ℂ) (transverseSectorForcing n f) (transverseSectorForcing n f)).re

private theorem integral_rowAmplitude_sq (n : ℤ) (f : CellL2) :
    (∫ y : Class43.TransverseCell, ‖rowAmplitude f y n‖^2) = ‖axialL2Projection n f‖^2 := by
  rw [← norm_transverseSectorForcing, norm_sq_eq_re_inner (𝕜 := ℂ), L2.inner_def,
    ← integral_re (L2.integrable_inner _ _)]
  simp only [rowAmplitude, ← norm_sq_eq_re_inner (𝕜 := ℂ)]

private theorem traceDiagonal_eq_finSum (p : DetuningRegime) (u : ℤ → ℂ) :
    p.traceDiagonal u = ∑ s : Bool, ∑ n : Fin 5, p.diagonal n*‖u (outerLabel s n.val)‖^2 := by
  unfold traceDiagonal
  apply Finset.sum_congr rfl
  intro s _
  simp [halfTraceDiagonal, Fin.sum_univ_succ, add_assoc]

private theorem traceDiagonal_integrable (p : DetuningRegime) (f : CellL2) :
    Integrable (fun y : Class43.TransverseCell => p.traceDiagonal (rowAmplitude f y)) volume := by
  simp_rw [traceDiagonal_eq_finSum]
  exact integrable_finsetSum _ (fun s _ => integrable_finsetSum _ (fun n _ =>
    (rowAmplitude_sq_integrable (outerLabel s n.val) f).const_mul _))

private theorem integral_traceDiagonal (p : DetuningRegime) (f : CellL2) :
    (∫ y : Class43.TransverseCell, p.traceDiagonal (rowAmplitude f y)) = p.physicalTraceDiagonal f := by
  simp_rw [traceDiagonal_eq_finSum]
  rw [physicalTraceDiagonal, integral_finsetSum _ (fun s _ =>
    integrable_finsetSum _ (fun n _ => (rowAmplitude_sq_integrable (outerLabel s n.val) f).const_mul _))]
  apply Finset.sum_congr rfl
  intro s _
  rw [integral_finsetSum _ (fun n _ => (rowAmplitude_sq_integrable (outerLabel s n.val) f).const_mul _)]
  apply Finset.sum_congr rfl
  intro n _
  rw [integral_const_mul, integral_rowAmplitude_sq]

private theorem removedCenterForm_integrable (p : DetuningRegime) (f : CellL2) :
    Integrable (fun y : Class43.TransverseCell => p.removedCenterForm y (rowAmplitude f y)) volume := by
  exact ((p.physicalSignedIntegrand_entry_integrable f 0 (-2)).re.add
    (p.physicalSignedIntegrand_entry_integrable f 1 (-1)).re).const_mul 2

private theorem integral_centerPair (p : DetuningRegime) (u : formGraph 0) (n m : ℤ) :
    (∫ y : Class43.TransverseCell, p.centerPair y (rowAmplitude (formGraphValue 0 u) y) n m) =
      (p.signedMomentumFactor n m*axialMaterialSlicePair n m u u).re := by
  let f := formGraphValue 0 u
  change (∫ y : Class43.TransverseCell,
    RCLike.re (conj (rowAmplitude f y n)*p.signedAxialEntry y n m*rowAmplitude f y m)) = _
  rw [integral_re (p.physicalSignedIntegrand_entry_integrable f n m), axialMaterialSlicePair,
    ← integral_const_mul]
  rw [RCLike.re_eq_complex_re]
  apply congrArg Complex.re
  apply integral_congr_ae
  filter_upwards with y
  unfold signedAxialEntry rowAmplitude
  ring

theorem integral_removedCenterForm (p : DetuningRegime) (u : formGraph 0) :
    (∫ y : Class43.TransverseCell, p.removedCenterForm y (rowAmplitude (formGraphValue 0 u) y)) =
      p.physicalRemovedCenter u := by
  have hA : Integrable (fun y : Class43.TransverseCell =>
      p.centerPair y (rowAmplitude (formGraphValue 0 u) y) 0 (-2)) volume :=
    (p.physicalSignedIntegrand_entry_integrable (formGraphValue 0 u) 0 (-2)).re
  have hB : Integrable (fun y : Class43.TransverseCell =>
      p.centerPair y (rowAmplitude (formGraphValue 0 u) y) 1 (-1)) volume :=
    (p.physicalSignedIntegrand_entry_integrable (formGraphValue 0 u) 1 (-1)).re
  unfold removedCenterForm physicalRemovedCenter
  rw [integral_const_mul, integral_add hA hB,
    p.integral_centerPair, p.integral_centerPair]

private theorem finitePhysicalTraceLower (p : DetuningRegime) (e : ℝ) (β : TransversePhase)
    (u : formGraph 0) (depth : ℕ) (hd : 30 ≤ depth)
    (hu : AxialL2SupportedOn (finiteReflectedAxialRows (outerTracePanel depth) : Set ℤ)
      (formGraphValue 0 u)) :
    p.physicalTraceDiagonal (formGraphValue 0 u)+p.physicalRemovedCenter u ≤
      p.dividedSignedForm e β u := by
  let f := formGraphValue 0 u
  let J := finiteReflectedAxialRows (outerTracePanel depth)
  let d (y : Class43.TransverseCell) := p.traceDiagonal (rowAmplitude f y)
  let k (y : Class43.TransverseCell) := p.removedCenterForm y (rowAmplitude f y)
  let q (y : Class43.TransverseCell) :=
    ∑ n ∈ J, ∑ m ∈ J, conj (rowAmplitude f y n)*p.signedAxialEntry y n m*rowAmplitude f y m
  have hPoint (y : Class43.TransverseCell) : d y+k y ≤ (q y).re :=
    p.finiteSignedForm_ge_trace_add_removedCenter y (rowAmplitude f y) depth (fun _ => hd)
  have h := integral_mono_ae ((p.traceDiagonal_integrable f).add (p.removedCenterForm_integrable f))
    (p.physicalSignedIntegrand_integrable f J).re (Eventually.of_forall hPoint)
  change (∫ y, d y+k y) ≤ ∫ y, RCLike.re (q y) at h
  rw [integral_add (p.traceDiagonal_integrable f) (p.removedCenterForm_integrable f),
    integral_re (p.physicalSignedIntegrand_integrable f J)] at h
  change (∫ y, p.traceDiagonal (rowAmplitude f y))+
    (∫ y, p.removedCenterForm y (rowAmplitude (formGraphValue 0 u) y)) ≤ _ at h
  rw [p.integral_traceDiagonal, p.integral_removedCenterForm] at h
  rw [p.dividedSignedForm_eq_integral_finiteAxial e β J u hu]
  exact h

private theorem traceLower_on_any_support (p : DetuningRegime) (e : ℝ) (β : TransversePhase)
    (J : Finset ℤ) (u : formGraph 0)
    (hu : AxialL2SupportedOn (J : Set ℤ) (formGraphValue 0 u)) :
    p.physicalTraceDiagonal (formGraphValue 0 u)+p.physicalRemovedCenter u ≤ p.dividedSignedForm e β u := by
  obtain ⟨S,hS,_,hJ⟩ := exists_finiteReflectedAxialRows_superset J
  obtain ⟨depth,hd,hSub⟩ := exists_outerTracePanel_superset S hS
  have hLarge : J ⊆ finiteReflectedAxialRows (outerTracePanel depth) := by
    intro n hn
    obtain ⟨m,hm,s,he⟩ := (mem_finiteReflectedAxialRows S n).mp (hJ hn)
    exact (mem_finiteReflectedAxialRows _ n).mpr
      ⟨m,(Finset.insert_subset_insert 0 hSub) hm,s,he⟩
  exact p.finitePhysicalTraceLower e β u depth hd (fun n hn => hu n (fun hm => hn (hLarge hm)))

/-- The exact Class 65 trace lower bound on the full physical weak graph.
Only the two opposite-sign second-harmonic links are placed on the
error side of this comparison. -/
theorem physicalTraceDiagonal_add_removedCenter_le_dividedSignedForm (p : DetuningRegime)
    (e : ℝ) (β : TransversePhase) (u : formGraph 0) :
    p.physicalTraceDiagonal (formGraphValue 0 u)+p.physicalRemovedCenter u ≤ p.dividedSignedForm e β u := by
  have h := (p.physicalTraceDiagonal_continuous.comp (formGraphValue 0).continuous).add
    p.physicalRemovedCenter_continuous
  apply le_of_axialBandGraphProjection_le u h.continuousAt (p.dividedSignedForm_continuous e β).continuousAt
  intro K
  let J := Finset.Icc (-(K : ℤ)) (K : ℤ)
  apply p.traceLower_on_any_support e β J
  intro n hn
  rw [axialBandGraphProjection_value_coeff,
    ite_eq_right (fun hh => hn (Finset.mem_Icc.mpr (abs_le.mp hh)))]

/-- The physical trace and removed crossings of any exact kernel obey
the signed inequality with zero right-hand side. -/
theorem physicalTraceDiagonal_add_removedCenter_le_zero_of_kernel (p : DetuningRegime)
    (e : ℝ) (β : TransversePhase) (u : formGraph 0) (hu : p.normalizedPencil e β u = 0) :
    p.physicalTraceDiagonal (formGraphValue 0 u)+p.physicalRemovedCenter u ≤ 0 :=
  (p.physicalTraceDiagonal_add_removedCenter_le_dividedSignedForm e β u).trans_eq
    (p.dividedSignedForm_of_kernel e β u hu)

end PeriodicAcoustic.Class65.DetuningRegime
