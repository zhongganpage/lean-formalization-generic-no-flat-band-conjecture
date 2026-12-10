import PeriodicAcoustic.Class65VerticalLaurentGrouping
import PeriodicAcoustic.Class65RoundedPhysicalEdges

/-! Exact infinite Class 65 Laurent commutator regrouping over the two
removed crossing chains and all physical horizontal modes. -/

noncomputable section

open UnitAddTorus
open scoped BigOperators ComplexConjugate InnerProductSpace

namespace PeriodicAcoustic.Class65

open Class59 Class62 Class49.AnalyticStrip

/-- A crossing has two axial labels, two directions, two product terms,
and one of the stored finitely many material frequencies. -/
abbrev HighLaurentSlot := Fin 2 × Bool × Bool × AxialHop

def slotEndpoints (slot : HighLaurentSlot) (r : ℤ) : DetuningRow × DetuningRow :=
  let n : ℤ := slot.1.val
  if slot.2.1 then ((n-2,r-1),(n,r)) else ((n,r),(n-2,r-1))

def hopInputRow (i : DetuningRow) (a : AxialHop) : DetuningRow :=
  (i.1-axialHopLabel a 0,i.2-axialHopLabel a 2)

def highLaurentSlotKey (slot : HighLaurentSlot) (r : ℤ) : HorizontalLaurentKey :=
  let (i,j) := slotEndpoints slot r
  let a := slot.2.2.2
  if slot.2.2.1 then (i,hopInputRow j a,axialHopLabel a 1)
  else (hopInputRow i a,j,-axialHopLabel a 1)

theorem highLaurentSlotKey_translate (slot : HighLaurentSlot) (r : ℤ) :
    highLaurentSlotKey slot r =
      let k := highLaurentSlotKey slot 0
      ((k.1.1,r+k.1.2),(k.2.1.1,r+k.2.1.2),k.2.2) := by
  obtain ⟨n,d,b,a⟩ := slot
  cases d <;> cases b <;> simp [highLaurentSlotKey, slotEndpoints, hopInputRow] <;> omega

theorem highLaurentSlotKey_outputVert (slot : HighLaurentSlot) (r : ℤ) :
    (highLaurentSlotKey slot r).1.2 = r+(highLaurentSlotKey slot 0).1.2 := by
  exact congrArg (fun k : HorizontalLaurentKey => k.1.2) (highLaurentSlotKey_translate slot r)

namespace DetuningRegime

def detunedCrossingGaussian (p : DetuningRegime) (r : ℤ) : GaussianRat :=
  if r.natAbs ≤ p.strip ∧ (r-1).natAbs ≤ p.strip then 0 else p.crossingEntry r

def axialHopGaussian (p : DetuningRegime) (n : ℤ) (a : AxialHop) : GaussianRat :=
  p.axialMomentum n*p.axialMomentum (n-axialHopLabel a 0)*sharpenedAxialCoefficient a

def highLaurentSlotCoefficient (p : DetuningRegime) (slot : HighLaurentSlot) (r : ℤ) : GaussianRat :=
  let (i,j) := slotEndpoints slot 0
  let a := slot.2.2.2
  let x := p.detunedCrossingGaussian r
  let x := if slot.2.1 then -star x else x
  if slot.2.2.1 then -(x*p.axialHopGaussian j.1 a) else star (p.axialHopGaussian i.1 a)*x

def highLaurentSlotPairing (p : DetuningRegime) (f : CellL2) (slot : HighLaurentSlot) (r : ℤ) : ℂ :=
  GaussianRat.toComplex (p.highLaurentSlotCoefficient slot r)*
    horizontalLaurentUnitPairing f (highLaurentSlotKey slot r)

def fullHighLaurentCoefficient (p : DetuningRegime) (k : HorizontalLaurentKey) : GaussianRat :=
  combinedVerticalCoefficient highLaurentSlotKey p.highLaurentSlotCoefficient
    (fun k => k.1.2) (fun slot => (highLaurentSlotKey slot 0).1.2) k

private theorem norm_detunedCrossingGaussian_le (p : DetuningRegime) (r : ℤ) :
    ‖GaussianRat.toComplex (p.detunedCrossingGaussian r)‖ ≤ (p.removedCrossing : ℝ) := by
  unfold detunedCrossingGaussian
  split
  · simpa using p.removedCrossing_pos.le
  · rw [p.norm_crossingEntry]
    have h : (1 : ℤ) ≤ |2*r-1| := by
      by_cases hr : 1 ≤ r
      · rw [abs_of_nonneg (by omega)]; omega
      · rw [abs_of_nonpos (by omega)]; omega
    have h' : (1 : ℝ) ≤ |2*(r : ℝ)-1| := by exact_mod_cast h
    exact div_le_self p.removedCrossing_pos.le h'

private theorem norm_highLaurentSlotCoefficient_bounded (p : DetuningRegime) (slot : HighLaurentSlot) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ r : ℤ, ‖GaussianRat.toComplex (p.highLaurentSlotCoefficient slot r)‖ ≤ C := by
  let j := if slot.2.2.1 then (slotEndpoints slot 0).2.1 else (slotEndpoints slot 0).1.1
  let a := p.axialHopGaussian j slot.2.2.2
  refine ⟨‖GaussianRat.toComplex a‖*(p.removedCrossing : ℝ),
    mul_nonneg (norm_nonneg _) p.removedCrossing_pos.le, ?_⟩
  intro r
  let x := if slot.2.1 then -star (p.detunedCrossingGaussian r) else p.detunedCrossingGaussian r
  have hx : ‖GaussianRat.toComplex x‖ ≤ (p.removedCrossing : ℝ) := by
    by_cases hr : slot.2.1 = true
    · simpa only [x, hr, ite_true, map_neg, GaussianRat.toComplex_star, norm_neg, Complex.norm_conj]
        using p.norm_detunedCrossingGaussian_le r
    · simpa only [x, hr, Bool.false_eq_true, ite_false] using p.norm_detunedCrossingGaussian_le r
  change ‖GaussianRat.toComplex (if slot.2.2.1 then
      -(x*p.axialHopGaussian (slotEndpoints slot 0).2.1 slot.2.2.2)
    else star (p.axialHopGaussian (slotEndpoints slot 0).1.1 slot.2.2.2)*x)‖ ≤ _
  split
  · rename_i h
    rw [show p.axialHopGaussian (slotEndpoints slot 0).2.1 slot.2.2.2 = a by simp [a,j,h],
      map_neg, map_mul, norm_neg, norm_mul, mul_comm]
    exact mul_le_mul_of_nonneg_left hx (norm_nonneg _)
  · rename_i h
    rw [show p.axialHopGaussian (slotEndpoints slot 0).1.1 slot.2.2.2 = a by simp [a,j,h],
      map_mul, GaussianRat.toComplex_star, norm_mul, Complex.norm_conj]
    exact mul_le_mul_of_nonneg_left hx (norm_nonneg _)

theorem summable_norm_highLaurentSlotPairing (p : DetuningRegime) (f : CellL2) (slot : HighLaurentSlot) :
    Summable (fun r => ‖p.highLaurentSlotPairing f slot r‖) := by
  obtain ⟨C,hC,hc⟩ := p.norm_highLaurentSlotCoefficient_bounded slot
  let k := highLaurentSlotKey slot 0
  let c (r : ℤ) := GaussianRat.toComplex (p.highLaurentSlotCoefficient slot r)
  let w (r : ℤ) := c (r-k.1.2)
  have h := summable_norm_horizontalVerticalPairing f k.1.1 k.2.1.1 k.2.2 (k.1.2-k.2.1.2)
    w hC (fun r => hc (r-k.1.2))
  have h' := h.comp_injective (Equiv.addRight k.1.2).injective
  refine h'.congr ?_
  intro r
  simp only [Function.comp_def]
  change ‖inner ℂ (horizontalFourierRow f k.1.1 (r+k.1.2))
    (w (r+k.1.2) • horizontalShift k.2.2
      (horizontalFourierRow f k.2.1.1 ((r+k.1.2)-(k.1.2-k.2.1.2))))‖ = _
  rw [show (r+k.1.2)-(k.1.2-k.2.1.2) = r+k.2.1.2 by omega]
  simp only [w,add_sub_cancel_right, highLaurentSlotPairing, highLaurentSlotKey_translate slot r,
    ← show highLaurentSlotKey slot 0 = k from rfl, horizontalLaurentUnitPairing,
    horizontalRowAt, inner_smul_right, c]

theorem summable_highLaurentSlotPairings (p : DetuningRegime) (f : CellL2) :
    Summable (fun a : HighLaurentSlot × ℤ => p.highLaurentSlotPairing f a.1 a.2) := by
  apply Summable.of_norm
  exact (summable_prod_of_nonneg (fun a => norm_nonneg (p.highLaurentSlotPairing f a.1 a.2))).mpr
    ⟨p.summable_norm_highLaurentSlotPairing f, summable_of_hasFiniteSupport (Set.toFinite _)⟩

/-- The entire physical high Laurent series combines all matching
horizontal coefficients on the actual infinite Fourier lattice. -/
theorem tsum_highLaurentSlotPairing_eq_combined (p : DetuningRegime) (f : CellL2) :
    (∑' k, GaussianRat.toComplex (p.fullHighLaurentCoefficient k)*horizontalLaurentUnitPairing f k) =
      ∑' a : HighLaurentSlot × ℤ, p.highLaurentSlotPairing f a.1 a.2 :=
  tsum_verticalLaurent_eq_combined highLaurentSlotKey p.highLaurentSlotCoefficient
    (fun k => k.1.2) (fun slot => (highLaurentSlotKey slot 0).1.2) highLaurentSlotKey_outputVert
    (horizontalLaurentUnitPairing f) (p.summable_highLaurentSlotPairings f)

end DetuningRegime
end PeriodicAcoustic.Class65
