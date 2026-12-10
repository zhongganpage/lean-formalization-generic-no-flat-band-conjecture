import PeriodicAcoustic.Class62SharpenedHighEdgeSum
import PeriodicAcoustic.Class65HorizontalVerticalSummability
import PeriodicAcoustic.Class65VerticalLaurentGrouping

/-! Exact combination of all sharpened Class 62 high Laurent coefficients
on the infinite axial and vertical row lattice. -/

noncomputable section

open UnitAddTorus
open scoped BigOperators ComplexConjugate InnerProductSpace

namespace PeriodicAcoustic.Class62

open Class59 Class65 Class49.AnalyticStrip

/-- The four crossing heights, the two orientations and products, and
one material frequency. -/
abbrev HighLaurentSlot := Fin 4 × Bool × Bool × AxialHop

def highLaurentTop (n : Fin 4) : ℤ := (n.val : ℤ)-1

def highSlotEndpoints (slot : HighLaurentSlot) (r : ℤ) : DetuningRow × DetuningRow :=
  let n := highLaurentTop slot.1
  if slot.2.1 then ((n-2,r-1),(n,r)) else ((n,r),(n-2,r-1))

def highSlotHopInput (i : DetuningRow) (a : AxialHop) : DetuningRow :=
  (i.1-axialHopLabel a 0,i.2-axialHopLabel a 2)

def highSlotKey (slot : HighLaurentSlot) (r : ℤ) : HorizontalLaurentKey :=
  let (i,j) := highSlotEndpoints slot r
  let a := slot.2.2.2
  if slot.2.2.1 then (i,highSlotHopInput j a,axialHopLabel a 1)
  else (highSlotHopInput i a,j,-axialHopLabel a 1)

theorem highSlotKey_translate (slot : HighLaurentSlot) (r : ℤ) :
    highSlotKey slot r =
      let k := highSlotKey slot 0
      ((k.1.1,r+k.1.2),(k.2.1.1,r+k.2.1.2),k.2.2) := by
  obtain ⟨n,d,b,a⟩ := slot
  cases d <;> cases b <;> simp [highSlotKey, highSlotEndpoints, highSlotHopInput] <;> omega

theorem highSlotKey_outputVert (slot : HighLaurentSlot) (r : ℤ) :
    (highSlotKey slot r).1.2 = r+(highSlotKey slot 0).1.2 :=
  congrArg (fun k : HorizontalLaurentKey => k.1.2) (highSlotKey_translate slot r)

def detunedSecondCenterGaussian (strip : ℕ) (n r : ℤ) : GaussianRat :=
  if r.natAbs ≤ strip ∧ (r-1).natAbs ≤ strip then 0 else sharpenedCrossingEntry n r

def sharpenedAxialHopGaussian (n : ℤ) (a : AxialHop) : GaussianRat :=
  sharpenedAxialMomentum n * sharpenedAxialMomentum (n-axialHopLabel a 0) * sharpenedAxialCoefficient a

def highSlotCoefficient (strip : ℕ) (slot : HighLaurentSlot) (r : ℤ) : GaussianRat :=
  let (i,j) := highSlotEndpoints slot 0
  let a := slot.2.2.2
  let x := detunedSecondCenterGaussian strip (highLaurentTop slot.1) r
  let x := if slot.2.1 then -star x else x
  if slot.2.2.1 then -(x*sharpenedAxialHopGaussian j.1 a)
  else star (sharpenedAxialHopGaussian i.1 a)*x

def highSlotPairing (strip : ℕ) (f : CellL2) (slot : HighLaurentSlot) (r : ℤ) : ℂ :=
  GaussianRat.toComplex (highSlotCoefficient strip slot r) *
    horizontalLaurentUnitPairing f (highSlotKey slot r)

def fullHighCoefficient (strip : ℕ) (k : HorizontalLaurentKey) : GaussianRat :=
  combinedVerticalCoefficient highSlotKey (highSlotCoefficient strip)
    (fun k => k.1.2) (fun slot => (highSlotKey slot 0).1.2) k

theorem highLaurentTop_mem (n : Fin 4) : -1 ≤ highLaurentTop n ∧ highLaurentTop n ≤ 2 := by
  have h := n.isLt
  unfold highLaurentTop
  omega

private theorem norm_detunedSecondCenterGaussian_le (strip : ℕ) (n r : ℤ)
    (hn : -1 ≤ n ∧ n ≤ 2) : ‖GaussianRat.toComplex (detunedSecondCenterGaussian strip n r)‖ ≤ 2 := by
  unfold detunedSecondCenterGaussian
  split
  · simp
  · rw [sharpenedCrossingEntry_toComplex_exact n r hn, norm_div, Complex.norm_real, Real.norm_eq_abs]
    have h : (1 : ℤ) ≤ |2*r-1| := by
      by_cases hr : 0 ≤ 2*r-1
      · rw [abs_of_nonneg hr]
        omega
      · rw [abs_of_nonpos (by omega : 2*r-1 ≤ 0)]
        omega
    have h' : (1 : ℝ) ≤ |2*(r : ℝ)-1| := by exact_mod_cast h
    refine (div_le_self (norm_nonneg _) h').trans ?_
    rw [secondCenterShiftCoefficient_norm]
    split
    · norm_num
    · split <;> norm_num

theorem norm_highSlotCoefficient_bounded (strip : ℕ) (slot : HighLaurentSlot) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ r, ‖GaussianRat.toComplex (highSlotCoefficient strip slot r)‖ ≤ C := by
  let i := (highSlotEndpoints slot 0).1
  let j := (highSlotEndpoints slot 0).2
  let a := slot.2.2.2
  let x (r : ℤ) :=
    let z := detunedSecondCenterGaussian strip (highLaurentTop slot.1) r
    if slot.2.1 then -star z else z
  have hx (r : ℤ) : ‖GaussianRat.toComplex (x r)‖ ≤ 2 := by
    have hz := norm_detunedSecondCenterGaussian_le strip (highLaurentTop slot.1) r
      (highLaurentTop_mem slot.1)
    unfold x
    split
    · simpa only [map_neg, GaussianRat.toComplex_star, norm_neg, Complex.norm_conj] using hz
    · exact hz
  let C : ℝ := if slot.2.2.1 then 2*‖GaussianRat.toComplex (sharpenedAxialHopGaussian j.1 a)‖
    else ‖GaussianRat.toComplex (sharpenedAxialHopGaussian i.1 a)‖*2
  refine ⟨C, by unfold C; split <;> positivity, ?_⟩
  intro r
  change ‖GaussianRat.toComplex (if slot.2.2.1 then -(x r*sharpenedAxialHopGaussian j.1 a)
    else star (sharpenedAxialHopGaussian i.1 a)*x r)‖ ≤ C
  unfold C
  by_cases hb : slot.2.2.1 = true
  · simp only [ite_eq_left hb, map_neg, map_mul, norm_neg, norm_mul]
    exact mul_le_mul_of_nonneg_right (hx r) (norm_nonneg _)
  · simp only [ite_eq_right hb, map_mul, GaussianRat.toComplex_star, norm_mul, Complex.norm_conj]
    exact mul_le_mul_of_nonneg_left (hx r) (norm_nonneg _)

theorem summable_norm_highSlotPairing (strip : ℕ) (f : CellL2) (slot : HighLaurentSlot) :
    Summable (fun r => ‖highSlotPairing strip f slot r‖) := by
  obtain ⟨C,hC,hc⟩ := norm_highSlotCoefficient_bounded strip slot
  let k := highSlotKey slot 0
  let c (r : ℤ) := GaussianRat.toComplex (highSlotCoefficient strip slot r)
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
  simp only [w, add_sub_cancel_right, highSlotPairing, highSlotKey_translate slot r,
    ← show highSlotKey slot 0 = k from rfl, horizontalLaurentUnitPairing, horizontalRowAt, inner_smul_right, c]

theorem summable_norm_highSlotPairings (strip : ℕ) (f : CellL2) :
    Summable (fun a : HighLaurentSlot × ℤ => ‖highSlotPairing strip f a.1 a.2‖) :=
  (summable_prod_of_nonneg (fun _ => norm_nonneg _)).mpr
    ⟨summable_norm_highSlotPairing strip f, summable_of_hasFiniteSupport (Set.toFinite _)⟩

theorem summable_highSlotPairings (strip : ℕ) (f : CellL2) :
    Summable (fun a : HighLaurentSlot × ℤ => highSlotPairing strip f a.1 a.2) :=
  (summable_norm_highSlotPairings strip f).of_norm

/-- All matching Laurent terms combine on the entire infinite lattice. -/
theorem tsum_highSlotPairing_eq_combined (strip : ℕ) (f : CellL2) :
    (∑' k, GaussianRat.toComplex (fullHighCoefficient strip k)*horizontalLaurentUnitPairing f k) =
      ∑' a : HighLaurentSlot × ℤ, highSlotPairing strip f a.1 a.2 :=
  tsum_verticalLaurent_eq_combined highSlotKey (highSlotCoefficient strip)
    (fun k => k.1.2) (fun slot => (highSlotKey slot 0).1.2) highSlotKey_outputVert
    (horizontalLaurentUnitPairing f) (summable_highSlotPairings strip f)

end PeriodicAcoustic.Class62

