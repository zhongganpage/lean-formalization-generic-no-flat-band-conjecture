import PeriodicAcoustic.Class62CombinedLaurentBound
import PeriodicAcoustic.Class65HighCrossingPairing
import PeriodicAcoustic.Class65RemovedCenterHorizontal

/-! The exact oriented Class 65 Gaussian Laurent terms represent the
actual high crossing error, before repeated frequencies are combined. -/

noncomputable section

open UnitAddTorus
open scoped BigOperators ComplexConjugate InnerProductSpace

namespace PeriodicAcoustic.Class65.DetuningRegime

open Class59 Class62 Class49.AnalyticStrip

private theorem sharpenedAxialHops_nodup : sharpenedAxialHops.Nodup := by decide +kernel

private theorem sharpenedAxialHops_toFinset : sharpenedAxialHops.toFinset = Finset.univ := by
  decide +kernel

theorem axialRow_apply (p : DetuningRegime) (f : CellL2) (i : DetuningRow) :
    ((p.axialRow i).map (horizontalAxialLaurentTerm f)).sum = p.horizontalForce f i.1 i.2 := by
  unfold axialRow horizontalForce
  rw [List.map_map, ← List.sum_toFinset _ sharpenedAxialHops_nodup, sharpenedAxialHops_toFinset]
  apply Finset.sum_congr rfl
  intro a _
  simp only [horizontalAxialLaurentTerm, Function.comp_apply, horizontalRowAt,
    horizontalHop, axialHopScalar, map_mul, p.axialMomentum_toComplex, sharpenedAxialCoefficient_toComplex]
  congr 1
  ring

def orientedHighTerms (p : DetuningRegime) (i j : DetuningRow) (x : GaussianRat) :
    List HorizontalLaurentTerm :=
  (p.axialRow i).map (fun (k,h,a) => (k,j,-h,star a*x)) ++
    (p.axialRow j).map (fun (k,h,a) => (i,k,h,-(x*a)))

private theorem inner_listSum_left (xs : List Horizontal) (v : Horizontal) :
    inner ℂ xs.sum v = (xs.map (fun u => inner ℂ u v)).sum := by
  induction xs with
  | nil => simp
  | cons a xs ih => simp only [List.sum_cons, List.map_cons, inner_add_left, ih]

private theorem inner_listSum_right (v : Horizontal) (xs : List Horizontal) :
    inner ℂ v xs.sum = (xs.map (fun u => inner ℂ v u)).sum := by
  induction xs with
  | nil => simp
  | cons a xs ih => simp only [List.sum_cons, List.map_cons, inner_add_right, ih]

private theorem orientedAdjointTerm_pairing (f : CellL2) (j : DetuningRow) (x : GaussianRat)
    (t : DetuningRow × ℤ × GaussianRat) :
    horizontalLaurentPairing f (t.1,j,-t.2.1,star t.2.2*x) =
      inner ℂ (horizontalAxialLaurentTerm f t) (GaussianRat.toComplex x • horizontalRowAt f j) := by
  simp only [horizontalLaurentPairing, horizontalAxialLaurentTerm, map_mul,
    GaussianRat.toComplex_star, inner_smul_left, inner_smul_right, horizontalShift_inner_adjoint]
  ring

private theorem orientedRightTerm_pairing (f : CellL2) (i : DetuningRow) (x : GaussianRat)
    (t : DetuningRow × ℤ × GaussianRat) :
    horizontalLaurentPairing f (i,t.1,t.2.1,-(x*t.2.2)) =
      -inner ℂ (horizontalRowAt f i) (GaussianRat.toComplex x • horizontalAxialLaurentTerm f t) := by
  simp only [horizontalLaurentPairing, horizontalAxialLaurentTerm, map_neg, map_mul,
    neg_smul, mul_smul, inner_neg_right]

/-- Summing the exact Gaussian terms gives the two oriented physical
commutator pairings, for arbitrary horizontal rows. -/
theorem orientedHighTerms_pairing_eq (p : DetuningRegime) (f : CellL2) (i j : DetuningRow)
    (x : GaussianRat) :
    ((p.orientedHighTerms i j x).map (horizontalLaurentPairing f)).sum =
      inner ℂ (p.horizontalForce f i.1 i.2)
        (GaussianRat.toComplex x • horizontalRowAt f j) -
      inner ℂ (horizontalRowAt f i)
        (GaussianRat.toComplex x • p.horizontalForce f j.1 j.2) := by
  have hFirst :
      (((p.axialRow i).map (fun (k,h,a) => ((k,j,-h,star a*x) : HorizontalLaurentTerm))).map
        (horizontalLaurentPairing f)).sum =
        inner ℂ (p.horizontalForce f i.1 i.2)
          (GaussianRat.toComplex x • horizontalRowAt f j) := by
    rw [← p.axialRow_apply, inner_listSum_left, List.map_map, List.map_map]
    congr 1
    apply List.map_congr_left
    rintro ⟨k,h,a⟩ _
    exact orientedAdjointTerm_pairing f j x (k,h,a)
  have hNegativeSum (L : List (DetuningRow × ℤ × GaussianRat)) :
      (L.map (fun t => -inner ℂ (horizontalRowAt f i)
        (GaussianRat.toComplex x • horizontalAxialLaurentTerm f t))).sum =
        -inner ℂ (horizontalRowAt f i)
          (GaussianRat.toComplex x • (L.map (horizontalAxialLaurentTerm f)).sum) := by
    induction L with
    | nil => simp
    | cons a L ih =>
      simp only [List.map_cons, List.sum_cons, smul_add, inner_add_right, ih]
      abel
  have hSecond :
      (((p.axialRow j).map (fun (k,h,a) => ((i,k,h,-(x*a)) : HorizontalLaurentTerm))).map
        (horizontalLaurentPairing f)).sum =
        -inner ℂ (horizontalRowAt f i)
          (GaussianRat.toComplex x • p.horizontalForce f j.1 j.2) := by
    rw [← p.axialRow_apply, ← hNegativeSum, List.map_map]
    congr 1
    apply List.map_congr_left
    rintro ⟨k,h,a⟩ _
    exact orientedRightTerm_pairing f i x (k,h,a)
  unfold orientedHighTerms
  rw [List.map_append, List.sum_append, hFirst, hSecond, sub_eq_add_neg]

theorem reverseOrientedHighTerms_pairing_eq_conj (p : DetuningRegime) (f : CellL2)
    (i j : DetuningRow) (x : GaussianRat) :
    ((p.orientedHighTerms j i (-star x)).map (horizontalLaurentPairing f)).sum =
      conj ((p.orientedHighTerms i j x).map (horizontalLaurentPairing f)).sum := by
  rw [p.orientedHighTerms_pairing_eq, p.orientedHighTerms_pairing_eq]
  simp only [map_neg, GaussianRat.toComplex_star, inner_smul_right, map_sub, map_mul, inner_conj_symm]
  ring

def horizontalOppositePairing (p : DetuningRegime) (f : CellL2) (n r : ℤ) : ℂ :=
  inner ℂ (horizontalFourierRow f n r)
    (p.oppositeShiftCoefficient n • horizontalFourierRow f (n-2) (r-1))

/-- On a physical kernel, one exact oriented term list is the negative
of one real signed removed crossing contribution. -/
theorem orientedHighTerms_pairing_re_negative (p : DetuningRegime) (β e : ℝ)
    (u : formGraph 0) (hu : p.normalizedPencil e (zeroVerticalPhase β) u = 0)
    (n r : ℤ) (hn : n = 0 ∨ n = 1) :
    let f := formGraphValue 0 u
    (((p.orientedHighTerms (n,r) (n-2,r-1) (p.crossingEntry r)).map
      (horizontalLaurentPairing f)).sum).re = -(p.horizontalOppositePairing f n r).re := by
  dsimp only
  rw [p.orientedHighTerms_pairing_eq]
  have h := congrArg Complex.re (p.highCrossing_pairing_eq_kernelForce β e u hu n r)
  have hs (U V : Horizontal) : (inner ℂ U V).re = (inner ℂ V U).re := by
    rw [← inner_conj_symm (𝕜 := ℂ) U V, Complex.conj_re]
  simp only [horizontalRowAt, horizontalOppositePairing, oppositeShiftCoefficient, hn, ite_true, Complex.sub_re]
  rw [hs (horizontalFourierRow (formGraphValue 0 u) n r)]
  rw [Complex.sub_re] at h
  rw [hs (p.horizontalForce (formGraphValue 0 u) n r), hs (horizontalFourierRow (formGraphValue 0 u) n r)]
  linarith only [h]

def highEdgeTerms (p : DetuningRegime) (n r : ℤ) : List HorizontalLaurentTerm :=
  let i : DetuningRow := (n,r)
  let j : DetuningRow := (n-2,r-1)
  let x := p.crossingEntry r
  p.orientedHighTerms i j x ++ p.orientedHighTerms j i (-star x)

theorem highEdgeTerms_pairing_re (p : DetuningRegime) (β e : ℝ)
    (u : formGraph 0) (hu : p.normalizedPencil e (zeroVerticalPhase β) u = 0)
    (n r : ℤ) (hn : n = 0 ∨ n = 1) :
    let f := formGraphValue 0 u
    (((p.highEdgeTerms n r).map (horizontalLaurentPairing f)).sum).re =
      -2*(p.horizontalOppositePairing f n r).re := by
  unfold highEdgeTerms
  simp only [List.map_append, List.sum_append, Complex.add_re,
    p.reverseOrientedHighTerms_pairing_eq_conj, Complex.conj_re, p.orientedHighTerms_pairing_re_negative β e u hu n r hn]
  ring

theorem highEdgeTerms_flatMap_pairing_re (p : DetuningRegime) (β e : ℝ)
    (u : formGraph 0) (hu : p.normalizedPencil e (zeroVerticalPhase β) u = 0)
    (E : List DetuningRow) (hE : ∀ i ∈ E, i.1 = 0 ∨ i.1 = 1) :
    let f := formGraphValue 0 u
    (((E.flatMap (fun i => p.highEdgeTerms i.1 i.2)).map (horizontalLaurentPairing f)).sum).re =
      -2*(E.map (fun i => (p.horizontalOppositePairing f i.1 i.2).re)).sum := by
  induction E with
  | nil => simp
  | cons i E ih =>
    have hi := hE i (by simp)
    have htail : ∀ j ∈ E, j.1 = 0 ∨ j.1 = 1 := fun j hj => hE j (by simp [hj])
    simp only [List.flatMap_cons, List.map_append, List.sum_append, Complex.add_re,
      List.map_cons, List.sum_cons, p.highEdgeTerms_pairing_re β e u hu i.1 i.2 hi, ih htail]
    ring

/-- All repeated Laurent coefficients in the finite set of actual high
crossings are combined before any rounding, at either height. -/
theorem abs_highEdgeSum_le_rounded (p : DetuningRegime) (β e : ℝ)
    (u : formGraph 0) (hu : p.normalizedPencil e (zeroVerticalPhase β) u = 0)
    (E : List DetuningRow) (hE : ∀ i ∈ E, i.1 = 0 ∨ i.1 = 1) :
    let f := formGraphValue 0 u
    let L := E.flatMap (fun i => p.highEdgeTerms i.1 i.2)
    let K := (L.map horizontalLaurentKey).toFinset
    |-2*(E.map (fun i => (p.horizontalOppositePairing f i.1 i.2).re)).sum| ≤
      ∑ k ∈ K, ((sharpenedRoundedModulus (combinedLaurentCoefficient L k) : ℝ)/100000000)*
        ‖horizontalRowAt f k.1‖*‖horizontalRowAt f k.2.1‖ := by
  dsimp only
  rw [← p.highEdgeTerms_flatMap_pairing_re β e u hu E hE]
  apply abs_horizontalLaurentPairing_sum_re_le_rounded
  intro t ht
  exact List.mem_toFinset.mpr (List.mem_map_of_mem ht)

end PeriodicAcoustic.Class65.DetuningRegime
