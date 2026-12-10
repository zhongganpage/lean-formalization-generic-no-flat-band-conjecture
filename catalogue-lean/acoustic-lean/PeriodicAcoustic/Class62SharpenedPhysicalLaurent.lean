import PeriodicAcoustic.Class62HorizontalEdgeCosts

/-! Exact neighbor coefficients of the physical axial force and of one
oriented detuned crossing in the composed commutator. -/

noncomputable section

open UnitAddTorus
open scoped BigOperators ComplexConjugate InnerProductSpace

namespace PeriodicAcoustic.Class62

open Class59 Class65 Class49.AnalyticStrip

def horizontalRowAt (f : CellL2) (p : DetuningRow) : Horizontal :=
  horizontalFourierRow f p.1 p.2

def horizontalAxialLaurentTerm (f : CellL2) (t : DetuningRow × ℤ × GaussianRat) : Horizontal :=
  GaussianRat.toComplex t.2.2 • horizontalShift t.2.1 (horizontalRowAt f t.1)

private theorem sharpenedAxialHops_nodup : sharpenedAxialHops.Nodup := by decide +kernel

private theorem sharpenedAxialHops_toFinset : sharpenedAxialHops.toFinset = Finset.univ := by
  decide +kernel

theorem sharpenedAxialRow_apply (f : CellL2) (p : DetuningRow) :
    ((sharpenedAxialRow p).map (horizontalAxialLaurentTerm f)).sum =
      DetuningRegime.pointSeven.horizontalForce f p.1 p.2 := by
  unfold sharpenedAxialRow DetuningRegime.horizontalForce
  rw [List.map_map, ← List.sum_toFinset _ sharpenedAxialHops_nodup, sharpenedAxialHops_toFinset]
  apply Finset.sum_congr rfl
  intro a _
  have hMom (n : ℤ) : GaussianRat.toComplex (sharpenedAxialMomentum n) =
      DetuningRegime.pointSeven.normalizedAxialMomentum n := by
    rw [sharpenedAxialMomentum_toComplex]
    norm_num [DetuningRegime.normalizedAxialMomentum, DetuningRegime.theta]
  simp only [horizontalAxialLaurentTerm, Function.comp_apply, horizontalRowAt,
    DetuningRegime.horizontalHop, DetuningRegime.axialHopScalar, map_mul,
    hMom, sharpenedAxialCoefficient_toComplex]
  congr 1
  ring

theorem horizontalShift_inner_adjoint (h : ℤ) (U V : Horizontal) :
    inner ℂ (horizontalShift h U) V = inner ℂ U (horizontalShift (-h) V) := by
  rw [lp.inner_eq_tsum, lp.inner_eq_tsum]
  have he := (Equiv.addRight h).tsum_eq (fun m : ℤ => inner ℂ (horizontalShift h U m) (V m))
  change (∑' m : ℤ, inner ℂ (horizontalShift h U (m+h)) (V (m+h))) = _ at he
  simpa only [horizontalShift_apply, add_sub_cancel_right, sub_neg_eq_add] using he.symm

/-- A single horizontal Laurent coefficient with its output and input axial
and vertical labels and horizontal displacement. -/
abbrev HorizontalLaurentTerm := DetuningRow × DetuningRow × ℤ × GaussianRat

def horizontalLaurentPairing (f : CellL2) (t : HorizontalLaurentTerm) : ℂ :=
  inner ℂ (horizontalRowAt f t.1) (horizontalAxialLaurentTerm f t.2)

def orientedSharpenedTerms (i j : DetuningRow) (x : GaussianRat) : List HorizontalLaurentTerm :=
  (sharpenedAxialRow i).map (fun (p,h,a) => (p,j,-h,star a*x)) ++
    (sharpenedAxialRow j).map (fun (q,h,a) => (i,q,h,-(x*a)))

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

theorem orientedSharpenedTerms_pairing_eq (f : CellL2) (i j : DetuningRow) (x : GaussianRat) :
    ((orientedSharpenedTerms i j x).map (horizontalLaurentPairing f)).sum =
      inner ℂ (DetuningRegime.pointSeven.horizontalForce f i.1 i.2)
        (GaussianRat.toComplex x • horizontalRowAt f j) -
      inner ℂ (horizontalRowAt f i)
        (GaussianRat.toComplex x • DetuningRegime.pointSeven.horizontalForce f j.1 j.2) := by
  have hFirst :
      (((sharpenedAxialRow i).map (fun (p,h,a) => ((p,j,-h,star a*x) : HorizontalLaurentTerm))).map
        (horizontalLaurentPairing f)).sum =
        inner ℂ (DetuningRegime.pointSeven.horizontalForce f i.1 i.2)
          (GaussianRat.toComplex x • horizontalRowAt f j) := by
    rw [← sharpenedAxialRow_apply, inner_listSum_left, List.map_map, List.map_map]
    congr 1
    apply List.map_congr_left
    rintro ⟨p,h,a⟩ _
    exact orientedAdjointTerm_pairing f j x (p,h,a)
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
      (((sharpenedAxialRow j).map (fun (q,h,a) => ((i,q,h,-(x*a)) : HorizontalLaurentTerm))).map
        (horizontalLaurentPairing f)).sum =
        -inner ℂ (horizontalRowAt f i)
          (GaussianRat.toComplex x • DetuningRegime.pointSeven.horizontalForce f j.1 j.2) := by
    rw [← sharpenedAxialRow_apply, ← hNegativeSum, List.map_map]
    congr 1
    apply List.map_congr_left
    rintro ⟨p,h,a⟩ _
    exact orientedRightTerm_pairing f i x (p,h,a)
  unfold orientedSharpenedTerms
  rw [List.map_append, List.sum_append, hFirst, hSecond, sub_eq_add_neg]

/-- Before rounding, the oriented coefficient list is the actual high-row
commutator with its sign fixed by the physical row equation. -/
theorem sharpenedOrientedPairing_eq_neg_secondCenter_re {e β : ℝ}
    (u : formGraph 0) (hu : normalizedPencil e (zeroVerticalPhase β) u = 0)
    (n r : ℤ) (hn : -1 ≤ n ∧ n ≤ 2) :
    let f := formGraphValue 0 u
    (((orientedSharpenedTerms (n,r) (n-2,r-1) (sharpenedCrossingEntry n r)).map
      (horizontalLaurentPairing f)).sum).re = -(horizontalSecondCenterPairing f n r).re := by
  dsimp only
  rw [orientedSharpenedTerms_pairing_eq, sharpenedCrossingEntry_toComplex_exact n r hn,
    horizontalSecondCenterPairing_eq_force u hu n r]
  simp only [horizontalRowAt, Complex.sub_re]
  have hsym (U V : Horizontal) : (inner ℂ U V).re = (inner ℂ V U).re := by
    rw [← inner_conj_symm (𝕜 := ℂ) U V, Complex.conj_re]
  rw [hsym (DetuningRegime.pointSeven.horizontalForce (formGraphValue 0 u) n r), hsym
    (horizontalFourierRow (formGraphValue 0 u) n r)]
  ring

end PeriodicAcoustic.Class62

