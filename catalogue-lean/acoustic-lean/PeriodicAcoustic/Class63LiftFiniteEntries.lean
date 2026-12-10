import PeriodicAcoustic.Class63LiftStencil
import PeriodicAcoustic.Class63WindowGeometry
import PeriodicAcoustic.Class59LiteralPairCaps

/-! Finite compressions of the literal lift and the full boundary Gram
sum, with the physical transpose symmetry of the Fourier coefficients. -/

noncomputable section

open Matrix MeasureTheory UnitAddTorus
open scoped BigOperators ComplexConjugate Matrix

namespace PeriodicAcoustic.Class63

open Class59

attribute [local instance] circleHaarMeasureSpace
local instance : IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (IsProbabilityMeasure AddCircle.haarAddCircle)

/-- The rectangle containing every standalone or product frequency of V_Z. -/
def liftFrequencyBox : Finset TransverseIndex :=
  ((Finset.range 9).product (Finset.range 5)).image
    (fun p => ![(p.1 : ℤ)-4,(p.2 : ℤ)-2])

set_option maxHeartbeats 4000000 in
theorem liftedPotentialStencil_support (i j : LiftRow) (p : TransverseIndex × GaussianRat)
    (hp : p ∈ liftedPotentialStencil i j) : p.1 ∈ liftFrequencyBox := by
  have h : ∀ i j : LiftRow,
      (liftedPotentialStencil i j).all (fun p => decide (p.1 ∈ liftFrequencyBox)) = true := by
    decide +kernel
  exact of_decide_eq_true (List.all_eq_true.mp (h i j) p hp)

/-- Consolidate all contributions to the same lift coefficient. -/
def liftedPotentialCoefficient (q : TransverseIndex) (i j : LiftRow) : GaussianRat :=
  stencilCoefficient (liftedPotentialStencil i j) q

private theorem stencilCoefficient_eq_zero_outside (L : TransverseStencil) (q : TransverseIndex)
    (h : ∀ p ∈ L, p.1 ≠ q) : stencilCoefficient L q = 0 := by
  induction L with
  | nil => rfl
  | cons p L ih =>
    simp only [stencilCoefficient,List.map_cons,List.sum_cons,ite_eq_right (h p List.mem_cons_self),
      zero_add]
    exact ih (fun z hz => h z (List.mem_cons_of_mem _ hz))

theorem liftedPotentialCoefficient_zero_outside (q : TransverseIndex) (i j : LiftRow)
    (hq : q ∉ liftFrequencyBox) : liftedPotentialCoefficient q i j = 0 := by
  apply stencilCoefficient_eq_zero_outside
  intro p hp he
  exact hq (he ▸ liftedPotentialStencil_support i j p hp)

private theorem stencilCoefficient_star (L : TransverseStencil) (q : TransverseIndex) :
    stencilCoefficient (stencilStar L) q = star (stencilCoefficient L (-q)) := by
  induction L with
  | nil => simp [stencilCoefficient,stencilStar]
  | cons p L ih =>
    change (if -p.1 = q then star p.2 else 0)+stencilCoefficient (stencilStar L) q =
      star ((if p.1 = -q then p.2 else 0)+stencilCoefficient L (-q))
    by_cases h : p.1 = -q
    · simp [h,ih,star_add]
    · have hn : -p.1 ≠ q := fun he => h (neg_eq_iff_eq_neg.mp he)
      simp [h,hn,ih]

private theorem transverseCharacter_integral (q : TransverseIndex) :
    (∫ y : Class43.TransverseCell, mFourier q y) = if q = 0 then 1 else 0 := by
  have h := orthonormal_iff_ite.mp (orthonormal_mFourier (d := Fin 2)) (0 : TransverseIndex) q
  simpa [ContinuousMap.inner_toLp, mFourierLp, mFourier_zero, eq_comm] using h

private theorem stencilEval_continuous (L : TransverseStencil) : Continuous (stencilEval L) := by
  induction L with
  | nil => exact continuous_const
  | cons p L ih =>
    change Continuous (fun y => p.2.toComplex*mFourier p.1 y+stencilEval L y)
    exact (continuous_const.mul (mFourier p.1).continuous).add ih

private theorem stencilCoefficient_integral (L : TransverseStencil) (q : TransverseIndex) :
    (∫ y : Class43.TransverseCell, mFourier (-q) y*stencilEval L y) =
      (stencilCoefficient L q).toComplex := by
  induction L with
  | nil => simp [stencilEval,stencilCoefficient]
  | cons p L ih =>
    change (∫ y : Class43.TransverseCell,
      mFourier (-q) y*(p.2.toComplex*mFourier p.1 y+stencilEval L y)) =
      ((if p.1 = q then p.2 else 0)+stencilCoefficient L q).toComplex
    have hp : Continuous (fun y : Class43.TransverseCell =>
        mFourier (-q) y*(p.2.toComplex*mFourier p.1 y)) :=
      (mFourier (-q)).continuous.mul (continuous_const.mul (mFourier p.1).continuous)
    have ht : Continuous (fun y : Class43.TransverseCell => mFourier (-q) y*stencilEval L y) :=
      (mFourier (-q)).continuous.mul (stencilEval_continuous L)
    simp_rw [mul_add]
    rw [integral_add (hp.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
      (ht.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)),ih,map_add]
    have hTerm : (∫ y : Class43.TransverseCell, mFourier (-q) y*(p.2.toComplex*mFourier p.1 y)) =
        ((if p.1 = q then p.2 else 0) : GaussianRat).toComplex := by
      calc
        _ = ∫ y : Class43.TransverseCell, p.2.toComplex*mFourier (p.1-q) y := by
          apply integral_congr_ae
          exact Filter.Eventually.of_forall (fun y => by
            change mFourier (-q) y*(p.2.toComplex*mFourier p.1 y) =
              p.2.toComplex*mFourier (p.1-q) y
            rw [mul_left_comm,← mFourier_add,show -q+p.1 = p.1-q by abel])
        _ = _ := by
          rw [integral_const_mul,transverseCharacter_integral]
          by_cases h : p.1 = q <;> simp [h,sub_eq_zero]
    rw [hTerm]

/-- The reverse Fourier direction has conjugate transposed coefficients. -/
theorem liftedPotentialCoefficient_neg (q : TransverseIndex) (i j : LiftRow) :
    (liftedPotentialCoefficient (-q) j i).toComplex =
      conj (liftedPotentialCoefficient q i j).toComplex := by
  have he : stencilEval (liftedPotentialStencil j i) =
      stencilEval (stencilStar (liftedPotentialStencil i j)) := by
    funext y
    rw [liftedPotentialStencil_eval,stencilEval_star,liftedPotentialStencil_eval]
    exact ((liftedPotentialSymbol_isHermitian y).apply j i).symm
  unfold liftedPotentialCoefficient
  rw [← stencilCoefficient_integral, he, stencilCoefficient_integral,stencilCoefficient_star,
    neg_neg,GaussianRat.toComplex_star]

/-- The eight stored absolute Fourier row-sum caps in source copy order. -/
def liftedPotentialRowCap (i : LiftRow) : ℚ :=
  if i.1 then ![14655/1000,4933/1000,4933/1000,14655/1000] i.2
  else ![14910/1000,4678/1000,4678/1000,14910/1000] i.2

def liftedPotentialRowMass (i : LiftRow) : ℚ :=
  ∑ j : LiftRow, ∑ q ∈ liftFrequencyBox,
    gaussianCoefficientAbsBound (liftedPotentialCoefficient q i j)

set_option maxHeartbeats 8000000 in
theorem liftedPotentialRowMass_le_cap (i : LiftRow) :
    liftedPotentialRowMass i ≤ liftedPotentialRowCap i := by
  rcases i with ⟨s,i⟩
  cases s <;> fin_cases i <;> decide +kernel

theorem liftedPotentialRowMass_lt_fifteen (i : LiftRow) : liftedPotentialRowMass i < 15 := by
  apply (liftedPotentialRowMass_le_cap i).trans_lt
  rcases i with ⟨s,i⟩
  cases s <;> fin_cases i <;> decide +kernel

/-- The Gaussian-rational entry of the original lift in transverse
Fourier coordinates, including the free negative swap. -/
def liftedFourierEntry (r : WindowRow) (e : ℚ)
    (I J : LiftRow × TransverseIndex) : GaussianRat :=
  liftedPotentialCoefficient (I.2-J.2) I.1 J.1 +
    if I.2 = J.2 ∧ I.1.2 = J.1.2 ∧ I.1.1 ≠ J.1.1 then
      QuadraticAlgebra.C (e-transverseEnergyQ r I.2) else 0

theorem liftedFourierEntry_symm (r : WindowRow) (e : ℚ) (I J : LiftRow × TransverseIndex) :
    (liftedFourierEntry r e J I).toComplex = conj (liftedFourierEntry r e I J).toComplex := by
  have he : (J.2 = I.2 ∧ J.1.2 = I.1.2 ∧ J.1.1 ≠ I.1.1) ↔
      (I.2 = J.2 ∧ I.1.2 = J.1.2 ∧ I.1.1 ≠ J.1.1) := by
    simp [eq_comm]
  rcases I with ⟨I,m⟩
  rcases J with ⟨J,n⟩
  unfold liftedFourierEntry
  simp only [map_add]
  have hc : (liftedPotentialCoefficient (n-m) J I).toComplex =
      conj (liftedPotentialCoefficient (m-n) I J).toComplex := by
    rw [show n-m = -(m-n) by abel, liftedPotentialCoefficient_neg]
  rw [hc]
  by_cases h : m = n ∧ I.2 = J.2 ∧ I.1 ≠ J.1
  · have hh : n = m ∧ J.2 = I.2 ∧ J.1 ≠ I.1 := he.mpr h
    rw [ite_eq_left h,ite_eq_left hh,h.1]
    simp
  · have hh : ¬ (n = m ∧ J.2 = I.2 ∧ J.1 ≠ I.1) := fun hn => h (he.mp hn)
    simp [h,hh]

/-- A finite superset of all exterior targets incident to the core. -/
def boundaryTransverseLabels (F : Finset TransverseIndex) : Finset TransverseIndex :=
  (F.biUnion fun m => liftFrequencyBox.image fun q => m-q) \ F

theorem liftedPotentialCoefficient_zero_off_boundary (F : Finset TransverseIndex)
    {m n : TransverseIndex} (hm : m ∈ F) (hn : n ∉ F)
    (hB : n ∉ boundaryTransverseLabels F) (i j : LiftRow) :
    liftedPotentialCoefficient (m-n) i j = 0 := by
  apply liftedPotentialCoefficient_zero_outside
  intro hq
  apply hB
  refine Finset.mem_sdiff.mpr ⟨Finset.mem_biUnion.mpr ⟨m,hm,Finset.mem_image.mpr ⟨m-n,hq,?_⟩⟩,hn⟩
  abel

/-- The boundary product sums every common exterior target before the
finite comparison is formed. -/
def boundaryGramEntry (F : Finset TransverseIndex)
    (I J : LiftRow × TransverseIndex) : GaussianRat :=
  ∑ t : LiftRow, ∑ n ∈ boundaryTransverseLabels F,
    liftedPotentialCoefficient (I.2-n) I.1 t*star (liftedPotentialCoefficient (J.2-n) J.1 t)

theorem boundaryGramEntry_symm (F : Finset TransverseIndex) (I J : LiftRow × TransverseIndex) :
    (boundaryGramEntry F J I).toComplex = conj (boundaryGramEntry F I J).toComplex := by
  simp only [boundaryGramEntry,map_sum,map_mul,GaussianRat.toComplex_star,Complex.conj_conj]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => mul_comm _ _

theorem boundaryGramEntry_eq_sum_on_superset (F E : Finset TransverseIndex)
    (hB : boundaryTransverseLabels F ⊆ E) (hDisj : Disjoint F E)
    (I J : LiftRow × TransverseIndex) (hI : I.2 ∈ F) :
    boundaryGramEntry F I J =
      ∑ t : LiftRow, ∑ n ∈ E, liftedPotentialCoefficient (I.2-n) I.1 t*
        star (liftedPotentialCoefficient (J.2-n) J.1 t) := by
  apply Finset.sum_congr rfl
  intro t _
  apply Finset.sum_subset hB
  intro n hn hnb
  have hnF := fun hF => Finset.disjoint_left.mp hDisj hF hn
  rw [liftedPotentialCoefficient_zero_off_boundary F hI hnF hnb,zero_mul]

abbrev FiniteLiftIndex (r : WindowRow) := LiftRow × transverseDisk r

/-- The two literal closed-panel comparison matrices on the core disk. -/
def finiteComparisonEntry (r : WindowRow) (upper : Bool) (I J : FiniteLiftIndex r) : GaussianRat :=
  let u : LiftRow × TransverseIndex := (I.1,I.2)
  let v : LiftRow × TransverseIndex := (J.1,J.2)
  let s : ℚ := if upper then 1 else -1
  liftedFourierEntry r r.midpoint u v +
    QuadraticAlgebra.C s *
      ((if I = J then QuadraticAlgebra.C r.radius else 0) +
        QuadraticAlgebra.C r.exteriorInverseBound*boundaryGramEntry (transverseDisk r) u v)

def finiteComparisonMatrix (r : WindowRow) (upper : Bool) :
    Matrix (FiniteLiftIndex r) (FiniteLiftIndex r) ℂ :=
  GaussianRat.complexMatrix (finiteComparisonEntry r upper)

theorem finiteComparisonMatrix_isHermitian (r : WindowRow) (upper : Bool) :
    (finiteComparisonMatrix r upper).IsHermitian := by
  apply Matrix.IsHermitian.ext
  intro I J
  have hq (q : ℚ) : conj ((q : ℚ) : ℂ) = (q : ℂ) := by
    rw [← Complex.ofReal_ratCast,Complex.conj_ofReal]
  change conj ((finiteComparisonEntry r upper J I).toComplex) = (finiteComparisonEntry r upper I J).toComplex
  simp only [finiteComparisonEntry,map_add,map_mul,GaussianRat.toComplex_real,hq]
  rw [liftedFourierEntry_symm,boundaryGramEntry_symm,Complex.conj_conj,Complex.conj_conj]
  by_cases h : I = J
  · subst J
    simp [hq]
  · simp [h,Ne.symm h]

end PeriodicAcoustic.Class63
