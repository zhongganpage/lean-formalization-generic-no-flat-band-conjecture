import PeriodicAcoustic.Class62AxialForceBound
import PeriodicAcoustic.Class62DetuningTail
import PeriodicAcoustic.Class65DetuningCertificate

/-! Interpretation of the Class 65 exact arithmetic checks and proof of
the cancellation-free comparison on the entire exterior lattice. -/

namespace PeriodicAcoustic.Class65.DetuningRegime

open Class62

theorem momentumNormSq100_cast (p : DetuningRegime) (n : ℤ) :
    (p.momentumNormSq100 n : ℝ)/100 = ((n : ℝ)+1/2)^2+(p.theta : ℝ)^2 := by
  have ht : (p.theta : ℝ) = (p.imagTenths : ℝ)/10 := by
    cases p <;> norm_num [theta, imagTenths]
  rw [ht]
  simp only [momentumNormSq100, Nat.cast_add, Nat.cast_mul, Nat.cast_pow,
    Nat.cast_ofNat, Nat.cast_natAbs, Int.cast_abs, sq_abs, Int.cast_add, Int.cast_mul,
    Int.cast_ofNat, Int.cast_one]
  ring

theorem forceMillion_dominates (p : DetuningRegime) (n m v : ℤ) :
    (axialVerticalCoefficientMilli (n-m) v : ℝ)/1000 *
      Real.sqrt ((((n : ℝ)+1/2)^2+(p.theta : ℝ)^2) * (((m : ℝ)+1/2)^2+(p.theta : ℝ)^2)) ≤
        (p.forceMillion n m v : ℝ)/1000000 := by
  rw [← p.momentumNormSq100_cast n, ← p.momentumNormSq100_cast m]
  apply (sq_le_sq₀ (by positivity) (by positivity)).mp
  rw [mul_pow, Real.sq_sqrt (by positivity)]
  have h := le_ceilSqrt_sq ((10*axialVerticalCoefficientMilli (n-m) v)^2 *
    p.momentumNormSq100 n * p.momentumNormSq100 m)
  have hReal : (10*(axialVerticalCoefficientMilli (n-m) v : ℝ))^2 *
      (p.momentumNormSq100 n : ℝ) * (p.momentumNormSq100 m : ℝ) ≤
        (p.forceMillion n m v : ℝ)^2 := by exact_mod_cast h
  nlinarith only [hReal]

theorem norm_axialMomentum (p : DetuningRegime) (n : ℤ) :
    ‖GaussianRat.toComplex (p.axialMomentum n)‖ =
      Real.sqrt (((n : ℝ)+1/2)^2+(p.theta : ℝ)^2) := by
  symm
  apply (Real.sqrt_eq_iff_eq_sq (by positivity) (norm_nonneg _)).mpr
  rw [Complex.sq_norm, Complex.normSq_apply, GaussianRat.toComplex_eq]
  simp only [axialMomentum, Rat.cast_add, Rat.cast_div, Rat.cast_intCast, Rat.cast_ofNat,
    Rat.cast_one]
  ring

theorem forceMillion_axialLaurent_bound (p : DetuningRegime) (n m v : ℤ) (phase : ℤ → ℂ)
    (hphase : ∀ h, ‖phase h‖ = 1) :
    ‖∑ a : Class59.AxialHop, if Class59.axialHopLabel a 0 = n-m ∧
        Class59.axialHopLabel a 2 = v then
        GaussianRat.toComplex (p.axialMomentum n * p.axialMomentum m) *
          Class49.tensor.coefficient (Class59.axialHopLabel a) 0 0 *
          phase (Class59.axialHopLabel a 1)
        else 0‖ ≤ (p.forceMillion n m v : ℝ)/1000000 := by
  refine (norm_sum_le _ _).trans ?_
  simp only [apply_ite norm, norm_zero, norm_mul, hphase, mul_one, map_mul]
  simp only [p.norm_axialMomentum]
  conv_lhs =>
    enter [2, a]
    rw [← mul_zero (Real.sqrt (((n : ℝ)+1/2)^2+(p.theta : ℝ)^2) *
      Real.sqrt (((m : ℝ)+1/2)^2+(p.theta : ℝ)^2)), ← mul_ite]
  rw [← Finset.mul_sum, ← axialVerticalCoefficientMilli_eq_sum_norm, ← Real.sqrt_mul (by positivity)]
  rw [mul_comm]
  exact p.forceMillion_dominates n m v

theorem checkWitness_entry_lower (p : DetuningRegime) {R Rfree : DetuningSparseRows} {x : Array ℕ}
    (hc : p.checkWitness R Rfree x = true) {i : ℕ} (hi : i < x.size) :
    1758000 ≤ x[i] := by
  simp only [checkWitness, Bool.and_eq_true] at hc
  exact of_decide_eq_true ((Array.all_eq_true.mp hc.1.1.2) i hi)

theorem checkRatios_row_bound (p : DetuningRegime) {R : DetuningSparseRows} {x : Array ℕ}
    {is : List ℕ} {ppm : ℕ} (hc : p.checkRatios R x is ppm = true) {i : ℕ} (hi : i ∈ is) :
    (rowResponse R x i : ℝ)/10000000000000000 ≤
      ((ppm : ℝ)/1000000) * ((p.diagonalWeightMilli (p.grid.row i).1 : ℝ)/1000) *
      ((x.getD i 0 : ℝ)/100000000) := by
  have hN : 10*rowResponse R x i ≤ ppm*p.diagonalWeightMilli (p.grid.row i).1*x.getD i 0 :=
    of_decide_eq_true ((List.all_eq_true.mp hc) i hi)
  have h : (10 : ℝ)*rowResponse R x i ≤
      (ppm : ℝ)*(p.diagonalWeightMilli (p.grid.row i).1 : ℝ)*x.getD i 0 := by exact_mod_cast hN
  nlinarith only [h]

theorem checkWitness_interior_bound (p : DetuningRegime) {R Rfree : DetuningSparseRows} {x : Array ℕ}
    (hc : p.checkWitness R Rfree x = true) {i : ℕ} (hi : i < p.grid.size)
    (hr : (p.grid.row i).2.natAbs ≤ p.checkedLayers) :
    (rowResponse R x i : ℝ)/10000000000000000 ≤
      ((p.ratioPPM : ℝ)/1000000) * ((p.diagonalWeightMilli (p.grid.row i).1 : ℝ)/1000) *
      ((x.getD i 0 : ℝ)/100000000) := by
  simp only [checkWitness, Bool.and_eq_true] at hc
  apply checkRatios_row_bound p hc.1.2
  simp [interiorIndices, hi, hr]

theorem checkWitness_exterior_bound (p : DetuningRegime) {R Rfree : DetuningSparseRows} {x : Array ℕ}
    (hc : p.checkWitness R Rfree x = true) {i : ℕ} (hi : i < p.grid.size)
    (hr : (p.grid.row i).2.natAbs = p.checkedLayers) :
    (rowResponse Rfree x i : ℝ)/10000000000000000 ≤
      ((p.outsideRatioPPM : ℝ)/1000000) * ((p.diagonalWeightMilli (p.grid.row i).1 : ℝ)/1000) *
      ((x.getD i 0 : ℝ)/100000000) := by
  simp only [checkWitness, Bool.and_eq_true] at hc
  apply checkRatios_row_bound p hc.2
  simp [outsideIndices, hi, hr]

private def tailShifts : List ℤ := [-1,0,1]

/-- Each contribution incident to a frozen outside row. The only crossing
axial labels are 0 and 1, the upper endpoints of the removed edges. -/
def outsidePlacements (p : DetuningRegime) (n : ℤ) : List ExteriorTailPlacement :=
  let crosses : List ℤ := [0,1]
  let axials : List ℤ := [-5,-4,-3,-2,-1,0,1,2,3,4]
  let atForce : List ExteriorTailPlacement := do
    let t ← crosses
    let q ← tailShifts
    [⟨t,q,t-2,p.forceMillion t n q⟩, ⟨t,q+1,t,p.forceMillion (t-2) n q⟩]
  let atCrossing : List ExteriorTailPlacement := do
    let t ← crosses
    let m ← axials
    let q ← tailShifts
    (if n = t-2 then [⟨t,1,m,p.forceMillion t m q⟩] else []) ++
      (if n = t then [⟨t,0,m,p.forceMillion (t-2) m q⟩] else [])
  atForce ++ atCrossing

theorem outsidePlacements_offset (p : DetuningRegime) (n : ℤ) (a : ExteriorTailPlacement)
    (ha : a ∈ p.outsidePlacements n) : -2 ≤ a.offset ∧ a.offset ≤ 2 := by
  simp only [outsidePlacements, List.mem_append, List.bind_eq_flatMap, List.mem_flatMap,
    List.mem_cons, List.mem_nil_iff, or_false] at ha
  rcases ha with ⟨t,_,q,hq,h⟩ | ⟨t,_,m,_,q,_,h⟩
  · simp only [tailShifts, List.mem_cons, List.mem_nil_iff, or_false] at hq
    rcases h with rfl | rfl <;> simp only <;> omega
  · rcases h with h | h
    · split at h <;> simp_all
    · split at h <;> simp_all

def outsideRowResponse (p : DetuningRegime) (P : List ExteriorTailPlacement) (r : ℤ) : ℕ :=
  (P.map (fun a => p.outsidePlacement (r+a.offset) a.force * (100000*iterationSeedMilli a.inputAxial))).sum

theorem outsidePlacement_le_of_gap_le (p : DetuningRegime) (r s : ℤ) (b : ℕ)
    (h : (2*r-1).natAbs ≤ (2*s-1).natAbs) :
    p.outsidePlacement s b ≤ p.outsidePlacement r b := by
  unfold outsidePlacement
  exact roundUpQuotient_antitone_denominator _ (by
    have hp : 0 < (2*r-1).natAbs := Int.natAbs_pos.mpr (by omega)
    positivity) (by omega)

theorem outsideRowResponse_le_of_gap_le (p : DetuningRegime) (P : List ExteriorTailPlacement)
    (r s : ℤ) (h : ∀ a ∈ P, (2*(r+a.offset)-1).natAbs ≤ (2*(s+a.offset)-1).natAbs) :
    p.outsideRowResponse P s ≤ p.outsideRowResponse P r := by
  induction P with
  | nil => simp [outsideRowResponse]
  | cons a P ih =>
    simp only [outsideRowResponse, List.map_cons, List.sum_cons]
    exact Nat.add_le_add (Nat.mul_le_mul_right _ (p.outsidePlacement_le_of_gap_le _ _ _ (h a (by simp))))
      (ih (fun b hb => h b (by simp [hb])))

set_option maxHeartbeats 0 in
private theorem outsideRowResponse_literal_boundary (p : DetuningRegime) (i : Fin 10) :
    let n := (i.val : ℤ)-5
    let C := p.outsideRatioPPM*p.diagonalWeightMilli n*(100000*iterationSeedMilli n)
    10*p.outsideRowResponse (p.outsidePlacements n) p.checkedLayers ≤ C ∧
      10*p.outsideRowResponse (p.outsidePlacements n) (-(p.checkedLayers : ℤ)) ≤ C := by
  cases p <;> fin_cases i <;> decide +kernel

/-- The literal exterior ratio extends to every row of either outer half-lattice. -/
theorem outsideRowResponse_lattice_bound (p : DetuningRegime) (n r : ℤ)
    (hnLower : -5 ≤ n) (hnUpper : n ≤ 4) (hr : p.checkedLayers ≤ r.natAbs) :
    10*p.outsideRowResponse (p.outsidePlacements n) r ≤
      p.outsideRatioPPM*p.diagonalWeightMilli n*(100000*iterationSeedMilli n) := by
  let i : Fin 10 := ⟨(n+5).toNat, by omega⟩
  have hi : (i.val : ℤ)-5 = n := by dsimp [i]; omega
  have h := p.outsideRowResponse_literal_boundary i
  dsimp only at h
  rw [hi] at h
  have hPos : 3 ≤ (p.checkedLayers : ℤ) := by cases p <;> decide +kernel
  have hOuter : (p.checkedLayers : ℤ) ≤ r ∨ r ≤ -(p.checkedLayers : ℤ) := by omega
  rcases hOuter with hOuter | hOuter
  · apply (Nat.mul_le_mul_left 10 ?_).trans h.1
    apply outsideRowResponse_le_of_gap_le
    intro a ha
    have hoff := p.outsidePlacements_offset n a ha
    omega
  · apply (Nat.mul_le_mul_left 10 ?_).trans h.2
    apply outsideRowResponse_le_of_gap_le
    intro a ha
    have hoff := p.outsidePlacements_offset n a ha
    omega

end PeriodicAcoustic.Class65.DetuningRegime
