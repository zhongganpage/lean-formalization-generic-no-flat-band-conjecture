import PeriodicAcoustic.Class44RowFourierSmooth
import PeriodicAcoustic.SmoothScalarConductivity

/-! Converting vertical derivative levels and fixed Fourier-mode limits
into the common square budget for Class 44 phase selection. -/

noncomputable section

open Filter MeasureTheory UnitAddTorus
open scoped BigOperators Topology

namespace PeriodicAcoustic.Class44

private theorem coordinateDeriv_lastSymbol_from_circle (v w : C(UnitAddCircle, ℂ))
    (h : ∀ t : ℝ, HasDerivAt (fun s : ℝ => v (s : UnitAddCircle)) (w (t : UnitAddCircle)) t)
    (x : Cell) : coordinateDeriv 2 (rowLastSymbol v) x = w (x 2) := by
  obtain ⟨t,_,ht⟩ := AddCircle.eq_coe_Ico (x 2)
  have hs (s : ℝ) : rowLastSymbol v (x + coordinateShift 2 s) =
      v ((t+s : ℝ) : UnitAddCircle) := by
    change v ((x + coordinateShift 2 s) 2) = _
    simp [coordinateShift, ht]
  have hShift : HasDerivAt (fun s : ℝ => t+s) 1 0 :=
    (hasDerivAt_id (0 : ℝ)).const_add t
  have hd := ((h t).scomp_of_eq (0 : ℝ) hShift (by simp)).deriv
  change deriv (fun s : ℝ => v ((t+s : ℝ) : UnitAddCircle)) 0 = (1 : ℝ) • w (t : UnitAddCircle) at hd
  rw [one_smul, ht] at hd
  simp_rw [coordinateDeriv, hs]
  exact hd

/-- Uniform bounds through the third vertical derivative and fixed-mode
decay through the second derivative produce the common square mass and
both multiplier caps used by the averaged row selection. -/
theorem exists_rowPhase_squareBudget
    {ι R : Type*} [Fintype R] (l : Filter ι)
    (e : ι → R → C(UnitAddCircle × UnitAddCircle, ℂ))
    (f : ι → R → Fin 4 → UnitAddCircle × UnitAddCircle → ℂ)
    (hf : ∀ i r j, Continuous (f i r j))
    (hzero : ∀ i r (z X : UnitAddCircle), f i r 0 (z,X) = e i r (X,z))
    (hDeriv : ∀ i r (j : Fin 3) (t : ℝ) (X : UnitAddCircle),
      HasDerivAt (fun s : ℝ => f i r j.castSucc ((s : UnitAddCircle),X))
        (f i r j.succ ((t : UnitAddCircle),X)) t)
    (B : R → Fin 4 → ℝ) (hB : ∀ i r j z X, ‖f i r j (z,X)‖ ≤ B r j)
    (hvan : ∀ r h (j : Fin 3), TendstoUniformly
      (fun i z => fourierCoeff (fun X => f i r j.castSucc (z,X)) h) 0 l) :
    ∃ (cap : ι → R → ℤ → ℝ) (mass : ι → ℤ → ℝ) (C : ℝ), 0 ≤ C ∧
      (∀ i r h, 0 ≤ cap i r h) ∧
      (∀ i r h x, ‖rowLastSymbol (rowFourierCoefficient (e i r) h) x‖ ≤ cap i r h) ∧
      (∀ i r h x, ‖scalarMomentum 2 (rowLastSymbol (rowFourierCoefficient (e i r) h)) x‖ ≤ cap i r h) ∧
      (∀ i h, 0 ≤ mass i h) ∧ (∀ i r h, (cap i r h)^2 ≤ mass i h) ∧
      (∀ i, Summable (mass i)) ∧ (∀ i, (∑' h, mass i h) ≤ C) ∧
      (∀ h, Tendsto (fun i => mass i h) l (𝓝 0)) := by
  classical
  choose v hv hvDeriv hvSum hvMass using fun i =>
    exists_summable_finiteAxialRows_C2_sq (Finset.univ : Finset R) (f i) (hf i)
      (fun r _ => hDeriv i r) B (hB i)
  let a (i : ι) (r : R) (h : ℤ) := ∑ j : Fin 3, ‖v i r j.castSucc h‖^2
  let cap (i : ι) (r : R) (h : ℤ) := Real.sqrt (a i r h)
  let mass (i : ι) (h : ℤ) := ∑ r : R, a i r h
  let C := ∑ r : R, ∑ j : Fin 3, (2*(B r j.castSucc)^2 + (B r j.succ)^2)
  have ha (i : ι) (r : R) (h : ℤ) : 0 ≤ a i r h :=
    Finset.sum_nonneg (fun _ _ => sq_nonneg _)
  have hC : 0 ≤ C := Finset.sum_nonneg fun _ _ =>
    Finset.sum_nonneg fun _ _ => add_nonneg (mul_nonneg (by norm_num) (sq_nonneg _)) (sq_nonneg _)
  have hCap (i : ι) (r : R) (h : ℤ) (j : Fin 3) : ‖v i r j.castSucc h‖ ≤ cap i r h :=
    (Real.le_sqrt (norm_nonneg _) (ha i r h)).mpr
      (Finset.single_le_sum (f := fun j : Fin 3 => ‖v i r j.castSucc h‖^2)
        (fun _ _ => sq_nonneg _) (Finset.mem_univ j))
  have hV0 (i : ι) (r : R) (h : ℤ) : v i r 0 h = rowFourierCoefficient (e i r) h := by
    ext z
    simp only [hv, rowFourierCoefficient_apply, hzero]
  refine ⟨cap, mass, C, hC, fun _ _ _ => Real.sqrt_nonneg _, ?_, ?_, ?_, ?_, hvSum, hvMass, ?_⟩
  · intro i r h x
    change ‖rowFourierCoefficient (e i r) h (x 2)‖ ≤ cap i r h
    rw [← hV0]
    exact ((v i r 0 h).norm_coe_le_norm _).trans (hCap i r h 0)
  · intro i r h x
    rw [scalarMomentum, norm_mul, norm_neg, Complex.norm_I, one_mul, ← hV0]
    have hd : ∀ t : ℝ, HasDerivAt (fun s : ℝ => v i r 0 h (s : UnitAddCircle))
        (v i r 1 h (t : UnitAddCircle)) t :=
      hvDeriv i r (Finset.mem_univ r) 0 h
    rw [coordinateDeriv_lastSymbol_from_circle _ _ hd x]
    exact ((v i r 1 h).norm_coe_le_norm _).trans (hCap i r h 1)
  · exact fun i h => Finset.sum_nonneg fun r _ => ha i r h
  · intro i r h
    change (Real.sqrt (a i r h))^2 ≤ mass i h
    rw [Real.sq_sqrt (ha i r h)]
    exact Finset.single_le_sum (f := fun r => a i r h) (fun r _ => ha i r h) (Finset.mem_univ r)
  · intro h
    suffices hzeroMass : Tendsto (fun i => mass i h) l (𝓝 (∑ _ : R, ∑ _ : Fin 3, (0 : ℝ))) by
      simpa only [Finset.sum_const_zero] using hzeroMass
    apply tendsto_finsetSum
    intro r _
    apply tendsto_finsetSum
    intro j _
    have ht : Tendsto (fun i => ‖v i r j.castSucc h‖) l (𝓝 0) := by
      rw [Metric.tendsto_nhds]
      intro ε hε
      have hU := Metric.tendstoUniformly_iff.mp (hvan r h j) (ε/2) (by positivity)
      filter_upwards [hU] with i hi
      have hnorm : ‖v i r j.castSucc h‖ ≤ ε/2 := (ContinuousMap.norm_le _ (by positivity)).2 (fun z => by
        rw [hv]
        exact (by simpa only [Pi.zero_apply, dist_zero_left] using hi z : ‖fourierCoeff
          (fun X => f i r j.castSucc (z,X)) h‖ < ε/2).le)
      simpa only [dist_zero_right, Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)] using
        hnorm.trans_lt (half_lt_self hε)
    simpa only [zero_pow (by decide : 2 ≠ 0)] using ht.pow 2

end PeriodicAcoustic.Class44

