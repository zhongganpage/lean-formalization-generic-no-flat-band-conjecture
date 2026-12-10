import PeriodicAcoustic.PassiveRankOneReduction
import PeriodicAcoustic.AxialProductInvariance

/-! A bounded scalar multiplier invariant under passive translations commutes
with the passive-mean projection. No Fourier cutoff of the multiplier is needed. -/

noncomputable section

open Filter MeasureTheory UnitAddTorus
open scoped BigOperators InnerProductSpace
namespace PeriodicAcoustic

attribute [local instance] circleHaarMeasureSpace
local instance : (volume : Measure UnitAddCircle).IsAddHaarMeasure :=
  inferInstanceAs AddCircle.haarAddCircle.IsAddHaarMeasure

/-- Translation invariance in each passive coordinate, at the level of
physical scalar functions and up to Haar-null sets. -/
def PassiveInvariantScalar (P : Finset (Fin 3)) (V : Cell → ℝ) : Prop :=
  ∀ j ∈ P, ∀ t : UnitAddCircle,
    ∀ᵐ x ∂(volume : Measure Cell), V (x+Pi.single j t) = V x

theorem passiveInvariantScalar_of_singleCoordinate (j : Fin 3) (V : UnitAddCircle → ℝ) :
    PassiveInvariantScalar (passiveExcept j) (fun x => V (x j)) := by
  intro i hi t
  apply Eventually.of_forall
  intro x
  change V (x j + (Pi.single i t : Cell) j) = V (x j)
  rw [Pi.single_eq_of_ne (Ne.symm (mem_passiveExcept.mp hi)),add_zero]

private theorem potential_passive_integral_zero {P : Finset (Fin 3)} {V : Cell → ℝ}
    (hV : PassiveInvariantScalar P V) {g : Index} (hg : ¬ PassiveMeanMode P g) :
    (∫ x : Cell, (V x : ℂ)*mFourier g x) = 0 := by
  have hex : ∃ j ∈ P, g j ≠ 0 := by
    by_contra! h
    exact hg h
  obtain ⟨j,hj,hgj⟩ := hex
  let t : UnitAddCircle := ((1/2/(g j : ℝ) : ℝ) : UnitAddCircle)
  have ht : fourier (g j) t = -1 := by
    simpa only [zero_add,fourier_eval_zero,t] using fourier_add_half_inv_index hgj (by norm_num : (0:ℝ)<1) 0
  have hchar : mFourier g (Pi.single j t) = -1 := by
    simp only [mFourier,ContinuousMap.coe_mk]
    rw [Finset.prod_eq_single j (fun i _ hi => by rw [Pi.single_eq_of_ne hi,fourier_eval_zero])
      (fun h => (h (Finset.mem_univ j)).elim),Pi.single_eq_same,ht]
  let F (x : Cell) := (V x : ℂ)*mFourier g x
  have hshift : ∫ x : Cell, F (x+Pi.single j t) = ∫ x, -F x := by
    apply integral_congr_ae
    filter_upwards [hV j hj t] with x hx
    simp only [F,hx,mFourier_eval_add,hchar,mul_neg,mul_one]
  rw [integral_add_right_eq_self,integral_neg] at hshift
  change (∫ x, F x) = 0
  linear_combination hshift / 2

private theorem potential_passive_entry_zero {P : Finset (Fin 3)} {V : Cell → ℝ}
    (hV : BoundedPotential V) (hinv : PassiveInvariantScalar P V) {m n : Index}
    (hbad : ¬ PassiveMeanMode P (m-n)) :
    mFourierCoeff (potentialOperator V hV (mFourierBasis m)) n = 0 := by
  refine Eq.trans (b := ∫ x : Cell, (V x : ℂ)*mFourier (m-n) x) ?_
    (potential_passive_integral_zero hinv hbad)
  unfold mFourierCoeff
  apply integral_congr_ae
  filter_upwards [potentialOperator_ae V hV (mFourierBasis m),coeFn_mFourierLp (d := Fin 3) 2 m] with x hVx hmx
  rw [hVx,coe_mFourierBasis,hmx,sub_eq_add_neg,mFourier_add,smul_eq_mul]
  ring

/-- Bounded multiplication by an active-only scalar potential or density
preserves the active subspace and its orthogonal complement. -/
theorem passiveMeanL2_potentialOperator_commute (P : Finset (Fin 3)) (V : Cell → ℝ)
    (hV : BoundedPotential V) (hinv : PassiveInvariantScalar P V) (f : CellL2) :
    passiveMeanL2 P (potentialOperator V hV f) = potentialOperator V hV (passiveMeanL2 P f) := by
  let T := potentialOperator V hV
  let Q := passiveMeanL2 P
  have hmode (m : Index) : Q (T (mFourierBasis m)) = T (Q (mFourierBasis m)) := by
    have hdelta (n : Index) : mFourierCoeff (mFourierBasis m : CellL2) n = if n=m then 1 else 0 := by
      rw [← mFourierBasis_repr,HilbertBasis.repr_self,lp.single_apply]
      by_cases hn : n=m <;> simp [hn,Pi.single_eq_of_ne]
    by_cases hm : PassiveMeanMode P m
    · have hQ : Q (mFourierBasis m) = mFourierBasis m := by
        apply (passiveMeanL2_eq_self_iff P _).mpr
        intro n hn
        have hne : n ≠ m := by
          rintro rfl
          exact hn hm
        rw [hdelta,ite_eq_right hne]
      rw [hQ]
      apply (passiveMeanL2_eq_self_iff P _).mpr
      intro n hn
      apply potential_passive_entry_zero hV hinv
      intro h
      apply hn
      intro i hi
      exact (sub_eq_zero.mp (h i hi)).symm.trans (hm i hi)
    · have hQ : Q (mFourierBasis m) = 0 := by
        apply (passiveMeanL2_eq_zero_iff P _).mpr
        intro n hn
        have hne : n ≠ m := by
          rintro rfl
          exact hm hn
        rw [hdelta,ite_eq_right hne]
      rw [hQ,map_zero]
      apply (passiveMeanL2_eq_zero_iff P _).mpr
      intro n hn
      apply potential_passive_entry_zero hV hinv
      intro h
      apply hm
      intro i hi
      exact (sub_eq_zero.mp (h i hi)).trans (hn i hi)
  have hL := ((Q.comp T).hasSum (mFourierBasis.hasSum_repr f))
  have hR := ((T.comp Q).hasSum (mFourierBasis.hasSum_repr f))
  apply hL.unique
  apply hR.congr_fun
  intro m
  simpa only [ContinuousLinearMap.comp_apply,map_smul] using
    congrArg (fun x : CellL2 => (mFourierBasis.repr f m) • x) (hmode m)

end PeriodicAcoustic
