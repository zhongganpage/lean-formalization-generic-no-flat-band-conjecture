import PeriodicAcoustic.PassiveSolenoidalWindow
import Mathlib.MeasureTheory.Integral.Prod

/-! Exact active/passive product coordinates for the normalized unit torus. -/

noncomputable section

open Filter MeasureTheory UnitAddTorus
open scoped BigOperators
namespace PeriodicAcoustic

attribute [local instance] circleHaarMeasureSpace
local instance : IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (IsProbabilityMeasure AddCircle.haarAddCircle)

abbrev PassiveCell (P : Finset (Fin 3)) := UnitAddTorus {i : Fin 3 // i ∈ P}

abbrev ActiveCell (P : Finset (Fin 3)) := UnitAddTorus {i : Fin 3 // i ∉ P}

/-- The normalized torus product chart, with the passive coordinates first. -/
def passiveSliceChart (P : Finset (Fin 3)) : Cell ≃ᵐ PassiveCell P × ActiveCell P :=
  MeasurableEquiv.piEquivPiSubtypeProd (fun _ : Fin 3 => UnitAddCircle) (· ∈ P)

theorem passiveSliceChart_preserves_measure (P : Finset (Fin 3)) :
    MeasurePreserving (passiveSliceChart P) (volume : Measure Cell)
      ((volume : Measure (PassiveCell P)).prod (volume : Measure (ActiveCell P))) := by
  simp only [volume_pi,passiveSliceChart]
  convert measurePreserving_piEquivPiSubtypeProd (fun _ : Fin 3 => (volume : Measure UnitAddCircle)) (· ∈ P)
    using 3 <;> rfl

/-- Exact Fubini formula integrating first over the passive torus. -/
theorem integral_passive_slices (P : Finset (Fin 3)) {F : Cell → ℝ} (hF : Integrable F) :
    (∫ x, F x) = ∫ t : ActiveCell P, ∫ y : PassiveCell P, F ((passiveSliceChart P).symm (y,t)) := by
  let e := passiveSliceChart P
  have hm := (passiveSliceChart_preserves_measure P).symm
  have hi := (hm.integrable_comp_emb e.symm.measurableEmbedding).mpr hF
  rw [← hm.integral_comp e.symm.measurableEmbedding F]
  exact integral_prod_symm (fun z => F (e.symm z)) hi

theorem mFourier_passiveSliceChart (P : Finset (Fin 3)) (n : Index)
    (y : PassiveCell P) (t : ActiveCell P) :
    mFourier n ((passiveSliceChart P).symm (y,t)) =
      mFourier (fun i : {i : Fin 3 // i ∈ P} => n i) y *
      mFourier (fun i : {i : Fin 3 // i ∉ P} => n i) t := by
  simp only [mFourier,ContinuousMap.coe_mk]
  rw [← Fintype.prod_subtype_mul_prod_subtype (· ∈ P)]
  congr 1
  · refine Finset.prod_congr (Finset.ext fun i => by simp) ?_
    intro i _
    change fourier (n i) ((Equiv.piEquivPiSubtypeProd (· ∈ P)
      (fun _ : Fin 3 => UnitAddCircle)).symm (y,t) i) = fourier (n i) (y i)
    rw [Equiv.piEquivPiSubtypeProd_symm_apply,dite_eq_left i.property]
  · refine Finset.prod_congr (Finset.ext fun i => by simp) ?_
    intro i _
    change fourier (n i) ((Equiv.piEquivPiSubtypeProd (· ∈ P)
      (fun _ : Fin 3 => UnitAddCircle)).symm (y,t) i) = fourier (n i) (t i)
    rw [Equiv.piEquivPiSubtypeProd_symm_apply,dite_eq_right i.property]

private theorem integral_passive_character {d : Type*} [Fintype d] (g : d → ℤ) :
    (∫ x : UnitAddTorus d, mFourier g x) = if g = 0 then 1 else 0 := by
  classical
  have h := orthonormal_iff_ite.mp (orthonormal_mFourier (d := d)) (0 : d → ℤ) g
  simpa [ContinuousMap.inner_toLp,mFourierLp,mFourier_zero,eq_comm] using h

/-- A nonzero passive label gives zero passive mean at every active point. -/
theorem integral_passive_character_eq_zero {P : Finset (Fin 3)} {n : Index}
    (hn : ¬ PassiveMeanMode P n) (t : ActiveCell P) :
    (∫ y : PassiveCell P, mFourier n ((passiveSliceChart P).symm (y,t))) = 0 := by
  have hn' : (fun i : {i : Fin 3 // i ∈ P} => n i) ≠ 0 := by
    intro h
    exact hn fun i hi => congrFun h ⟨i,hi⟩
  simp_rw [mFourier_passiveSliceChart]
  rw [integral_mul_const,integral_passive_character,ite_eq_right hn',zero_mul]

/-- The finite Fourier polynomial evaluated on physical torus coordinates. -/
def classicalFourierPolynomial (S : Finset Index) (c : Index → ℂ) (x : Cell) : ℂ :=
  ∑ n ∈ S, c n*mFourier n x

theorem classicalFourierPolynomial_continuous (S : Finset Index) (c : Index → ℂ) :
    Continuous (classicalFourierPolynomial S c) := by
  unfold classicalFourierPolynomial
  exact continuous_finsetSum _ fun n _ => continuous_const.mul (mFourier n).continuous

/-- The classical Fourier polynomial and its `L²` realization agree a.e. -/
theorem fourierPolynomial_ae_classical (S : Finset Index) (c : Index → ℂ) :
    ∀ᵐ x ∂(volume : Measure Cell), fourierPolynomial S c x = classicalFourierPolynomial S c x := by
  have hm (n : Index) : ∀ᵐ x ∂(volume : Measure Cell),
      (c n • (mFourierBasis (d := Fin 3) n) : CellL2) x = c n*mFourier n x := by
    filter_upwards [Lp.coeFn_smul (c n) (mFourierBasis (d := Fin 3) n),
      coeFn_mFourierLp (d := Fin 3) 2 n] with x hx hy
    rw [hx,Pi.smul_apply,coe_mFourierBasis,hy,smul_eq_mul]
  filter_upwards [Lp.coeFn_finsetSum S (fun n => c n • mFourierBasis (d := Fin 3) n),
    ae_all_iff.mpr hm] with x hx hy
  unfold classicalFourierPolynomial fourierPolynomial
  rw [hx,Finset.sum_apply]
  exact Finset.sum_congr rfl fun n _ => hy n

/-- A finite Fourier polynomial with no zero-passive-label coefficients
has zero passive mean on every individual slice. -/
theorem classicalFourierPolynomial_passive_mean_zero (P : Finset (Fin 3))
    (S : Finset Index) (c : Index → ℂ) (hzero : ∀ n ∈ S, PassiveMeanMode P n → c n = 0)
    (t : ActiveCell P) :
    (∫ y : PassiveCell P, classicalFourierPolynomial S c ((passiveSliceChart P).symm (y,t))) = 0 := by
  unfold classicalFourierPolynomial
  simp_rw [mFourier_passiveSliceChart]
  have hterm (n : Index) : Integrable (fun y : PassiveCell P => c n *
      (mFourier (fun i : {i : Fin 3 // i ∈ P} => n i) y *
        mFourier (fun i : {i : Fin 3 // i ∉ P} => n i) t)) :=
    ((continuous_const.mul ((mFourier _).continuous.mul continuous_const))).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  rw [integral_finsetSum _ (fun n _ => hterm n)]
  apply Finset.sum_eq_zero
  intro n hmem
  rw [integral_const_mul,integral_mul_const,integral_passive_character]
  by_cases hn : PassiveMeanMode P n
  · rw [hzero n hmem hn,zero_mul]
  · have hne : (fun i : {i : Fin 3 // i ∈ P} => n i) ≠ 0 :=
      fun h => hn (fun i hi => congrFun h ⟨i,hi⟩)
    rw [ite_eq_right hne,zero_mul,mul_zero]

end PeriodicAcoustic
