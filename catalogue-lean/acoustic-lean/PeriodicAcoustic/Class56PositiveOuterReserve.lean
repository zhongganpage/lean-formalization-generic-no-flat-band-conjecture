import PeriodicAcoustic.Class56PhysicalImaginary

/-! The positive outer block retains the exact first-four-row reserves
from the floor and dominant square. -/

noncomputable section

open MeasureTheory Set UnitAddTorus
open scoped BigOperators InnerProductSpace

namespace PeriodicAcoustic.Class56

open Class37 Class38 Class43 Class49 Class52

attribute [local instance] circleHaarMeasureSpace

theorem dominantStencilOperator_eq_characterFactor (f : CellL2) :
    stencilOperator (squareStencil 0) f = characterFactorValue (g 2 0 1) 1 f := by
  have h0 : characterL2Mul 0 f = f := by
    apply Lp.ext
    filter_upwards [characterL2Mul_ae 0 f] with x hx
    rw [mFourier_zero] at hx
    change (characterL2Mul 0 f) x = (1:ℂ)*f x at hx
    simpa only [one_mul] using hx
  simp [stencilOperator,squareStencil,characterFactorValue,h0]

theorem halfShiftGraphMomentum_real_lower_on_positive (u : formGraph 0)
    (hu : AxialL2SupportedOn (Ioi (0:ℤ)) (formGraphValue 0 u)) :
    (3/2:ℝ)*‖formGraphValue 0 u‖^2 ≤
      (inner ℂ (formGraphValue 0 u) (halfShiftGraphMomentum u)).re := by
  let f := formGraphValue 0 u
  have hMass : HasSum (fun n : Index => ‖mFourierCoeff f n‖^2) (‖f‖^2) := by
    rw [← mass_eq_norm,mass_fourierCoeff]
    exact hasSum_sq_mFourierCoeff f
  have hf := hMass.mul_left (3/2:ℝ)
  have hWeighted := halfShiftGraphMomentum_real_hasSum u
  rw [← hf.tsum_eq,← hWeighted.tsum_eq]
  apply hf.summable.tsum_le_tsum _ hWeighted.summable
  intro n
  by_cases hn : n 0 ∈ Ioi (0:ℤ)
  · have hn' : (1:ℝ) ≤ n 0 := by
      have hn1 : (1:ℤ) ≤ n 0 := by
        change (0:ℤ) < n 0 at hn
        omega
      exact_mod_cast hn1
    exact mul_le_mul_of_nonneg_right (by linarith only [hn']) (sq_nonneg _)
  · simp [f,hu n hn]

/-- The exact positive-block reserve before the restored-mean links are
charged. The last two terms concern the actual dominant stencil. -/
theorem normalizedPencil_positiveOuter_firstFour (e : ℝ) (β : TransversePhase)
    (u : formGraph 0) (hu : AxialL2SupportedOn (Ioi (0:ℤ)) (formGraphValue 0 u)) :
    let f := formGraphValue 0 u
    let v := characterFactorValue (g 2 0 1) 1 f
    (11/40:ℝ)*‖axialL2Projection 1 f‖^2+(157/200:ℝ)*‖axialL2Projection 2 f‖^2+
      (1/10:ℝ)*‖axialL2Projection 3 v‖^2+(1/10:ℝ)*‖axialL2Projection 4 v‖^2 ≤
      (inner ℂ u (normalizedPencil e β u)).im := by
  let f := formGraphValue 0 u
  let p := halfShiftGraphMomentum u
  let v := characterFactorValue (g 2 0 1) 1 f
  let σ (j : Fin 5) := (inner ℂ (stencilOperator (squareStencil j) f)
    (stencilOperator (squareStencil j) p)).re
  have hFloor := weighted_axialRows_le_of_positiveSupport f hu (fun r => (r:ℝ)+1/2)
    (fun r hr => by
      have hr' : (1:ℝ) ≤ r := by exact_mod_cast (show (1:ℤ) ≤ r by omega)
      linarith only [hr']) {1,2} (halfShiftGraphMomentum_real_hasSum u)
  have hFloor' : (3/2:ℝ)*‖axialL2Projection 1 f‖^2+
      (5/2:ℝ)*‖axialL2Projection 2 f‖^2 ≤ (inner ℂ f p).re := by
    change (∑ r ∈ ({1,2}:Finset ℤ), ((r:ℝ)+1/2)*‖axialL2Projection r f‖^2) ≤
      (inner ℂ f p).re at hFloor
    norm_num [Finset.sum_insert,Finset.mem_singleton] at hFloor
    linarith only [hFloor]
  have hRows : Finset.Icc (1:ℤ) 4 = {1,2,3,4} := by
    ext r
    simp only [Finset.mem_Icc,Finset.mem_insert,Finset.mem_singleton]
    omega
  have hD := dominantFactor_firstFourRowBound u hu
  rw [hRows] at hD
  have hD' : (1/2:ℝ)*‖axialL2Projection 1 f‖^2+
      (3/2:ℝ)*‖axialL2Projection 2 f‖^2+(5/2:ℝ)*‖axialL2Projection 3 v‖^2+
      (7/2:ℝ)*‖axialL2Projection 4 v‖^2 ≤ σ 0 := by
    change _ ≤ (inner ℂ (stencilOperator (squareStencil 0) f)
      (stencilOperator (squareStencil 0) p)).re
    rw [dominantStencilOperator_eq_characterFactor,dominantStencilOperator_eq_characterFactor]
    change _ ≤ (inner ℂ v (characterFactorValue (g 2 0 1) 1 p)).re
    change (∑ r ∈ ({1,2,3,4}:Finset ℤ), ((r:ℝ)-1/2)*‖axialL2Projection r v‖^2) ≤ _ at hD
    have h1 : axialL2Projection 1 v = axialL2Projection 1 f :=
      dominantFactor_axialProjection_eq_of_firstTwo 1 (by decide) f hu
    have h2 : axialL2Projection 2 v = axialL2Projection 2 f :=
      dominantFactor_axialProjection_eq_of_firstTwo 2 (by decide) f hu
    norm_num [Finset.sum_insert,Finset.mem_insert,Finset.mem_singleton,h1,h2] at hD
    linarith only [hD]
  have hσ : (49/100:ℝ)*σ 0 ≤ ∑ j : Fin 5, (squareWeightNumerator j:ℝ)/200*σ j := by
    have h := Finset.single_le_sum
      (f := fun j : Fin 5 => (squareWeightNumerator j:ℝ)/200*σ j)
      (fun j _ => mul_nonneg (by positivity) (literalSquare_normalized_momentum_nonneg j u hu))
      (Finset.mem_univ (0:Fin 5))
    change (98:ℝ)/200*σ 0 ≤ _ at h
    convert h using 1
    ring
  dsimp only
  rw [normalizedPencil_im_eq_stencil_squares]
  change _ ≤ (1/50:ℝ)*(inner ℂ f p).re+∑ j : Fin 5, (squareWeightNumerator j:ℝ)/200*σ j
  nlinarith only [hFloor',hD',hσ,sq_nonneg ‖axialL2Projection 3 v‖,sq_nonneg ‖axialL2Projection 4 v‖]

/-- Floor coercivity stays strict on every nonzero positive outer
vector, regardless of the finite row reserve used separately. -/
theorem normalizedPencil_positiveOuter_strict (e : ℝ) (β : TransversePhase)
    (u : formGraph 0) (hu : AxialL2SupportedOn (Ioi (0:ℤ)) (formGraphValue 0 u)) :
    (3/100:ℝ)*‖formGraphValue 0 u‖^2 ≤ (inner ℂ u (normalizedPencil e β u)).im := by
  rw [normalizedPencil_im_eq_stencil_squares]
  have hS : 0 ≤ ∑ j : Fin 5, (squareWeightNumerator j:ℝ)/200*
      (inner ℂ (stencilOperator (squareStencil j) (formGraphValue 0 u))
        (stencilOperator (squareStencil j) (halfShiftGraphMomentum u))).re :=
    Finset.sum_nonneg (fun j _ => mul_nonneg (by positivity) (literalSquare_normalized_momentum_nonneg j u hu))
  linarith only [hS,halfShiftGraphMomentum_real_lower_on_positive u hu]

/-- A shifted-projection triangle estimate recovers an unmodified row
from the dominant factor and the preceding row. -/
theorem axialProjection_sq_le_twice_dominantFactor (r : ℤ) (f : CellL2) :
    ‖axialL2Projection r f‖^2 ≤
      2*‖axialL2Projection r (characterFactorValue (g 2 0 1) 1 f)‖^2+
      2*‖axialL2Projection (r-2) f‖^2 := by
  let a := axialL2Projection r f
  let v := axialL2Projection r (characterFactorValue (g 2 0 1) 1 f)
  let c := axialL2Projection (r-2) f
  let d := characterL2Mul (g 2 0 1) c
  have hSub : a = v-d := by
    simp only [a,v,d,c,axialL2Projection_characterFactor,one_smul,(show g 2 0 1 0 = 2 by rfl),
      add_sub_cancel_right]
  have h := norm_sub_le v d
  rw [← hSub,show ‖d‖ = ‖c‖ from Class38.characterL2Mul_norm_eq _ _] at h
  have hs : ‖a‖^2 ≤ (‖v‖+‖c‖)^2 := pow_le_pow_left₀ (norm_nonneg a) h 2
  change ‖a‖^2 ≤ 2*‖v‖^2+2*‖c‖^2
  nlinarith only [hs,sq_nonneg (‖v‖-‖c‖)]

end PeriodicAcoustic.Class56
