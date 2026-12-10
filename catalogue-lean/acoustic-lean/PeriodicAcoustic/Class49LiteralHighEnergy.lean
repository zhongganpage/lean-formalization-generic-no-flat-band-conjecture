import PeriodicAcoustic.Class49RawSignPhysical
import PeriodicAcoustic.Class40ZeroSlopeHighEnergy
import PeriodicAcoustic.PassiveRankOneThomas

/-! The literal Class 49 tensor has the qualitative Class 40 high-energy
cutoff at its original transverse strength. -/

noncomputable section

open Filter Set UnitAddTorus
open scoped ContDiff BigOperators

namespace PeriodicAcoustic.Class49

open Class35 Class39 Class40 Class43

/-- At the literal coefficients, the verified high-energy comparison
excludes every sufficiently high real energy. -/
theorem exists_highEnergy_noFlatOn_tensor :
    ∃ T : ℝ, NoFlatOn tensor.field (Ici T) := by
  have hs : SmoothPeriodicScalar (fun x => (alpha x : ℂ)) := by
    have h := tensor.entry_smooth_lift 0 0
    simp only [field_axial] at h
    exact Complex.ofRealCLM.contDiff.comp h
  obtain ⟨B,hB,hBudget⟩ := exists_axialDerivativesBounded_of_smooth hs 4
  let C : Matrix (Fin 2) (Fin 2) ℝ := 1
  have hCsym (i j : Fin 2) : C i j = C j i := by
    simp only [C,Matrix.one_apply,Eq.comm (a := i) (b := j)]
  have hC (v : TransversePhase) : (1:ℝ)*(v 0^2+v 1^2) ≤ transverseQuadratic C v := by
    norm_num [C,transverseQuadratic,Fin.sum_univ_two,Matrix.one_apply,pow_two]
  have hαFloor (x : Cell) : (1/50 : ℝ) ≤ alpha x := by
    have hcos (q : Index) : cosine q x ≤ 1 :=
      (Complex.re_le_norm _).trans (((mFourier q).norm_coe_le_norm x).trans_eq (mFourier_norm (n := q)))
    linarith only [alpha_floor x,hcos (g 0 1 0),hcos (g 0 1 1)]
  obtain ⟨ε,hε,T,h⟩ := exists_highEnergy_smallError_noFlatOn_of_constant_transverse C hCsym
    (by norm_num : (0:ℝ) < 1) hC alpha hs (by norm_num : (0:ℝ) < 1/50) hB hαFloor hBudget
  have h0 : realCoordinateDeriv 0 (0 : Cell → ℝ) = 0 :=
    funext fun _ => deriv_const _ _
  have he (m : ℕ) : (realCoordinateDeriv 0)^[m] (0 : Cell → ℝ) = 0 := by
    induction m with
    | zero => rfl
    | succ m ih => rw [Function.iterate_succ_apply',ih,h0]
  have hp : SmoothPeriodicScalar (fun x : Cell => ((0 : Cell → ℝ) x : ℂ)) := by
    change ContDiff ℝ ∞ (fun _ : Phase => (0:ℂ))
    exact contDiff_const
  have hpe : AxialDerivativesBounded 4 ε (0 : Cell → ℝ) := by
    intro n _ x
    rw [he n,Pi.zero_apply,abs_zero]
    exact hε.le
  refine ⟨T,?_⟩
  have ht : tensor.field = stationaryField alpha (fun _ => C) 0 := rawSign_tensor_stationary
  rw [ht]
  simpa only [add_zero] using h 0 hp hpe

end PeriodicAcoustic.Class49
