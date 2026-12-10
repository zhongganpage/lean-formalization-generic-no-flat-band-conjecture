import Mathlib.Analysis.Fourier.AddCircle
import Mathlib.Analysis.PSeries
import Mathlib.LinearAlgebra.Dimension.RankNullity
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.Analysis.Real.Pi.Bounds

/-! Weighted circle Fourier coefficients give a continuous representative,
so imposing the values at finitely many interval endpoints is a
finite-dimensional linear constraint. -/

noncomputable section

open MeasureTheory
open scoped ENNReal

namespace PeriodicAcoustic.Class41

private def circleWeight (n : ℤ) : ℝ := 1+|(n : ℝ)|

private theorem circleWeight_pos (n : ℤ) : 0 < circleWeight n := by
  unfold circleWeight
  positivity

private theorem summable_circleWeight_inv_sq :
    Summable (fun n : ℤ => ((circleWeight n)⁻¹)^2) := by
  apply Summable.of_nat_of_neg
  · have h : Summable (fun n : ℕ => 1/((n : ℝ)^2)) :=
      Real.summable_one_div_nat_pow.mpr (by decide : 1 < 2)
    have h' := (summable_nat_add_iff 1).mpr h
    refine h'.congr ?_
    intro n
    simp only [circleWeight,Int.cast_natCast,abs_of_nonneg (show 0 ≤ (n : ℝ) from Nat.cast_nonneg n),Nat.cast_add,
      Nat.cast_one,inv_pow,one_div,add_comm]
  · have h : Summable (fun n : ℕ => 1/((n : ℝ)^2)) :=
      Real.summable_one_div_nat_pow.mpr (by decide : 1 < 2)
    have h' := (summable_nat_add_iff 1).mpr h
    refine h'.congr ?_
    intro n
    simp only [circleWeight,Int.cast_neg,Int.cast_natCast,abs_neg,abs_of_nonneg
      (show 0 ≤ (n : ℝ) from Nat.cast_nonneg n),
      Nat.cast_add,Nat.cast_one,inv_pow,one_div,add_comm]

/-- The first weighted square moment implies absolute convergence of the
circle Fourier coefficients. The reciprocal weight is square summable. -/
theorem summable_norm_circleFourier_of_weighted_sq (c : ℤ → ℂ)
    (hc : Summable (fun n : ℤ => ((1+|(n : ℝ)|)*‖c n‖)^2)) :
    Summable (fun n => ‖c n‖) := by
  let F : lp (fun _ : ℤ => ℝ) 2 :=
    ⟨fun n => circleWeight n*‖c n‖, (memℓp_gen_iff (by norm_num : 0 < (2 : ℝ≥0∞).toReal)).mpr (by
      refine hc.congr ?_
      intro n
      rw [ENNReal.toReal_ofNat,Real.rpow_two,Real.norm_eq_abs,
        abs_of_nonneg (mul_nonneg (circleWeight_pos n).le (norm_nonneg _))]
      rfl)⟩
  let G : lp (fun _ : ℤ => ℝ) 2 :=
    ⟨fun n => (circleWeight n)⁻¹, (memℓp_gen_iff (by norm_num : 0 < (2 : ℝ≥0∞).toReal)).mpr (by
      refine summable_circleWeight_inv_sq.congr ?_
      intro n
      rw [ENNReal.toReal_ofNat,Real.rpow_two,Real.norm_eq_abs,
        abs_of_nonneg (inv_nonneg.mpr (circleWeight_pos n).le)])⟩
  have hConj : (2 : ℝ≥0∞).toReal.HolderConjugate (2 : ℝ≥0∞).toReal := by
    simpa only [ENNReal.toReal_ofNat] using Real.HolderConjugate.two_two
  refine (lp.summable_mul hConj F G).congr ?_
  intro n
  change ‖circleWeight n*‖c n‖‖ * ‖(circleWeight n)⁻¹‖ = ‖c n‖
  rw [Real.norm_eq_abs,Real.norm_eq_abs,
    abs_of_nonneg (mul_nonneg (circleWeight_pos n).le (norm_nonneg _)),
    abs_of_nonneg (inv_nonneg.mpr (circleWeight_pos n).le),mul_right_comm,
    mul_inv_cancel₀ (circleWeight_pos n).ne',one_mul]

local instance circleOnePos : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

/-- An absolute Fourier sequence converges in the uniform norm. -/
theorem summable_circleFourier_series (c : ℤ → ℂ) (hc : Summable (fun n => ‖c n‖)) :
    Summable (fun n => c n • @fourier 1 n) := by
  apply Summable.of_norm
  simpa only [norm_smul,fourier_norm,mul_one] using hc

/-- The actual shifted momentum controls the first weighted square moment
whenever the mass and the shifted derivative belong to the circle L² space. -/
theorem summable_circleFourier_weighted_sq_of_shiftedMomentum
    (b : ℝ) (c : ℤ → ℂ) (hc : Summable (fun n => ‖c n‖^2))
    (hm : Summable (fun n : ℤ => ‖((2*Real.pi*(n:ℝ)+b : ℝ) : ℂ)*c n‖^2)) :
    Summable (fun n : ℤ => ((1+|(n : ℝ)|)*‖c n‖)^2) := by
  apply Summable.of_nonneg_of_le (fun n => sq_nonneg _) _
    ((hc.mul_left (2*(1+|b|)^2)).add (hm.mul_left 2))
  intro n
  let q : ℝ := 2*Real.pi*(n:ℝ)+b
  have hq : |(n:ℝ)| ≤ |q|+|b| := by
    have hπ : 1 ≤ 2*Real.pi := by linarith [Real.pi_gt_three]
    calc
      _ ≤ (2*Real.pi)*|(n:ℝ)| := le_mul_of_one_le_left (abs_nonneg _) hπ
      _ = |q-b| := by
        dsimp only [q]
        rw [add_sub_cancel_right,abs_mul,abs_of_nonneg (show 0 ≤ 2*Real.pi by positivity)]
      _ ≤ _ := abs_sub _ _
  have h1 : 0 ≤ (1+|(n:ℝ)|)*‖c n‖ := by positivity
  have h2 : (1+|(n:ℝ)|)*‖c n‖ ≤ ((1+|b|)+|q|)*‖c n‖ :=
    mul_le_mul_of_nonneg_right (by linarith [hq]) (norm_nonneg _)
  calc
    _ ≤ (((1+|b|)+|q|)*‖c n‖)^2 := pow_le_pow_left₀ h1 h2 2
    _ ≤ 2*((1+|b|)*‖c n‖)^2+2*(|q| * ‖c n‖)^2 := by
      nlinarith only [sq_nonneg (((1+|b|)*‖c n‖)-(|q| * ‖c n‖))]
    _ = _ := by
      simp only [norm_mul,Complex.norm_real,Real.norm_eq_abs,q]
      ring

abbrev CircleFourierL2 := Lp ℂ 2 (@AddCircle.haarAddCircle 1 circleOnePos)

private def continuousCircleToL2 : C(AddCircle (1 : ℝ),ℂ) →L[ℂ] CircleFourierL2 :=
  ContinuousMap.toLp 2 AddCircle.haarAddCircle ℂ

/-- A weighted Fourier vector has a continuous representative in its actual
circle L² class. The representative is the uniform Fourier sum. -/
theorem exists_continuous_circleFourier_repr_of_weighted_sq (f : CircleFourierL2)
    (hf : Summable (fun n : ℤ => ((1+|(n : ℝ)|)*‖fourierCoeff f n‖)^2)) :
    ∃ g : C(AddCircle (1 : ℝ),ℂ), ContinuousMap.toLp 2 AddCircle.haarAddCircle ℂ g = f ∧
      HasSum (fun n => fourierCoeff f n • @fourier 1 n) g := by
  let c := fourierCoeff f
  have hS := summable_circleFourier_series c (summable_norm_circleFourier_of_weighted_sq c hf)
  let g := ∑' n, c n • @fourier 1 n
  have hg : HasSum (fun n => c n • @fourier 1 n) g := hS.hasSum
  refine ⟨g,?_,hg⟩
  have hL := continuousCircleToL2.hasSum hg
  have hF := hasSum_fourier_series_L2 f
  have hm (n : ℤ) : continuousCircleToL2 (c n • @fourier 1 n) =
      c n • fourierLp 2 n := by
    rw [map_smul]
    rfl
  simp only [hm] at hL
  exact hL.unique hF

/-- A finite-dimensional Fourier family can be constrained to vanish at
all marked nodes at a dimension cost of at most the number of nodes. -/
theorem exists_circleFourier_nodeTrace {X : Type*} [AddCommGroup X] [Module ℂ X]
    [FiniteDimensional ℂ X] (F : X →ₗ[ℂ] CircleFourierL2)
    (hF : ∀ u : X, Summable
      (fun n : ℤ => ((1+|(n : ℝ)|)*‖fourierCoeff (F u) n‖)^2))
    (J : Finset (AddCircle (1 : ℝ))) :
    ∃ G : X →ₗ[ℂ] C(AddCircle (1 : ℝ),ℂ),
      (∀ u, ContinuousMap.toLp 2 AddCircle.haarAddCircle ℂ (G u) = F u) ∧
      ∃ S : Submodule ℂ X, (∀ u, u ∈ S ↔ ∀ z ∈ J, G u z = 0) ∧
        Module.finrank ℂ X ≤ J.card+Module.finrank ℂ S := by
  classical
  have hLift (u : X) : ∃ g : C(AddCircle (1 : ℝ),ℂ), continuousCircleToL2 g = F u :=
    let ⟨g,hg,_⟩ := exists_continuous_circleFourier_repr_of_weighted_sq (F u) (hF u)
    ⟨g,hg⟩
  choose g hg using hLift
  have hInject : Function.Injective continuousCircleToL2 :=
    ContinuousMap.toLp_injective AddCircle.haarAddCircle
  let G : X →ₗ[ℂ] C(AddCircle (1 : ℝ),ℂ) :=
    { toFun := g
      map_add' := fun x y => hInject (by simp only [map_add,hg])
      map_smul' := fun s x => hInject (by simp only [RingHom.id_apply,map_smul,hg]) }
  let P : X →ₗ[ℂ] (J → ℂ) :=
    LinearMap.pi fun z : J => (ContinuousMap.evalCLM ℂ (z : AddCircle (1 : ℝ))).toLinearMap.comp G
  refine ⟨G,hg,P.ker,?_,?_⟩
  · intro u
    change (P u = 0) ↔ _
    constructor
    · intro hu z hz
      exact congrFun hu ⟨z,hz⟩
    · intro hu
      funext z
      exact hu z z.property
  · have hdim := P.finrank_range_add_finrank_ker
    have hr := Submodule.finrank_le P.range
    rw [Module.finrank_pi, Fintype.card_coe] at hr
    exact hdim.symm.trans_le (Nat.add_le_add_right hr _)

/-- In a physical circle channel the mass summability is automatic.
Square summability of its shifted momentum is enough for nodal traces. -/
theorem exists_circleFourier_nodeTrace_of_shiftedMomentum
    {X : Type*} [AddCommGroup X] [Module ℂ X] [FiniteDimensional ℂ X]
    (b : ℝ) (F : X →ₗ[ℂ] CircleFourierL2)
    (hF : ∀ u : X, Summable
      (fun n : ℤ => ‖((2*Real.pi*(n:ℝ)+b : ℝ) : ℂ)*fourierCoeff (F u) n‖^2))
    (J : Finset (AddCircle (1 : ℝ))) :
    ∃ G : X →ₗ[ℂ] C(AddCircle (1 : ℝ),ℂ),
      (∀ u, ContinuousMap.toLp 2 AddCircle.haarAddCircle ℂ (G u) = F u) ∧
      ∃ S : Submodule ℂ X, (∀ u, u ∈ S ↔ ∀ z ∈ J, G u z = 0) ∧
        Module.finrank ℂ X ≤ J.card+Module.finrank ℂ S :=
  exists_circleFourier_nodeTrace F (fun u =>
    summable_circleFourier_weighted_sq_of_shiftedMomentum b _
      (hasSum_sq_fourierCoeff (F u)).summable (hF u)) J

end PeriodicAcoustic.Class41
