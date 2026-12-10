import PeriodicAcoustic.ContrastEndpointPhases
import PeriodicAcoustic.ShellGradientProduct

/-! The seven fixed-phase contrast joins from the low-energy shell
comparisons. Each closed endpoint follows from the two material
saturations and the exact nonzero momentum dots. -/

open MeasureTheory UnitAddTorus
open scoped BigOperators

namespace PeriodicAcoustic

attribute [local instance] circleHaarMeasureSpace

private def fixedJoinCornerPairs : Fin 7 → (Fin 3 × Fin 4) × (Fin 3 × Fin 4) :=
  ![((1,0),(1,1)), ((1,1),(1,2)), ((1,2),(1,3)), ((1,3),(2,0)),
    ((2,0),(2,1)), ((2,1),(2,2)), ((0,1),(0,2))]

private theorem fixedJoinCornerPairsCheck :
    ∀ r : Fin 7, let c := contrastFixedMomentumJoin r
      let old := (fixedJoinCornerPairs r).1
      let new := (fixedJoinCornerPairs r).2
      c.oldAxes.card = old.2.val ∧ c.newAxes.card = new.2.val ∧
      (cornerShellPair old.1 old.2).2 = c.oldLevel ∧
      (cornerShellPair new.1 new.2).1 = c.newLevel ∧
      (cornerShellPair old.1 old.2).1 < c.newLevel ∧
      c.oldLevel < (cornerShellPair new.1 new.2).2 ∧ c.newLevel < c.oldLevel := by
  decide +kernel

variable (A : Field) (hA : BoundedField A) (hsym : ∀ x i j, A x i j = A x j i)
  {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (hell : RealElliptic A a)
  (hupper : ∀ x (z : Phase), (∑ i, ∑ j, A x i j * (z i*z j)) ≤ b * ∑ i, z i ^ 2)

include hA hsym ha hb hell hupper

/-- At the exact touching contrast in any fixed comparison row, the
joining energy is not flat. -/
theorem not_flat_contrastFixedMomentumJoin (r : Fin 7)
    (hjoin : b * ((contrastFixedMomentumJoin r).newLevel : ℝ) =
      a * ((contrastFixedMomentumJoin r).oldLevel : ℝ)) :
    ¬ Flat A (a * (Real.pi^2 * ((contrastFixedMomentumJoin r).oldLevel : ℝ))) := by
  let c := contrastFixedMomentumJoin r
  let old := (fixedJoinCornerPairs r).1
  let new := (fixedJoinCornerPairs r).2
  let E := a * (Real.pi^2 * (c.oldLevel : ℝ))
  obtain ⟨holdCard,hnewCard,hold,hnew,holdStrict,hnewStrict,hle⟩ := fixedJoinCornerPairsCheck r
  change (cornerShellPair old.1 old.2).2 = c.oldLevel at hold
  change (cornerShellPair new.1 new.2).1 = c.newLevel at hnew
  change b * (c.newLevel : ℝ) = a * (c.oldLevel : ℝ) at hjoin
  have hπ : 0 < Real.pi^2 := by positivity
  have hOld : E = a * (Real.pi^2 * ((cornerShellPair old.1 old.2).2 : ℝ)) := by rw [hold]
  have hNew : E = b * (Real.pi^2 * ((cornerShellPair new.1 new.2).1 : ℝ)) := by
    rw [hnew]
    calc
      _ = (a * (c.oldLevel : ℝ)) * Real.pi^2 := by dsimp [E]; ring
      _ = (b * (c.newLevel : ℝ)) * Real.pi^2 := by rw [hjoin]
      _ = _ := by ring
  have hOldStrict : b * (Real.pi^2 * ((cornerShellPair old.1 old.2).1 : ℝ)) < E := by
    rw [hNew, hnew]
    exact mul_lt_mul_of_pos_left (mul_lt_mul_of_pos_left (by exact_mod_cast holdStrict) hπ) hb
  have hNewStrict : E < a * (Real.pi^2 * ((cornerShellPair new.1 new.2).2 : ℝ)) := by
    rw [hOld,hold]
    exact mul_lt_mul_of_pos_left (mul_lt_mul_of_pos_left (by exact_mod_cast hnewStrict) hπ) ha
  have hab : a ≠ b := by
    intro h
    rw [← h] at hjoin
    have he := mul_left_cancel₀ ha.ne' hjoin
    exact hle.ne (by exact_mod_cast he)
  change ¬ Flat A E
  refine not_flat_halfShift_cornerShellPair_join_of_gradient_product A hA hsym ha hb hell hupper
    c.oldAxes c.newAxes old.1 new.1 old.2 new.2 holdCard hnewCard hab
    hOldStrict hOld hNew hNewStrict ?_
  intro u v hu hv hsu hsv
  refine shiftedGradient_dot_not_ae_zero u v hu hv _ _ hsu hsv ?_
  intro n hn m hm
  have hn' := (Finset.mem_filter.mp hn).2.trans hold
  have hm' := (Finset.mem_filter.mp hm).2.trans hnew
  exact halfShiftAxes_momentum_dot_ne_zero (contrastJoinMomentum_fixed_ne_zero r n m hn' hm')

private theorem not_flat_contrastFixedMomentumJoin_by_levels (r : Fin 7) (old new : ℤ)
    (hold : (contrastFixedMomentumJoin r).oldLevel = old)
    (hnew : (contrastFixedMomentumJoin r).newLevel = new)
    (hjoin : (new : ℝ) * b = (old : ℝ) * a) :
    ¬ Flat A ((old : ℝ) * a * Real.pi^2) := by
  have h : b * ((contrastFixedMomentumJoin r).newLevel : ℝ) =
      a * ((contrastFixedMomentumJoin r).oldLevel : ℝ) := by
    rw [hold,hnew]
    simpa only [mul_comm] using hjoin
  have hflat := not_flat_contrastFixedMomentumJoin A hA hsym ha hb hell hupper r h
  rw [hold] at hflat
  rwa [show a * (Real.pi^2 * (old : ℝ)) = (old : ℝ) * a * Real.pi^2 by ring] at hflat

theorem not_flat_contrast_join_5 (hjoin : 2*b = 5*a) :
    ¬ Flat A (5*a*Real.pi^2) :=
  not_flat_contrastFixedMomentumJoin_by_levels A hA hsym ha hb hell hupper 6 5 2 rfl rfl hjoin

theorem not_flat_contrast_join_12 (hjoin : 9*b = 12*a) :
    ¬ Flat A (12*a*Real.pi^2) :=
  not_flat_contrastFixedMomentumJoin_by_levels A hA hsym ha hb hell hupper 0 12 9 rfl rfl hjoin

theorem not_flat_contrast_join_13 (hjoin : 10*b = 13*a) :
    ¬ Flat A (13*a*Real.pi^2) :=
  not_flat_contrastFixedMomentumJoin_by_levels A hA hsym ha hb hell hupper 1 13 10 rfl rfl hjoin

theorem not_flat_contrast_join_14 (hjoin : 11*b = 14*a) :
    ¬ Flat A (14*a*Real.pi^2) :=
  not_flat_contrastFixedMomentumJoin_by_levels A hA hsym ha hb hell hupper 2 14 11 rfl rfl hjoin

theorem not_flat_contrast_join_19 (hjoin : 16*b = 19*a) :
    ¬ Flat A (19*a*Real.pi^2) :=
  not_flat_contrastFixedMomentumJoin_by_levels A hA hsym ha hb hell hupper 3 19 16 rfl rfl hjoin

theorem not_flat_contrast_join_20 (hjoin : 17*b = 20*a) :
    ¬ Flat A (20*a*Real.pi^2) :=
  not_flat_contrastFixedMomentumJoin_by_levels A hA hsym ha hb hell hupper 4 20 17 rfl rfl hjoin

theorem not_flat_contrast_join_21 (hjoin : 18*b = 21*a) :
    ¬ Flat A (21*a*Real.pi^2) :=
  not_flat_contrastFixedMomentumJoin_by_levels A hA hsym ha hb hell hupper 5 21 18 rfl rfl hjoin

end PeriodicAcoustic
