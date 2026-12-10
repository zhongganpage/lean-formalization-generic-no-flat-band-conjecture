import PeriodicAcoustic.Class38LayeredPhasePanel

/-! A common first-phase clearance for every retained ordered axial hop
of a diagonal layered transverse reference. -/

noncomputable section

open UnitAddTorus
open scoped BigOperators

namespace PeriodicAcoustic.Class38

open Class35 Class37 Class43
attribute [local instance] circleHaarMeasureSpace

/-- The common squared-momentum separation per unit of reciprocal shift. -/
def finiteLayeredHopClearance (D : Finset (ℤ × ℤ)) : ℝ :=
  Real.pi^2/((D.card : ℝ)+1)

theorem finiteLayeredHopClearance_pos (D : Finset (ℤ × ℤ)) :
    0 < finiteLayeredHopClearance D := by
  unfold finiteLayeredHopClearance
  positivity

/-- Each strip is indexed by an ordered source-target pair. The shell
separation holds at every first-channel input label and every hop. -/
theorem exists_finiteLayeredHop_phasePanel
    (G : TransverseCell → Fin 2 → Fin 2 → ℝ)
    (hG : ∀ i j, Continuous fun y => G y i j)
    (hGsym : ∀ y i j, G y i j = G y j i)
    (hGpos : ∀ y (z : TransversePhase), z ≠ 0 → 0 < ∑ i, ∑ j, G y i j*(z i*z j))
    (hthin : UniformTransverseThinBand G) :
    ∃ g > 0, ∀ (E c₁ : ℝ) (D : Finset (ℤ × ℤ)),
      ∃ b ∈ transversePhaseBox (2*Real.pi),
        CentralReferenceWeakGap G hG 0 b ![c₁,0] E g ∧
        ∀ e ∈ D, ∀ m q : ℤ, finiteLayeredHopClearance D*|((q : ℝ)+((e.2-e.1 : ℤ) : ℝ)*c₁)| ≤
          |layeredFirstMomentum (b 0) c₁ e.2 (m+q)^2-layeredFirstMomentum (b 0) c₁ e.1 m^2| := by
  obtain ⟨g,hg,h⟩ := exists_layeredTransverse_phasePanel G hG hGsym hGpos hthin
  refine ⟨g,hg,fun E c₁ D => ?_⟩
  let s (i : D) : ℝ := Real.pi*((i.1.1 : ℝ)+(i.1.2 : ℝ))*c₁
  obtain ⟨b,hb,hgap,hclear⟩ := h E ![c₁,0] s
  refine ⟨b,hb,hgap,fun e he m q => ?_⟩
  let ξ := Real.pi/(4*((D.card : ℝ)+1))
  have harg : 2*(e.1 : ℝ)+((e.2-e.1 : ℤ) : ℝ) = (e.1 : ℝ)+(e.2 : ℝ) := by push_cast; ring
  have hclear' (k : ℤ) :
      ξ ≤ |b 0+Real.pi*(2*(e.1 : ℝ)+((e.2-e.1 : ℤ) : ℝ))*c₁+Real.pi*(k : ℝ)| := by
    simpa only [ξ,s,Fintype.card_coe,harg] using hclear ⟨e,he⟩ k
  have hh := layeredFirstMomentum_sq_sub_abs_lower e.1 (e.2-e.1) m q hclear'
  have heq : e.1+(e.2-e.1) = e.2 := by abel
  rw [heq] at hh
  have hcoef (x : ℝ) : 4*Real.pi*x*ξ = finiteLayeredHopClearance D*x := by
    dsimp [ξ,finiteLayeredHopClearance]
    field_simp [show (D.card : ℝ)+1 ≠ 0 by positivity]
  rwa [hcoef] at hh

/-- Padded phases for the transverse reference share every component
except the first transverse momentum. -/
def finiteLayeredHopPaddedPhase (b : TransversePhase) (c₁ : ℝ) (r : ℤ) : Phase :=
  linkedPhase (shiftedTransversePhase b ![c₁,0] r) 0 0

theorem finiteLayeredHopPaddedPhase_eq_except_first (b : TransversePhase) (c₁ : ℝ) (r t : ℤ) :
    ∀ i : Fin 3, i ≠ 1 →
      finiteLayeredHopPaddedPhase b c₁ t i = finiteLayeredHopPaddedPhase b c₁ r i := by
  intro i hi
  fin_cases i
  · rfl
  · exact (hi rfl).elim
  · change (b 1+0*(2*Real.pi*(t : ℝ)))-0*0 =
      (b 1+0*(2*Real.pi*(r : ℝ)))-0*0
    simp

theorem finiteLayeredHopPaddedPhase_firstMomentum (b : TransversePhase) (c₁ : ℝ) (r m : ℤ) :
    2*Real.pi*(m : ℝ)+finiteLayeredHopPaddedPhase b c₁ r 1 =
      layeredFirstMomentum (b 0) c₁ r m := by
  change 2*Real.pi*(m : ℝ)+(b 0+c₁*(2*Real.pi*(r : ℝ))-0*0) = _
  rw [layeredFirstMomentum]
  ring

/-- A single cutoff tied to the axial degree covers the displacement
budget of every hop in that degree. -/
theorem finiteLayeredHop_displacement_budget {M N : ℕ} (c₁ : ℝ) {r t : ℤ}
    (hhop : |t-r| ≤ (M : ℤ)) (hN : 2*(M : ℝ)*|c₁| ≤ N) :
    2*|((t-r : ℤ) : ℝ)*c₁| ≤ N := by
  rw [abs_mul,← Int.cast_abs,← mul_assoc]
  have h : (↑|t-r| : ℝ) ≤ M := by exact_mod_cast hhop
  exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h (by norm_num))
    (abs_nonneg c₁)).trans hN

end PeriodicAcoustic.Class38

