import PeriodicAcoustic.Class49

/-! Exact transverse detuning geometry for the five material shifts.
The nine independent pairs have corner radius at most 533262.5. -/

open UnitAddTorus

namespace PeriodicAcoustic.Class59

abbrev TransverseMode := Fin 2 → ℤ
abbrev TransversePhase := Fin 2 → ℝ

/-- The five shifts in the source threshold table. -/
def resonantShift : Fin 5 → TransverseMode :=
  ![![1,0],![2,0],![1,1],![2,1],![0,1]]

def detuningThreshold : Fin 5 → ℚ := ![540,590,490,260,750]
def diskWidth : ℚ := 25000
def comparisonCutoff : ℚ := 558263

def shiftNormSq (i : Fin 5) : ℚ :=
  (resonantShift i 0 : ℚ)^2+(resonantShift i 1 : ℚ)^2

def projectionHalfWidth (i : Fin 5) : ℚ :=
  (detuningThreshold i+shiftNormSq i)/2

def shiftDet (i j : Fin 5) : ℤ :=
  resonantShift i 0*resonantShift j 1-resonantShift i 1*resonantShift j 0

/-- The exact largest squared corner radius of the two strips, for an
independent pair. The total definition also applies when the determinant vanishes. -/
def cornerRadiusSq (i j : Fin 5) : ℚ :=
  let a : ℚ := resonantShift i 0
  let b : ℚ := resonantShift i 1
  let c : ℚ := resonantShift j 0
  let d : ℚ := resonantShift j 1
  let A := projectionHalfWidth i
  let B := projectionHalfWidth j
  ((c^2+d^2)*A^2+(a^2+b^2)*B^2+2*|a*c+b*d| *A*B)/(shiftDet i j : ℚ)^2

def independentPair : Fin 9 → Fin 5 × Fin 5 :=
  ![(0,2),(0,3),(0,4),(1,2),(1,3),(1,4),(2,3),(2,4),(3,4)]

def sourceCornerRadiusSq : Fin 9 → ℚ :=
  ![3399425/10,5267725/10,2141705/10,1776825/10,2065225/10,
    1630525/10,5332625/10,5272625/10,20551625/100]

theorem sourceCornerRadiusSq_exact (q : Fin 9) :
    shiftDet (independentPair q).1 (independentPair q).2 ≠ 0 ∧
      cornerRadiusSq (independentPair q).1 (independentPair q).2 = sourceCornerRadiusSq q := by
  have h : ∀ i : Fin 9, shiftDet (independentPair i).1 (independentPair i).2 ≠ 0 ∧
      cornerRadiusSq (independentPair i).1 (independentPair i).2 = sourceCornerRadiusSq i := by
    decide +kernel
  exact h q

theorem cornerRadiusSq_le (i j : Fin 5) (h : shiftDet i j ≠ 0) :
    cornerRadiusSq i j ≤ 5332625/10 := by
  have hall : ∀ i j : Fin 5, shiftDet i j ≠ 0 → cornerRadiusSq i j ≤ 5332625/10 := by
    decide +kernel
  exact hall i j h

private theorem radius_le_two_strips (a b c d A B x y : ℝ)
    (hdet : a*d-b*c ≠ 0) (hA : |a*x+b*y| ≤ A) (hB : |c*x+d*y| ≤ B) :
    x^2+y^2 ≤ ((c^2+d^2)*A^2+(a^2+b^2)*B^2+2*|a*c+b*d| *A*B)/(a*d-b*c)^2 := by
  let u := a*x+b*y
  let v := c*x+d*y
  have hAn : 0 ≤ A := (abs_nonneg u).trans hA
  have hBn : 0 ≤ B := (abs_nonneg v).trans hB
  have hu2 : u^2 ≤ A^2 := by
    simpa only [sq_abs] using (sq_le_sq₀ (abs_nonneg u) hAn).mpr hA
  have hv2 : v^2 ≤ B^2 := by
    simpa only [sq_abs] using (sq_le_sq₀ (abs_nonneg v) hBn).mpr hB
  have huv : |u*v| ≤ A*B := by
    rw [abs_mul]
    exact mul_le_mul hA hB (abs_nonneg v) hAn
  have hcross : -(a*c+b*d)*(u*v) ≤ |a*c+b*d| *(A*B) := by
    calc
      _ ≤ |-(a*c+b*d)*(u*v)| := le_abs_self _
      _ = |a*c+b*d| *|u*v| := by rw [abs_mul,abs_neg]
      _ ≤ _ := mul_le_mul_of_nonneg_left huv (abs_nonneg _)
  have heq : (x^2+y^2)*(a*d-b*c)^2 =
      (c^2+d^2)*u^2+(a^2+b^2)*v^2-2*(a*c+b*d)*(u*v) := by
    dsimp only [u,v]
    ring
  apply (le_div_iff₀ (sq_pos_of_ne_zero hdet)).mpr
  rw [heq]
  nlinarith only [mul_le_mul_of_nonneg_left hu2 (show 0 ≤ c^2+d^2 by positivity),
    mul_le_mul_of_nonneg_left hv2 (show 0 ≤ a^2+b^2 by positivity),hcross]

def transverseRadiusSq (p : TransversePhase) : ℝ := p 0^2+p 1^2

def shiftDot (p : TransversePhase) (i : Fin 5) : ℝ :=
  (resonantShift i 0 : ℝ)*p 0+(resonantShift i 1 : ℝ)*p 1

private theorem cornerRadiusSq_cast (i j : Fin 5) :
    (cornerRadiusSq i j : ℝ) =
      (((resonantShift j 0 : ℝ)^2+(resonantShift j 1 : ℝ)^2)*(projectionHalfWidth i : ℝ)^2+
        ((resonantShift i 0 : ℝ)^2+(resonantShift i 1 : ℝ)^2)*(projectionHalfWidth j : ℝ)^2+
        2*|(resonantShift i 0 : ℝ)*(resonantShift j 0 : ℝ)+
          (resonantShift i 1 : ℝ)*(resonantShift j 1 : ℝ)| *
          (projectionHalfWidth i : ℝ)*(projectionHalfWidth j : ℝ))/(shiftDet i j : ℝ)^2 := by
  unfold cornerRadiusSq
  push_cast
  rfl

/-- The physical real radius is bounded by the exact rational
corner value once both projected strip inequalities hold. -/
theorem transverseRadiusSq_le_corner (p : TransversePhase) (i j : Fin 5)
    (hdet : shiftDet i j ≠ 0)
    (hi : |shiftDot p i| ≤ (projectionHalfWidth i : ℝ))
    (hj : |shiftDot p j| ≤ (projectionHalfWidth j : ℝ)) :
    transverseRadiusSq p ≤ (cornerRadiusSq i j : ℝ) := by
  have hd : ((shiftDet i j : ℤ) : ℝ) ≠ 0 := by exact_mod_cast hdet
  have he : ((shiftDet i j : ℤ) : ℝ) =
      (resonantShift i 0 : ℝ)*(resonantShift j 1 : ℝ)-
        (resonantShift i 1 : ℝ)*(resonantShift j 0 : ℝ) := by
    simp [shiftDet]
  rw [he] at hd
  rw [cornerRadiusSq_cast,he]
  exact radius_le_two_strips _ _ _ _ _ _ _ _ hd hi hj

def transverseMomentum (β : TransversePhase) (m : TransverseMode) : TransversePhase :=
  fun j => (m j : ℝ)+β j

def freeTransverseEnergy (β : TransversePhase) (m : TransverseMode) : ℝ :=
  transverseRadiusSq (transverseMomentum β m)

/-- An actual transverse edge with one of the source material shifts
and strictly smaller than its source detuning threshold. -/
def resonantEdge (β : TransversePhase) (m n : TransverseMode) (i : Fin 5) : Prop :=
  (n = m+resonantShift i ∨ n = m-resonantShift i) ∧
    |freeTransverseEnergy β n-freeTransverseEnergy β m| < (detuningThreshold i : ℝ)

private theorem freeTransverseEnergy_add_shift (β : TransversePhase) (m : TransverseMode) (i : Fin 5) :
    freeTransverseEnergy β (m+resonantShift i)-freeTransverseEnergy β m =
      2*shiftDot (transverseMomentum β m) i+(shiftNormSq i : ℝ) := by
  simp only [freeTransverseEnergy,transverseRadiusSq,transverseMomentum,shiftDot,shiftNormSq,
    Pi.add_apply,Int.cast_add,Rat.cast_add,Rat.cast_pow,Rat.cast_intCast]
  ring

private theorem freeTransverseEnergy_sub_shift (β : TransversePhase) (m : TransverseMode) (i : Fin 5) :
    freeTransverseEnergy β (m-resonantShift i)-freeTransverseEnergy β m =
      -(2*shiftDot (transverseMomentum β m) i)+(shiftNormSq i : ℝ) := by
  simp only [freeTransverseEnergy,transverseRadiusSq,transverseMomentum,shiftDot,shiftNormSq,
    Pi.sub_apply,Int.cast_sub,Rat.cast_add,Rat.cast_pow,Rat.cast_intCast]
  ring

theorem resonantEdge_dot_bound (β : TransversePhase) (m n : TransverseMode) (i : Fin 5)
    (h : resonantEdge β m n i) :
    |shiftDot (transverseMomentum β m) i| ≤ (projectionHalfWidth i : ℝ) := by
  have hWidth : (projectionHalfWidth i : ℝ) = ((detuningThreshold i : ℝ)+(shiftNormSq i : ℝ))/2 := by
    simp [projectionHalfWidth]
  have hnorm : 0 ≤ (shiftNormSq i : ℝ) := by unfold shiftNormSq; positivity
  rw [hWidth]
  obtain ⟨hn,hgap⟩ := h
  rcases hn with rfl|rfl
  · rw [freeTransverseEnergy_add_shift] at hgap
    exact abs_le.mpr ⟨by linarith only [(abs_lt.mp hgap).1,hnorm],
      by linarith only [(abs_lt.mp hgap).2,hnorm]⟩
  · rw [freeTransverseEnergy_sub_shift] at hgap
    exact abs_le.mpr ⟨by linarith only [(abs_lt.mp hgap).2,hnorm],
      by linarith only [(abs_lt.mp hgap).1,hnorm]⟩

/-- At the literal cutoff and above, a high transverse vertex cannot be
incident to two low-detuning edges in independent directions. -/
theorem no_independent_resonant_incident_shifts (β : TransversePhase) (e : ℝ)
    (he : (comparisonCutoff : ℝ) ≤ e) (m n n' : TransverseMode) (i j : Fin 5)
    (hHigh : e-(diskWidth : ℝ) ≤ freeTransverseEnergy β m)
    (hi : resonantEdge β m n i) (hj : resonantEdge β m n' j) : shiftDet i j = 0 := by
  by_contra hDet
  have hc := transverseRadiusSq_le_corner (transverseMomentum β m) i j hDet
    (resonantEdge_dot_bound β m n i hi) (resonantEdge_dot_bound β m n' j hj)
  have hmax : (cornerRadiusSq i j : ℝ) ≤ ((5332625/10 : ℚ) : ℝ) := by
    exact_mod_cast cornerRadiusSq_le i j hDet
  norm_num [comparisonCutoff,diskWidth] at he hHigh hmax
  unfold freeTransverseEnergy at hHigh
  linarith only [he,hHigh,hc,hmax]

end PeriodicAcoustic.Class59
