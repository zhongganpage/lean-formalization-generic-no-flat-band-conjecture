import PeriodicAcoustic.Class37ConstantTransverseGap
import PeriodicAcoustic.Class37LowerEdge

/-! Explicit central omission radii for constant transverse matrices. -/

noncomputable section

open MeasureTheory Set UnitAddTorus
open scoped BigOperators InnerProductSpace

namespace PeriodicAcoustic.Class37

open Class35 Class43
attribute [local instance] circleHaarMeasureSpace

/-- The number of central axial labels counted by the phase panel. -/
def centralAxialCount (N : ℕ) : ℕ :=
  (Finset.Icc (-(N : ℤ)) (N : ℤ)).card

theorem centralAxialCount_eq (N : ℕ) : centralAxialCount N = 2*N+1 := by
  unfold centralAxialCount
  rw [Int.card_Icc]
  omega

/-- An explicit uniform closed-window radius proportional to the planar
ellipse Jacobian and inversely proportional to the number of labels. -/
def constantTransverseCentralRadius (N : ℕ) (M : Matrix (Fin 2) (Fin 2) ℝ) : ℝ :=
  Real.pi*Real.sqrt M.det/((centralAxialCount N : ℝ)+1)

theorem constantTransverseCentralRadius_pos (N : ℕ) (M : Matrix (Fin 2) (Fin 2) ℝ) (hdet : 0 < M.det) :
    0 < constantTransverseCentralRadius N M := by
  unfold constantTransverseCentralRadius
  positivity

theorem exists_constant_transverse_central_closed_bands
    (N : ℕ) (M : Matrix (Fin 2) (Fin 2) ℝ) (hMsym : ∀ i j, M i j = M j i)
    {a : ℝ} (ha : 0 < a)
    (hell : ∀ x : TransversePhase, a*(x 0^2+x 1^2) ≤ transverseQuadratic M x)
    (c : TransversePhase) (E : ℝ) :
    let g := constantTransverseCentralRadius N M
    ∃ b ∈ transversePhaseBox (2*Real.pi), ∀ r ∈ Finset.Icc (-(N : ℤ)) (N : ℤ),
      ∀ F ∈ Icc (E-g) (E+g), ¬ TransverseWeakPresent (fun _ => M) (shiftedTransversePhase b c r) F := by
  let g := constantTransverseCentralRadius N M
  let J := Finset.Icc (-(N : ℤ)) (N : ℤ)
  let offset (i : J) : TransversePhase := (2*Real.pi*(i.1 : ℝ)) • c
  obtain ⟨hd,hdet⟩ := transverseQuadratic_floor_diagonal_det_pos M hMsym ha hell
  have hg := constantTransverseCentralRadius_pos N M hdet
  have hp : 0 < 2*Real.pi := by positivity
  have hsqr : 0 < Real.sqrt M.det := Real.sqrt_pos.2 hdet
  have hcard : Fintype.card J = centralAxialCount N := Fintype.card_coe _
  have hBudget : (Fintype.card J : ℝ)*(2*Real.pi*(2*g)/Real.sqrt M.det) < (2*Real.pi)^2 := by
    rw [hcard]
    let n : ℝ := centralAxialCount N
    have hn₀ : 0 ≤ n := Nat.cast_nonneg _
    have hn : 0 < n+1 := by positivity
    have heq : 2*Real.pi*(2*g)/Real.sqrt M.det = (2*Real.pi)^2/(n+1) := by
      unfold g constantTransverseCentralRadius n
      field_simp [hsqr.ne',show (centralAxialCount N : ℝ)+1 ≠ 0 from hn.ne']
    rw [heq]
    change n*((2*Real.pi)^2/(n+1)) < _
    rw [← mul_div_assoc]
    apply (div_lt_iff₀ hn).mpr
    nlinarith only [sq_pos_of_pos hp]
  obtain ⟨b,hb,hclear⟩ := exists_phase_transverseEnergy_gap (ι := J) M hMsym hd hdet
    hp (by positivity : 0 ≤ 2*g) offset (fun _ => E) hBudget
  refine ⟨b,hb,fun r hr F hF hpres => ?_⟩
  have hM₀ (x : TransversePhase) : 0 ≤ transverseQuadratic M x :=
    (mul_nonneg ha.le (add_nonneg (sq_nonneg _) (sq_nonneg _))).trans (hell x)
  have htrans := (transversePresent_iff_transverseWeakPresent
    (fun _ => M) (fun _ _ => continuous_const) (shiftedTransversePhase b c r) F).mpr hpres
  obtain ⟨m,hm⟩ := (constant_transversePresent_iff M hMsym hM₀ _ F).mp htrans
  have hshift : shiftedTransversePhase b c r + transverseLatticeShift (2*Real.pi) m =
      b+(offset ⟨r,hr⟩+transverseLatticeShift (2*Real.pi) m) := by
    funext i
    simp only [shiftedTransversePhase,offset,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
    ring
  have hfar := hclear ⟨r,hr⟩ m
  rw [← hshift,hm] at hfar
  have hnear : |F-E| ≤ g := abs_le.mpr ⟨by linarith only [hF.1],by linarith only [hF.2]⟩
  linarith only [hfar,hnear,hg]

end PeriodicAcoustic.Class37
