import PeriodicAcoustic.Class39ReferenceRowTail
import PeriodicAcoustic.Class38FiniteConstantShell

/-! Both complementary free-shell tails of the Class 39 reference. -/

noncomputable section

open Set UnitAddTorus
open scoped Classical ComplexConjugate InnerProductSpace

namespace PeriodicAcoustic.Class39

open Class31 Class35 Class37 Class38 Class43

attribute [local instance] circleHaarMeasureSpace

def halfShiftReferenceRowCap (J : ℕ) (s : ℂ) (α : Cell → ℝ) (hα : Continuous α)
    (hαs : SmoothPeriodicScalar (fun x => (α x : ℂ))) (a₀ : ℝ) (W V : CellL2 →L[ℂ] CellL2) : ℝ :=
  max (smoothAxialRowCap J s α hα hαs (W+V))
    (smoothAxialRowCap J s (fun _ => a₀) continuous_const contDiff_const V)

theorem halfShiftReferenceRowCap_nonneg (J : ℕ) (s : ℂ) (α : Cell → ℝ) (hα : Continuous α)
    (hαs : SmoothPeriodicScalar (fun x => (α x : ℂ))) (a₀ : ℝ) (W V : CellL2 →L[ℂ] CellL2) :
    0 ≤ halfShiftReferenceRowCap J s α hα hαs a₀ W V :=
  (smoothAxialRowCap_nonneg J s α hα hαs (W+V)).trans (le_max_left _ _)

theorem halfShiftReferenceRowCap_conj (J : ℕ) (s : ℂ) (α : Cell → ℝ) (hα : Continuous α)
    (hαs : SmoothPeriodicScalar (fun x => (α x : ℂ))) (a₀ : ℝ) (W V : CellL2 →L[ℂ] CellL2) :
    halfShiftReferenceRowCap J (conj s) α hα hαs a₀ W V = halfShiftReferenceRowCap J s α hα hαs a₀ W V := by
  simp only [halfShiftReferenceRowCap,smoothAxialRowCap,Complex.norm_conj]

theorem constantHalfShiftReference_rightTail_opNorm_le
    (α : Cell → ℝ) (hα : Continuous α) (hαs : SmoothPeriodicScalar (fun x => (α x : ℂ)))
    (a₀ : ℝ) (G : Matrix (Fin 2) (Fin 2) ℝ) (hGsym : ∀ i j, G i j = G j i)
    (b : TransversePhase) (hA : BoundedField (stationaryField α (fun _ => G) 0))
    (hA₀ : BoundedField (stationaryField (fun _ => a₀) (fun _ => G) 0))
    (hB : BoundedField (stationaryField 0 (fun _ => G) 0)) (E : ℝ) (s : ℂ)
    (W V : CellL2 →L[ℂ] CellL2) (N : ℕ) {J : ℕ} (rows : Finset ℤ)
    (hRows : ∀ r ∈ rows, |r| ≤ (J:ℤ))
    {ρ L : ℝ} (hρ : 0 ≤ ρ) (hL : 0 < L) (R : CellL2 →L[ℂ] CellL2) :
    let z := alignedShift (linkedPhase b 0 0) (linkedDirection 0) s
    let Tout := complexPencilWithPotential (stationaryField α (fun _ => G) 0) hA E (W+V) z
    let Tin := complexPencilWithPotential (stationaryField (fun _ => a₀) (fun _ => G) 0) hA₀ E V z
    HasHalfShiftReferenceRows N Tout Tin R ρ →
    let χ := constantFiniteHopShellProjection G E L b 0 rows
    ‖(1-χ).comp ((finiteAxialTrace rows).comp R)‖ ≤
      Real.sqrt (rows.card : ℝ)*(1+halfShiftReferenceRowCap J s α hα hαs a₀ W V*ρ)/L := by
  dsimp only
  intro hrows
  let χ := constantFiniteHopShellProjection G E L b 0 rows
  let D := halfShiftReferenceRowCap J s α hα hαs a₀ W V
  have hD : 0 ≤ D := halfShiftReferenceRowCap_nonneg J s α hα hαs a₀ W V
  have hcomm := constantFiniteHopShellProjection_commutes_axial G E L b 0 rows
  apply finiteAxialTrace_rightTail_of_row_bounds rows χ R hL (by positivity) hcomm
  intro f r hr
  obtain ⟨u,hu,hRu,hweak⟩ := hrows f r
  let w := (1-χ) (axialL2Projection r (R f))
  have hw' : w = axialL2Projection r (formGraphValue 0 u-χ (formGraphValue 0 u)) := by
    dsimp only [w]
    rw [sub_apply,one_apply_eq_self,map_sub,hcomm,← hRu]
  have hw (n : Index) : mFourierCoeff w n = if n 0 = r ∧
      (fun j => n j.succ) ∉ freeTransverseShell G (2*Real.pi) E L (shiftedTransversePhase b 0 r) then
        mFourierCoeff (formGraphValue 0 u) n else 0 := by
    rw [hw']
    exact constantFiniteHopShellProjection_row_complement_coeff G E L b 0 rows hr _ n
  have hv : L*‖w‖ ≤ ‖f‖+D*‖formGraphValue 0 u‖ := by
    unfold halfShiftReferenceBlockPencil at hweak
    by_cases hc : |finiteReferenceLabel N r| ≤ (N:ℤ)
    · simp only [ite_eq_left hc] at hweak
      exact (constant_smooth_axialRow_tail_norm_le (fun _ => a₀) continuous_const contDiff_const G hGsym
        b 0 hA₀ hB E s V r (hRows r hr) u f hweak hL.le w hw).trans
        (add_le_add le_rfl (mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _)))
    · simp only [ite_eq_right hc] at hweak
      exact (constant_smooth_axialRow_tail_norm_le α hα hαs G hGsym b 0 hA hB E s (W+V)
        r (hRows r hr) u f hweak hL.le w hw).trans
        (add_le_add le_rfl (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _)))
  calc
    L*‖w‖ ≤ _ := hv
    _ ≤ ‖f‖+D*(ρ*‖f‖) := add_le_add le_rfl (mul_le_mul_of_nonneg_left hu hD)
    _ = _ := by ring

theorem constantHalfShiftReference_bothTails_opNorm_le
    (α : Cell → ℝ) (hα : Continuous α) (hαs : SmoothPeriodicScalar (fun x => (α x : ℂ)))
    (a₀ : ℝ) (G : Matrix (Fin 2) (Fin 2) ℝ) (hGsym : ∀ i j, G i j = G j i)
    (b : TransversePhase) (hA : BoundedField (stationaryField α (fun _ => G) 0))
    (hA₀ : BoundedField (stationaryField (fun _ => a₀) (fun _ => G) 0))
    (hB : BoundedField (stationaryField 0 (fun _ => G) 0)) (E τ : ℝ)
    (W V : CellL2 →L[ℂ] CellL2) (N : ℕ) {J : ℕ} (rows : Finset ℤ)
    (hRows : ∀ r ∈ rows, |r| ≤ (J:ℤ))
    {ρ L : ℝ} (hρ : 0 ≤ ρ) (hL : 0 < L) (R R' : CellL2 →L[ℂ] CellL2) (hR : R.adjoint = R') :
    let Tout := complexPencilWithPotential (stationaryField α (fun _ => G) 0) hA E (W+V) (halfShiftPhase b τ)
    let Tin := complexPencilWithPotential (stationaryField (fun _ => a₀) (fun _ => G) 0) hA₀ E V (halfShiftPhase b τ)
    let Uout := complexPencilWithPotential (stationaryField α (fun _ => G) 0) hA E (W+V) (halfShiftPhase b (-τ))
    let Uin := complexPencilWithPotential (stationaryField (fun _ => a₀) (fun _ => G) 0) hA₀ E V (halfShiftPhase b (-τ))
    HasHalfShiftReferenceRows N Tout Tin R ρ → HasHalfShiftReferenceRows N Uout Uin R' ρ →
    let χ := constantFiniteHopShellProjection G E L b 0 rows
    let D := halfShiftReferenceRowCap J ((Real.pi:ℂ)+(τ:ℂ)*Complex.I) α hα hαs a₀ W V
    let d := Real.sqrt (rows.card : ℝ)*(1+D*ρ)/L
    ‖(1-χ).comp ((finiteAxialTrace rows).comp R)‖ ≤ d ∧
    ‖(R.comp (finiteAxialTrace rows)).comp (1-χ)‖ ≤ d := by
  dsimp only
  intro hrows hrows'
  let χ := constantFiniteHopShellProjection G E L b 0 rows
  let s := (Real.pi:ℂ)+(τ:ℂ)*Complex.I
  refine ⟨constantHalfShiftReference_rightTail_opNorm_le α hα hαs a₀ G hGsym b hA hA₀ hB
    E s W V N rows hRows hρ hL R hrows,?_⟩
  refine finiteAxialTrace_leftTail_of_adjoint rows χ R R'
    (constantFiniteHopShellProjection_adjoint G E L b 0 rows) hR ?_
  have hs : conj s = (Real.pi:ℂ)+((-τ:ℝ):ℂ)*Complex.I := by
    simp only [s,map_add,map_mul,Complex.conj_ofReal,Complex.conj_I,Complex.ofReal_neg]
    ring
  have hconj := constantHalfShiftReference_rightTail_opNorm_le α hα hαs a₀ G hGsym b hA hA₀ hB
    E (conj s) W V N rows hRows hρ hL R'
  have hrowsConj : HasHalfShiftReferenceRows N
      (complexPencilWithPotential (stationaryField α (fun _ => G) 0) hA E (W+V)
        (alignedShift (linkedPhase b 0 0) (linkedDirection 0) (conj s)))
      (complexPencilWithPotential (stationaryField (fun _ => a₀) (fun _ => G) 0) hA₀ E V
        (alignedShift (linkedPhase b 0 0) (linkedDirection 0) (conj s))) R' ρ := by
    rw [hs]
    exact hrows'
  simpa only [halfShiftReferenceRowCap_conj] using hconj hrowsConj

end PeriodicAcoustic.Class39
