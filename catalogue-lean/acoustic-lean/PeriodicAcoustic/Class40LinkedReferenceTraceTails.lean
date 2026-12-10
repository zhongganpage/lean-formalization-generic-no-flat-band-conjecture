import PeriodicAcoustic.Class39ReferenceTraceTails

/-! Free-shell trace bounds for the reference built entirely from the
actual linked pencil. Its inner and outer blocks use the same coefficients. -/

noncomputable section

open Set UnitAddTorus
open scoped Classical ComplexConjugate InnerProductSpace

namespace PeriodicAcoustic.Class40

open Class31 Class35 Class37 Class38 Class39 Class43

attribute [local instance] circleHaarMeasureSpace

theorem linkedReference_rightTail_opNorm_le
    (α : Cell → ℝ) (hα : Continuous α) (hαs : SmoothPeriodicScalar (fun x => (α x : ℂ)))
    (G : Matrix (Fin 2) (Fin 2) ℝ) (hGsym : ∀ i j, G i j = G j i)
    (b c : TransversePhase) (hA : BoundedField (stationaryField α (fun _ => G) c))
    (hB : BoundedField (stationaryField 0 (fun _ => G) c)) (E : ℝ) (s : ℂ)
    (V : CellL2 →L[ℂ] CellL2) (N : ℕ) {J : ℕ} (rows : Finset ℤ)
    (hRows : ∀ r ∈ rows, |r| ≤ (J:ℤ))
    {ρ L : ℝ} (hρ : 0 ≤ ρ) (hL : 0 < L) (R : CellL2 →L[ℂ] CellL2) :
    let z := alignedShift (linkedPhase b c 0) (linkedDirection c) s
    let T := complexPencilWithPotential (stationaryField α (fun _ => G) c) hA E V z
    HasHalfShiftReferenceRows N T T R ρ →
    let χ := constantFiniteHopShellProjection G E L b c rows
    ‖(1-χ).comp ((finiteAxialTrace rows).comp R)‖ ≤
      Real.sqrt (rows.card : ℝ)*(1+smoothAxialRowCap J s α hα hαs V*ρ)/L := by
  dsimp only
  intro hrows
  let χ := constantFiniteHopShellProjection G E L b c rows
  let D := smoothAxialRowCap J s α hα hαs V
  have hD : 0 ≤ D := smoothAxialRowCap_nonneg J s α hα hαs V
  have hcomm := constantFiniteHopShellProjection_commutes_axial G E L b c rows
  apply finiteAxialTrace_rightTail_of_row_bounds rows χ R hL (by positivity) hcomm
  intro f r hr
  obtain ⟨u,hu,hRu,hweak⟩ := hrows f r
  let w := (1-χ) (axialL2Projection r (R f))
  have hw' : w = axialL2Projection r (formGraphValue 0 u-χ (formGraphValue 0 u)) := by
    dsimp only [w]
    rw [sub_apply,one_apply_eq_self,map_sub,hcomm,← hRu]
  have hw (n : Index) : mFourierCoeff w n = if n 0 = r ∧
      (fun j => n j.succ) ∉ freeTransverseShell G (2*Real.pi) E L (shiftedTransversePhase b c r) then
        mFourierCoeff (formGraphValue 0 u) n else 0 := by
    rw [hw']
    exact constantFiniteHopShellProjection_row_complement_coeff G E L b c rows hr _ n
  simp only [halfShiftReferenceBlockPencil,ite_self] at hweak
  calc
    L*‖w‖ ≤ ‖f‖+D*‖formGraphValue 0 u‖ :=
      constant_smooth_axialRow_tail_norm_le α hα hαs G hGsym b c hA hB E s V r
        (hRows r hr) u f hweak hL.le w hw
    _ ≤ ‖f‖+D*(ρ*‖f‖) := add_le_add le_rfl (mul_le_mul_of_nonneg_left hu hD)
    _ = _ := by ring

theorem linkedReference_bothTails_opNorm_le
    (α : Cell → ℝ) (hα : Continuous α) (hαs : SmoothPeriodicScalar (fun x => (α x : ℂ)))
    (G : Matrix (Fin 2) (Fin 2) ℝ) (hGsym : ∀ i j, G i j = G j i)
    (b c : TransversePhase) (hA : BoundedField (stationaryField α (fun _ => G) c))
    (hB : BoundedField (stationaryField 0 (fun _ => G) c)) (E : ℝ) (s : ℂ)
    (V : CellL2 →L[ℂ] CellL2) (N : ℕ) {J : ℕ} (rows : Finset ℤ)
    (hRows : ∀ r ∈ rows, |r| ≤ (J:ℤ))
    {ρ L : ℝ} (hρ : 0 ≤ ρ) (hL : 0 < L) (R R' : CellL2 →L[ℂ] CellL2) (hR : R.adjoint = R') :
    let z := alignedShift (linkedPhase b c 0) (linkedDirection c) s
    let z' := alignedShift (linkedPhase b c 0) (linkedDirection c) (conj s)
    let T := complexPencilWithPotential (stationaryField α (fun _ => G) c) hA E V z
    let T' := complexPencilWithPotential (stationaryField α (fun _ => G) c) hA E V z'
    HasHalfShiftReferenceRows N T T R ρ → HasHalfShiftReferenceRows N T' T' R' ρ →
    let χ := constantFiniteHopShellProjection G E L b c rows
    let d := Real.sqrt (rows.card : ℝ)*(1+smoothAxialRowCap J s α hα hαs V*ρ)/L
    ‖(1-χ).comp ((finiteAxialTrace rows).comp R)‖ ≤ d ∧
    ‖(R.comp (finiteAxialTrace rows)).comp (1-χ)‖ ≤ d := by
  dsimp only
  intro hrows hrows'
  let χ := constantFiniteHopShellProjection G E L b c rows
  refine ⟨linkedReference_rightTail_opNorm_le α hα hαs G hGsym b c hA hB
    E s V N rows hRows hρ hL R hrows,?_⟩
  refine finiteAxialTrace_leftTail_of_adjoint rows χ R R'
    (constantFiniteHopShellProjection_adjoint G E L b c rows) hR ?_
  simpa only [smoothAxialRowCap,Complex.norm_conj] using linkedReference_rightTail_opNorm_le
    α hα hαs G hGsym b c hA hB E (conj s) V N rows hRows hρ hL R' hrows'

end PeriodicAcoustic.Class40
