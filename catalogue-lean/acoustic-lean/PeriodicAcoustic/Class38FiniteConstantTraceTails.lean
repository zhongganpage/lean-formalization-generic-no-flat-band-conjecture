import PeriodicAcoustic.Class38FiniteTraceTails
import PeriodicAcoustic.Class38FiniteConstantShell

/-! Constant transverse shells give the same finite-trace estimates through
the exact free Fourier mask. -/

noncomputable section

open Set UnitAddTorus
open scoped Classical InnerProductSpace ComplexConjugate

namespace PeriodicAcoustic.Class38

open Class31 Class37 Class43

attribute [local instance] circleHaarMeasureSpace

/-- Right tail for the actual constant transverse shell on every retained
axial row. The row count contributes only its square root. -/
theorem constantFiniteHopShell_rightTail_opNorm_le
    (α : Cell → ℝ) (hα : Continuous α) {M N : ℕ} (hdeg : AxialProfileDegree M α)
    (J : Finset ℤ) (hJ : ∀ r ∈ J, |r| ≤ (N : ℤ))
    (G : Matrix (Fin 2) (Fin 2) ℝ) (hGsym : ∀ i j, G i j = G j i)
    (b c : TransversePhase) (hA : BoundedField (stationaryField α (fun _ => G) c))
    (hB : BoundedField (stationaryField 0 (fun _ => G) c)) (E : ℝ) (s : ℂ) (hs : ‖s‖ ≤ 1)
    {A ρ L : ℝ} (hA₀ : 0 ≤ A) (hαcap : ‖axialProfileMultiplier α hα‖ ≤ A)
    (hρ : 0 ≤ ρ) (hL : 0 < L) (R : CellL2 →L[ℂ] CellL2)
    (hrows : HasFiniteAxialReferenceRows J (complexFormPencil (stationaryField α (fun _ => G) c) hA E
      (alignedShift (linkedPhase b c 0) (linkedDirection c) s)) R ρ) :
    let χ := constantFiniteHopShellProjection G E L b c J
    ‖(1-χ).comp ((finiteAxialTrace J).comp R)‖ ≤
      Real.sqrt (J.card : ℝ)*(1+finiteAxialRowCap N M A*ρ)/L := by
  dsimp only
  let χ := constantFiniteHopShellProjection G E L b c J
  let D := finiteAxialRowCap N M A
  have hD : 0 ≤ D := finiteAxialRowCap_nonneg N M hA₀
  have hcap := finiteAxialRowCap_controls N M α hα hαcap s hs
  have hcomm := constantFiniteHopShellProjection_commutes_axial G E L b c J
  apply finiteAxialTrace_rightTail_of_row_bounds J χ R hL (by positivity) hcomm
  intro f r hr
  obtain ⟨u,hu,hRu,hweak⟩ := hrows f r hr
  let w := (1-χ) (axialL2Projection r (R f))
  have hw' : w = axialL2Projection r (formGraphValue 0 u-χ (formGraphValue 0 u)) := by
    dsimp only [w]
    rw [sub_apply,one_apply_eq_self,map_sub,hcomm,← hRu]
  have hw (n : Index) : mFourierCoeff w n = if n 0 = r ∧
      (fun j => n j.succ) ∉ freeTransverseShell G (2*Real.pi) E L (shiftedTransversePhase b c r) then
        mFourierCoeff (formGraphValue 0 u) n else 0 := by
    rw [hw']
    exact constantFiniteHopShellProjection_row_complement_coeff G E L b c J hr _ n
  have hv := constant_finiteDegree_axialRow_tail_norm_le α hα G hGsym b c hA hB E s
    hdeg r (hJ r hr) u f hweak hL.le w hw
  calc
    L*‖w‖ ≤ _ := hv
    _ ≤ ‖f‖+D*(ρ*‖f‖) := add_le_add le_rfl (mul_le_mul hcap hu (norm_nonneg _) hD)
    _ = _ := by ring

/-- The original and conjugate-height row estimates give both tails of the
same constant transverse shell. -/
theorem constantFiniteHopShell_bothTails_opNorm_le
    (α : Cell → ℝ) (hα : Continuous α) {M N : ℕ} (hdeg : AxialProfileDegree M α)
    (J : Finset ℤ) (hJ : ∀ r ∈ J, |r| ≤ (N : ℤ))
    (G : Matrix (Fin 2) (Fin 2) ℝ) (hGsym : ∀ i j, G i j = G j i)
    (b c : TransversePhase) (hA : BoundedField (stationaryField α (fun _ => G) c))
    (hB : BoundedField (stationaryField 0 (fun _ => G) c)) (E : ℝ) (s : ℂ) (hs : ‖s‖ ≤ 1)
    {A ρ L : ℝ} (hA₀ : 0 ≤ A) (hαcap : ‖axialProfileMultiplier α hα‖ ≤ A)
    (hρ : 0 ≤ ρ) (hL : 0 < L) (R R' : CellL2 →L[ℂ] CellL2) (hR : R.adjoint = R')
    (hrows : HasFiniteAxialReferenceRows J (complexFormPencil (stationaryField α (fun _ => G) c) hA E
      (alignedShift (linkedPhase b c 0) (linkedDirection c) s)) R ρ)
    (hrows' : HasFiniteAxialReferenceRows J (complexFormPencil (stationaryField α (fun _ => G) c) hA E
      (alignedShift (linkedPhase b c 0) (linkedDirection c) (conj s))) R' ρ) :
    let χ := constantFiniteHopShellProjection G E L b c J
    let d := Real.sqrt (J.card : ℝ)*(1+finiteAxialRowCap N M A*ρ)/L
    ‖(1-χ).comp ((finiteAxialTrace J).comp R)‖ ≤ d ∧
    ‖(R.comp (finiteAxialTrace J)).comp (1-χ)‖ ≤ d := by
  dsimp only
  let χ := constantFiniteHopShellProjection G E L b c J
  refine ⟨constantFiniteHopShell_rightTail_opNorm_le α hα hdeg J hJ G hGsym b c hA hB E s hs
    hA₀ hαcap hρ hL R hrows,?_⟩
  refine finiteAxialTrace_leftTail_of_adjoint J χ R R'
    (constantFiniteHopShellProjection_adjoint G E L b c J) hR ?_
  exact constantFiniteHopShell_rightTail_opNorm_le α hα hdeg J hJ G hGsym b c hA hB E (conj s)
    (by simpa only [Complex.norm_conj] using hs) hA₀ hαcap hρ hL R' hrows'

end PeriodicAcoustic.Class38
