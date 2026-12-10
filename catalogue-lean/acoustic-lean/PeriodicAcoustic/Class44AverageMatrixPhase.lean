import PeriodicAcoustic.Class44AverageRowPhase
import PeriodicAcoustic.Class44LayeredRowAssembly
import PeriodicAcoustic.Class41LayeredShiftClearance

/-! The finite omitted matrix has small physical shell compression
at the phase selected from the common row Fourier budget. -/

noncomputable section

open Filter Set UnitAddTorus
open scoped ContDiff InnerProductSpace Topology

namespace PeriodicAcoustic.Class44

open Class35 Class37 Class38 Class39 Class41 Class43

/-- The exact transverse multiplier of an omitted axial pair, expressed
in the two transverse circles used by the row Fourier estimates. -/
def layeredOmittedPairRow (N : ℕ) (s : ℂ) (d U : Cell → ℝ)
    (hd : Continuous d) (hU : Continuous U) (r m : ℤ) : C(UnitAddCircle × UnitAddCircle, ℂ) :=
  layeredRowOnTwoCircles (omittedShellMatrixEnvelope N s d U hd hU r m)

/-- A common decaying Fourier budget for the exact retained axial pairs
supplies the finite physical matrix estimate in the layered criterion.
Fix the cutoff, complex momentum, finite rows, shell width and target
tolerance first. One eventual index set then works for every energy in
the prescribed nonnegative windows, with its physical padding chosen
using the same ellipticity floor. -/
theorem eventually_exists_layeredOmittedMatrix_clearance_of_rowBudget
    (F B : UnitAddCircle → ℝ) (hF : Continuous F) (hB : Continuous B)
    (hFs : ContDiff ℝ ∞ (fun z : ℝ => F (z : UnitAddCircle)))
    (hBs : ContDiff ℝ ∞ (fun z : ℝ => B (z : UnitAddCircle)))
    {Bmin Bmax Flo Fhi a : ℝ} (hFlo : 0 < Flo) (hFbounds : ∀ z, Flo ≤ F z ∧ F z ≤ Fhi)
    (hBmin : 0 < Bmin) (hBbounds : ∀ z, Bmin ≤ B z ∧ B z ≤ Bmax)
    (ha : 0 < a) (hBa : ∀ z, a ≤ B z) (hFa : ∀ z, a ≤ F z)
    (hG : ∀ i j, Continuous (fun y => layeredTransverseMatrix B 0 F y i j))
    (hGsym : ∀ y i j, layeredTransverseMatrix B 0 F y i j = layeredTransverseMatrix B 0 F y j i)
    (hG₀ : ∀ y (z : TransversePhase), 0 ≤ ∑ i, ∑ j, layeredTransverseMatrix B 0 F y i j*(z i*z j))
    {ι : Type*} (l : Filter ι) (S : ι → Set ℝ) (hS : ∀ j, S j ⊆ Ici 0)
    (N : ℕ) (s : ℂ) (rows : Finset ℤ) {L δ : ℝ} (hL : 0 ≤ L) (hδ : 0 < δ)
    (d U : ι → Cell → ℝ) (hd : ∀ j, Continuous (d j)) (hU : ∀ j, Continuous (U j))
    (cap : ι → ℤ → ℤ → ℤ → ℝ) (mass : ι → ℤ → ℝ) {C : ℝ} (hC : 0 ≤ C)
    (he : ∀ j, ∀ r ∈ rows, ∀ m ∈ rows,
      SmoothPeriodicScalar (rowTransverseSymbol (layeredOmittedPairRow N s (d j) (U j) (hd j) (hU j) r m)))
    (hc : ∀ j, ∀ r ∈ rows, ∀ m ∈ rows, ∀ n, 0 ≤ cap j r m n)
    (h₀ : ∀ j, ∀ r ∈ rows, ∀ m ∈ rows, ∀ n x,
      let e := layeredOmittedPairRow N s (d j) (U j) (hd j) (hU j) r m
      ‖rowLastSymbol (rowFourierCoefficient e n) x‖ ≤ cap j r m n)
    (h₁ : ∀ j, ∀ r ∈ rows, ∀ m ∈ rows, ∀ n x,
      let e := layeredOmittedPairRow N s (d j) (U j) (hd j) (hU j) r m
      ‖scalarMomentum 2 (rowLastSymbol (rowFourierCoefficient e n)) x‖ ≤ cap j r m n)
    (hm₀ : ∀ j n, 0 ≤ mass j n)
    (hcap : ∀ j, ∀ r ∈ rows, ∀ m ∈ rows, ∀ n, (cap j r m n)^2 ≤ mass j n)
    (hSum : ∀ j, Summable (mass j)) (hMass : ∀ j, (∑' n, mass j n) ≤ C)
    (hvan : ∀ n, Tendsto (fun j => mass j n) l (𝓝 0)) :
    ∀ᶠ j in l, ∀ E ∈ S j, ∃ (b : TransversePhase) (p : ℝ)
      (hell : RealElliptic (stationaryField (fun _ => p) (layeredTransverseMatrix B 0 F) 0) a),
      let χ := finitePaddedShellProjection rows
        (fun r => (paddedTransverseRowShell (layeredTransverseMatrix B 0 F)
          hG hGsym p ha hell b 0 E L r).starProjection)
      let K := finiteOmittedAxialMatrix N rows
        (class39OmittedBlocks s (axialProfileMultiplier (d j) (hd j)) (axialProfileMultiplier (U j) (hU j)))
      ‖χ.comp (K.comp χ)‖ ≤ δ := by
  classical
  let R := ↥rows × ↥rows
  let e (j : ι) (r : R) := layeredOmittedPairRow N s (d j) (U j) (hd j) (hU j) r.1.val r.2.val
  let M := (rows.card : ℝ)^2
  let ε := δ/(M+1)
  have hM : 0 ≤ M := sq_nonneg _
  have hDen : 0 < M+1 := by positivity
  have hε : 0 < ε := div_pos hδ hDen
  have hFactor : M*ε ≤ δ := by
    dsimp only [ε]
    rw [← mul_div_assoc]
    apply (div_le_iff₀ hDen).mpr
    linarith only [hδ]
  have hPhase := eventually_exists_layeredPhysicalRowPhase F B hF hB hFs hBs hFlo hFbounds
    hBmin hBbounds hL ha hG hGsym hG₀ l e
    (fun j r => he j r.1.val r.1.property r.2.val r.2.property)
    (fun j r n => cap j r.1.val r.2.val n)
    (fun j r n => hc j r.1.val r.1.property r.2.val r.2.property n)
    (fun j r n x => h₀ j r.1.val r.1.property r.2.val r.2.property n x)
    (fun j r n x => h₁ j r.1.val r.1.property r.2.val r.2.property n x)
    mass hC hm₀ (fun j r n => hcap j r.1.val r.1.property r.2.val r.2.property n)
    hSum hMass hvan hε
  filter_upwards [hPhase] with j hj
  intro E hE
  obtain ⟨p,hp,hell,hPad⟩ := exists_layeredPadding_above_shell B F ha hBa hFa E L
  obtain ⟨b,_,hRow⟩ := hj E (hS j hE) p hp hell hPad
  let G := layeredTransverseMatrix B 0 F
  let β : TransversePhase := ![b.1,b.2]
  let Q (r : ℤ) := (paddedTransverseRowShell G hG hGsym p ha hell β 0 E L r).starProjection
  have hQ (r : ℤ) (_ : r ∈ rows) : (Q r).adjoint = Q r :=
    ((ContinuousLinearMap.eq_adjoint_iff _ _).mpr
      (fun u v => (paddedTransverseRowShell G hG hGsym p ha hell β 0 E L r).starProjection_isSymmetric u v)).symm
  have hZero (r : ℤ) (_ : r ∈ rows) (x : CellL2) : axialL2Projection 0 (Q r x) = Q r x :=
    paddedTransverseRowShell_axialZero_fixed G hG hGsym hG₀ hp ha hell β 0 hPad r
      (Submodule.starProjection_apply_mem _ x)
  have hRows (r : ℤ) (hr : r ∈ rows) (m : ℤ) (hm : m ∈ rows) :
      ‖(Q r).comp ((continuousScalarL2Mul (rowTransverseSymbol (e j (⟨r,hr⟩,⟨m,hm⟩)))).comp (Q m))‖ ≤ ε := by
    change ‖(paddedTransverseRowShell G hG hGsym p ha hell β 0 E L r).starProjection.comp
      ((continuousScalarL2Mul (rowTransverseSymbol (e j (⟨r,hr⟩,⟨m,hm⟩)))).comp
        (paddedTransverseRowShell G hG hGsym p ha hell β 0 E L m).starProjection)‖ ≤ ε
    rw [paddedTransverseRowShellProjection_unlinked_eq_zero_row G hG hGsym p ha hell β E L r,
      paddedTransverseRowShellProjection_unlinked_eq_zero_row G hG hGsym p ha hell β E L m]
    exact (hRow (⟨r,hr⟩,⟨m,hm⟩)).le
  refine ⟨β,p,hell,?_⟩
  exact (finiteOmittedAxialMatrix_layeredShell_norm_le_of_rowBounds N rows s (d j) (U j)
    (hd j) (hU j) Q hQ hZero ε hRows).trans hFactor

end PeriodicAcoustic.Class44
