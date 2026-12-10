import PeriodicAcoustic.Class44AverageMatrixPhase
import PeriodicAcoustic.Class44RowPhaseBudget

/-! The exact omitted row needs three bounded vertical derivatives and
fixed first-mode decay through the second derivative. -/

noncomputable section

open Filter Set UnitAddTorus
open scoped ContDiff Topology

namespace PeriodicAcoustic.Class44

open Class35 Class37 Class38 Class39 Class41 Class43

/-- The actual omitted pair's vertical derivative levels produce the
summable common Fourier budget and the exact finite physical matrix
clearance. Derivative bounds are needed through level three and the
fixed-mode limits only through level two. -/
theorem eventually_exists_layeredOmittedMatrix_clearance_of_rowLevels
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
    (he : ∀ j (r : ↥rows × ↥rows), SmoothPeriodicScalar (rowTransverseSymbol
      (layeredOmittedPairRow N s (d j) (U j) (hd j) (hU j) r.1.val r.2.val)))
    (hLevels : ∃ (f : ι → (↥rows × ↥rows) → Fin 4 → UnitAddCircle × UnitAddCircle → ℂ)
      (M : (↥rows × ↥rows) → Fin 4 → ℝ),
      (∀ i r k, Continuous (f i r k)) ∧
      (∀ i r (z X : UnitAddCircle), f i r 0 (z,X) =
        layeredOmittedPairRow N s (d i) (U i) (hd i) (hU i) r.1.val r.2.val (X,z)) ∧
      (∀ i r (k : Fin 3) (t : ℝ) (X : UnitAddCircle),
        HasDerivAt (fun v : ℝ => f i r k.castSucc ((v : UnitAddCircle),X))
          (f i r k.succ ((t : UnitAddCircle),X)) t) ∧
      (∀ i r k z X, ‖f i r k (z,X)‖ ≤ M r k) ∧
      (∀ r h (k : Fin 3), TendstoUniformly
        (fun i z => fourierCoeff (fun X => f i r k.castSucc (z,X)) h) 0 l)) :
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
  let e (i : ι) (r : R) := layeredOmittedPairRow N s (d i) (U i) (hd i) (hU i) r.1.val r.2.val
  obtain ⟨f,M,hf,hZero,hDeriv,hBound,hVan⟩ := hLevels
  obtain ⟨cap,mass,C,hC,hc,h₀,h₁,hm₀,hcap,hSum,hMass,hvan⟩ :=
    exists_rowPhase_squareBudget l e f hf hZero hDeriv M hBound hVan
  let cap' (i : ι) (r m n : ℤ) := if hr : r ∈ rows then
    if hm : m ∈ rows then cap i (⟨r,hr⟩,⟨m,hm⟩) n else 0 else 0
  refine eventually_exists_layeredOmittedMatrix_clearance_of_rowBudget F B hF hB hFs hBs
    hFlo hFbounds hBmin hBbounds ha hBa hFa hG hGsym hG₀ l S hS N s rows hL hδ d U hd hU
    cap' mass hC (fun i r hr m hm => he i (⟨r,hr⟩,⟨m,hm⟩)) ?_ ?_ ?_ hm₀ ?_ hSum hMass hvan
  · intro i r hr m hm n
    simpa only [cap',dite_eq_left hr,dite_eq_left hm] using hc i (⟨r,hr⟩,⟨m,hm⟩) n
  · intro i r hr m hm n x
    simpa only [cap',dite_eq_left hr,dite_eq_left hm] using h₀ i (⟨r,hr⟩,⟨m,hm⟩) n x
  · intro i r hr m hm n x
    simpa only [cap',dite_eq_left hr,dite_eq_left hm] using h₁ i (⟨r,hr⟩,⟨m,hm⟩) n x
  · intro i r hr m hm n
    simpa only [cap',dite_eq_left hr,dite_eq_left hm] using hcap i (⟨r,hr⟩,⟨m,hm⟩) n

end PeriodicAcoustic.Class44
