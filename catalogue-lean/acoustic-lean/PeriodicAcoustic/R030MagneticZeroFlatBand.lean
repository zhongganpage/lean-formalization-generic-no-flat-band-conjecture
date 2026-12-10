import PeriodicAcoustic.R030MagneticFibre

/-! The smooth genus-one null section gives a zero eigenvector of the
actual nonnegative self-adjoint unbounded Bloch fibre. -/

noncomputable section

open scoped InnerProductSpace

namespace PeriodicAcoustic.Remark030

def RegularZeroChernLaw (degree : (Position → MagneticMatrix) → ℤ) : Prop :=
  ∀ P B, PeriodicHermitianLine P B → Nonempty (PositiveRegularSectionZero P) → degree P = 1

def GenusOneIndexLaw (degree : (Position → MagneticMatrix) → ℤ) : Prop :=
  ∀ P B, PeriodicHermitianLine P B → 0 < degree P →
    ∀ k : Fin 2 → ℝ, ∃ u : MagneticSection, u ≠ 0 ∧
      (∀ i, ContDiff ℝ ⊤ (fun p => u p i)) ∧ LatticePeriodic u ∧
      (∀ p, (P p).mulVec (u p) = u p) ∧ lineHolomorphicFactor B k u = 0

/-- The actual graph of the weighted adjoint product, with its outer
adjoint domain included. -/
def IsMagneticSandwich (k : Fin 2 → ℝ)
    (L : MagneticFourierL2 →ₗ.[ℂ] MagneticFourierL2) : Prop :=
  let P := magneticFibreFactor k
  ∀ x y : MagneticFourierL2, (x,y) ∈ L.graph ↔ ∃ u : P.domain, (u : MagneticFourierL2) = x ∧
    ∃ hq : magneticFibreWeight (P u) ∈ P.adjoint.domain,
      P.adjoint ⟨magneticFibreWeight (P u),hq⟩ = y

theorem magneticSandwich_exists_selfAdjoint (k : Fin 2 → ℝ) :
    ∃ L : MagneticFourierL2 →ₗ.[ℂ] MagneticFourierL2, IsSelfAdjoint L ∧ IsMagneticSandwich k L :=
  exists_closed_weightedFactor_selfAdjoint (magneticFibreFactor k) (fourierFactor_closed _ _)
    (fourierFactor_dense _ _) magneticFibreWeight magneticFibreWeight_symmetric zero_lt_one
    (fun v => by simpa only [one_mul] using magneticFibreWeight_positive v)

theorem magneticSandwich_nonnegative {k : Fin 2 → ℝ}
    {L : MagneticFourierL2 →ₗ.[ℂ] MagneticFourierL2}
    (hL : IsMagneticSandwich k L) {x y : MagneticFourierL2} (h : (x,y) ∈ L.graph) :
    0 ≤ (inner ℂ x y).re := by
  let P := magneticFibreFactor k
  obtain ⟨u,hu,hq,hy⟩ := (hL x y).mp h
  have he := P.adjoint_isFormalAdjoint (fourierFactor_dense _ _) ⟨magneticFibreWeight (P u),hq⟩ u
  change inner ℂ (P.adjoint ⟨magneticFibreWeight (P u),hq⟩) (u : MagneticFourierL2) =
    inner ℂ (magneticFibreWeight (P u)) (P u) at he
  rw [hy,hu] at he
  have hr := congrArg Complex.re he
  have hre : (inner ℂ x y).re = (inner ℂ (P u) (magneticFibreWeight (P u))).re := by
    exact ((inner_re_symm (𝕜 := ℂ) x y).trans hr).trans (inner_re_symm (𝕜 := ℂ) _ _)
  rw [hre]
  exact (sq_nonneg _).trans (magneticFibreWeight_positive (P u))

theorem magneticSandwich_zero_eigenvalue {k : Fin 2 → ℝ}
    {L : MagneticFourierL2 →ₗ.[ℂ] MagneticFourierL2}
    (hL : IsMagneticSandwich k L) {x : MagneticFourierL2}
    (hx : (x,0) ∈ (magneticFibreFactor k).graph) : (x,0) ∈ L.graph := by
  let P := magneticFibreFactor k
  obtain ⟨u,hu,h0⟩ := (LinearPMap.mem_graph_iff P).mp hx
  apply (hL x 0).mpr
  refine ⟨u,hu,?_⟩
  change ∃ hq : magneticFibreWeight (P u) ∈ P.adjoint.domain,
    P.adjoint ⟨magneticFibreWeight (P u),hq⟩ = 0
  rw [h0,map_zero]
  exact ⟨P.adjoint.domain.zero_mem, P.adjoint.toFun.map_zero⟩

/-- On the full two-channel L² space every real phase has the exact
nonnegative elliptic fibre and a nonzero zero eigenvector. The only
topological/complex-geometric inputs are the regular-zero Chern formula
and the genus-one holomorphic index law. -/
theorem magnetic_zero_flat_band_of_genusOne
    (degree : (Position → MagneticMatrix) → ℤ)
    (hChern : RegularZeroChernLaw degree) (hIndex : GenusOneIndexLaw degree)
    (k : Fin 2 → ℝ) :
    ∃ L : MagneticFourierL2 →ₗ.[ℂ] MagneticFourierL2, IsSelfAdjoint L ∧
      IsMagneticSandwich k L ∧
      (∀ x y, (x,y) ∈ L.graph → 0 ≤ (inner ℂ x y).re) ∧
      ∃ x : MagneticFourierL2, x ≠ 0 ∧ (x,0) ∈ L.graph := by
  obtain ⟨u,hne,hs,hp,_,hzero⟩ := magneticBlochFactor_has_smooth_kernel_of_genusOne degree hChern hIndex k
  obtain ⟨x,hx,hker⟩ := magneticFibreFactor_smooth_null k u hs hp hne hzero
  obtain ⟨L,hself,hL⟩ := magneticSandwich_exists_selfAdjoint k
  exact ⟨L,hself,hL,fun _ _ h => magneticSandwich_nonnegative hL h,
    x,hx,magneticSandwich_zero_eigenvalue hL hker⟩

end PeriodicAcoustic.Remark030
