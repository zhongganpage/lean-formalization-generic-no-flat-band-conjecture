import PeriodicAcoustic.R030MagneticZeroFlatBand

/-! Real constant potentials translate the actual self-adjoint fibre graph. -/

noncomputable section

open scoped InnerProductSpace

namespace PeriodicAcoustic.Remark030

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

def realScalarGraphShift (L : H →ₗ.[ℂ] H) (c : ℝ) : H →ₗ.[ℂ] H where
  domain := L.domain
  toFun := L.toFun + (c : ℂ) • L.domain.subtype

theorem realScalarGraphShift_graph (L : H →ₗ.[ℂ] H) (c : ℝ) (x y : H) :
    (x,y) ∈ (realScalarGraphShift L c).graph ↔ (x,y-(c : ℂ) • x) ∈ L.graph := by
  rw [LinearPMap.mem_graph_iff, LinearPMap.mem_graph_iff]
  constructor
  · rintro ⟨u, rfl, hu⟩
    change L u + (c : ℂ) • (u : H) = y at hu
    exact ⟨u,rfl,eq_sub_of_add_eq hu⟩
  · rintro ⟨u, rfl, hu⟩
    exact ⟨u,rfl,eq_add_of_sub_eq hu.symm |>.symm⟩

variable [CompleteSpace H]

theorem realScalarGraphShift_selfAdjoint (L : H →ₗ.[ℂ] H) (hL : IsSelfAdjoint L) (c : ℝ) :
    IsSelfAdjoint (realScalarGraphShift L c) := by
  let S := realScalarGraphShift L c
  have hDense : Dense (S.domain : Set H) := hL.dense_domain
  have hG : L.graph.adjoint = L.graph := by
    rw [← LinearPMap.adjoint_graph_eq_graph_adjoint hL.dense_domain,
      LinearPMap.isSelfAdjoint_def.mp hL]
  rw [LinearPMap.isSelfAdjoint_def]
  apply LinearPMap.eq_of_eq_graph
  change S.adjoint.graph = S.graph
  rw [LinearPMap.adjoint_graph_eq_graph_adjoint hDense]
  ext ⟨x,y⟩
  rw [realScalarGraphShift_graph, ← hG, Submodule.mem_adjoint_iff, Submodule.mem_adjoint_iff]
  have hc : (starRingEnd ℂ) (c : ℂ) = c := Complex.conj_ofReal _
  constructor
  · intro h a b hab
    have hs : (a,b + (c : ℂ) • a) ∈ S.graph := by
      rw [realScalarGraphShift_graph,add_sub_cancel_right]
      exact hab
    have hh := h a (b + (c : ℂ) • a) hs
    simp only [inner_add_left, inner_smul_left, hc] at hh
    simp only [inner_sub_right, inner_smul_right]
    linear_combination (norm := abel) hh
  · intro h a b hab
    have hs : (a,b - (c : ℂ) • a) ∈ L.graph := (realScalarGraphShift_graph _ _ _ _).mp hab
    have hh := h a (b - (c : ℂ) • a) hs
    simp only [inner_sub_left, inner_smul_left, hc, inner_sub_right,
      inner_smul_right] at hh
    linear_combination (norm := abel) hh

theorem magnetic_fixed_flat_energy_of_genusOne
    (degree : (Position → MagneticMatrix) → ℤ)
    (hChern : RegularZeroChernLaw degree) (hIndex : GenusOneIndexLaw degree)
    (E : ℝ) (k : Fin 2 → ℝ) :
    ∃ L : MagneticFourierL2 →ₗ.[ℂ] MagneticFourierL2, IsMagneticSandwich k L ∧
      IsSelfAdjoint (realScalarGraphShift L E) ∧ ∃ x : MagneticFourierL2,
        x ≠ 0 ∧ (x,(E : ℂ) • x) ∈ (realScalarGraphShift L E).graph := by
  obtain ⟨L,hAdj,hL,_,x,hx,he⟩ := magnetic_zero_flat_band_of_genusOne degree hChern hIndex k
  refine ⟨L,hL,realScalarGraphShift_selfAdjoint L hAdj E,x,hx,?_⟩
  rwa [realScalarGraphShift_graph,sub_self]

end PeriodicAcoustic.Remark030
