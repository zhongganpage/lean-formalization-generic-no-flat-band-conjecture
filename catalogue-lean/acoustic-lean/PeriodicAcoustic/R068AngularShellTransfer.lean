import PeriodicAcoustic.R068JointLabelRate
import PeriodicAcoustic.R068NearbyShell
import Mathlib.Analysis.InnerProductSpace.LinearPMap

/-! Spectral localization for actual closed angular operators on their common domain. -/

noncomputable section

open Filter
open scoped Topology BigOperators

namespace PeriodicAcoustic.Remark068

private theorem symmetric_graph_residual_coefficient
    {ι H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (B : HilbertBasis ι ℂ H) (Q : H →ₗ.[ℂ] H) (hQ : IsSelfAdjoint Q)
    {u Qu : H} (hGraph : (u, Qu) ∈ Q.graph) {i : ι} {eigenvalue a b : ℝ}
    (hEigen : (B i, (eigenvalue : ℂ) • B i) ∈ Q.graph) :
    B.repr ((a : ℂ) • Qu - (b : ℂ) • u) i =
      ((a * eigenvalue - b : ℝ) : ℂ) * B.repr u i := by
  obtain ⟨w, hw, hQw⟩ := Q.mem_graph_iff.mp hGraph
  obtain ⟨v, hv, hQv⟩ := Q.mem_graph_iff.mp hEigen
  have hAdj := LinearPMap.adjoint_isFormalAdjoint hQ.dense_domain
  rw [LinearPMap.isSelfAdjoint_def.mp hQ] at hAdj
  have hInner := hAdj v w
  rw [hQv, hQw, hv, hw, inner_smul_left, Complex.conj_ofReal] at hInner
  simp only [B.repr_apply_apply, inner_sub_right, inner_smul_right,
    Complex.ofReal_sub, Complex.ofReal_mul, ← hInner]
  ring

/-- Localization uses the graph of each operator on the actual normalized packet.
The symmetric operators give the residual coefficients in the common eigenbasis. -/
theorem eventual_joint_labels_of_closed_angular_packets
    {X ι J H : Type*} [Fintype J]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (B : HilbertBasis ι ℂ H) (Q : J → (H →ₗ.[ℂ] H)) (hQ : ∀ j, IsSelfAdjoint (Q j))
    (eigenvalue : ι → J → ℝ) (hEigen : ∀ i j, (B i, (eigenvalue i j : ℂ) • B i) ∈ (Q j).graph)
    (s : X → J → ℝ)
    (hPacket : ∀ x, ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ n : ℕ in atTop,
      ∃ (u : H) (Qu : J → H), ‖u‖ = 1 ∧ (∀ j, (u, Qu j) ∈ (Q j).graph) ∧
        (∑ j, ‖((((n : ℝ) ^ 2)⁻¹ : ℝ) : ℂ) • Qu j - (s x j : ℂ) • u‖ ^ 2) ≤
          C / (n : ℝ)) :
    ∀ x, ∀ᶠ n : ℕ in atTop, ∃ i, ∀ j,
      |((n : ℝ) ^ 2)⁻¹ * eigenvalue i j - s x j| ≤ fourthRootScale n := by
  intro x
  obtain ⟨C, hC, hSmall⟩ := hPacket x
  have hLarge : ∀ᶠ n : ℕ in atTop, C ^ 2 < (n : ℝ) :=
    (tendsto_natCast_atTop_atTop (R := ℝ)).eventually (eventually_gt_atTop (C ^ 2))
  filter_upwards [hSmall, hLarge] with n hn hCn
  obtain ⟨u, Qu, hUnit, hGraph, hNorm⟩ := hn
  let a : ℝ := ((n : ℝ) ^ 2)⁻¹
  let residual (j : J) : H := (a : ℂ) • Qu j - (s x j : ℂ) • u
  refine exists_joint_label_of_fourth_root_residual B u hUnit residual
    (fun j i => a * eigenvalue i j) (s x) ?_ hC hCn hNorm
  intro j i
  exact symmetric_graph_residual_coefficient B (Q j) (hQ j) (hGraph j) (hEigen i j)

/-- A calibration valid uniformly on the nearby joint labels forces a common
classical shell exponent for these differential operator packets. -/
theorem common_shell_exponent_of_closed_angular_packets
    {X ι J H : Type*} [Fintype J]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (B : HilbertBasis ι ℂ H) (Q : J → (H →ₗ.[ℂ] H)) (hQ : ∀ j, IsSelfAdjoint (Q j))
    (eigenvalue : ι → J → ℝ) (hEigen : ∀ i j, (B i, (eigenvalue i j : ℂ) • B i) ∈ (Q j).graph)
    (j₀ : J) (s : X → J → ℝ) (hs : ∀ x, s x j₀ = 1)
    (hPacket : ∀ x, ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ n : ℕ in atTop,
      ∃ (u : H) (Qu : J → H), ‖u‖ = 1 ∧ (∀ j, (u, Qu j) ∈ (Q j).graph) ∧
        (∑ j, ‖((((n : ℝ) ^ 2)⁻¹ : ℝ) : ℂ) • Qu j - (s x j : ℂ) • u‖ ^ 2) ≤
          C / (n : ℝ))
    (g : (J → ℝ) → ℝ) (hg : ∀ x, ContinuousAt g (s x)) (δ ν : ℕ → ℝ)
    (C : ℝ) (hC : 0 ≤ C) (hδ : Tendsto δ atTop (𝓝 0))
    (hCal : ∀ᶠ n : ℕ in atTop, ∀ i,
      |((n : ℝ) ^ 2)⁻¹ * eigenvalue i j₀ - 1| ≤ fourthRootScale n →
      |g (fun j => ((n : ℝ) ^ 2)⁻¹ * eigenvalue i j) - ν n| ≤
        C * |((n : ℝ) ^ 2)⁻¹ * eigenvalue i j₀ - 1| + δ n) :
    ∀ x y, g (s x) = g (s y) :=
  common_exponent_of_nearby_joint_labels j₀ s hs g hg
    (fun n i j => ((n : ℝ) ^ 2)⁻¹ * eigenvalue i j) (fun n => fourthRootScale n) δ ν C hC
    tendsto_fourthRootScale_nat hδ
    (eventual_joint_labels_of_closed_angular_packets B Q hQ eigenvalue hEigen s hPacket) hCal

end PeriodicAcoustic.Remark068
