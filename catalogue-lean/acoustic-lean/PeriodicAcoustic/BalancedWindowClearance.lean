import PeriodicAcoustic.BalancedCrossingOverlap
import PeriodicAcoustic.BalancedStationaryWitness
/-! A certified lower bound for window overlap excludes a flat energy in the window. -/

noncomputable section

open Set UnitAddTorus
open scoped InnerProductSpace

namespace PeriodicAcoustic.Remark158

open Inertia.R159 Class43
open private etaFloor etaFloor_pos from PeriodicAcoustic.EtaBalancedRayReduction

private theorem present_eta_normalized (η : ℝ) (k : Phase) (E : ℝ)
    (h : Present (etaField η) k E) : ∃ u : FormVector k, ‖u.val‖ = 1 ∧
      ∀ v, weakForm (etaField η) v u = (E : ℂ) * inner ℂ v.val u.val := by
  obtain ⟨u, hne, he⟩ := h
  let c : ℂ := (‖u.val‖ : ℂ)⁻¹
  let w : FormVector k :=
    { val := c • u.val
      grad := fun j => c • u.grad j
      grad_coeff := fun j n => by
        rw [← coefficientCLM_apply n, map_smul, coefficientCLM_apply n, u.grad_coeff j n,
          ← coefficientCLM_apply n (c • u.val), map_smul, coefficientCLM_apply n]
        simp only [smul_eq_mul]
        ring }
  refine ⟨w, ?_, ?_⟩
  · change ‖c • u.val‖ = 1
    simp [c, norm_smul, (norm_pos_iff.mpr hne).ne']
  · intro v
    rw [weakForm_eq_fieldEntryCLM _ (etaField_bounded η)]
    change (∑ i, ∑ j, inner ℂ (v.grad i) (fieldEntryCLM (etaField η) (etaField_bounded η) i j
      (c • u.grad j))) = (E : ℂ) * inner ℂ v.val (c • u.val)
    simp only [map_smul, inner_smul_right, ← Finset.mul_sum, ← weakForm_eq_fieldEntryCLM, he]
    ring

theorem etaBalancedMove_noFlat_of_window_overlap (η : ℝ) (hη : |η| < 1)
    (negative : Bool) (k : Phase) (h L U : ℝ) (hwidth : U - L < 2*h^2)
    (hfloor : ∀ x ∈ realFibreSpectralShell (etaField η) (etaField_bounded η)
        (etaFloor η) (etaFloor_pos hη) (etaField_elliptic η) (etaField_symmetric η) k L U,
      ‖x‖ = 1 → 8*U*h^2 / (8*U*h^2 + (2*h^2 - (U - L))^2) <
        ‖realFibreSpectralShellProjection (etaField η) (etaField_bounded η)
          (etaFloor η) (etaFloor_pos hη) (etaField_elliptic η) (etaField_symmetric η)
          (etaBalancedMove negative k h) 0 U x‖^2) :
    NoFlatOn (etaField η) (Icc L U) := by
  apply (noFlatOn_iff_not_flat _ _).mpr
  intro E hE hflat
  have hEpos := present_nonneg (etaFloor_pos hη).le (etaField_bounded η) (etaField_elliptic η) (hflat k)
  obtain ⟨u, hu, _, he, hv⟩ := etaBalanced_stationary_of_persistent_energy η hη negative k hEpos
    (⊤ : Submodule ℂ CellL2) (by simpa only [Submodule.top_coe] using isClosed_univ)
    (fun t => by
      obtain ⟨w, hw, hwe⟩ := present_eta_normalized η _ E (hflat (etaBalancedMove negative k t))
      exact ⟨w, hw, Submodule.mem_top, hwe⟩)
  have hgraph : (u.val, (E : ℂ) • u.val) ∈ (realFibreOperator (etaField η)
      (etaField_bounded η) (etaFloor η) (etaFloor_pos hη) (etaField_elliptic η) k).graph :=
    (realFibreOperator_mem_graph_iff_weak _ _ _ _ _ k _ _).mpr ⟨u, rfl, by
      simpa only [inner_smul_right] using he⟩
  have hk : u.val ∈ (fibreEigenTest (etaField η) (etaField_bounded η)
      (etaFloor η) (etaFloor_pos hη) (etaField_elliptic η) E k).ker :=
    (fibreEigenTest_eq_zero_iff_graph _ _ _ _ _ E k _).mpr hgraph
  have hs := fibreEigenTest_ker_le_realFibreSpectralShell (etaField η) (etaField_bounded η)
    (etaFloor η) (etaFloor_pos hη) (etaField_elliptic η) (etaField_symmetric η) k L U hE (hflat k) hk
  exact (not_lt_of_ge (etaBalancedMove_window_projection_le η hη negative h L E U hE.1 hE.2 hwidth
    u hu he (by rw [hv, Complex.zero_re]))) (hfloor u.val hs hu)


end PeriodicAcoustic.Remark158
