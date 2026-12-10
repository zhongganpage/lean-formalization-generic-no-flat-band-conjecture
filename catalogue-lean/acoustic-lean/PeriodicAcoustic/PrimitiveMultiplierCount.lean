import Mathlib.LinearAlgebra.Eigenspace.Basic
import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.Tactic

/-! Translation eigenvectors from distinct primitive multiplier sectors count separately. -/

namespace PeriodicAcoustic.Remark126

theorem primitiveMultiplier_omissions {V : Type*} [AddCommGroup V] [Module ℂ V]
    [Module.Finite ℂ V] {N j : ℕ} (T : Module.End ℂ V) (ζ : Fin N → ℂ) (hζ : Function.Injective ζ)
    (present : Fin N → Prop) [DecidablePred present]
    (hvec : ∀ i, present i → ∃ v : V, T v = ζ i • v ∧ v ≠ 0)
    (hdim : Module.finrank ℂ V ≤ j) :
    N-j ≤ (Finset.univ.filter fun i => ¬present i).card := by
  let S := Finset.univ.filter present
  have hp (i : S) : present i := (Finset.mem_filter.mp i.property).2
  choose v hv hn using fun i : S => hvec i (hp i)
  have he : ∀ i : S, T.HasEigenvector (ζ i) (v i) := fun i =>
    ⟨Module.End.mem_eigenspace_iff.mpr (hv i),hn i⟩
  have hlin := T.eigenvectors_linearIndependent' (fun i : S => ζ i) (hζ.comp Subtype.val_injective) v he
  have hj : S.card ≤ j := by
    simpa only [Fintype.card_coe] using hlin.fintype_card_le_finrank.trans hdim
  have hc := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin N))) (p := present)
  rw [Finset.card_univ, Fintype.card_fin] at hc
  change S.card + (Finset.univ.filter fun i => ¬present i).card = N at hc
  omega


end PeriodicAcoustic.Remark126
