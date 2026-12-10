import PeriodicAcoustic.RealFlatness

/-! Bounded invertibility of a real weak Bloch pencil at an omitting energy.
The invertible exterior block reduces solvability to a finite Schur complement. -/

noncomputable section

namespace PeriodicAcoustic

namespace Schur

theorem block_bijective_of_injective {R X Y : Type*} [_root_.Field R]
    [AddCommGroup X] [Module R X] [FiniteDimensional R X] [AddCommGroup Y] [Module R Y]
    (A : X →ₗ[R] X) (B : Y →ₗ[R] X) (C : X →ₗ[R] Y) (D : Y ≃ₗ[R] Y)
    (h : Function.Injective (block A B C D)) : Function.Bijective (block A B C D) := by
  have hinj : Function.Injective (complement A B C D) := by
    apply LinearMap.ker_eq_bot.mp
    apply (Submodule.eq_bot_iff _).mpr
    intro x hx
    have hz := (mem_kernel_iff A B C D x (-(D.symm (C x)))).mpr ⟨hx, rfl⟩
    have hh := h ((LinearMap.mem_ker.mp hz).trans ((block A B C D).map_zero).symm)
    exact congrArg Prod.fst hh
  refine ⟨h, fun z => ?_⟩
  obtain ⟨x, hx⟩ := LinearMap.surjective_of_injective hinj (z.1 - B (D.symm z.2))
  refine ⟨(x, D.symm (z.2 - C x)), Prod.ext ?_ ?_⟩
  · change A x + B (D.symm (z.2 - C x)) = z.1
    change A x - B (D.symm (C x)) = z.1 - B (D.symm z.2) at hx
    calc
      _ = (A x - B (D.symm (C x))) + B (D.symm z.2) := by rw [map_sub, map_sub]; abel
      _ = _ := by rw [hx, sub_add_cancel]
  · change C x + D (D.symm (z.2 - C x)) = z.2
    rw [D.apply_symm_apply]
    abel

end Schur

set_option maxHeartbeats 1400000 in
/-- An injective graph pencil with an invertible exterior compression
has a bounded inverse by finite-dimensional Schur elimination. -/
theorem isUnit_graphPencil_of_injective (P : formGraph 0 →L[ℂ] formGraph 0) (S : Finset Index)
    (hN : IsUnit ((exteriorGraph 0 S).orthogonalProjectionOnto.comp
      (P.comp (exteriorGraph 0 S).subtypeL))) (hp : Function.Injective P) : IsUnit P := by
  apply ContinuousLinearMap.isUnit_iff_bijective.mpr
  refine ⟨hp, ?_⟩
  let L := formGraphSplit 0 S
  let lo := (lowGraph 0 S).orthogonalProjectionOnto
  let hi := (exteriorGraph 0 S).orthogonalProjectionOnto
  let il := (lowGraph 0 S).subtypeL
  let ih := (exteriorGraph 0 S).subtypeL
  let Q := lo.comp (P.comp il)
  let B := lo.comp (P.comp ih)
  let C := hi.comp (P.comp il)
  let D := ContinuousLinearEquiv.ofUnit hN.unit
  have hD : D.toContinuousLinearMap = hi.comp (P.comp ih) := hN.unit_spec
  have hL (v : lowGraph 0 S × exteriorGraph 0 S) :
      L.symm (P (L v)) = Schur.block Q.toLinearMap B.toLinearMap C.toLinearMap D.toLinearEquiv v := by
    have hDa (w : exteriorGraph 0 S) : D w = (hi.comp (P.comp ih)) w :=
      DFunLike.congr_fun hD w
    change L.symm (P (L v)) = (Q v.1 + B v.2, C v.1 + D v.2)
    apply Prod.ext <;>
      simp only [Q, B, C, hDa, L, il, ih, lo, hi, formGraphSplit_symm_fst, formGraphSplit_symm_snd,
        formGraphSplit_apply, ContinuousLinearMap.comp_apply, Submodule.subtypeL_apply,
        map_add, Prod.fst_add, Prod.snd_add]
  have hb : Function.Injective (Schur.block Q.toLinearMap B.toLinearMap C.toLinearMap D.toLinearEquiv) := by
    intro u v h
    exact L.injective (hp (L.symm.injective ((hL u).trans (h.trans (hL v).symm))))
  intro y
  obtain ⟨v, hv⟩ := (Schur.block_bijective_of_injective _ _ _ _ hb).2 (L.symm y)
  exact ⟨L v, L.symm.injective ((hL v).trans hv)⟩

/-- The physical weak pencil is a bounded isomorphism precisely at energies
omitted from the real fibre. -/
theorem isUnit_formPencil_iff_omitted (A : Field) (hA : BoundedField A) (a : ℝ) (ha : 0 < a)
    (hell : RealElliptic A a) (E : ℝ) (k : Phase) : IsUnit (formPencil A hA E k) ↔ ¬ Present A k E := by
  let P := formPencil A hA E k
  have hiff : (¬ Present A k E) ↔ Function.Injective P := by
    rw [present_iff_formPencil_kernel]
    change (¬ ∃ u, u ≠ 0 ∧ P u = 0) ↔ Function.Injective P.toLinearMap
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
    exact ⟨fun h u hu => by_contradiction fun hn => h ⟨u, hn, hu⟩,
      fun h ⟨u, hu, hz⟩ => hu (h u hz)⟩
  constructor
  · intro h
    exact hiff.mpr (ContinuousLinearMap.isUnit_iff_bijective.mp h).1
  · intro h
    obtain ⟨N, hN⟩ := exists_isUnit_fixedExteriorCompression A hA a ha hell E k
    exact isUnit_graphPencil_of_injective P (modeCube N) hN (hiff.mp h)

end PeriodicAcoustic
