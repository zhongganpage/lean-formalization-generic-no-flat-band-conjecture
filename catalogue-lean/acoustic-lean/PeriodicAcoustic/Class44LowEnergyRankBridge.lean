import PeriodicAcoustic.Class41VariationalCount

/-! A finite-dimensional reducing window contributes its full rank
to a variational trial-count gap. -/

noncomputable section

open Module

namespace PeriodicAcoustic.Class44

open Class41

/-- Subtracting a reducing-window projection from a strict lower trial
preserves its dimension and its trial inequality. The resulting space
can be added to the whole window at the closed upper cutoff. -/
theorem finrank_le_trialCount_gap_of_reducingWindow
    {X : Type*} [AddCommGroup X] [Module ℂ X]
    (Q mass : X → ℝ) (W : Submodule ℂ X) [FiniteDimensional ℂ W]
    (proj : X →ₗ[ℂ] W) (hFix : ∀ w : W, proj w = w)
    (hQ : ∀ x : X, Q x = Q (x-(proj x : X))+Q (proj x : X))
    (hM : ∀ x : X, mass x = mass (x-(proj x : X))+mass (proj x : X))
    (hMass : ∀ x : X, 0 ≤ mass x) {lo hi : ℝ} (hOrder : lo ≤ hi)
    (hWindow : ∀ w : W, lo*mass w ≤ Q w ∧ Q w ≤ hi*mass w)
    (hLow : BddAbove (trialDimensions (fun x => Q x < lo*mass x)))
    (hHigh : BddAbove (trialDimensions (fun x => Q x ≤ hi*mass x))) :
    finrank ℂ W ≤ closedTrialCount Q mass hi - strictTrialCount Q mass lo := by
  obtain ⟨U,hFin,hU,hDim⟩ := trialCount_attained _ hLow
  let _ : FiniteDimensional ℂ U := hFin
  let cut : X →ₗ[ℂ] X := LinearMap.id - W.subtype.comp proj
  let move : U →ₗ[ℂ] X := cut.comp U.subtype
  let V := move.range
  have hCut (x : X) : cut x = x-(proj x : X) := rfl
  have hProjCut (x : X) : proj (cut x) = 0 := by rw [hCut, map_sub, hFix, sub_self]
  have hMove (u : U) : move u = (u : X)-(proj u : X) := rfl
  have hInj : Function.Injective move := by
    apply LinearMap.ker_eq_bot.mp
    ext u
    change move u = 0 ↔ u = 0
    constructor
    · intro hu
      by_contra hne
      have hu0 : (u : X) ≠ 0 := fun h => hne (Subtype.ext h)
      have ht := hU u u.property hu0
      have he : (u : X) = (proj u : X) := sub_eq_zero.mp (by simpa only [hMove] using hu)
      have hw := (hWindow (proj u)).1
      rw [← he] at hw
      exact ht.not_ge hw
    · rintro rfl
      exact map_zero _
  have hProjV {x : X} (hx : x ∈ V) : proj x = 0 := by
    obtain ⟨u,rfl⟩ := hx
    exact hProjCut u
  have hVlow (x : X) (hx : x ∈ V) (hx0 : x ≠ 0) : Q x < lo*mass x := by
    obtain ⟨u,rfl⟩ := hx
    have hu : (u : X) ≠ 0 := fun h => hx0 (by rw [show u = 0 from Subtype.ext h, map_zero])
    have ht := hU u u.property hu
    have hw := (hWindow (proj u)).1
    have hq := hQ (u : X)
    have hm := hM (u : X)
    rw [← hMove] at hq hm
    rw [hm, mul_add, hq] at ht
    linarith only [ht, hw]
  have hDisjoint : Disjoint V W := by
    rw [Submodule.disjoint_def]
    intro x hx hw
    have he : proj x = (⟨x,hw⟩ : W) := hFix ⟨x,hw⟩
    exact congrArg Subtype.val (he.symm.trans (hProjV hx))
  have hQ0 : Q 0 = 0 := by
    have h := hQ 0
    rw [map_zero, Submodule.coe_zero, sub_zero] at h
    linarith only [h]
  have hM0 : mass 0 = 0 := by
    have h := hM 0
    rw [map_zero, Submodule.coe_zero, sub_zero] at h
    linarith only [h]
  have hUpper (x : X) (hx : x ∈ V ⊔ W) (_ : x ≠ 0) : Q x ≤ hi*mass x := by
    obtain ⟨v,hv,w,hw,rfl⟩ := Submodule.mem_sup.mp hx
    have hp : (proj (v+w) : X) = w := by
      rw [map_add, hProjV hv, zero_add, hFix (⟨w,hw⟩ : W)]
    have hr : v+w-(proj (v+w) : X) = v := by rw [hp, add_sub_cancel_right]
    have hq := hQ (v+w)
    have hm := hM (v+w)
    rw [hr,hp] at hq hm
    have hv' : Q v ≤ hi*mass v := by
      by_cases hz : v = 0
      · rw [hz,hQ0,hM0,mul_zero]
      · exact (hVlow v hv hz).le.trans (mul_le_mul_of_nonneg_right hOrder (hMass v))
    rw [hm, mul_add, hq]
    exact add_le_add hv' (hWindow (⟨w,hw⟩ : W)).2
  have hRankV : finrank ℂ V = strictTrialCount Q mass lo := by
    change finrank ℂ move.range = _
    rw [← (LinearEquiv.ofInjective move hInj).finrank_eq]
    exact hDim
  have hRank := Submodule.finrank_sup_add_finrank_inf_eq V W
  rw [hDisjoint.eq_bot, finrank_bot, add_zero, hRankV] at hRank
  have hCount := finrank_le_trialCount _ hHigh (V ⊔ W) hUpper
  change finrank ℂ ↥(V ⊔ W) ≤ closedTrialCount Q mass hi at hCount
  omega

/-- When the upper trial cutoff is strictly beyond the closed spectral
window, the same rank is bounded by a gap of two strict counts. -/
theorem finrank_le_strictTrialCount_gap_of_reducingWindow
    {X : Type*} [AddCommGroup X] [Module ℂ X]
    (Q mass : X → ℝ) (W : Submodule ℂ X) [FiniteDimensional ℂ W]
    (proj : X →ₗ[ℂ] W) (hFix : ∀ w : W, proj w = w)
    (hQ : ∀ x : X, Q x = Q (x-(proj x : X))+Q (proj x : X))
    (hM : ∀ x : X, mass x = mass (x-(proj x : X))+mass (proj x : X))
    (hMass : ∀ x : X, x ≠ 0 → 0 < mass x) {lo hi cutoff : ℝ}
    (hOrder : lo ≤ hi) (hCutoff : hi < cutoff)
    (hWindow : ∀ w : W, lo*mass w ≤ Q w ∧ Q w ≤ hi*mass w)
    (hLow : BddAbove (trialDimensions (fun x => Q x < lo*mass x)))
    (hHigh : BddAbove (trialDimensions (fun x => Q x ≤ hi*mass x)))
    (hCutoffCount : BddAbove (trialDimensions (fun x => Q x < cutoff*mass x))) :
    finrank ℂ W ≤ strictTrialCount Q mass cutoff - strictTrialCount Q mass lo := by
  have hMass₀ (x : X) : 0 ≤ mass x := by
    by_cases hx : x = 0
    · subst x
      have h := hM 0
      rw [map_zero, Submodule.coe_zero, sub_zero] at h
      linarith only [h]
    · exact (hMass x hx).le
  refine (finrank_le_trialCount_gap_of_reducingWindow Q mass W proj hFix hQ hM hMass₀
    hOrder hWindow hLow hHigh).trans (Nat.sub_le_sub_right ?_ _)
  exact trialCount_mono hCutoffCount (fun x hx h => h.trans_lt
    (mul_lt_mul_of_pos_right hCutoff (hMass x hx)))

end PeriodicAcoustic.Class44
