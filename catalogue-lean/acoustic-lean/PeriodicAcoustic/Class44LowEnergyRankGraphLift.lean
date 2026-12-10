import PeriodicAcoustic.Class44LowEnergyRankPhysical

/-! Comparing actual channel-shell rank with the strict trial counts
of an equivalent physical form graph. -/

noncomputable section

open Module UnitAddTorus
open scoped InnerProductSpace

namespace PeriodicAcoustic.Class44

open Class41 Class43

attribute [local instance] circleHaarMeasureSpace

/-- An injective lift from a trial graph, whose values cover the
physical shell, transfers the shell rank into a gap of strict trial
counts. The trial energy can be a positive constant times the weak
energy. -/
theorem finrank_physicalChannelShell_le_strictTrialCount_gap_of_graphLift
    (A : Field) (hA : BoundedField A) (a : ℝ) (ha : 0 < a) (hell : RealElliptic A a)
    (hinv : ∀ i j, PassiveInvariantScalar {1} (fun x => A x i j))
    (hs : ∀ x i j, A x i j = A x j i) (k : Phase) (lo hi : ℝ) (m : ℤ)
    {X : Type*} [AddCommGroup X] [Module ℂ X]
    (lift : X →ₗ[ℂ] formGraph k) (hLift : Function.Injective lift)
    (hCover : physicalChannelShell A hA a ha hell hs k lo hi m ≤
      ((formGraphValue k).toLinearMap.comp lift).range)
    (Q mass : X → ℝ) {σ : ℝ} (hσ : 0 < σ)
    (hQ : ∀ x : X, Q x = σ*
      (weakForm A (formGraphEquiv k (lift x)) (formGraphEquiv k (lift x))).re)
    (hMass : ∀ x : X, mass x = ‖formGraphValue k (lift x)‖^2)
    {eLo eHi cutoff : ℝ} (hElo : eLo ≤ σ*lo) (hEhi : σ*hi ≤ eHi)
    (hOrder : eLo ≤ eHi) (hCutoff : eHi < cutoff)
    (hLow : BddAbove (trialDimensions (fun x => Q x < eLo*mass x)))
    (hHigh : BddAbove (trialDimensions (fun x => Q x ≤ eHi*mass x)))
    (hCutoffCount : BddAbove (trialDimensions (fun x => Q x < cutoff*mass x))) :
    finrank ℂ (physicalChannelShell A hA a ha hell hs k lo hi m) ≤
      strictTrialCount Q mass cutoff - strictTrialCount Q mass eLo := by
  let S := physicalChannelShell A hA a ha hell hs k lo hi m
  let f : X →ₗ[ℂ] CellL2 := (formGraphValue k).toLinearMap.comp lift
  have hf_inj : Function.Injective f := by
    apply LinearMap.ker_eq_bot.mp
    apply LinearMap.ker_eq_bot'.mpr
    intro x hx
    apply hLift
    rw [map_zero]
    exact formGraph_zero_of_value_zero k _ hx
  let W := S.comap f
  let p : W →ₗ[ℂ] S := (f.comp W.subtype).codRestrict S (fun w => w.property)
  let e : W ≃ₗ[ℂ] S := LinearEquiv.ofBijective p
    ⟨fun u v h => Subtype.ext (hf_inj (congrArg Subtype.val h)), fun u => by
      obtain ⟨x, hx⟩ := hCover u.property
      have hxW : x ∈ W := by
        change (↑(formGraphValue k) ∘ₗ lift) x ∈ S
        rw [hx]
        exact u.property
      exact ⟨⟨x, hxW⟩, Subtype.ext hx⟩⟩
  let _ : FiniteDimensional ℂ W := FiniteDimensional.of_injective p e.injective
  let proj : X →ₗ[ℂ] W := e.symm.toLinearMap.comp (S.orthogonalProjectionOnto.toLinearMap.comp f)
  have hProj (x : X) : f (proj x : X) = S.starProjection (f x) :=
    congrArg Subtype.val (e.apply_symm_apply (S.orthogonalProjectionOnto (f x)))
  have hFix (w : W) : proj w = w := by
    apply Subtype.ext
    apply hf_inj
    rw [hProj]
    exact S.starProjection_eq_self_iff.mpr w.property
  have hSplit := fun x => physicalChannelShell_projection_form_split A hA a ha hell hinv hs
    k lo hi m (lift x) (lift (proj x : X)) (hProj x)
  have hQsplit (x : X) : Q x = Q (x-(proj x : X))+Q (proj x : X) := by
    simp only [hQ, map_sub]
    rw [(hSplit x).1, mul_add]
  have hMsplit (x : X) : mass x = mass (x-(proj x : X))+mass (proj x : X) := by
    simpa only [hMass, map_sub] using (hSplit x).2
  have hMpos (x : X) (hx : x ≠ 0) : 0 < mass x := by
    rw [hMass]
    apply sq_pos_of_pos (norm_pos_iff.mpr _)
    exact fun hz => hx (hf_inj (hz.trans (map_zero f).symm))
  have hWindow (w : W) : eLo*mass w ≤ Q w ∧ Q w ≤ eHi*mass w := by
    have hw : f w ∈ realFibreSpectralShell A hA a ha hell hs k lo hi :=
      ((mem_physicalChannelShell_iff A hA a ha hell hs k lo hi m _).mp w.property).1
    obtain ⟨u,hu,hlo,hhi⟩ := realFibreSpectralShell_weak_rayleigh A hA a ha hell hs k lo hi hw
    have he : u = formGraphEquiv k (lift w) := FormVector.val_injective k hu
    subst u
    simp only [hMass, hQ]
    constructor
    · calc
        _ ≤ (σ*lo)*‖formGraphValue k (lift w)‖^2 :=
          mul_le_mul_of_nonneg_right hElo (sq_nonneg _)
        _ = σ*(lo*‖formGraphValue k (lift w)‖^2) := by rw [mul_assoc]
        _ ≤ _ := mul_le_mul_of_nonneg_left hlo hσ.le
    · calc
        _ ≤ σ*(hi*‖formGraphValue k (lift w)‖^2) := mul_le_mul_of_nonneg_left hhi hσ.le
        _ = (σ*hi)*‖formGraphValue k (lift w)‖^2 := by rw [mul_assoc]
        _ ≤ _ := mul_le_mul_of_nonneg_right hEhi (sq_nonneg _)
  rw [show physicalChannelShell A hA a ha hell hs k lo hi m = S from rfl, ← e.finrank_eq]
  exact finrank_le_strictTrialCount_gap_of_reducingWindow Q mass W proj hFix hQsplit hMsplit
    hMpos hOrder hCutoff hWindow hLow hHigh hCutoffCount

end PeriodicAcoustic.Class44
