import PeriodicAcoustic.AffineCollisionContinuation

/-! A bounded separated endpoint suffices for finitely many physical
two-phase collisions in a smaller window. -/

noncomputable section

open Set Filter
open scoped Topology

namespace PeriodicAcoustic.Class191

theorem finite_two_phase_collisions_of_bounded_terminal_gap
    (A B : Field) (hA : BoundedField A) (hB : BoundedField B) (k l : Phase)
    {J : Set ℝ} (hJClosed : IsClosed J) (hJ : ∀ t ∈ Icc (0 : ℝ) 1, J ∈ 𝓝 t)
    (hSym : ∀ t x i j, affineField A B t x i j = affineField A B t x j i)
    {a C E₀ : ℝ} (ha : 0 < a) (hEll : ∀ t ∈ J, RealElliptic (affineField A B t) a)
    (hC : 4*tensorNormSum B hB/a ≤ C)
    (hEnd : ∀ E ∈ Icc 0 (E₀*Real.exp C),
      ¬ (Present (affineField A B 1) k E ∧ Present (affineField A B 1) l E)) :
    {t ∈ Icc (0 : ℝ) 1 | ∃ E ∈ Icc 0 E₀,
      Present (affineField A B t) k E ∧ Present (affineField A B t) l E}.Finite := by
  classical
  let K := Icc (0 : ℝ) 1 ×ˢ Icc 0 E₀
  let S := affineCommonEnergies A B J k l
  have hAdm (t : ℝ) (ht : t ∈ J) : ∃ b > 0, RealElliptic (affineField A B t) b := ⟨a,ha,hEll t ht⟩
  have hS : IsClosed S := affineCommonEnergies_isClosed A B hA hB hJClosed hAdm k l
  have hPos (p : ℝ × ℝ) (hp : p ∈ S) : 0 ≤ p.2 :=
    affineCommonEnergies_nonneg A B hA hB hAdm k l p hp
  have hC₀ : 0 ≤ C := by
    refine le_trans ?_ hC
    unfold tensorNormSum
    positivity
  have hstep : ForwardCollisionBound (collisionCondensation S) 0 1 C := by
    apply forwardCollisionBound_of_eventually_collisions
    intro t E ht ht₀ ht₁
    have htS := collisionCondensation_subset hS ht
    have hE := hPos _ htS
    have htn := hJ t ⟨ht₀,ht₁.le⟩
    have hSpeed := affine_local_eigenEnergy_exponential A B hA hB k t E hE ha (hEll t htS.1) (hSym t)
    have hRaw := affine_two_phase_collision_persists_joint A B hA hB k l ht
      (fun p hp => hp.2) hE (Eventually.mono htn hAdm) (Eventually.of_forall hSym) hSpeed
    filter_upwards [nhdsWithin_le_nhds hRaw,nhdsWithin_le_nhds htn,self_mem_nhdsWithin] with s hs hsJ hts
    obtain ⟨e,he,hk,hl⟩ := hs
    have hst : 0 ≤ s-t := sub_nonneg.mpr (le_of_lt hts)
    have hb := he (hEll s hsJ) hk
    rw [abs_of_nonneg hst] at hb
    refine ⟨e,⟨hsJ,hk,hl⟩,hb.trans ?_⟩
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hC hst)) hE
  have hn (p : K) : p.1 ∉ collisionCondensation S := by
    intro hp
    obtain ⟨e,he,he₀,he'⟩ := closed_collision_propagates (collisionCondensation_closed S)
      (fun q hq => hPos q (collisionCondensation_subset hS hq))
      p.2.1.2 hp (fun t E hq ht => hstep t E hq (p.2.1.1.trans ht))
    apply hEnd e ⟨he₀,he'.trans ?_⟩ (collisionCondensation_subset hS he).2
    calc
      _ ≤ E₀ * Real.exp (C*(1-p.1.1)) :=
        mul_le_mul_of_nonneg_right p.2.2.2 (Real.exp_pos _).le
      _ ≤ _ := mul_le_mul_of_nonneg_left
        (Real.exp_le_exp.mpr (by nlinarith only [mul_nonneg hC₀ p.2.1.1])) (p.2.2.1.trans p.2.2.2)
  have hloc (p : K) : ∀ᶠ q in 𝓝 p.1, ¬ (q ∈ S ∧ q.1 ≠ p.1.1) := by
    by_contra h
    have hfreq : ∃ᶠ q in 𝓝 p.1, q ∈ S ∧ q.1 ≠ p.1.1 := h
    apply hn p
    intro U hU hpU hCount
    obtain ⟨U₀,hU₀,V,hV,hUV⟩ := mem_nhds_prod_iff.mp (hU.mem_nhds hpU)
    have hj := hJ p.1.1 p.2.1
    have hev := affine_two_phase_collision_persists_of_accumulation A B hA hB k l hfreq
      (fun q hq => hq.2) p.2.2.1 (Eventually.mono hj hAdm) (Eventually.of_forall hSym) hV
    obtain ⟨b,c,ht,hbc⟩ := mem_nhds_iff_exists_Ioo_subset.mp (hev.and (show ∀ᶠ t in 𝓝 p.1.1, t ∈ U₀ ∧ t ∈ J from inter_mem hU₀ hj))
    have hi : Ioo b c ⊆ Prod.fst '' (U ∩ S) := by
      intro t ht'
      obtain ⟨⟨E,hEV,hk,hl⟩,htU,htJ⟩ := hbc ht'
      exact ⟨(t,E),⟨hUV ⟨htU,hEV⟩,htJ,hk,hl⟩,rfl⟩
    exact (not_le_of_gt (ht.1.trans ht.2)) (Cardinal.Real.Ioo_countable_iff.mp (hCount.mono hi))
  choose U hU ho hu using (fun p : K => eventually_nhds_iff.mp (hloc p))
  obtain ⟨F,hF⟩ := (isCompact_Icc.prod isCompact_Icc : IsCompact K).elim_finite_subcover
    U ho (fun x hx => mem_iUnion.mpr ⟨⟨x,hx⟩,hu ⟨x,hx⟩⟩)
  apply (F.finite_toSet.image (fun p : K => p.1.1)).subset
  rintro t ⟨ht,E,hE,hk,hl⟩
  obtain ⟨p,hp,hq⟩ := mem_iUnion₂.mp (hF (show (t,E) ∈ K from ⟨ht,hE⟩))
  have hs : (t,E) ∈ S := ⟨mem_of_mem_nhds (hJ t ht),hk,hl⟩
  exact ⟨p,hp,not_ne_iff.mp (fun hne => hU p (t,E) hq ⟨hs,Ne.symm hne⟩)⟩

end PeriodicAcoustic.Class191
