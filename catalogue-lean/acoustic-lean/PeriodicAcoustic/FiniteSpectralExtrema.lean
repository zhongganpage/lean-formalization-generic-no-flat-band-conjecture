import Mathlib.Analysis.Normed.Field.Approximation
import Mathlib.Analysis.Complex.Polynomial.Basic

/-! Quantitative stability of maxima over finite spectral clusters.
The proof needs no ordering of the complex algebraic roots. -/

noncomputable section

open Set Filter Polynomial
open scoped Topology

namespace PeriodicAcoustic

/-- A uniform coefficient tolerance supplies a two-way matching of root
sets at fixed positive degree and bounded root norms. -/
theorem close_roots_of_close_coefficients (d : ℕ) (hd : 0 < d) (R η : ℝ) (hη : 0 < η) :
    ∃ ε > 0, ∀ (P Q : ℂ[X]), P.Monic → Q.Monic → P.natDegree = d → Q.natDegree = d →
      (∀ w ∈ P.roots, ‖w‖ ≤ R) → (∀ n, ‖Q.coeff n - P.coeff n‖ < ε) →
      ∀ w ∈ P.roots, ∃ z ∈ Q.roots, ‖w-z‖ < η := by
  let C := max R 1
  have hC : 0 < C := zero_lt_one.trans_le (le_max_right _ _)
  let δ := η/C
  have hδ : 0 < δ := div_pos hη hC
  let ε := δ^d/((d : ℝ)+1)
  have hε : 0 < ε := by dsimp [ε]; positivity
  refine ⟨ε,hε,fun P Q hP hQ hPd hQd hR hcoeff w hw => ?_⟩
  have hbase : ((d : ℝ)+1)*ε = δ^d := by
    dsimp only [ε]
    field_simp
  have hdℝ : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hd.ne'
  have hh : (((d : ℝ)+1)*ε) ^ ((d : ℝ)⁻¹) = δ := by
    rw [hbase,← Real.rpow_natCast,← Real.rpow_mul hδ.le,mul_inv_cancel₀ hdℝ,Real.rpow_one]
  obtain ⟨z,hz,hn⟩ := exists_roots_norm_sub_lt_of_norm_coeff_sub_lt (K := ℂ) hε
    (mem_roots hP.ne_zero |>.mp hw) hP hQ (hQd.trans hPd.symm) hcoeff (IsAlgClosed.splits _)
  refine ⟨z,hz,hn.trans_le ?_⟩
  rw [hPd,hh]
  have hm : max ‖w‖ 1 ≤ C := max_le_max_right _ (hR w hw)
  exact (mul_le_mul_of_nonneg_left hm hδ.le).trans_eq (div_mul_cancel₀ _ hC.ne')

/-- Supremum of a real score on the algebraic roots. For a monic
polynomial of positive degree this is the maximum of a nonempty finite set. -/
def spectralRootMaximum (P : ℂ[X]) (score : ℂ → ℝ) : ℝ :=
  sSup (score '' {z | z ∈ P.roots})

private theorem finite_scored_roots (P : ℂ[X]) (score : ℂ → ℝ) :
    (score '' {z | z ∈ P.roots}).Finite := P.roots.finite_toSet.image _

/-- The maximum is attained by a root of every nonconstant monic
polynomial, including at a multiple root. -/
theorem spectralRootMaximum_attained {P : ℂ[X]} (hP : P.Monic) (hd : 0 < P.natDegree) (score : ℂ → ℝ) :
    ∃ w ∈ P.roots, spectralRootMaximum P score = score w := by
  have hfin := finite_scored_roots P score
  have hne : P.degree ≠ 0 := by
    rw [degree_eq_natDegree hP.ne_zero]
    exact_mod_cast hd.ne'
  obtain ⟨z,hz⟩ := (IsAlgClosed.splits P).exists_eval_eq_zero hne
  have hn : (score '' {z | z ∈ P.roots}).Nonempty := ⟨_,⟨z,(mem_roots hP.ne_zero).mpr hz,rfl⟩⟩
  obtain ⟨_,⟨p,hp,rfl⟩,hpmax⟩ := hfin.isCompact.exists_isGreatest hn
  exact ⟨p,hp,le_antisymm (csSup_le hn fun _ hz => hpmax hz) (le_csSup hfin.bddAbove ⟨p,hp,rfl⟩)⟩

/-- The maximum bounds the score of each root. -/
theorem score_le_spectralRootMaximum {P : ℂ[X]} {w : ℂ} (hw : w ∈ P.roots) (score : ℂ → ℝ) :
    score w ≤ spectralRootMaximum P score := le_csSup (finite_scored_roots P score).bddAbove ⟨w,hw,rfl⟩

/-- A common bounded range and a Lipschitz score give uniform stability
of the cluster maximum under coefficient perturbations. -/
theorem spectralRootMaximum_stable (d : ℕ) (hd : 0 < d) (R η L : ℝ)
    (hη : 0 < η) (hL : 0 ≤ L) (score : ℂ → ℝ) (W : Set ℂ)
    (hW : ∀ w ∈ W, ‖w‖ ≤ R)
    (hscore : ∀ w ∈ W, ∀ z ∈ W, |score w-score z| ≤ L*‖w-z‖) :
    ∃ ε > 0, ∀ P Q : ℂ[X], P.Monic → Q.Monic → P.natDegree = d → Q.natDegree = d →
      (∀ w ∈ P.roots, w ∈ W) → (∀ z ∈ Q.roots, z ∈ W) →
      (∀ n, ‖Q.coeff n-P.coeff n‖ < ε) →
        |spectralRootMaximum P score - spectralRootMaximum Q score| < η := by
  let γ := η/(L+1)
  have hγ : 0 < γ := by dsimp [γ]; positivity
  obtain ⟨ε,hε,hmatch⟩ := close_roots_of_close_coefficients d hd R γ hγ
  refine ⟨ε,hε,fun P Q hP hQ hPd hQd hRP hRQ hc => ?_⟩
  have hbound (F G : ℂ[X]) (hF : F.Monic) (hG : G.Monic) (hFd : F.natDegree = d)
      (hGd : G.natDegree = d) (hRF : ∀ w ∈ F.roots, w ∈ W) (hRG : ∀ z ∈ G.roots, z ∈ W)
      (hFG : ∀ n, ‖G.coeff n - F.coeff n‖ < ε) :
      spectralRootMaximum F score - spectralRootMaximum G score < η := by
    obtain ⟨p,hp,hmax⟩ := spectralRootMaximum_attained hF (hFd.symm ▸ hd) score
    obtain ⟨q,hq,hclose⟩ := hmatch F G hF hG hFd hGd (fun w hw => hW w (hRF w hw)) hFG p hp
    have hqmax := score_le_spectralRootMaximum hq score
    have hdiff : score p - score q ≤ L * γ := (le_abs_self _).trans
      ((hscore p (hRF p hp) q (hRG q hq)).trans (mul_le_mul_of_nonneg_left hclose.le hL))
    have hγ' : L*γ < η := by
      dsimp only [γ]
      rw [← mul_div_assoc]
      exact (div_lt_iff₀ (by positivity)).mpr (by nlinarith)
    rw [hmax]
    linarith only [hqmax,hdiff,hγ']
  have h₁ := hbound P Q hP hQ hPd hQd hRP hRQ hc
  have h₂ := hbound Q P hQ hP hQd hPd hRQ hRP (fun n => by rw [norm_sub_rev]; exact hc n)
  exact abs_lt.mpr ⟨by linarith only [h₂],h₁⟩

/-- Coefficientwise convergence of monic polynomials of one fixed degree
implies convergence of the maximum score over each spectral cluster. -/
theorem spectralRootMaximum_tendsto {X : Type*} {l : Filter X} (P : X → ℂ[X]) (Q : ℂ[X])
    {d : ℕ} (hd : 0 < d) {R L : ℝ} (hL : 0 ≤ L) (score : ℂ → ℝ) (W : Set ℂ)
    (hW : ∀ w ∈ W, ‖w‖ ≤ R)
    (hscore : ∀ w ∈ W, ∀ z ∈ W, |score w-score z| ≤ L*‖w-z‖)
    (hQ : Q.Monic) (hQd : Q.natDegree = d) (hQr : ∀ w ∈ Q.roots, w ∈ W)
    (hP : ∀ᶠ x in l, (P x).Monic ∧ (P x).natDegree = d ∧ ∀ w ∈ (P x).roots, w ∈ W)
    (hcoeff : ∀ n, Tendsto (fun x => (P x).coeff n) l (𝓝 (Q.coeff n))) :
    Tendsto (fun x => spectralRootMaximum (P x) score) l (𝓝 (spectralRootMaximum Q score)) := by
  rw [Metric.tendsto_nhds]
  intro η hη
  obtain ⟨ε,hε,H⟩ := spectralRootMaximum_stable d hd R η L hη hL score W hW hscore
  have hlo : ∀ᶠ x in l, ∀ n : Fin (d+1), ‖(P x).coeff n - Q.coeff n‖ < ε :=
    eventually_all.mpr fun n => (Metric.tendsto_nhds.mp (hcoeff n) ε hε).mono fun x hx => by
      simpa only [dist_eq_norm] using hx
  filter_upwards [hP,hlo] with x ⟨hx₀,hxd,hxr⟩ hx
  have hc (n : ℕ) : ‖Q.coeff n - (P x).coeff n‖ < ε := by
    by_cases hn : n < d+1
    · rw [norm_sub_rev]
      exact hx ⟨n,hn⟩
    · rw [coeff_eq_zero_of_natDegree_lt (hQd.symm ▸ Nat.lt_of_succ_le (Nat.le_of_not_gt hn)),
        coeff_eq_zero_of_natDegree_lt (hxd.symm ▸ Nat.lt_of_succ_le (Nat.le_of_not_gt hn)),sub_zero,norm_zero]
      exact hε
  simpa only [Real.dist_eq] using H (P x) Q hx₀ hQ hxd hQd hxr hQr hc

end PeriodicAcoustic
