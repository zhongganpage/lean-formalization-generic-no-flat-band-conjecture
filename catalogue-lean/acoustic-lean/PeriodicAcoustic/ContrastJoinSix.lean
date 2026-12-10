import PeriodicAcoustic.ContrastJoinSixConstancy
import PeriodicAcoustic.ShellLineMaterial
import PeriodicAcoustic.ShellMomentumOrthogonality
import PeriodicAcoustic.LowEnergyContrast

/-! The contrast-two equality join. At the touching energy, material
saturation at three phases forces a constant coefficient tensor. -/

noncomputable section

open MeasureTheory UnitAddTorus Set
open scoped BigOperators

namespace PeriodicAcoustic

attribute [local instance] circleHaarMeasureSpace

private abbrev oldAxes (j : Fin 3) : Finset (Fin 3) := Finset.univ.erase j

set_option maxHeartbeats 800000 in
/-- The joining energy `6aπ²` is excluded at contrast exactly two. -/
theorem not_flat_twofold_contrast_join (A : Field) (hA : BoundedField A)
    (hsym : ∀ x i j, A x i j = A x j i) {a : ℝ} (ha : 0 < a)
    (hell : RealElliptic A a) (hupper : ∀ x (z : Phase),
      (∑ i, ∑ j, A x i j * (z i*z j)) ≤ (2*a) * ∑ i, z i^2) :
    ¬ Flat A (6*a*Real.pi^2) := by
  intro hf
  have hb : 0 < 2*a := by positivity
  have haπ : 0 < a*Real.pi^2 := by positivity
  have hnew : cornerShellPair 0 3 = (3,11) := by decide
  have hold : cornerShellPair 0 2 = (2,6) := by decide
  have hv_gap : (2*a)*(Real.pi^2*((cornerShellPair 0 3).1 : ℝ)) <
      a*(Real.pi^2*((cornerShellPair 0 3).2 : ℝ)) := by
    norm_num [hnew]
    nlinarith only [haπ]
  have hv_present : Present A (halfShiftAxesPhase Finset.univ)
      ((2*a)*(Real.pi^2*((cornerShellPair 0 3).1 : ℝ))) := by
    have he : (2*a)*(Real.pi^2*((cornerShellPair 0 3).1 : ℝ)) = 6*a*Real.pi^2 := by
      norm_num [hnew]
      ring
    rw [he]
    exact hf _
  obtain ⟨v,hv,hvS,hvMaterial⟩ := halfShiftAxes_cornerShellPair_upper_material A hA hsym ha hb
    hell hupper Finset.univ 0 3 (by decide) hv_gap hv_present
  rw [hnew] at hvS
  have huExists (j : Fin 3) : ∃ u : FormVector (halfShiftAxesPhase (oldAxes j)), u.val ≠ 0 ∧
      (∀ n ∉ exactHalfShiftShell (oldAxes j) 6, mFourierCoeff u.val n = 0) ∧
      ∀ᵐ x ∂(volume : Measure Cell), ∀ i,
        (∑ l, (A x i l : ℂ) * u.grad l x) = (a : ℂ) * u.grad i x := by
    have hu_card : (oldAxes j).card = (2 : Fin 4).val := by
      rw [oldAxes,Finset.card_erase_of_mem (Finset.mem_univ j)]
      decide
    have hu_gap : (2*a)*(Real.pi^2*((cornerShellPair 0 2).1 : ℝ)) <
        a*(Real.pi^2*((cornerShellPair 0 2).2 : ℝ)) := by
      norm_num [hold]
      nlinarith only [haπ]
    have hu_present : Present A (halfShiftAxesPhase (oldAxes j))
        (a*(Real.pi^2*((cornerShellPair 0 2).2 : ℝ))) := by
      have he : a*(Real.pi^2*((cornerShellPair 0 2).2 : ℝ)) = 6*a*Real.pi^2 := by
        norm_num [hold]
        ring
      rw [he]
      exact hf _
    simpa only [hold] using halfShiftAxes_cornerShellPair_lower_material A hA hsym ha hb hell
      hupper (oldAxes j) 0 2 hu_card hu_gap hu_present
  choose u hu huS huMaterial using huExists
  let T := exactHalfShiftShell Finset.univ 3
  let S (j : Fin 3) := exactHalfShiftShell (oldAxes j) 6
  have hT (m : Index) (hm : m ∈ T) : halfShiftAxesFreeLevel Finset.univ m = 3 :=
    (mem_exactHalfShiftShell_iff _ _ (by decide) m).mp hm
  have hS (j : Fin 3) (n : Index) (hn : n ∈ S j) : halfShiftAxesFreeLevel (oldAxes j) n = 6 :=
    (mem_exactHalfShiftShell_iff _ _ (by decide) n).mp hn
  have huLevel (j : Fin 3) (n : Index) (hnc : mFourierCoeff (u j).val n ≠ 0) :
      halfShiftAxesFreeLevel (oldAxes j) n = 6 :=
    hS j n (by by_contra hn; exact hnc (huS j n hn))
  have hvLevel (m : Index) (hmc : mFourierCoeff v.val m ≠ 0) :
      halfShiftAxesFreeLevel Finset.univ m = 3 :=
    hT m (by by_contra hm; exact hmc (hvS m hm))
  have hdot (j : Fin 3) (n m : Index) (hnc : mFourierCoeff (u j).val n ≠ 0)
      (hmc : mFourierCoeff v.val m ≠ 0) : halfShiftMomentumDot (oldAxes j) Finset.univ n m = 0 := by
    by_contra hne
    exact halfShiftAxes_momentum_dot_ne_zero hne
      (momentum_dot_eq_zero_of_halfShift_material_shells (u j) v (S j) T (huS j) hvS hT
        hsym (by linarith) (huMaterial j) hvMaterial hnc hmc)
  obtain ⟨m,hm,hmc⟩ := exists_mem_fourier_support_coeff_ne_zero hv T hvS
  let p := halfShiftMomentumIndex Finset.univ m
  have hp (j : Fin 3) : (p j).natAbs = 1 := contrastJoinSix_tripleMomentum_natAbs m (hT m hm) j
  have huLine (j : Fin 3) (n : Index) (hnc : mFourierCoeff (u j).val n ≠ 0) :
      halfShiftMomentumIndex (oldAxes j) n = contrastJoinSixDirection p j ∨
        halfShiftMomentumIndex (oldAxes j) n = -contrastJoinSixDirection p j :=
    contrastJoinSix_oldMomentum_eq_direction_or_neg j n m (huLevel j n hnc) (hT m hm)
      (hdot j n m hnc hmc)
  obtain ⟨n₀,hn₀,hnc₀⟩ := exists_mem_fourier_support_coeff_ne_zero (hu 0) (S 0) (huS 0)
  obtain ⟨n₁,hn₁,hnc₁⟩ := exists_mem_fourier_support_coeff_ne_zero (hu 1) (S 1) (huS 1)
  have hvLine (l : Index) (hlc : mFourierCoeff v.val l ≠ 0) :
      halfShiftMomentumIndex Finset.univ l = p ∨ halfShiftMomentumIndex Finset.univ l = -p :=
    contrastJoinSix_tripleMomentum_eq_or_neg_of_old_dots (j := 0) (l := 1) (by decide)
      m l n₀ n₁ (hT m hm) (hvLevel l hlc) (hS 0 n₀ hn₀) (hS 1 n₁ hn₁)
      (hdot 0 n₀ m hnc₀ hmc) (hdot 1 n₁ m hnc₁ hmc)
      (hdot 0 n₀ l hnc₀ hlc) (hdot 1 n₁ l hnc₁ hlc)
  have hpRows := ae_material_rows_of_halfShift_shell_line v T hv hvS p 0 (hp 0) hvLine hvMaterial
  have hqRows (j : Fin 3) (hj : j ≠ 2) := ae_material_rows_of_halfShift_shell_line
    (u j) (S j) (hu j) (huS j) (contrastJoinSixDirection p j) 2
    (by simpa only [contrastJoinSixDirection,ite_eq_right hj.symm] using hp 2)
    (huLine j) (huMaterial j)
  have hconst := noFlatOn_univ_of_contrastJoinSix_material_rows ha hp hpRows
    (hqRows 0 (by decide)) (hqRows 1 (by decide))
  obtain ⟨k,hk⟩ := hconst _ (mem_univ _)
  exact hk (hf k)

/-- At contrast at most two the connected low-energy window reaches
`11aπ²`, with the right endpoint open. -/
theorem noFlatOn_lowEnergy_twofoldContrast (A : Field) (hA : BoundedField A)
    (hsym : ∀ x i j, A x i j = A x j i) {a b : ℝ} (ha : 0 < a) (hb : 0 ≤ b)
    (hell : RealElliptic A a) (hupper : ∀ x (z : Phase),
      (∑ i, ∑ j, A x i j * (z i*z j)) ≤ b * ∑ i, z i^2)
    (hi : b ≤ 2*a) : NoFlatOn A (Ico 0 (11*a*Real.pi^2)) := by
  have hr : (lowEnergyStrictContrast 2 : ℝ) = 2 := by
    exact_mod_cast (show lowEnergyStrictContrast 2 = 2 by decide)
  have hlevel : lowEnergyContrastJoinLevel 2 = 6 := by decide
  have hend : lowEnergyContrastEndpoint 2 = 11 := by decide
  have hi' : b ≤ (lowEnergyStrictContrast 2 : ℝ)*a := by simpa only [hr] using hi
  have h := noFlatOn_lowEnergyContrast_of_join A hA hsym ha hb hell hupper 2 hi'
  rw [hr] at h
  have hj : b = 2*a → ¬ Flat A (a*Real.pi^2*(lowEnergyContrastJoinLevel 2 : ℝ)) := by
    intro he
    have h' := not_flat_twofold_contrast_join A hA hsym ha hell (by simpa only [he] using hupper)
    simpa only [hlevel,Int.cast_ofNat,mul_comm,mul_left_comm,mul_assoc] using h'
  have hw := h hj
  simpa only [hend,Int.cast_ofNat,mul_comm,mul_left_comm,mul_assoc] using hw

end PeriodicAcoustic
