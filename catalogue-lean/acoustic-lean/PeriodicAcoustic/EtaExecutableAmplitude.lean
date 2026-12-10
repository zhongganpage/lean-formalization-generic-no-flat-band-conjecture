import PeriodicAcoustic.EtaTranscendentalSets
import PeriodicAcoustic.NestedRationalIntervalSearch
import Mathlib.Order.Interval.Set.Infinite

/-! Assemble the executable midpoint sequence for Class 116 from a
locally complete finite spectral certificate test. -/

open Set

namespace PeriodicAcoustic.Inertia.R159

/-- A code certifies the spectral part. Polynomial root avoidance is
verified by the exact rational test on the same interval. -/
def etaStageTest (spectral : ℕ → ℚ × ℚ → ℕ → Bool) (n : ℕ) (I : ℚ × ℚ) (code : ℕ) : Bool :=
  spectral n I code && RationalPolynomialAvoidance.checkAll (RationalPolynomialAvoidance.tests n) I.1 I.2

/-- A spectral test that gives arbitrarily small passing brackets at each
stage-good point supplies a terminating search at every tested parent.
The finitely many exceptional parameters cannot fill a parent interior. -/
theorem etaStageTest_complete_of_local_spectral_brackets
    (hanchor : NoFlatOn Class49.tensor.field univ)
    (spectral : ℕ → ℚ × ℚ → ℕ → Bool) (initial : ℚ × ℚ)
    (hlo : -1 < initial.1) (hhi : initial.2 < 1)
    (hlocal : ∀ n η, η ∈ etaStageGood n →
      ∀ a b : ℚ, η ∈ Ioo (a : ℝ) (b : ℝ) →
        ∃ I : ℚ × ℚ, a ≤ I.1 ∧ I.2 ≤ b ∧ η ∈ Ioo (I.1 : ℝ) (I.2 : ℝ) ∧
          ∃ code, spectral n I code = true) :
    RationalIntervalSearchComplete (etaStageTest spectral) initial := by
  intro n parent hparent
  obtain ⟨hparentLo,hparentHi,hparentLt,_⟩ := hparent
  have hinitLo : (-1 : ℝ) < (initial.1 : ℝ) := by exact_mod_cast hlo
  have hinitHi : (initial.2 : ℝ) < 1 := by exact_mod_cast hhi
  have hparentLo' : (initial.1 : ℝ) ≤ (parent.1 : ℝ) := by exact_mod_cast hparentLo
  have hparentHi' : (parent.2 : ℝ) ≤ (initial.2 : ℝ) := by exact_mod_cast hparentHi
  have hparentLt' : (parent.1 : ℝ) < (parent.2 : ℝ) := by exact_mod_cast hparentLt
  have hbad := finite_sdiff_etaStageGood_of_class49_anchor hanchor hinitLo hinitHi n
  obtain ⟨η,hηP,hηNotBad⟩ := ((Ioo_infinite hparentLt').sdiff hbad).nonempty
  have hηJ : η ∈ Icc (initial.1 : ℝ) (initial.2 : ℝ) :=
    ⟨hparentLo'.trans hηP.1.le,hηP.2.le.trans hparentHi'⟩
  have hηGood : η ∈ etaStageGood n := by
    by_contra hmiss
    exact hηNotBad ⟨hηJ,hmiss⟩
  let d : ℝ := (1/2)^(n+1)/2
  have hd : 0 < d := by positivity
  let a : ℝ := max (parent.1 : ℝ) (η-d)
  let b : ℝ := min (parent.2 : ℝ) (η+d)
  have ha : a < η := max_lt hηP.1 (sub_lt_self _ hd)
  have hb : η < b := lt_min hηP.2 (lt_add_of_pos_right _ hd)
  have ha₁ : -1 ≤ a := (hinitLo.le.trans hparentLo').trans (le_max_left _ _)
  have hb₁ : b ≤ 1 := ((min_le_left _ _).trans hparentHi').trans hinitHi.le
  obtain ⟨l,r,hal,hlη,hηr,hrb,hpoly⟩ := RationalPolynomialAvoidance.exists_checkAll_bracket
    (RationalPolynomialAvoidance.tests n) ha₁ hb₁ ha hb hηGood.2.2
  obtain ⟨I,hIL,hIR,hηI,code,hcode⟩ := hlocal n η hηGood l r ⟨hlη,hηr⟩
  have hIL' : (l : ℝ) ≤ (I.1 : ℝ) := by exact_mod_cast hIL
  have hIR' : (I.2 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hIR
  have hlt : I.1 < I.2 := by exact_mod_cast hηI.1.trans hηI.2
  have hLl : (parent.1 : ℝ) < (I.1 : ℝ) := (le_max_left _ _).trans_lt (hal.trans_le hIL')
  have hRr : (I.2 : ℝ) < (parent.2 : ℝ) := (hIR'.trans_lt hrb).trans_le (min_le_left _ _)
  have hWidth : (I.2 : ℝ)-(I.1 : ℝ) ≤ (1/2)^(n+1) := by
    have hLeft := (le_max_right (parent.1 : ℝ) (η-d)).trans (hal.le.trans hIL')
    have hRight := (hIR'.trans hrb.le).trans (min_le_right (parent.2 : ℝ) (η+d))
    dsimp [d] at hLeft hRight
    linarith only [hLeft,hRight]
  have hWidth' : I.2-I.1 ≤ (1/2 : ℚ)^(n+1) := by
    apply (Rat.cast_le (K := ℝ)).mp
    simpa only [Rat.cast_sub,Rat.cast_pow,Rat.cast_div,Rat.cast_one,Rat.cast_ofNat] using hWidth
  refine ⟨(I,code),by exact_mod_cast hLl, hlt,by exact_mod_cast hRr,hWidth',?_⟩
  have hpoly' := RationalPolynomialAvoidance.checkAll_of_checkAll_of_subset hpoly hIL hlt.le hIR
  simp [etaStageTest,hcode,hpoly']

/-- If the finite spectral tests are sound and every interval search
terminates, the executable midpoint sequence computes a transcendental
amplitude for the literal family. The analytical completeness hypothesis
is a proof argument and is erased when evaluating the midpoints. -/
theorem exists_eta_computed_of_complete_stage_tests
    (spectral : ℕ → ℚ × ℚ → ℕ → Bool) (initial : ℚ × ℚ)
    (hinit : initial.1 < initial.2) (hlo : -1 < initial.1) (hhi : initial.2 < 1)
    (hcomplete : RationalIntervalSearchComplete (etaStageTest spectral) initial)
    (hsound : ∀ n I code, spectral n I code = true →
      ∀ η ∈ Icc (I.1 : ℝ) (I.2 : ℝ), |η| < 1 →
        ∀ e ∈ Icc (0 : ℝ) ((n : ℝ)+1), ¬ Flat (etaField η) (fourierEnergyUnit*e)) :
    ∃ η ∈ Icc (initial.1 : ℝ) (initial.2 : ℝ),
      Transcendental ℤ η ∧ NoFlatOn (etaField η) univ ∧
      ∀ n, |(nestedRationalMidpoint (etaStageTest spectral) initial hinit hcomplete (n+1) : ℝ)-η| ≤
        (1/2)^(n+1) := by
  let I (n : ℕ) := (nestedRationalInterval (etaStageTest spectral) initial hinit hcomplete n).val
  obtain ⟨η,hη,_⟩ := nestedRationalInterval_existsUnique_limit (etaStageTest spectral) initial hinit hcomplete
  have hη₀ : η ∈ Icc (initial.1 : ℝ) (initial.2 : ℝ) := hη.1 0
  have hlor : (-1 : ℝ) < (initial.1 : ℝ) := by exact_mod_cast hlo
  have hhir : (initial.2 : ℝ) < 1 := by exact_mod_cast hhi
  have hη₁ : |η| < 1 := abs_lt.mpr ⟨hlor.trans_le hη₀.1,hη₀.2.trans_lt hhir⟩
  have hstage (n : ℕ) : η ∈ etaStageGood n := by
    have hs := nestedRationalInterval_accepts (etaStageTest spectral) initial hinit hcomplete n
    obtain ⟨code,hcode⟩ := hs.2.2.2.2
    simp only [etaStageTest, Bool.and_eq_true] at hcode
    have hηn : η ∈ Icc ((I (n+1)).1 : ℝ) ((I (n+1)).2 : ℝ) := hη.1 (n+1)
    exact ⟨hη₁,hsound n _ code hcode.1 η hηn hη₁,
      fun p hp => RationalPolynomialAvoidance.aeval_ne_zero_of_checkAll hcode.2 hηn hp⟩
  obtain ⟨ht,hno⟩ := transcendental_and_noFlat_of_mem_all_etaStageGood hstage
  exact ⟨η,hη₀,ht,hno,hη.2.1⟩

end PeriodicAcoustic.Inertia.R159
