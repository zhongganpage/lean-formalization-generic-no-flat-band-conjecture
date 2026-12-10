import PeriodicAcoustic.ShellGradientPrescribedMode
import PeriodicAcoustic.ContrastEndpointPhases

/-! The comparison phase at the touching energy 22aπ² is chosen using
one nonzero mode of the upper-saturating triple-shift wave. -/

noncomputable section

open MeasureTheory UnitAddTorus
open scoped BigOperators

namespace PeriodicAcoustic

attribute [local instance] circleHaarMeasureSpace

/-- The integer additive height associated to one half-shift momentum. -/
def halfShiftMomentumHeight (axes : Finset (Fin 3)) (m : Index) : Index →+ ℤ where
  toFun n := ∑ j, halfShiftMomentumIndex axes m j * n j
  map_zero' := by simp
  map_add' n n' := by simp [Pi.add_apply,mul_add,Finset.sum_add_distrib]

/-- A momentum exposes its own label among all labels of the same norm.
This is the strict squared-distance identity on the integer momentum sphere. -/
theorem halfShiftMomentumHeight_lt_of_same_level {axes : Finset (Fin 3)} {m n : Index}
    (hlevel : halfShiftAxesFreeLevel axes n = halfShiftAxesFreeLevel axes m) (hne : n ≠ m) :
    halfShiftMomentumHeight axes m n < halfShiftMomentumHeight axes m m := by
  let p := halfShiftMomentumIndex axes m
  let q := halfShiftMomentumIndex axes n
  have hd (i : Fin 3) : p i-q i = 2*(m i-n i) := by
    simp only [p,q,halfShiftMomentumIndex]
    ring
  obtain ⟨i,hi⟩ : ∃ i, n i ≠ m i := by
    classical
    by_contra! h
    exact hne (funext h)
  have hdi : 0 < (p i-q i)^2 := by
    apply sq_pos_of_ne_zero
    rw [hd]
    exact mul_ne_zero (by norm_num) (sub_ne_zero.mpr (Ne.symm hi))
  have hpos : 0 < ∑ i, (p i-q i)^2 :=
    hdi.trans_le (Finset.single_le_sum (f := fun i => (p i-q i)^2)
      (fun _ _ => sq_nonneg _) (Finset.mem_univ i))
  have hsum : (∑ i, (p i-q i)^2) =
      4*(halfShiftMomentumHeight axes m m - halfShiftMomentumHeight axes m n) := by
    calc
      _ = ∑ i, ((q i^2-p i^2) + 4*(p i*m i-p i*n i)) := by
        apply Finset.sum_congr rfl
        intro i _
        calc
          _ = (q i^2-p i^2) + 2*p i*(p i-q i) := by ring
          _ = _ := by rw [hd]; ring
      _ = _ := by
        simp only [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_sub_distrib]
        change halfShiftAxesFreeLevel axes n - halfShiftAxesFreeLevel axes m +
          4*(halfShiftMomentumHeight axes m m - halfShiftMomentumHeight axes m n) = _
        rw [hlevel,sub_self,zero_add]
  rw [hsum] at hpos
  omega

/-- The R045 join at energy 22aπ² is excluded at exact contrast 22/19. -/
theorem not_flat_contrastJoin_22 (A : Field) (hA : BoundedField A)
    (hsym : ∀ x i j, A x i j = A x j i) {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hell : RealElliptic A a)
    (hupper : ∀ x (z : Phase), (∑ i, ∑ j, A x i j * (z i*z j)) ≤ b * ∑ i, z i^2)
    (hcontrast : b*19 = a*22) :
    ¬ Flat A (a*(Real.pi^2*22)) := by
  intro hflat
  let newAxes : Finset (Fin 3) := Finset.univ
  have hNewCorner : cornerShellPair 2 3 = (19,27) := by decide
  have hOldCorner : cornerShellPair 2 2 = (18,22) := by decide
  have hE : b*(Real.pi^2*19) = a*(Real.pi^2*22) := by
    linear_combination Real.pi^2 * hcontrast
  have hnewGap : b*(Real.pi^2*((cornerShellPair 2 3).1 : ℝ)) <
      a*(Real.pi^2*((cornerShellPair 2 3).2 : ℝ)) := by
    norm_num [hNewCorner]
    rw [hE]
    exact mul_lt_mul_of_pos_left
      (mul_lt_mul_of_pos_left (by norm_num : (22 : ℝ) < 27) (by positivity)) ha
  have hvPresent : Present A (halfShiftAxesPhase newAxes)
      (b*(Real.pi^2*((cornerShellPair 2 3).1 : ℝ))) := by
    simpa only [hNewCorner,Int.cast_ofNat,hE] using hflat (halfShiftAxesPhase newAxes)
  obtain ⟨v,hv,hvs,hvm⟩ := halfShiftAxes_cornerShellPair_upper_material A hA hsym ha hb hell hupper
    newAxes 2 3 (by simp [newAxes]) hnewGap hvPresent
  have hvS : ∀ m ∉ exactHalfShiftShell newAxes 19, mFourierCoeff v.val m = 0 := by
    simpa only [hNewCorner] using hvs
  obtain ⟨m,hm,hmc⟩ := exists_mem_fourier_support_coeff_ne_zero hv
    (exactHalfShiftShell newAxes 19) hvS
  have hm19 : halfShiftAxesFreeLevel Finset.univ m = 19 :=
    (mem_exactHalfShiftShell_iff newAxes 19 (by norm_num) m).mp hm
  obtain ⟨j,_,hdot⟩ := contrastJoinMomentum_22_exists_old_axes m hm19
  let oldAxes := Finset.univ.erase j
  have holdCard : oldAxes.card = (2 : Fin 4).val := by
    dsimp [oldAxes]
    rw [Finset.card_erase_of_mem (Finset.mem_univ j)]
    decide
  have holdGap : b*(Real.pi^2*((cornerShellPair 2 2).1 : ℝ)) <
       a*(Real.pi^2*((cornerShellPair 2 2).2 : ℝ)) := by
    norm_num [hOldCorner]
    rw [← hE]
    exact mul_lt_mul_of_pos_left
      (mul_lt_mul_of_pos_left (by norm_num : (18 : ℝ) < 19) (by positivity)) hb
  have huPresent : Present A (halfShiftAxesPhase oldAxes)
      (a*(Real.pi^2*((cornerShellPair 2 2).2 : ℝ))) := by
    simpa only [hOldCorner,Int.cast_ofNat] using hflat (halfShiftAxesPhase oldAxes)
  obtain ⟨u,hu,hus,hum⟩ := halfShiftAxes_cornerShellPair_lower_material A hA hsym ha hb hell hupper
    oldAxes 2 2 holdCard holdGap huPresent
  have huS : ∀ n ∉ exactHalfShiftShell oldAxes 22, mFourierCoeff u.val n = 0 := by
    simpa only [hOldCorner] using hus
  have hab : a ≠ b := by
    intro he
    rw [← he] at hcontrast
    linarith
  apply (shiftedGradient_dot_not_ae_zero_of_exposed_right u v hu
    (exactHalfShiftShell oldAxes 22) (exactHalfShiftShell newAxes 19) huS hvS
    hm hmc (halfShiftMomentumHeight newAxes m) ?_ ?_)
    (ae_material_gradients_bilinear_orthogonal hsym hab u v hum hvm)
  · intro m' hm' hne
    apply halfShiftMomentumHeight_lt_of_same_level _ hne
    rw [(mem_exactHalfShiftShell_iff newAxes 19 (by norm_num) m').mp hm',hm19]
  · intro n hn
    apply halfShiftAxes_momentum_dot_ne_zero
    exact hdot n ((mem_exactHalfShiftShell_iff oldAxes 22 (by norm_num) n).mp hn)

end PeriodicAcoustic
