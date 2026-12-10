import PeriodicAcoustic.Class41HighEnergyPhaseSelection
import PeriodicAcoustic.Class41LayeredShiftClearance
import PeriodicAcoustic.Class41VariationalChannelWidth

/-! Phase selection from unfolded low-energy channel sets, and the join
with the high-energy optical estimate. -/

noncomputable section

open Filter MeasureTheory Set UnitAddTorus
open scoped BigOperators ContDiff ENNReal

namespace PeriodicAcoustic.Class41

open Class35 Class37 Class38 Class43

attribute [local instance] circleHaarMeasureSpace

/-- The phase excludes every source channel where the commutator
denominator is too small, for any admissible axial padding. -/
def LayeredDangerousChannelsClear {ι : Type*}
    (B F : UnitAddCircle → ℝ)
    (hG : ∀ i j, Continuous (fun y => layeredTransverseMatrix B 0 F y i j))
    (hGsym : ∀ y i j, layeredTransverseMatrix B 0 F y i j = layeredTransverseMatrix B 0 F y j i)
    (wind : ι → ℤ) (E L D N : ℝ) (b : TransversePhase) : Prop :=
  ∀ i : ι, ∀ m : ℤ,
    |b 0+2*Real.pi*(m:ℝ)+(2*Real.pi*(wind i:ℝ))/2| ≤ D*Real.sqrt (E+L+1)/N →
    ∀ (d : ℝ) (_hd : 0 ≤ d) (a₀ : ℝ) (ha₀ : 0 < a₀)
      (hell : RealElliptic (stationaryField (fun _ => d) (layeredTransverseMatrix B 0 F) 0) a₀),
      E+L < d*(2*Real.pi)^2 →
        (firstChannelL2Projection m).comp
          (paddedTransverseRowShell (layeredTransverseMatrix B 0 F)
            hG hGsym d ha₀ hell b 0 E L 0).starProjection = 0

/-- A common first phase is available at a prescribed last phase if the
total length of all unfolded bad-momentum sets is below one period. -/
theorem exists_layeredGoodPhase_of_unfolded_badMomentum_bound {ι : Type*} [Fintype ι]
    (B F : UnitAddCircle → ℝ)
    (hG : ∀ i j, Continuous (fun y => layeredTransverseMatrix B 0 F y i j))
    (hGsym : ∀ y i j, layeredTransverseMatrix B 0 F y i j = layeredTransverseMatrix B 0 F y j i)
    (wind : ι → ℤ) (E L D N b₂ : ℝ) (S : ι → Set ℝ)
    (hBad : ∀ (i : ι) (b₁ : ℝ) (m : ℤ),
      |b₁+2*Real.pi*(m:ℝ)+(2*Real.pi*(wind i:ℝ))/2| ≤ D*Real.sqrt (E+L+1)/N →
      ∀ (d : ℝ) (_hd : 0 ≤ d) (a₀ : ℝ) (ha₀ : 0 < a₀)
        (hell : RealElliptic (stationaryField (fun _ => d) (layeredTransverseMatrix B 0 F) 0) a₀),
        E+L < d*(2*Real.pi)^2 →
        ∀ x ∈ paddedTransverseRowShell (layeredTransverseMatrix B 0 F)
          hG hGsym d ha₀ hell ![b₁,b₂] 0 E L 0,
            firstChannelL2Projection m x ≠ 0 → b₁+2*Real.pi*(m:ℝ) ∈ S i)
    (hSize : (∑ i, volume (S i)) < ENNReal.ofReal (2*Real.pi)) :
    ∃ b : TransversePhase, b 0 ∈ Ico 0 (2*Real.pi) ∧ b 1 = b₂ ∧
      LayeredDangerousChannelsClear B F hG hGsym wind E L D N b := by
  classical
  obtain ⟨b₁,hb₁,hAvoid⟩ := exists_phase_avoiding_finite_unfoldedChannelSets
    Finset.univ (2*Real.pi) (by positivity) S hSize
  refine ⟨![b₁,b₂],hb₁,rfl,?_⟩
  intro i m hm d hd a₀ ha₀ hell hhi
  ext1 x
  let H := paddedTransverseRowShell (layeredTransverseMatrix B 0 F)
    hG hGsym d ha₀ hell ![b₁,b₂] 0 E L 0
  change firstChannelL2Projection m (H.starProjection x) = 0
  by_contra hNZ
  have hmem := hBad i b₁ m hm d hd a₀ ha₀ hell hhi
    (H.starProjection x) (H.starProjection_apply_mem x) hNZ
  exact hAvoid i (Finset.mem_univ i) m (by simpa only [mul_comm (m:ℝ)] using hmem)

/-- A fixed finite family of unfolded phase sets with each length
bounded by a multiple of `N^(2/3)/N` has total length below any prescribed
positive phase period for all sufficiently large winding degrees. -/
theorem eventually_finite_unfoldedChannelMeasure_sum_lt {ι : Type*} [Fintype ι]
    {C p : ℝ} (hC : 0 ≤ C) (hp : 0 < p) :
    ∀ᶠ N : ℕ in atTop, ∀ S : ι → Set ℝ,
      (∀ i, volume (S i) ≤ ENNReal.ofReal (C*(N:ℝ)^(2/3:ℝ)/N)) →
      (∑ i, volume (S i)) < ENNReal.ofReal p := by
  let T := (Fintype.card ι : ℝ)*C
  obtain ⟨N₀,hN₀⟩ := exists_nat_gt (max (1:ℝ) ((T/p)^3))
  filter_upwards [eventually_ge_atTop N₀] with N hN
  intro S hS
  have hCast : (N₀:ℝ) ≤ N := by exact_mod_cast hN
  have hNbig : max (1:ℝ) ((T/p)^3) < (N:ℝ) := hN₀.trans_le hCast
  have hN1 : 1 < (N:ℝ) := (le_max_left _ _).trans_lt hNbig
  have hNpos : 0 < (N:ℝ) := zero_lt_one.trans hN1
  let q : ℝ := (N:ℝ)^(1/3:ℝ)
  have hq : 0 < q := Real.rpow_pos_of_pos hNpos _
  have hq₂ : q^2 = (N:ℝ)^(2/3:ℝ) := by
    dsimp only [q]
    rw [← Real.rpow_natCast _ 2,← Real.rpow_mul hNpos.le]
    congr 1
    norm_num
  have hq₃ : q^3 = (N:ℝ) := by
    dsimp only [q]
    rw [← Real.rpow_natCast _ 3,← Real.rpow_mul hNpos.le,
      show (1/3 : ℝ)*(3:ℕ) = 1 by norm_num,Real.rpow_one]
  have hTq : T/p < q := by
    by_contra! h
    have hh := pow_le_pow_left₀ hq.le h 3
    rw [hq₃] at hh
    exact ((le_max_right _ _).trans_lt hNbig).not_ge hh
  have hsum : (Fintype.card ι:ℝ)*(C*(N:ℝ)^(2/3:ℝ)/N) < p := by
    calc
      _ = T/q := by rw [← hq₂,← hq₃]; dsimp only [T]; field_simp [hq.ne']
      _ < p := by
        apply (div_lt_iff₀ hq).mpr
        rw [mul_comm]
        exact (div_lt_iff₀ hp).mp hTq
  calc
    (∑ i, volume (S i)) ≤ ∑ _ : ι, ENNReal.ofReal (C*(N:ℝ)^(2/3:ℝ)/N) :=
      Finset.sum_le_sum fun i _ => hS i
    _ = ENNReal.ofReal ((Fintype.card ι:ℝ)*(C*(N:ℝ)^(2/3:ℝ)/N)) := by
      rw [← ENNReal.ofReal_sum_of_nonneg (fun _ _ => by positivity)]
      simp
    _ < ENNReal.ofReal p := (ENNReal.ofReal_lt_ofReal_iff hp).mpr hsum

/-- Low-energy phase clearance up to each positive quadratic threshold
and the optical high-energy bound clear a finite winding family on the
whole nonnegative energy axis. The selected padding has a fixed floor. -/
theorem eventually_layeredWindingGoodPhase_of_lowEnergy
    (B F : UnitAddCircle → ℝ) (hB : Continuous B) (hF : Continuous F)
    (hBs : ContDiff ℝ ∞ (fun z : ℝ => B (z : UnitAddCircle)))
    (hFs : ContDiff ℝ ∞ (fun z : ℝ => F (z : UnitAddCircle)))
    {a Bmax Fhi L D : ℝ}
    (ha : 0 < a) (hBa : ∀ z, a ≤ B z) (hFa : ∀ z, a ≤ F z)
    (hBmaxPos : 0 < Bmax) (hBmax : ∀ z, B z ≤ Bmax) (hFmax : ∀ z, F z ≤ Fhi)
    (hL : 0 ≤ L) (hD : 0 ≤ D)
    (hG : ∀ i j, Continuous (fun y => layeredTransverseMatrix B 0 F y i j))
    (hGsym : ∀ y i j, layeredTransverseMatrix B 0 F y i j = layeredTransverseMatrix B 0 F y j i)
    (hG₀ : ∀ y (z : TransversePhase), 0 ≤ ∑ i, ∑ j, layeredTransverseMatrix B 0 F y i j*(z i*z j))
    (R : Finset (Fin 4 → ℤ)) (hR : ∀ n ∈ R, n 0 ≠ 0)
    (hLow : ∀ A > (0:ℝ), ∀ᶠ N : ℕ in atTop, ∀ E ≥ (0:ℝ), E ≤ A*(N:ℝ)^2 →
      ∃ b : TransversePhase, LayeredDangerousChannelsClear B F hG hGsym
        (fun n : R => windingCharacterIndex N n 1) E L D N b) :
    ∀ᶠ N : ℕ in atTop, ∀ E ≥ (0:ℝ), ∃ (b : TransversePhase) (d : ℝ), 0 ≤ d ∧
      ∃ hell : RealElliptic (stationaryField (fun _ => d) (layeredTransverseMatrix B 0 F) 0) a,
        E+L < d*(2*Real.pi)^2 ∧
        ∀ n ∈ R, ∀ m : ℤ,
          |b 0+2*Real.pi*(m:ℝ)+(2*Real.pi*(windingCharacterIndex N n 1:ℝ))/2| ≤
            D*Real.sqrt (E+L+1)/N →
          (firstChannelL2Projection m).comp
            (paddedTransverseRowShell (layeredTransverseMatrix B 0 F)
              hG hGsym d ha hell b 0 E L 0).starProjection = 0 := by
  classical
  obtain ⟨W,hW,Nseed,hwind⟩ := exists_physical_winding_bounds R hR
  let wind (n : R) (N : ℕ) := windingCharacterIndex N n 1
  obtain ⟨A,hA,N₀,hHigh⟩ := exists_layeredHighEnergy_common_goodPhase B F hB hF hBs hFs
    ha (fun z => ⟨hFa z,hFmax z⟩) hBmaxPos (fun z => ha.le.trans (hBa z)) hBmax
    hL hD hW.le hG hGsym hG₀ wind Nseed (fun n N hN => (hwind N hN n n.property).2)
  filter_upwards [eventually_ge_atTop N₀,hLow A hA] with N hN hLowN
  intro E hE
  obtain ⟨d,hd,hell,hhi⟩ := exists_layeredPadding_above_shell B F ha hBa hFa E L
  have hSelect : ∃ b : TransversePhase,
      LayeredDangerousChannelsClear B F hG hGsym (fun n : R => wind n N) E L D N b := by
    rcases le_total E (A*(N:ℝ)^2) with hElow | hEhigh
    · exact hLowN E hE hElow
    · obtain ⟨b,_,hGood⟩ := hHigh N hN E hEhigh
      exact ⟨b,hGood⟩
  obtain ⟨b,hGood⟩ := hSelect
  exact ⟨b,d,hd,hell,hhi,fun n hn m hm => hGood ⟨n,hn⟩ m hm d hd a ha hell hhi⟩

end PeriodicAcoustic.Class41
