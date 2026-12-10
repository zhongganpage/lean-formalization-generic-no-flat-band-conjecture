import PeriodicAcoustic.Class62HighIntegerDenominator

/-! Integer-only square rounding for the same high response. -/

namespace PeriodicAcoustic.Class62

def detuningIntSquare (a : DetuningIntegerComplex) : ℕ :=
  a.1.natAbs^2+a.2.natAbs^2

theorem detuningIntSquare_cast (a : DetuningIntegerComplex) :
    (detuningIntSquare a : ℝ) = ‖detuningIntToComplex a‖^2 := by
  rw [Complex.sq_norm, Complex.normSq_apply]
  simp [detuningIntSquare,detuningIntToComplex,Nat.cast_natAbs,Int.cast_abs,pow_two]

def highLocalIntRounded (strip : ℕ) (p : DetuningRow) (k : HorizontalLaurentKey) : ℕ :=
  ceilSqrt (roundUpQuotient (100 * detuningIntSquare (localFastHighIntNumerator strip p k))
    ((highLocalDenominator p.2).natAbs^2))

theorem roundedIntGaussian_eq (a : DetuningIntegerComplex) (d : ℤ) (z : GaussianRat)
    (base up down : ℕ) (hd : d ≠ 0) (hdown : 0 < down)
    (hscale : (up : ℝ)*(base : ℝ)^2 = (down : ℝ)*10^16)
    (hNumerator : detuningIntToComplex a = ((base : ℂ)*(d : ℂ))*GaussianRat.toComplex z) :
    ceilSqrt (roundUpQuotient (up*detuningIntSquare a) (down*d.natAbs^2)) =
      sharpenedRoundedModulus z := by
  have hdNat : 0 < d.natAbs := Int.natAbs_pos.mpr hd
  have hDen : 0 < down*d.natAbs^2 := Nat.mul_pos hdown (pow_pos hdNat _)
  have hs : ((up*detuningIntSquare a : ℕ) : ℝ)/((down*d.natAbs^2 : ℕ) : ℝ) =
      (10^16 : ℝ)*‖GaussianRat.toComplex z‖^2 := by
    simp only [Nat.cast_mul,Nat.cast_pow,detuningIntSquare_cast]
    rw [hNumerator,norm_mul,norm_mul,Complex.norm_natCast,Complex.norm_intCast]
    simp only [Nat.cast_natAbs,Int.cast_abs]
    apply (div_eq_iff (by positivity)).mpr
    calc
      (up : ℝ) * ((base : ℝ) * |(d : ℝ)| * ‖GaussianRat.toComplex z‖)^2 =
          ((up : ℝ)*(base : ℝ)^2) * |(d : ℝ)| ^ 2 * ‖GaussianRat.toComplex z‖^2 := by ring
      _ = _ := by rw [hscale]; ring
  have hOrder (m : ℕ) :
      ceilSqrt (roundUpQuotient (up*detuningIntSquare a) (down*d.natAbs^2)) ≤ m ↔
      sharpenedRoundedModulus z ≤ m := by
    rw [sharpenedRoundedModulus_le_iff,ceilSqrt_le_iff]
    have hc : roundUpQuotient (up*detuningIntSquare a) (down*d.natAbs^2) ≤ m^2 ↔
        (roundUpQuotient (up*detuningIntSquare a) (down*d.natAbs^2) : ℤ) ≤
          ((m^2 : ℕ) : ℤ) := by exact_mod_cast Iff.rfl
    rw [hc,roundUpQuotient_eq_intCeil _ _ hDen,Int.ceil_le,hs]
    push_cast
    rw [← sq_le_sq₀ (norm_nonneg _) (by positivity),div_pow]
    constructor <;> intro h <;> nlinarith only [h]
  exact le_antisymm ((hOrder _).mpr le_rfl) ((hOrder _).mp le_rfl)

theorem highLocalIntRounded_eq (strip : ℕ) (p : DetuningRow) (k : HorizontalLaurentKey) :
    highLocalIntRounded strip p k = sharpenedRoundedModulus (localFastHighCoefficient strip p k) := by
  unfold highLocalIntRounded
  rw [← one_mul ((highLocalDenominator p.2).natAbs^2)]
  apply roundedIntGaussian_eq _ _ _ 10000000 100 1 (highLocalDenominator_ne_zero _) (by decide)
  · norm_num
  · exact localFastHighIntNumerator_exact strip p k

def localIntegerHighRowResponse (g : DetuningGrid) (x : Array ℕ) (i : ℕ) : ℕ :=
  let p := g.row i
  ((localFastHighKeys p).map fun k =>
    highLocalIntRounded g.strip p k*x.getD (g.index k.2.1) 0).sum

theorem localIntegerHighRowResponse_eq (g : DetuningGrid) (x : Array ℕ) (i : ℕ) :
    localIntegerHighRowResponse g x i = localHighRowResponse g x i := by
  rw [← localFastHighRowResponse_eq]
  unfold localIntegerHighRowResponse localFastHighRowResponse
  simp only [highLocalIntRounded_eq]

def checkIntegerSharpenedRow (x : Array ℕ) (i : ℕ) : Bool :=
  decide (10*(localLowRowResponse sharpenedGrid x i + localIntegerHighRowResponse sharpenedGrid x i) ≤
    989344*signedWeightMilli (sharpenedGrid.row i).1*x.getD i 0)

theorem checkIntegerSharpenedRow_eq (x : Array ℕ) (i : ℕ) :
    checkIntegerSharpenedRow x i = checkLocalSharpenedRow x i := by
  unfold checkIntegerSharpenedRow checkLocalSharpenedRow localSharpenedRowResponse
  exact congrArg (fun b : ℕ => decide
    (10*(localLowRowResponse sharpenedGrid x i+b) ≤
      989344*signedWeightMilli (sharpenedGrid.row i).1*x.getD i 0))
    (localIntegerHighRowResponse_eq sharpenedGrid x i)

end PeriodicAcoustic.Class62
