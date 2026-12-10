import PeriodicAcoustic.R090TimeOrbit
import PeriodicAcoustic.R082FastCharacter

/-! Two distinct divisor mechanisms and fast-label preservation. -/

noncomputable section

open scoped NNReal

namespace PeriodicAcoustic.R089

open R090

def correlatedDisplacement {ι : Type*} [Fintype ι]
    (m q l : ι → ℤ) (Nx N : ℤ) (k : ι → ℤ) (jw jv : ℤ) : ℤ × ℤ × ℤ :=
  (timeIndex m k,timeIndex q k+Nx*jw,timeIndex l k+N*jv)

theorem timeOrAngularDivisor {ι : Type*} [Fintype ι]
    (m q l : ι → ℤ) (Nx N : ℤ) (k : ι → ℤ) (jw jv : ℤ)
    (hn : correlatedDisplacement m q l Nx N k jw jv ≠ 0) :
    2*Real.pi ≤ ‖timeDivisor (timeIndex m k)‖ ∨
      (timeIndex m k = 0 ∧ (timeIndex q k+Nx*jw,timeIndex l k+N*jv) ≠ (0,0)) := by
  by_cases h : timeIndex m k = 0
  · right
    refine ⟨h,fun z => hn ?_⟩
    rw [correlatedDisplacement,h,z]
    rfl
  · exact Or.inl (timeDivisor_norm_lower h)

theorem exactFullResonance_has_no_divisor {ι : Type*} [Fintype ι]
    (m q l : ι → ℤ) (Nx N : ℤ) (k : ι → ℤ) (jw jv : ℤ)
    (h : correlatedDisplacement m q l Nx N k jw jv = 0) :
    timeDivisor (timeIndex m k) = 0 ∧
      timeIndex q k+Nx*jw = 0 ∧ timeIndex l k+N*jv = 0 := by
  have h₁ : timeIndex m k = 0 := congrArg Prod.fst h
  exact ⟨by simp [h₁,timeDivisor],congrArg (fun p => p.2.1) h,congrArg (fun p => p.2.2) h⟩

/-- A correlated angular divisor remains nonzero if the displacement
error is at most half the lower bound for the limiting donor. -/
theorem angularDivisor_stable {E : Type*} [NormedAddCommGroup E]
    {limit actual : E} {c : ℝ} (hl : c ≤ ‖limit‖) (he : ‖actual-limit‖ ≤ c/2) :
    c/2 ≤ ‖actual‖ := by
  have h := norm_sub_le actual (actual-limit)
  rw [sub_sub_cancel] at h
  linarith

def taggedCoefficient {Γ : Type*} [DecidableEq Γ] (tag atTag : Γ) (a : ℂ) : ℂ :=
  if atTag = tag then a else 0

/-- A correction to a first bracket with a stationary diagonal still
has the original nonzero fast tag, regardless of the ordinary shift. -/
theorem firstError_zero_at_ordinaryTag {Γ E : Type*} [AddCommGroup Γ] [DecidableEq Γ]
    [AddGroup E] {tag : Γ} (ht : tag ≠ 0) (a b : E → ℂ)
    (x fast ordinary : E) (δ h : ℝ) :
    taggedCoefficient (0+tag) 0 (R082.normalizedRowError a b x fast ordinary δ h) = 0 := by
  simp [taggedCoefficient,Ne.symm ht]

def normalizedAngularBracket {E : Type*} [AddGroup E] (a b : E → ℂ)
    (x v w : E) (h : ℝ) : ℂ :=
  (a x*b (x-v)-b x*a (x-w))/(h : ℂ)

/-- Subsequent brackets that can return to the ordinary sector have
an additional angular displacement factor after division by h. -/
theorem normalizedAngularBracket_norm_le
    {E : Type*} [NormedAddCommGroup E] {a b : E → ℂ} {x v w : E}
    {h κ : ℝ} (hh : 0 < h)
    {Ka Kb : NNReal} {U : Set E}
    (ha : LipschitzOnWith Ka a U) (hb : LipschitzOnWith Kb b U)
    (hx : x ∈ U) (hv : x-v ∈ U) (hw : x-w ∈ U)
    (hvs : ‖v‖ ≤ h*κ) (hws : ‖w‖ ≤ h*κ) :
    ‖normalizedAngularBracket a b x v w h‖ ≤ κ*(‖a x‖*(Kb : ℝ)+‖b x‖*(Ka : ℝ)) := by
  have hb' := hb.norm_sub_le hv hx
  have ha' := ha.norm_sub_le hw hx
  rw [sub_sub_cancel_left,norm_neg] at hb' ha'
  have hB := hb'.trans (mul_le_mul_of_nonneg_left hvs (NNReal.coe_nonneg Kb))
  have hA := ha'.trans (mul_le_mul_of_nonneg_left hws (NNReal.coe_nonneg Ka))
  have hsum : ‖a x*(b (x-v)-b x)‖+‖b x*(a (x-w)-a x)‖ ≤
      ‖a x‖*((Kb : ℝ)*(h*κ))+‖b x‖*((Ka : ℝ)*(h*κ)) := by
    rw [norm_mul,norm_mul]
    exact add_le_add (mul_le_mul_of_nonneg_left hB (norm_nonneg _))
      (mul_le_mul_of_nonneg_left hA (norm_nonneg _))
  have hnorm := (norm_sub_le (a x*(b (x-v)-b x)) (b x*(a (x-w)-a x))).trans hsum
  unfold normalizedAngularBracket
  rw [norm_div,Complex.norm_real,Real.norm_of_nonneg hh.le]
  apply (div_le_iff₀ hh).mpr
  have hsplit : a x*b (x-v)-b x*a (x-w) =
      a x*(b (x-v)-b x)-b x*(a (x-w)-a x) := by ring
  rw [hsplit]
  convert hnorm using 1
  ring

end PeriodicAcoustic.R089
