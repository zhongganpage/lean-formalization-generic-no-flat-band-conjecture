import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.Analytic.Composition
import Mathlib.Analysis.SpecificLimits.Basic

/-! Oblique fast characters, slow phase powers, and the true row product. -/

noncomputable section

open Filter Set
open scoped Topology NNReal

namespace PeriodicAcoustic.R082

abbrev FastLabel := ℤ × ℤ × ℤ
abbrev FastPoint := ℝ × ℝ × ℝ

def obliqueDegree (b : ℤ) : FastLabel →+ ℤ where
  toFun j := j.1+b*j.2.1
  map_zero' := by simp
  map_add' j k := by change (j.1+k.1)+b*(j.2.1+k.2.1) = _; ring

def neutralCharacter (q : ℕ) (b : ℤ) (j : FastLabel) : Prop :=
  (q : ℤ) ∣ obliqueDegree b j

def fastWave (j : FastLabel) (x : FastPoint) : ℂ :=
  Complex.exp (((2*Real.pi*((j.1 : ℝ)*x.1+(j.2.1 : ℝ)*x.2.1+(j.2.2 : ℝ)*x.2.2) : ℝ) : ℂ)
    *Complex.I)

def obliqueShift (q : ℕ) (b : ℤ) (x : FastPoint) : FastPoint :=
  (x.1+1/(q : ℝ),x.2.1+(b : ℝ)/(q : ℝ),x.2.2)

def obliquePhase (q : ℕ) (b : ℤ) (j : FastLabel) : ℂ :=
  Complex.exp (((2*Real.pi*((obliqueDegree b j : ℤ) : ℝ)/(q : ℝ) : ℝ) : ℂ)*Complex.I)

theorem fastWave_obliqueShift (q : ℕ) (b : ℤ) (j : FastLabel) (x : FastPoint) :
    fastWave j (obliqueShift q b x) = obliquePhase q b j * fastWave j x := by
  unfold fastWave obliqueShift obliquePhase
  rw [← Complex.exp_add]
  congr 1
  change _ =
    (((2*Real.pi*((j.1+b*j.2.1 : ℤ) : ℝ)/(q : ℝ) : ℝ) : ℂ)*Complex.I) + _
  push_cast
  ring

theorem fastWave_oblique_invariant_iff {q : ℕ} (hq : 0 < q) (b : ℤ) (j : FastLabel) (x : FastPoint) :
    fastWave j (obliqueShift q b x) = fastWave j x ↔ neutralCharacter q b j := by
  have hn : fastWave j x ≠ 0 := Complex.exp_ne_zero _
  have he (z : ℂ) : z*fastWave j x = fastWave j x ↔ z = 1 := by
    constructor
    · intro hz
      apply mul_right_cancel₀ hn
      simpa only [one_mul] using hz
    · rintro rfl
      exact one_mul _
  rw [fastWave_obliqueShift,he]
  have hq' : (q : ℝ) ≠ 0 := by exact_mod_cast hq.ne'
  simp only [neutralCharacter,obliquePhase,Complex.exp_eq_one_iff]
  constructor
  · rintro ⟨n,hn⟩
    refine ⟨n,?_⟩
    have h := congrArg Complex.im hn
    norm_num [Complex.mul_im,Complex.mul_re] at h
    have h' := (div_eq_iff hq').mp h
    have hh : (2*Real.pi)*(((obliqueDegree b j : ℤ) : ℝ)-(q : ℝ)*(n : ℝ)) = 0 := by
      linear_combination h'
    have hlin := sub_eq_zero.mp ((mul_eq_zero.mp hh).resolve_left (by positivity))
    exact_mod_cast hlin
  · rintro ⟨n,hn⟩
    refine ⟨n,?_⟩
    rw [hn]
    push_cast
    have hqC : ((q : ℕ) : ℂ) ≠ 0 := by exact_mod_cast hq.ne'
    field_simp [hqC]

def obliqueExample (c s w : ℝ) : ℝ := 1+c*Real.cos (2*Real.pi*(s-w))

/-- An oblique symmetry does not require a shortened period in the
axial fast coordinate by itself. -/
theorem obliqueExample_shift_and_no_short_axial {c : ℝ} (hc : c ≠ 0) :
    (∀ s w d : ℝ, obliqueExample c (s+d) (w+d) = obliqueExample c s w) ∧
      (∀ w d : ℝ, 0 < d → d < 1 → obliqueExample c (w+d) w ≠ obliqueExample c w w) := by
  constructor
  · intro s w d
    simp [obliqueExample,add_sub_add_right_eq_sub]
  · intro w d hd hd1 he
    have h := (mul_left_cancel₀ hc) (add_left_cancel (show
      1+c*Real.cos (2*Real.pi*d) = 1+c*1 by
        simpa [obliqueExample,add_sub_cancel_left] using he))
    have hlt : 2*Real.pi*d < 2*Real.pi := by nlinarith [Real.pi_pos]
    have hlo : -(2*Real.pi) < 2*Real.pi*d := by
      linarith [mul_pos (show 0 < 2*Real.pi by positivity) hd,Real.pi_pos]
    have hz := (Real.cos_eq_one_iff_of_lt_of_lt hlo hlt).mp h
    exact (ne_of_gt (show 0 < 2*Real.pi*d by positivity)) hz

def phaseCharge (plus minus : ℕ) : ℤ := (plus : ℤ)-(minus : ℤ)

theorem phaseCharge_add (plus minus plus' minus' : ℕ) :
    phaseCharge (plus+plus') (minus+minus') = phaseCharge plus minus+phaseCharge plus' minus' := by
  unfold phaseCharge
  push_cast
  ring

/-- Charge is added by multiplication in the algebra that preserves
fast character and treats slow phase factors as central. -/
theorem phasePower_mul {z : ℂ} (hz : z ≠ 0) (plus minus plus' minus' : ℕ) :
    z^phaseCharge plus minus * z^phaseCharge plus' minus' =
      z^phaseCharge (plus+plus') (minus+minus') := by
  rw [phaseCharge_add,zpow_add₀ hz]

/-- Below degree q, every neutral product has zero signed phase power.
Its slow phase multiplier is therefore identically one. -/
theorem phaseCharge_zero_of_neutral_below_order {q plus minus : ℕ}
    (hdegree : plus+minus < q) (hneutral : (q : ℤ) ∣ phaseCharge plus minus) :
    phaseCharge plus minus = 0 := by
  obtain ⟨m,hm⟩ := hneutral
  by_cases hm0 : m = 0
  · simp [hm,hm0]
  · have hlow : 1 ≤ |m| := (Int.add_one_le_iff.mpr (abs_pos.mpr hm0))
    have hsq : (q : ℤ) ≤ |(q : ℤ)*m| := by
      rw [abs_mul,abs_of_nonneg (Int.natCast_nonneg q)]
      simpa using mul_le_mul_of_nonneg_left hlow (Int.natCast_nonneg q)
    have hhi : |phaseCharge plus minus| ≤ (plus : ℤ)+(minus : ℤ) := by
      unfold phaseCharge
      exact abs_sub (plus : ℤ) (minus : ℤ) |>.trans_eq (by simp)
    rw [hm] at hhi
    omega

theorem neutralPhasePower_eq_one {q plus minus : ℕ} (hdegree : plus+minus < q)
    (hneutral : (q : ℤ) ∣ phaseCharge plus minus) (z : ℂ) :
    z^phaseCharge plus minus = 1 := by rw [phaseCharge_zero_of_neutral_below_order hdegree hneutral,zpow_zero]

theorem character_tracks_phaseCharge_add {q : ℕ} {b : ℤ} {j k : FastLabel}
    {plus minus plus' minus' : ℕ}
    (hj : (q : ℤ) ∣ obliqueDegree b j-phaseCharge plus minus)
    (hk : (q : ℤ) ∣ obliqueDegree b k-phaseCharge plus' minus') :
    (q : ℤ) ∣ obliqueDegree b (j+k)-phaseCharge (plus+plus') (minus+minus') := by
  rw [map_add,phaseCharge_add]
  have h := dvd_add hj hk
  rwa [show obliqueDegree b j-phaseCharge plus minus+(obliqueDegree b k-phaseCharge plus' minus') =
    obliqueDegree b j+obliqueDegree b k-(phaseCharge plus minus+phaseCharge plus' minus') by ring] at h

theorem zeroFastPhasePower_eq_one {q plus minus : ℕ} (b : ℤ) (hdegree : plus+minus < q)
    (hcharge : (q : ℤ) ∣ obliqueDegree b 0-phaseCharge plus minus) (z : ℂ) :
    z^phaseCharge plus minus = 1 := by
  apply neutralPhasePower_eq_one hdegree _ z
  simpa using hcharge

/-- At degree q, q plus factors can have total fast label zero.
The axial labels can be q - 1 copies of 1 and one copy of 1 - q. -/
theorem first_possible_nonconstant_return {q : ℕ} (hq : 2 ≤ q) (b : ℤ) :
    ∃ j k : FastLabel, (q : ℤ) ∣ obliqueDegree b j-1 ∧
      (q : ℤ) ∣ obliqueDegree b k-1 ∧
      (q-1) • j+k = 0 ∧ phaseCharge q 0 = (q : ℤ) := by
  refine ⟨(1,0,0),(1-(q : ℤ),0,0),?_,?_,?_,?_⟩
  · change (q : ℤ) ∣ 1+b*0-1
    simp
  · change (q : ℤ) ∣ 1-(q : ℤ)+b*0-1
    refine ⟨-1,by ring⟩
  · change ((((q-1 : ℕ) : ℤ) * 1 + (1-(q : ℤ))), ((q-1) • (0 : ℤ))+0,
      ((q-1) • (0 : ℤ))+0) = 0
    simp only [mul_one,nsmul_zero,add_zero]
    rw [Nat.cast_sub (by omega),Nat.cast_one]
    ext <;> simp
  · simp [phaseCharge]

/-- Opposite nonzero characters already permit a quadratic neutral
return. Unlike reciprocal phase factors, arbitrary slow scalars multiply. -/
theorem quadratic_neutral_return {q : ℕ} (hq : 2 ≤ q) (b : ℤ) :
    ∃ j : FastLabel, ¬ neutralCharacter q b j ∧ ¬ neutralCharacter q b (-j) ∧
      neutralCharacter q b (j + -j) := by
  let j : FastLabel := (1,0,0)
  have hj : obliqueDegree b j = 1 := by change 1+b*0 = 1; ring
  have h1 : ¬ (q : ℤ) ∣ 1 := by
    intro h
    have hh := Int.le_of_dvd (by decide : (0 : ℤ) < 1) h
    omega
  refine ⟨j,?_,?_,?_⟩
  · simpa only [neutralCharacter,hj] using h1
  · simpa only [neutralCharacter,map_neg,hj,dvd_neg] using h1
  · simp [neutralCharacter]

theorem no_fast_alias_below_carrier {N j l : ℤ} (hN : 0 < N) (hl : |l| < N)
    (h : N*j+l = 0) : j = 0 ∧ l = 0 := by
  have hj : j = 0 := by
    by_contra hn
    have hj : 1 ≤ |j| := Int.add_one_le_iff.mpr (abs_pos.mpr hn)
    have ha : N ≤ |N*j| := by
      rw [abs_mul,abs_of_pos hN]
      simpa using mul_le_mul_of_nonneg_left hj hN.le
    have he : N*j = -l := by omega
    rw [he,abs_neg] at ha
    omega
  exact ⟨hj,by simpa [hj] using h⟩

/-- The exact coefficient error after dividing the true-minus-fast row
product by the semiclassical step. -/
def normalizedRowError {E : Type*} [AddGroup E] (a b : E → ℂ)
    (x fast ordinary : E) (δ h : ℝ) : ℂ :=
  ((δ/h : ℝ) : ℂ)*a x*(b (x-fast-ordinary)-b (x-fast))

theorem normalizedRowError_norm_le
    {E : Type*} [NormedAddCommGroup E] (a b : E → ℂ) (x fast ordinary : E)
    {δ h d L : ℝ} (hh : 0 < h) {K : ℝ≥0} {S : Set E}
    (hx : x-fast-ordinary ∈ S) (hy : x-fast ∈ S)
    (hLip : LipschitzOnWith K b S) (hstep : ‖ordinary‖ ≤ h*d*L) :
    ‖normalizedRowError a b x fast ordinary δ h‖ ≤ ‖a x‖*(K : ℝ)*L*(d*|δ|) := by
  have hnorm := hLip.norm_sub_le hx hy
  have hdiff : (x-fast-ordinary)-(x-fast) = -ordinary := by abel
  rw [hdiff,norm_neg] at hnorm
  unfold normalizedRowError
  rw [norm_mul,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_div,abs_of_pos hh]
  have hpref : 0 ≤ |δ|/h*‖a x‖ := by positivity
  refine (mul_le_mul_of_nonneg_left (hnorm.trans (mul_le_mul_of_nonneg_left hstep (NNReal.coe_nonneg K))) hpref).trans_eq ?_
  field_simp [hh.ne']

/-- The replacement error is itself an analytic coefficient on the
intersection of the protected translated domains. -/
theorem normalizedRowError_analyticOnNhd
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] (a b : E → ℂ)
    (fast ordinary : E) (δ h : ℝ) {U V : Set E}
    (ha : AnalyticOnNhd ℂ a U) (hb : AnalyticOnNhd ℂ b V) :
    AnalyticOnNhd ℂ (fun x => normalizedRowError a b x fast ordinary δ h)
      {x | x ∈ U ∧ x-fast-ordinary ∈ V ∧ x-fast ∈ V} := by
  intro x hx
  have hF : AnalyticAt ℂ (fun y : E => y-fast) x := analyticAt_id.sub analyticAt_const
  have hT : AnalyticAt ℂ (fun y : E => y-fast-ordinary) x := hF.sub analyticAt_const
  have hreal : AnalyticAt ℂ (fun y : E => b (y-fast-ordinary)) x := by
    exact (hb _ hx.2.1).comp (f := fun y : E => y-fast-ordinary) (x := x) hT
  have hjustFast : AnalyticAt ℂ (fun y : E => b (y-fast)) x := by
    exact (hb _ hx.2.2).comp (f := fun y : E => y-fast) (x := x) hF
  exact (analyticAt_const.mul (ha x hx.1)).mul (hreal.sub hjustFast)

theorem quadratic_return_le_ordinary_scale {d δ : ℝ} (hd : 0 ≤ d) (hδ : |δ| ≤ Real.sqrt d) :
    |δ|^2 ≤ d := by
  rw [← Real.sq_sqrt hd]
  exact sq_le_sq₀ (abs_nonneg δ) (Real.sqrt_nonneg _) |>.mpr hδ

/-- The tail beginning at the first allowed nonconstant neutral return
is of degree q in the insertion amplitude. -/
theorem degreeTail_norm_le {q : ℕ} (a : ℕ → ℂ) {C δ : ℝ}
    (hC : 0 ≤ C) (hδ : |δ| ≤ (1 : ℝ)/2) (ha : ∀ n, ‖a n‖ ≤ C) :
    ‖∑' n : ℕ, a (n+q)*(δ : ℂ)^(n+q)‖ ≤ 2*C*|δ|^q := by
  let f (n : ℕ) := a (n+q)*(δ : ℂ)^(n+q)
  let B (n : ℕ) := (C*|δ|^q)*|δ|^n
  have hlt : |δ| < 1 := hδ.trans_lt (by norm_num)
  have hB : Summable B := (summable_geometric_of_lt_one (abs_nonneg δ) hlt).mul_left _
  have hbound (n : ℕ) : ‖f n‖ ≤ B n := by
    simp only [f,B,norm_mul,norm_pow,Complex.norm_real,Real.norm_eq_abs,pow_add]
    calc
      ‖a (n+q)‖ * (|δ|^n*|δ|^q) ≤ C*(|δ|^n*|δ|^q) :=
        mul_le_mul_of_nonneg_right (ha _) (by positivity)
      _ = C*|δ|^q*|δ|^n := by ring
  have hf : Summable (fun n => ‖f n‖) :=
    Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hbound hB
  refine (norm_tsum_le_tsum_norm hf).trans ((hf.tsum_le_tsum hbound hB).trans ?_)
  have hgap : 0 < 1-|δ| := sub_pos.mpr hlt
  rw [show (∑' n, B n) = (C*|δ|^q)/(1-|δ|) by
    rw [show B = fun n => (C*|δ|^q)*|δ|^n from rfl,tsum_mul_left,tsum_geometric_of_lt_one (abs_nonneg δ) hlt]
    ring]
  apply (div_le_iff₀ hgap).mpr
  nlinarith only [mul_nonneg (mul_nonneg hC (pow_nonneg (abs_nonneg δ) q))
    (show 0 ≤ 1-2*|δ| by linarith)]

theorem fixedMixedScale_dominates_ordinary {κ : ℝ} (hκ : 0 < κ) (C : ℝ) :
    ∀ᶠ d : ℝ in 𝓝[>] 0, C*d < κ^2 := by
  have hc : Continuous (fun d : ℝ => C*d) := continuous_const.mul continuous_id
  have hlim : Tendsto (fun d : ℝ => C*d) (𝓝 0) (𝓝 0) := by
    simpa only [mul_zero] using hc.tendsto (0 : ℝ)
  exact (hlim.mono_left nhdsWithin_le_nhds).eventually_lt_const (sq_pos_of_pos hκ)

end PeriodicAcoustic.R082
