import PeriodicAcoustic.Class47ParabolicSchurJets
import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.Asymptotics.Ring

/-! Bivariate Taylor remainders give the normalized limits on the real
parabolic paths used by the higher-order Schur tests. -/

noncomputable section

open Asymptotics Filter Set
open scoped Topology ComplexConjugate

namespace PeriodicAcoustic.Class47

private def phaseParabola (θ : ℝ) (s : ℝ) : ℝ × ℝ := (s,θ*s^2)

private theorem phaseParabola_fst (θ s : ℝ) : (phaseParabola θ s).1 = s := rfl

private theorem phaseParabola_tendsto (θ : ℝ) :
    Tendsto (phaseParabola θ) (𝓝[≠] (0:ℝ)) (𝓝 (0,0)) := by
  have hC : Continuous (phaseParabola θ) :=
    continuous_id.prodMk (continuous_const.mul (continuous_id.pow 2))
  simpa only [phaseParabola,zero_pow (by decide : (2:ℕ) ≠ 0),mul_zero] using
    (hC.continuousAt (x := (0:ℝ))).tendsto.mono_left nhdsWithin_le_nhds

private theorem phaseParabola_norm_isBigO (θ : ℝ) :
    (fun s => ‖phaseParabola θ s‖) =O[𝓝[≠] (0:ℝ)] (fun s : ℝ => (s:ℂ)) := by
  refine isBigO_iff.mpr ⟨1+|θ|,?_⟩
  have hNear : ∀ᶠ s : ℝ in 𝓝[≠] 0, |s| < 1 := by
    have h : ∀ᶠ s : ℝ in 𝓝 0, s ∈ Metric.ball (0:ℝ) 1 := Metric.ball_mem_nhds _ zero_lt_one
    filter_upwards [h.filter_mono nhdsWithin_le_nhds] with s hs
    simpa only [Metric.mem_ball,Real.dist_eq,sub_zero] using hs
  filter_upwards [hNear] with s hs
  have hs₁ : |s| ≤ (1+|θ|) * |s| := by
    have h : (1:ℝ) ≤ 1+|θ| := le_add_of_nonneg_right (abs_nonneg θ)
    simpa only [one_mul] using mul_le_mul_of_nonneg_right h (abs_nonneg s)
  have hs₂ : |θ| * |s|^2 ≤ (1+|θ|) * |s| := by
    have hsq : |s|^2 ≤ |s| := by
      nlinarith only [mul_nonneg (abs_nonneg s) (sub_nonneg.mpr hs.le)]
    exact (mul_le_mul_of_nonneg_left hsq (abs_nonneg θ)).trans
      (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left zero_le_one) (abs_nonneg s))
  rw [Real.norm_of_nonneg (norm_nonneg _)]
  simp only [Complex.norm_real,phaseParabola,Prod.norm_def,Real.norm_eq_abs,abs_mul,abs_pow]
  exact max_le hs₁ hs₂

/-- A bivariate remainder smaller than the n-th power of the distance
to the crossing remains smaller than the n-th axial power along every
fixed parabolic path. -/
theorem tendsto_parabolic_normalized_remainder
    {R : ℝ × ℝ → ℂ} (n : ℕ) (hR : R =o[𝓝 (0,0)] (fun x => ‖x‖^n)) (θ : ℝ) :
    Tendsto (fun s : ℝ => R (s,θ*s^2)/(s:ℂ)^n) (𝓝[≠] 0) (𝓝 0) := by
  exact ((hR.comp_tendsto (phaseParabola_tendsto θ)).trans_isBigO
    ((phaseParabola_norm_isBigO θ).pow n)).tendsto_div_nhds_zero

/-- Ordinary monomial coefficients of a second-order bivariate
expansion, with the remainder measured at the crossing. -/
structure SchurBivariateTaylor₂ (f : ℝ × ℝ → ℂ) where
  constant : ℂ
  axial : ℂ
  transverse : ℂ
  axial₂ : ℂ
  mixed : ℂ
  transverse₂ : ℂ
  remainder :
    (fun p : ℝ × ℝ => f p-(constant+(p.1:ℂ)*axial+(p.2:ℂ)*transverse+
      (p.1:ℂ)^2*axial₂+(p.1:ℂ)*(p.2:ℂ)*mixed+(p.2:ℂ)^2*transverse₂)) =o[𝓝 (0,0)]
        (fun p => ‖p‖^2)

private theorem parabolic_complex_tendsto :
    Tendsto (fun s : ℝ => (s:ℂ)) (𝓝[≠] 0) (𝓝 0) := by
  simpa only [Complex.ofReal_zero] using
    (Complex.continuous_ofReal.continuousAt (x := (0:ℝ))).tendsto.mono_left nhdsWithin_le_nhds

/-- The same bivariate expansion gives the zeroth, first, and second
normalized limits. Only the linear transverse term enters the second
parabolic coefficient. -/
theorem SchurBivariateTaylor₂.parabolic_limits
    {f : ℝ × ℝ → ℂ} (T : SchurBivariateTaylor₂ f) (θ : ℝ) :
    Tendsto (fun s : ℝ => f (s,θ*s^2)) (𝓝[≠] 0) (𝓝 T.constant) ∧
    Tendsto (fun s : ℝ => (f (s,θ*s^2)-T.constant)/(s:ℂ)) (𝓝[≠] 0) (𝓝 T.axial) ∧
    Tendsto (fun s : ℝ => (f (s,θ*s^2)-T.constant-(s:ℂ)*T.axial)/(s:ℂ)^2)
      (𝓝[≠] 0) (𝓝 (T.axial₂+(θ:ℂ)*T.transverse)) := by
  let F (s : ℝ) := f (s,θ*s^2)
  let Q (s : ℝ) := (F s-T.constant-(s:ℂ)*T.axial)/(s:ℂ)^2
  let q := T.axial₂+(θ:ℂ)*T.transverse
  have hRem := tendsto_parabolic_normalized_remainder 2 T.remainder θ
  have ht := parabolic_complex_tendsto
  have hCalc : Tendsto (fun s : ℝ =>
      (F s-(T.constant+(s:ℂ)*T.axial+((θ*s^2:ℝ):ℂ)*T.transverse+
      (s:ℂ)^2*T.axial₂+(s:ℂ)*((θ*s^2:ℝ):ℂ)*T.mixed+((θ*s^2:ℝ):ℂ)^2*T.transverse₂))/(s:ℂ)^2+
      q+(s:ℂ)*(θ:ℂ)*T.mixed+(s:ℂ)^2*(θ:ℂ)^2*T.transverse₂)
      (𝓝[≠] 0) (𝓝 q) := by
    simpa only [F,zero_add,zero_mul,zero_pow (by decide : (2:ℕ) ≠ 0),add_zero] using
      (((hRem.add tendsto_const_nhds).add ((ht.mul tendsto_const_nhds).mul tendsto_const_nhds)).add
      (((ht.pow 2).mul tendsto_const_nhds).mul tendsto_const_nhds))
  have hQ : Tendsto Q (𝓝[≠] 0) (𝓝 q) := by
    refine hCalc.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with s hs
    have hsc : (s:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by simpa using hs)
    simp only [Q,q,Complex.ofReal_mul,Complex.ofReal_pow]
    field_simp [hsc]
    ring
  have hLin : Tendsto (fun s : ℝ => (F s-T.constant)/(s:ℂ)) (𝓝[≠] 0) (𝓝 T.axial) := by
    have h : Tendsto (fun s : ℝ => T.axial+(s:ℂ)*Q s) (𝓝[≠] 0) (𝓝 (T.axial+0*q)) :=
      tendsto_const_nhds.add (ht.mul hQ)
    rw [zero_mul,add_zero] at h
    refine h.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with s hs
    have hsc : (s:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by simpa using hs)
    dsimp only [Q]
    field_simp [hsc]
    ring
  have hVal : Tendsto F (𝓝[≠] 0) (𝓝 T.constant) := by
    have h : Tendsto (fun s : ℝ => T.constant+(s:ℂ)*((F s-T.constant)/(s:ℂ)))
        (𝓝[≠] 0) (𝓝 (T.constant+0*T.axial)) := tendsto_const_nhds.add (ht.mul hLin)
    rw [zero_mul,add_zero] at h
    refine h.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with s hs
    have hsc : (s:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by simpa using hs)
    field_simp [hsc]
    ring
  exact ⟨hVal,hLin,hQ⟩


variable {ι : Type*} [Fintype ι]

/-- Local axial factorizations of the Schur column and lower block,
together with their bivariate quadratic Taylor data. -/
structure SchurFactoredBivariateTaylor₂ (S : ℝ × ℝ → Matrix (Option ι) (Option ι) ℂ) where
  pivot : SchurBivariateTaylor₂ (fun x => S x none none)
  pivot_zero : pivot.constant = 0
  pivot_axial_zero : pivot.axial = 0
  colFactor : ι → (ℝ × ℝ) → ℂ
  blockFactor : ι → ι → (ℝ × ℝ) → ℂ
  column : ∀ i, SchurBivariateTaylor₂ (colFactor i)
  block : ∀ i j, SchurBivariateTaylor₂ (blockFactor i j)
  col_eq : ∀ i, ∀ᶠ x : ℝ × ℝ in 𝓝 (0,0),
    S x (some i) none = (x.1:ℂ)*colFactor i x
  block_eq : ∀ i j, ∀ᶠ x : ℝ × ℝ in 𝓝 (0,0),
    S x (some i) (some j) = (x.1:ℂ)^2*blockFactor i j x

/-- The first-order column coefficient must vanish under rank-one
persistence once the pivot and lower block start at quadratic order. -/
theorem SchurFactoredBivariateTaylor₂.column_constant_eq_zero
    {S : ℝ × ℝ → Matrix (Option ι) (Option ι) ℂ}
    (T : SchurFactoredBivariateTaylor₂ S)
    (hS : ∀ᶠ x : ℝ × ℝ in 𝓝 (0,0), (S x).IsHermitian ∧ (S x).rank ≤ 1) (i : ι) :
    (T.column i).constant = 0 := by
  have hA : Tendsto (parabolicSchurScaledEntry S 0 none none 1) (𝓝[≠] 0) (𝓝 0) := by
    change Tendsto (fun s : ℝ => S (s,(0:ℝ)*s^2) none none/(s:ℂ)^1) (𝓝[≠] 0) (𝓝 0)
    simpa only [pow_one,T.pivot_zero,T.pivot_axial_zero,sub_zero] using (T.pivot.parabolic_limits 0).2.1
  have hW : Tendsto (parabolicSchurScaledEntry S 0 (some i) (some i) 1) (𝓝[≠] 0) (𝓝 0) := by
    have h := parabolic_complex_tendsto.mul ((T.block i i).parabolic_limits 0).1
    rw [zero_mul] at h
    refine h.congr' ?_
    filter_upwards [(phaseParabola_tendsto 0).eventually (T.block_eq i i),self_mem_nhdsWithin] with s hs hn
    have hsc : (s:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by simpa using hn)
    change (s:ℂ)*T.blockFactor i i (phaseParabola 0 s) = _
    simp only [parabolicSchurScaledEntry,parabolicSchurEntry,pow_one,
      show (s,(0:ℝ)*s^2) = phaseParabola 0 s from rfl,hs,phaseParabola_fst]
    field_simp [hsc]
  have hU : Tendsto (parabolicSchurScaledEntry S 0 (some i) none 1) (𝓝[≠] 0)
      (𝓝 (T.column i).constant) := by
    refine ((T.column i).parabolic_limits 0).1.congr' ?_
    filter_upwards [(phaseParabola_tendsto 0).eventually (T.col_eq i),self_mem_nhdsWithin] with s hs hn
    have hsc : (s:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by simpa using hn)
    change T.colFactor i (phaseParabola 0 s) = _
    simp only [parabolicSchurScaledEntry,parabolicSchurEntry,pow_one,
      show (s,(0:ℝ)*s^2) = phaseParabola 0 s from rfl,hs,phaseParabola_fst]
    field_simp [hsc]
  have he := parabolicSchur_pivot_limit hS 0 i i rfl hA hW hU hU
  rcases mul_eq_zero.mp (by simpa only [zero_mul] using he.symm) with h | h
  · exact h
  · simpa only [Complex.conj_conj,map_zero] using congrArg (starRingEnd ℂ) h

/-- The physical Taylor coefficients determine every entry of the
cubic parabolic jet once the first-order column term has vanished. -/
def SchurFactoredBivariateTaylor₂.toCubicJet
    {S : ℝ × ℝ → Matrix (Option ι) (Option ι) ℂ}
    (T : SchurFactoredBivariateTaylor₂ S)
    (hU : ∀ i, (T.column i).constant = 0) : SchurParabolicCubicJet S where
  a₂ := T.pivot.axial₂
  aη := T.pivot.transverse
  u₂ i := (T.column i).axial
  v₂ i j := (T.block i j).constant
  u₃ θ i := (T.column i).axial₂+(θ:ℂ)*(T.column i).transverse
  v₃ i j := (T.block i j).axial
  pivot θ := by
    change Tendsto (fun s : ℝ => S (s,θ*s^2) none none/(s:ℂ)^2) _ _
    simpa only [T.pivot_zero,T.pivot_axial_zero,mul_zero,sub_zero] using (T.pivot.parabolic_limits θ).2.2
  column₂ θ i := by
    have h := (T.column i).parabolic_limits θ
    refine h.2.1.congr' ?_
    filter_upwards [(phaseParabola_tendsto θ).eventually (T.col_eq i),self_mem_nhdsWithin] with s hs hn
    have hsc : (s:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by simpa using hn)
    change (T.colFactor i (phaseParabola θ s)-(T.column i).constant)/(s:ℂ) = _
    simp only [parabolicSchurScaledEntry,parabolicSchurEntry,
      show (s,θ*s^2) = phaseParabola θ s from rfl,hs,phaseParabola_fst,hU,sub_zero]
    field_simp [hsc]
  block₂ θ i j := by
    refine ((T.block i j).parabolic_limits θ).1.congr' ?_
    filter_upwards [(phaseParabola_tendsto θ).eventually (T.block_eq i j),self_mem_nhdsWithin] with s hs hn
    have hsc : (s:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by simpa using hn)
    change T.blockFactor i j (phaseParabola θ s) = _
    simp only [parabolicSchurScaledEntry,parabolicSchurEntry,
      show (s,θ*s^2) = phaseParabola θ s from rfl,hs,phaseParabola_fst]
    field_simp [hsc]
  column₃ θ i := by
    refine ((T.column i).parabolic_limits θ).2.2.congr' ?_
    filter_upwards [(phaseParabola_tendsto θ).eventually (T.col_eq i),self_mem_nhdsWithin] with s hs hn
    have hsc : (s:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by simpa using hn)
    change (T.colFactor i (phaseParabola θ s)-(T.column i).constant-(s:ℂ)*(T.column i).axial) /
      (s:ℂ)^2 = _
    simp only [parabolicSchurEntry,
      show (s,θ*s^2) = phaseParabola θ s from rfl,hs,phaseParabola_fst,hU,sub_zero]
    field_simp [hsc]
  block₃ θ i j := by
    refine ((T.block i j).parabolic_limits θ).2.1.congr' ?_
    filter_upwards [(phaseParabola_tendsto θ).eventually (T.block_eq i j),self_mem_nhdsWithin] with s hs hn
    have hsc : (s:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by simpa using hn)
    change (T.blockFactor i j (phaseParabola θ s)-(T.block i j).constant)/(s:ℂ) = _
    simp only [parabolicSchurEntry,
      show (s,θ*s^2) = phaseParabola θ s from rfl,hs,phaseParabola_fst]
    field_simp [hsc]

omit [Fintype ι] in
/-- The cubic column and quartic lower block have the affine
dependence on the parabola required by the rank-one test. -/
theorem SchurFactoredBivariateTaylor₂.toCubicJet_quartic_data
    {S : ℝ × ℝ → Matrix (Option ι) (Option ι) ℂ}
    (T : SchurFactoredBivariateTaylor₂ S)
    (hU : ∀ i, (T.column i).constant = 0) :
    let J := T.toCubicJet hU
    (∀ θ i, J.u₃ θ i = J.u₃ 0 i+(θ:ℂ)*(T.column i).transverse) ∧
    ∀ θ i j, Tendsto
      (fun s => (parabolicSchurEntry S θ (some i) (some j) s -
        (s:ℂ)^2*J.v₂ i j - (s:ℂ)^3*J.v₃ i j)/(s:ℂ)^4)
      (𝓝[≠] 0) (𝓝 ((T.block i j).axial₂+(θ:ℂ)*(T.block i j).transverse)) := by
  dsimp only
  constructor
  · intro θ i
    simp only [SchurFactoredBivariateTaylor₂.toCubicJet,Complex.ofReal_zero,zero_mul,add_zero]
  · intro θ i j
    refine ((T.block i j).parabolic_limits θ).2.2.congr' ?_
    filter_upwards [(phaseParabola_tendsto θ).eventually (T.block_eq i j),self_mem_nhdsWithin] with s hs hn
    have hsc : (s:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by simpa using hn)
    change (T.blockFactor i j (phaseParabola θ s)-(T.block i j).constant-
      (s:ℂ)*(T.block i j).axial)/(s:ℂ)^2 = _
    simp only [parabolicSchurEntry,SchurFactoredBivariateTaylor₂.toCubicJet,
      show (s,θ*s^2) = phaseParabola θ s from rfl,hs,phaseParabola_fst]
    field_simp [hsc]


/-- At a rank-one crossing the factored Taylor coefficients obey the
quadratic, cubic, and quartic Class 47 identities. -/
theorem SchurFactoredBivariateTaylor₂.coefficients_of_rankOne
    {S : ℝ × ℝ → Matrix (Option ι) (Option ι) ℂ}
    (T : SchurFactoredBivariateTaylor₂ S) (hη : T.pivot.transverse ≠ 0)
    (hS : ∀ᶠ x : ℝ × ℝ in 𝓝 (0,0), (S x).IsHermitian ∧ (S x).rank ≤ 1) :
    (∀ i, (T.column i).axial = 0) ∧ (∀ i j, (T.block i j).constant = 0) ∧
    (∀ i j, (T.block i j).axial = 0) ∧
    (∀ i j, T.pivot.axial₂*(T.block i j).axial₂ =
      (T.column i).axial₂*conj (T.column j).axial₂) ∧
    (T.pivot.axial₂ = 0 → (∀ i, (T.column i).axial₂ = 0) ∧
      (∀ i j, (T.block i j).axial₂ = 0)) := by
  let hU := T.column_constant_eq_zero hS
  let J := T.toCubicJet hU
  obtain ⟨hU₂,hV₂,hV₃⟩ := J.vanish_of_rankOne hη hS
  obtain ⟨h₁,h₂⟩ := T.toCubicJet_quartic_data hU
  obtain ⟨hQuartic,hZero⟩ := J.quartic_of_rankOne hη hS (fun i => (T.column i).transverse)
    (fun i j => (T.block i j).axial₂) (fun i j => (T.block i j).transverse) h₁ h₂
  refine ⟨hU₂,hV₂,hV₃,?_,?_⟩
  · simpa only [J,SchurFactoredBivariateTaylor₂.toCubicJet,Complex.ofReal_zero,zero_mul,add_zero]
      using hQuartic
  · simpa only [J,SchurFactoredBivariateTaylor₂.toCubicJet,Complex.ofReal_zero,zero_mul,add_zero]
      using hZero

end PeriodicAcoustic.Class47
