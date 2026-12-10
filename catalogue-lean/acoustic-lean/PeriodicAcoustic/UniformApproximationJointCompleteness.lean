import PeriodicAcoustic.UniformApproximationJointRectangle
import PeriodicAcoustic.UniformApproximationAffineCover

/-! Local completeness for affine rectangles with exact rational Fourier
reference names. The same exterior floor data can be used in the point
witness and in the chart comparison. -/

open Encodable MeasureTheory UnitAddTorus
open scoped Matrix BigOperators Topology
open Set Filter

namespace PeriodicAcoustic.UniformAffineChecker

open RationalTrigTensor Inertia.R159 GaussianRat ComplexResidual

attribute [local instance] circleHaarMeasureSpace

/-- One common rational guard suffices for the positive exterior chart
and the positive point floor. Both finite tests use the same cutoff. -/
theorem exists_common_real_exterior_checks (a cap : ℚ) (k : Fin 3 → ℚ) (S : Finset Index)
    (ha : 0 < a)
    (hp : ∀ n ∉ S, 0 < rationalSharpExteriorWeight a 0 cap k (fun _ => 0) n) :
    ∃ (μ : ℚ) (N : ℕ) (K : ℚ), 0 ≤ K ∧
      exteriorComparisonPasses a cap μ k S N K = true ∧
      rationalExteriorFloorPasses a 0 cap k (fun _ => 0) S N K = true := by
  obtain ⟨μ,N₀,K,h₀⟩ := exists_exteriorComparisonPasses a cap k S ha hp
  obtain ⟨N₁,hN₁⟩ := exists_nat_gt (K+1+|cap|/a)
  let N := max N₀ N₁
  have hN₀ : (N₀ : ℚ) ≤ N := by exact_mod_cast le_max_left N₀ N₁
  have hN₁' : (N₁ : ℚ) ≤ N := by exact_mod_cast le_max_right N₀ N₁
  have htail : K+1+|cap|/a < N := hN₁.trans_le hN₁'
  obtain ⟨hμ,hμ₁,hμa,hK,hk,hTail,_⟩ : 0 < μ ∧ μ ≤ 1 ∧ μ ≤ a/4 ∧ 0 ≤ K ∧
      (∀ j, |k j| ≤ K) ∧ 3*a*K^2+cap+μ/36 ≤ (a/2-μ)*((N₀ : ℚ)+1)^2 ∧
      (∀ n : (RationalTensor.cube N₀ \ S : Finset Index),
        μ*(rationalModeSq n.1+1/36) ≤ rationalSharpExteriorWeight a 0 cap k (fun _ => 0) n.1) := by
    simpa only [exteriorComparisonPasses,decide_eq_true_eq] using h₀
  obtain ⟨_,_,hAll⟩ := exteriorComparisonPasses_scaled_sound a cap μ k S N₀ K h₀
  refine ⟨μ,N,K,hK,?_ ,?_⟩
  · rw [exteriorComparisonPasses,decide_eq_true_eq]
    refine ⟨hμ,hμ₁,hμa,hK,hk,hTail.trans ?_,fun n => hAll n.1 (Finset.mem_sdiff.mp n.2).2⟩
    have hT : 0 ≤ a/2-μ := by linarith only [hμa,ha]
    exact mul_le_mul_of_nonneg_left
      ((sq_le_sq₀ (by positivity) (by positivity)).mpr (by linarith only [hN₀])) hT
  · have hd : 1 ≤ (N : ℚ)+1-K := by
      have hq : 0 ≤ |cap|/a := div_nonneg (abs_nonneg _) ha.le
      linarith only [htail,hq]
    have hcap : cap < a*((N : ℚ)+1-K)^2 := by
      have hb : |cap|/a < (N : ℚ)+1-K := by linarith only [htail]
      have hprod := (div_lt_iff₀ ha).mp hb
      have hsq : (N : ℚ)+1-K ≤ ((N : ℚ)+1-K)^2 := by nlinarith only [hd]
      exact (le_abs_self _).trans_lt ((by simpa only [mul_comm a] using hprod : |cap| < a*((N : ℚ)+1-K)).trans_le
        (mul_le_mul_of_nonneg_left hsq ha.le))
    rw [rationalExteriorFloorPasses,decide_eq_true_eq]
    exact ⟨ha,by linarith only [hd],hk,by simpa only [zero_mul,zero_add] using hcap,
      fun n => hp n.1 (Finset.mem_sdiff.mp n.2).2⟩

/-- The cutoff and phase bound enter only the floor test. After replacing
them by another verified pair, the Gram inequalities are identical. -/
theorem schurPointPasses_change_real_floor (B : RationalTrigTensor) (a cap e : ℚ) (k : Fin 3 → ℚ)
    {S F : Finset Index} (X : SchurTrial S F) (c : SchurPointWitness S) (N : ℕ) (K : ℚ)
    (hPass : B.schurPointPasses (fun i => QuadraticAlgebra.C (k i)) a 0 cap e X c = true)
    (hFloor : rationalExteriorFloorPasses a 0 cap k (fun _ => 0) S N K = true) :
    B.schurPointPasses (fun i => QuadraticAlgebra.C (k i)) a 0 cap e X
      { c with cubeRadius := N, phaseBound := K } = true := by
  simp only [schurPointPasses,Bool.and_eq_true,QuadraticAlgebra.re_C,QuadraticAlgebra.im_C] at hPass ⊢
  exact ⟨hFloor,hPass.2⟩

/-- The reference-margin theorem gives a physical slack budget. Charging
at most half of that budget suffices for the conservative rational 6/36
test, using the other side of the same 36 ≤ 4π² ≤ 64 bound. -/
theorem normalizedSchurMargin_of_half_physical_budget (L R G d l r ρ : ℚ) (ε : ℝ)
    (hL : 0 ≤ L) (hR : 0 ≤ R) (hd : 0 ≤ d) (hl : 0 ≤ l) (hr : 0 ≤ r) (hρ : 0 ≤ ρ)
    (hsmall : 2*(ρ : ℝ) ≤ ε)
    (hgap : (Real.sqrt fourierEnergyUnit*(L : ℝ)+(d : ℝ)*l*ε) *
      (Real.sqrt fourierEnergyUnit*(R : ℝ)+(d : ℝ)*r*ε) <
        fourierEnergyUnit*(G : ℝ)-(l : ℝ)*r*ε) :
    normalizedSchurMargin L R G d l r ρ := by
  let C := fourierEnergyUnit
  let s := Real.sqrt C
  have hε : 0 ≤ ε := (mul_nonneg (by norm_num) (Rat.cast_nonneg.mpr hρ)).trans hsmall
  have hC : 0 < C := fourierEnergyUnit_pos
  have hC₈ : C ≤ 64 := by
    unfold C fourierEnergyUnit
    have h := (sq_le_sq₀ Real.pi_pos.le (by norm_num : (0 : ℝ) ≤ 4)).mpr Real.pi_lt_four.le
    nlinarith only [h]
  have hss : s*s = C := by
    rw [← pow_two]
    exact Real.sq_sqrt hC.le
  have hs₀ : 0 ≤ s := Real.sqrt_nonneg _
  have hs₈ : s ≤ 8 := by
    apply (sq_le_sq₀ hs₀ (by norm_num)).mp
    rw [pow_two,hss]
    norm_num
    exact hC₈
  have hρ' : (0 : ℝ) ≤ ρ := Rat.cast_nonneg.mpr hρ
  have hε₆ : s*((ρ : ℝ)/6) ≤ ε := by
    have h := mul_le_mul_of_nonneg_right hs₈ (show 0 ≤ (ρ : ℝ)/6 by positivity)
    linarith only [h,hρ',hsmall]
  have hε₃₆ : C*((ρ : ℝ)/36) ≤ ε := by
    have h := mul_le_mul_of_nonneg_right hC₈ (show 0 ≤ (ρ : ℝ)/36 by positivity)
    linarith only [h,hρ',hsmall]
  have hL' : 0 ≤ (L : ℝ)+(d : ℝ)*l*ρ/6 := by positivity
  have hR' : 0 ≤ (R : ℝ)+(d : ℝ)*r*ρ/6 := by positivity
  have hL₆ : s*((L : ℝ)+(d : ℝ)*l*ρ/6) ≤ s*(L : ℝ)+(d : ℝ)*l*ε := by
    have h := mul_le_mul_of_nonneg_left hε₆ (show 0 ≤ (d : ℝ)*l by positivity)
    linear_combination h
  have hR₆ : s*((R : ℝ)+(d : ℝ)*r*ρ/6) ≤ s*(R : ℝ)+(d : ℝ)*r*ε := by
    have h := mul_le_mul_of_nonneg_left hε₆ (show 0 ≤ (d : ℝ)*r by positivity)
    linear_combination h
  have hG₃₆ : C*(G : ℝ)-(l : ℝ)*r*ε ≤ C*((G : ℝ)-(l : ℝ)*r*ρ/36) := by
    have h := mul_le_mul_of_nonneg_left hε₃₆ (show 0 ≤ (l : ℝ)*r by positivity)
    linear_combination h
  have hle := mul_le_mul hL₆ hR₆ (mul_nonneg hs₀ hR') ((mul_nonneg hs₀ hL').trans hL₆)
  have hstrict := (hle.trans_lt hgap).trans_le hG₃₆
  have hmul : (s*((L : ℝ)+(d : ℝ)*l*ρ/6))*(s*((R : ℝ)+(d : ℝ)*r*ρ/6)) =
      C*(((L : ℝ)+(d : ℝ)*l*ρ/6)*((R : ℝ)+(d : ℝ)*r*ρ/6)) := by
    rw [← hss]
    ring
  rw [hmul] at hstrict
  unfold normalizedSchurMargin
  exact_mod_cast (lt_of_mul_lt_mul_left hstrict hC.le)

/-- A pair of uniformly convergent rational approximations together with
rational affine reference tensors and a finite bound for each approximate
direction. No common bound in the accuracy index is required. -/
structure AffineReferenceName (A C : Field) where
  intercept : ℕ → RationalTrigTensor
  direction : ℕ → RationalTrigTensor
  reference : ℕ → ℚ → RationalTrigTensor
  errorA : ℕ → ℚ
  errorC : ℕ → ℚ
  directionBound : ℕ → ℚ
  errorA_nonneg : ∀ n, 0 ≤ errorA n
  errorC_nonneg : ∀ n, 0 ≤ errorC n
  directionBound_nonneg : ∀ n, 0 ≤ directionBound n
  errorA_tendsto : Tendsto (fun n => (errorA n : ℝ)) atTop (𝓝 0)
  errorC_tendsto : Tendsto (fun n => (errorC n : ℝ)) atTop (𝓝 0)
  errorA_sound : ∀ n, EntrywiseUniformError A (intercept n).toTrig.field (errorA n : ℝ)
  errorC_sound : ∀ n, EntrywiseUniformError C (direction n).toTrig.field (errorC n : ℝ)
  directionBound_sound : ∀ n i j, ∀ᵐ x : Cell ∂volume,
    |(direction n).toTrig.field x i j| ≤ (directionBound n : ℝ)
  reference_eq : ∀ n t, (reference n t).toTrig.field =
    affineField (intercept n).toTrig.field (direction n).toTrig.field (t : ℝ)

namespace AffineReferenceName

private theorem abs_endpoint_le {a b s : ℝ} (h : s ∈ Icc a b) :
    |s| ≤ max |a| |b| :=
  abs_le.mpr ⟨(neg_le_neg (le_max_left _ _)).trans ((neg_abs_le _).trans h.1),
    h.2.trans ((le_abs_self _).trans (le_max_right _ _))⟩

/-- The reference accuracy is chosen first. Shrinking the rational
amplitude box afterward absorbs the chosen direction bound. -/
theorem exists_small_amplitude_box {A C : Field} (nA : AffineReferenceName A C)
    {D : Set ℝ} (hD : IsOpen D) {s d : ℝ} (hs : s ∈ D) (hd : 0 < d) :
    ∃ (n : ℕ) (l u t : ℚ),
      s ∈ Ioo (l : ℝ) (u : ℝ) ∧ Icc (l : ℝ) (u : ℝ) ⊆ D ∧ t ∈ Icc l u ∧
      (affineUniformError l u t (nA.errorA n) (nA.errorC n) (nA.directionBound n) : ℝ) < d := by
  let B := |s|+1
  have hlim : Tendsto (fun n => (nA.errorA n : ℝ)+B*(nA.errorC n : ℝ)) atTop (𝓝 0) := by
    simpa only [mul_zero,add_zero] using nA.errorA_tendsto.add (tendsto_const_nhds.mul nA.errorC_tendsto)
  have hd₂ : 0 < d/2 := by positivity
  obtain ⟨n,hn⟩ := eventually_atTop.mp ((tendsto_order.mp hlim).2 _ hd₂)
  have hsmall : (nA.errorA n : ℝ)+B*(nA.errorC n : ℝ) < d/2 := hn n le_rfl
  let M := (nA.directionBound n : ℝ)
  have hM : 0 ≤ M := Rat.cast_nonneg.mpr (nA.directionBound_nonneg n)
  obtain ⟨r,hr,hball⟩ := Metric.isOpen_iff.mp hD s hs
  let τ := min 1 (min r (d/(8*(1+M))))
  have hτ : 0 < τ := lt_min (by norm_num) (lt_min hr (by positivity))
  have hτ₁ : τ ≤ 1 := min_le_left _ _
  have hτr : τ ≤ r := (min_le_right _ _).trans (min_le_left _ _)
  have hτd : τ ≤ d/(8*(1+M)) := (min_le_right _ _).trans (min_le_right _ _)
  obtain ⟨l,hl,hls⟩ := exists_rat_btwn (sub_lt_self s hτ)
  obtain ⟨u,hsu,hu⟩ := exists_rat_btwn (lt_add_of_pos_right s hτ)
  let t := (l+u)/2
  have hlu : l < u := Rat.cast_lt.mp (hls.trans hsu)
  have ht : t ∈ Icc l u := ⟨by unfold t; linarith only [hlu],by unfold t; linarith only [hlu]⟩
  have hcr : (t : ℝ) ∈ Icc (l : ℝ) (u : ℝ) := ⟨Rat.cast_le.mpr ht.1,Rat.cast_le.mpr ht.2⟩
  refine ⟨n,l,u,t,⟨hls,hsu⟩,?_,ht,?_⟩
  · intro x hx
    apply hball
    rw [Metric.mem_ball,Real.dist_eq,abs_lt]
    constructor <;> linarith only [hτr,hl,hu,hx.1,hx.2]
  · have hLo : |(l : ℝ)| ≤ B := by
      have h : |(l : ℝ)-s| ≤ 1 := abs_le.mpr ⟨by linarith only [hl,hτ₁],by linarith only [hls]⟩
      calc
        _ = |((l : ℝ)-s)+s| := by rw [sub_add_cancel]
        _ ≤ |(l : ℝ)-s|+|s| := abs_add_le _ _
        _ ≤ B := by unfold B; linarith only [h]
    have hHi : |(u : ℝ)| ≤ B := by
      have h : |(u : ℝ)-s| ≤ 1 := abs_le.mpr ⟨by linarith only [hsu],by linarith only [hu,hτ₁]⟩
      calc
        _ = |((u : ℝ)-s)+s| := by rw [sub_add_cancel]
        _ ≤ |(u : ℝ)-s|+|s| := abs_add_le _ _
        _ ≤ B := by unfold B; linarith only [h]
    have hLt : |(l : ℝ)-t| ≤ 2*τ := abs_le.mpr ⟨by linarith only [hl,hu,hcr.2],
      by linarith only [hcr.1,hτ]⟩
    have hUt : |(u : ℝ)-t| ≤ 2*τ := abs_le.mpr ⟨by linarith only [hcr.2,hτ],
      by linarith only [hl,hu,hcr.1]⟩
    have hprod : (2*τ)*M ≤ d/4 := by
      have htau := (le_div_iff₀ (show 0 < 8*(1+M) by positivity)).mp hτd
      nlinarith only [htau,hτ]
    have hCpos : (0 : ℝ) ≤ (nA.errorC n : ℚ) := Rat.cast_nonneg.mpr (nA.errorC_nonneg n)
    have hB1 := mul_le_mul_of_nonneg_right (max_le hLo hHi) hCpos
    have hB2 := mul_le_mul_of_nonneg_right (max_le hLt hUt) hM
    simp only [affineUniformError,Rat.cast_add,Rat.cast_mul,Rat.cast_max,Rat.cast_abs,Rat.cast_sub]
    change (nA.errorA n : ℝ)+max |(l : ℝ)| |(u : ℝ)| * (nA.errorC n : ℝ)+
      max |(l : ℝ)-t| |(u : ℝ)-t| * M < d
    linarith only [hsmall,hB1,hB2,hprod,hd]

end AffineReferenceName

/-- The normalized energy endpoints can be chosen strictly inside the cap
with arbitrarily small error after multiplying by the upper physical unit. -/
theorem exists_small_energy_box {E σ : ℝ} {cap : ℚ} (hE : E < (cap : ℝ)) (hσ : 0 < σ) :
    ∃ lo hi e : ℚ, E ∈ Ioo (lo : ℝ) (hi : ℝ) ∧ e ∈ Icc lo hi ∧ hi ≤ cap ∧
      ((64 * max |lo-e| |hi-e| : ℚ) : ℝ) < σ := by
  let τ := min (((cap : ℝ)-E)/2) (σ/256)
  have hτ : 0 < τ := lt_min (by linarith only [hE]) (by positivity)
  have hcap : τ ≤ ((cap : ℝ)-E)/2 := min_le_left _ _
  have hsmall : τ ≤ σ/256 := min_le_right _ _
  obtain ⟨lo,hlo,hLo⟩ := exists_rat_btwn (sub_lt_self E hτ)
  obtain ⟨hi,hHi,hhi⟩ := exists_rat_btwn (lt_add_of_pos_right E hτ)
  let e := (lo+hi)/2
  have hlohi : lo < hi := Rat.cast_lt.mp (hLo.trans hHi)
  have he : e ∈ Icc lo hi := ⟨by unfold e; linarith only [hlohi],by unfold e; linarith only [hlohi]⟩
  have he' : (e : ℝ) ∈ Icc (lo : ℝ) (hi : ℝ) := ⟨Rat.cast_le.mpr he.1,Rat.cast_le.mpr he.2⟩
  have hHiCap : (hi : ℝ) ≤ (cap : ℝ) := by linarith only [hhi,hcap,hE]
  refine ⟨lo,hi,e,⟨hLo,hHi⟩,he,Rat.cast_le.mp hHiCap,?_⟩
  simp only [Rat.cast_mul,Rat.cast_ofNat,Rat.cast_max,Rat.cast_abs,Rat.cast_sub]
  have hl : |(lo : ℝ)-e| ≤ 2*τ := abs_le.mpr ⟨by linarith only [hlo,hhi,he'.2],
    by linarith only [he'.1,hτ]⟩
  have hh : |(hi : ℝ)-e| ≤ 2*τ := abs_le.mpr ⟨by linarith only [he'.2,hτ],
    by linarith only [hlo,hhi,he'.1]⟩
  linarith only [max_le hl hh,hsmall,hσ]


/-- The rectangle projection used by the finite-panel search. -/
def AffineRectangleSpec.box (b : AffineRectangleSpec) : EtaRationalRectangle :=
  ⟨b.paramLo,b.paramHi,b.energyLo,b.energyHi,b.phase⟩

set_option maxHeartbeats 4500000 in
set_option maxRecDepth 6500 in
/-- Every nonflat point with a positive ellipticity floor has a passing
joint checker certificate based on the supplied approximation name. The
parameter interval can be required to stay inside any prescribed open
neighbourhood of the point. -/
theorem exists_passing_affine_rectangle_of_not_flat
    (A C : Field) (name : AffineReferenceName A C)
    (hAcont : ∀ i j, Continuous (fun x => A x i j))
    (hCcont : ∀ i j, Continuous (fun x => C x i j))
    (hSym : ∀ s x i j, affineField A C s x i j = affineField A C s x j i)
    {D : Set ℝ} (hD : IsOpen D)
    (p : ℝ × ℝ) (hp : p.1 ∈ D)
    {γ : ℝ} (hγ : 0 < γ) (hEll : RealElliptic (affineField A C p.1) γ)
    (hO : ¬ Flat (affineField A C p.1) (fourierEnergyUnit*p.2)) :
    ∃ (b : AffineRectangleSpec) (n : ℕ) (S F : Finset Index) (X : SchurTrial S F) (c : SchurPointWitness S),
      p ∈ b.box.interior ∧ b.box.amplitudeInterval ⊆ D ∧
      decodedAffineRectangleCheck (encodeAffineRectangleInput (name.reference n b.referenceParam) b
        (name.errorA n) (name.errorC n) (name.directionBound n) X c) = true := by
  let A₀ := affineField A C p.1
  have hcont (i j : Fin 3) : Continuous (fun x => A₀ x i j) :=
    (hAcont i j).add (continuous_const.mul (hCcont i j))
  let hA₀ := continuous_boundedField hcont
  let E := fourierEnergyUnit*p.2
  obtain ⟨a,haR,haγ⟩ := exists_rat_btwn hγ
  have ha : 0 < a := Rat.cast_pos.mp haR
  have hEllA : RealElliptic A₀ (a : ℝ) := fun x v =>
    (mul_le_mul_of_nonneg_right haγ.le (Finset.sum_nonneg fun _ _ => sq_nonneg _)).trans (hEll x v)
  obtain ⟨k,hk⟩ := exists_rationalRealPhase_omission_of_not_flat A₀ hA₀ haR hEllA E hO
  let q : Fin 3 → GaussianRat := fun i => QuadraticAlgebra.C (k i)
  have hq : rationalPhysicalComplexPhase q = fun i => (normalizedRationalRealPhase k i : ℂ) := by
    funext i
    simp [q,rationalPhysicalComplexPhase,normalizedRationalRealPhase,physicalPhase]
  have hO₁ : ¬ ComplexPresent A₀ hA₀ E (rationalPhysicalComplexPhase q) := by
    rw [hq,complexPresent_real_iff]
    exact hk
  obtain ⟨cap,hcap⟩ := exists_rat_gt p.2
  have hEcap : E < fourierEnergyUnit*(cap : ℝ) := mul_lt_mul_of_pos_left hcap fourierEnergyUnit_pos
  obtain ⟨upper,hupper⟩ := exists_quadratic_upper A₀ hcont
  obtain ⟨S,F,hFS,W,X,m,hW,_,hPass⟩ := exists_rationalTrial_for_omitting_field A₀ hA₀ (hSym p.1)
    q a upper cap E ha hEllA hupper hEcap hO₁
  have hW₀ : ∀ n ∉ S, W.weight n =
      fourierEnergyUnit*(rationalSharpExteriorWeight a 0 cap k (fun _ => 0) n : ℝ) := by
    simpa only [q,QuadraticAlgebra.re_C,QuadraticAlgebra.im_C,rationalSharpExteriorWeight,
      zero_pow (by decide : (2 : ℕ) ≠ 0),Finset.sum_const_zero,mul_zero,sub_zero] using hW
  have hweight (g : Index) (hg : g ∉ S) : 0 < rationalSharpExteriorWeight a 0 cap k (fun _ => 0) g :=
    Rat.cast_pos.mp (pos_of_mul_pos_right (by rw [← hW₀ g hg]; exact W.weight_pos g) fourierEnergyUnit_pos.le)
  obtain ⟨μ,N,K,hK,hCompare,hFloor⟩ := exists_common_real_exterior_checks a cap k S ha hweight
  have hkK : ∀ i, |k i| ≤ K := by
    simp only [exteriorComparisonPasses,decide_eq_true_eq] at hCompare
    exact hCompare.2.2.2.2.1
  have hμ : 0 < μ := (exteriorComparisonPasses_scaled_sound a cap μ k S N K hCompare).1
  obtain ⟨d₀,hd₀⟩ := exists_rat_gt ‖weightedExteriorPhysicalMap W S‖
  obtain ⟨d,hd',hd,hdμ⟩ := exists_rational_chart_budget hμ d₀
  have hdW : ‖weightedExteriorPhysicalMap W S‖ ≤ (d : ℝ) := hd₀.le.trans (Rat.cast_lt.mpr hd').le
  obtain ⟨l,hl,hL⟩ := exists_generous_rawTrialBudget X.leftᴴ 0
  obtain ⟨r,hr,hR⟩ := exists_generous_rawTrialBudget X.right 0
  have hlX := (rawLeftAdjoint_norm_le_rationalBudget X hFS).trans (Rat.cast_le.mpr hL)
  have hrX := (rawRight_norm_le_rationalBudget X hFS).trans (Rat.cast_le.mpr hR)
  obtain ⟨ε,hε,hRef⟩ := exists_schurPoint_reference_budget_of_massWeightedPasses A₀ hA₀ E q a upper cap ha
    X hFS W hW hdW hrX hlX hPass
  let M : ℚ := 8*K
  have hM : 0 ≤ M := mul_nonneg (by norm_num) hK
  let J := 9*(1+(M : ℝ))^2
  have hJ : 0 < J := by unfold J; positivity
  let T := min ((γ-(a : ℝ))/12) (ε/(8*J))
  have hT : 0 < T := lt_min (by linarith only [haγ]) (by positivity)
  obtain ⟨n,L,U,t,hs,hsD,ht,hdA⟩ := name.exists_small_amplitude_box hD hp hT
  obtain ⟨mE,nE,e,hEn,he,hecap,hσ⟩ := exists_small_energy_box hcap (show 0 < ε/8 by positivity)
  let δ := affineUniformError L U t (name.errorA n) (name.errorC n) (name.directionBound n)
  let B := name.reference n t
  let b₀ : AffineRectangleSpec := ⟨L,U,t,mE,nE,e,k,a,cap,μ,d,l,r,0⟩
  have hδ : 0 ≤ δ := by
    unfold δ affineUniformError
    exact add_nonneg (add_nonneg (name.errorA_nonneg n)
      (mul_nonneg ((abs_nonneg _).trans (le_max_left _ _)) (name.errorC_nonneg n)))
      (mul_nonneg ((abs_nonneg _).trans (le_max_left _ _)) (name.directionBound_nonneg n))
  have hδsmall : (δ : ℝ) < ε/(8*J) := hdA.trans_le (min_le_right _ _)
  have hSmall := (lt_div_iff₀ (show 0 < 8*J by positivity)).mp hδsmall
  have hMarginEll : (a : ℝ)+6*(δ : ℝ) < γ := by
    have h : (δ : ℝ) < (γ-(a : ℝ))/12 := hdA.trans_le (min_le_left _ _)
    linarith only [h,haγ]
  have hs' : p.1 ∈ Icc (L : ℝ) (U : ℝ) := ⟨hs.1.le,hs.2.le⟩
  have hEn' : p.2 ∈ Icc (mE : ℝ) (nE : ℝ) := ⟨hEn.1.le,hEn.2.le⟩
  have hAB : EntrywiseUniformError A₀ B.toTrig.field (δ : ℝ) := by
    rw [show B.toTrig.field = affineField (name.intercept n).toTrig.field (name.direction n).toTrig.field (t : ℝ)
      from name.reference_eq n t]
    exact affineUniformError_sound A C _ _ L U t _ _ _ (name.errorA_sound n) (name.errorC_sound n)
      (name.directionBound_sound n) (name.errorC_nonneg n) (name.directionBound_nonneg n) hs'
  have hphase := physicalPhase_norm_le k hkK
  have hP := complexFormPencil_sub_norm_le_uniform_and_energy_error A₀ B.toTrig.field hA₀ B.toTrig.boundedField
    E (fourierEnergyUnit*(e : ℝ)) (rationalPhysicalComplexPhase q) (Rat.cast_nonneg.mpr hδ) hAB
    (Rat.cast_nonneg.mpr hM) hphase
  let ρ := pencilErrorBudget δ M (energyRadius b₀)
  have hρ : 0 ≤ ρ := by
    unfold ρ pencilErrorBudget
    exact add_nonneg (mul_nonneg (mul_nonneg (by norm_num) (sq_nonneg _)) hδ) (energyRadius_nonneg _)
  have hρEq : (ρ : ℝ) = J*(δ : ℝ)+(energyRadius b₀ : ℝ) := by
    simp only [ρ,pencilErrorBudget,J,Rat.cast_add,Rat.cast_mul,Rat.cast_ofNat,Rat.cast_one,Rat.cast_pow]
  have hρsmall : 2*(ρ : ℝ) ≤ ε := by
    rw [hρEq]
    change (energyRadius b₀ : ℝ) < ε/8 at hσ
    nlinarith only [hSmall,hσ,hε]
  have hδE : |E-fourierEnergyUnit*(e : ℝ)| ≤ (energyRadius b₀ : ℝ) :=
    physical_energy_error_le b₀ hEn'
  have hP' := hP.trans (add_le_add le_rfl hδE)
  have hPref : ‖complexFormPencil B.toTrig.field B.toTrig.boundedField (fourierEnergyUnit*(e : ℝ))
      (rationalPhysicalComplexPhase q) - complexFormPencil A₀ hA₀ E (rationalPhysicalComplexPhase q)‖ ≤ ε := by
    let G := formGraph 0 →L[ℂ] formGraph 0
    let normG := (ContinuousLinearMap.toSeminormedAddCommGroup : SeminormedAddCommGroup G).toSeminormedAddGroup
    rw [@norm_sub_rev G normG]
    exact hP'.trans (hρEq.symm.le.trans (by linarith only [hρsmall,hε]))
  obtain ⟨c',hc',hG⟩ := hRef B e (he.2.trans hecap) hPref
  have hPoint₀ : B.schurPointPasses q a 0 cap e X c' = true :=
    (realPointUpper_irrelevant B a upper cap e k X c').symm.trans hc'
  let c : SchurPointWitness S := { c' with cubeRadius := N, phaseBound := K }
  have hPoint : B.schurPointPasses q a 0 cap e X c = true :=
    schurPointPasses_change_real_floor B a cap e k X c' N K hPoint₀ hFloor
  have hLR : 0 ≤ c.left.bound ∧ 0 ≤ c.right.bound := by
    simp only [schurPointPasses,Bool.and_eq_true] at hPoint
    exact ⟨c.left.bound_nonneg_of_passesUpper _ _ _ hPoint.2.2.2.1,
      c.right.bound_nonneg_of_passesUpper _ _ _ hPoint.2.2.1⟩
  have hNmargin := normalizedSchurMargin_of_half_physical_budget c.left.bound c.right.bound c.effective.bound
    d l r ρ ε hLR.1 hLR.2 hd hl.le hr.le hρ hρsmall hG
  obtain ⟨Ng,hGrid⟩ := RationalTensorEllipticGrid.exists_affine_approximationFloorGridCode A C _ _ B a
    L U t (name.errorA n) (name.errorC n) (name.directionBound n) hs' hAcont hCcont (name.reference_eq n t)
    (name.errorA_sound n) (name.errorC_sound n) (name.directionBound_sound n) (name.errorA_nonneg n)
    (name.errorC_nonneg n) (name.directionBound_nonneg n) hMarginEll hEll
  let b : AffineRectangleSpec := {b₀ with ellipticMesh := Ng}
  have hGrid' : RationalTensorEllipticGrid.tensorApproximationFloorCode
      (encodeTensorCoefficients B,encode a,encode δ,Ng) = true := by
    rw [affineUniformErrorCode_encode] at hGrid
    rwa [RationalTensorEllipticGrid.tensorApproximationFloorCode_encode]
  refine ⟨b,n,S,F,X,c,⟨hs,hEn⟩,hsD,?_⟩
  exact decodedAffineRectangleCheck_of_typed_checks B b (name.errorA n) (name.errorC n) (name.directionBound n) X c
    ⟨hFS,ha,Rat.cast_le.mp (hs.1.le.trans hs.2.le),Rat.cast_le.mp (hEn.1.le.trans hEn.2.le),hecap⟩
    hGrid' hPoint hCompare ⟨hd,hdμ⟩ hR hL ⟨hLR.1,hLR.2,hNmargin⟩


end PeriodicAcoustic.UniformAffineChecker
