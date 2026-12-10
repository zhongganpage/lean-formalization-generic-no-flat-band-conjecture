import PeriodicAcoustic.UniformApproximationAffineChecker

/-! Rational bounds for the normalization chart and the finite trial maps
used in uniform-approximation Schur certificates. -/

noncomputable section

open Encodable MeasureTheory UnitAddTorus ContinuousLinearMap
open scoped BigOperators Matrix

namespace PeriodicAcoustic.UniformAffineChecker

open Inertia.R159 GaussianRat RationalTrigTensor ComplexResidual

attribute [local instance] circleHaarMeasureSpace

/-- Squared length of the integer mode, in rational units. -/
def rationalModeSq (n : Index) : ℚ := ∑ j, (n j : ℚ)^2

theorem rationalModeSq_nonneg (n : Index) : 0 ≤ rationalModeSq n := Finset.sum_nonneg fun _ _ => sq_nonneg _

private theorem fourierEnergyUnit_bounds : (36 : ℝ) ≤ fourierEnergyUnit ∧ fourierEnergyUnit ≤ 64 := by
  unfold fourierEnergyUnit
  constructor
  · nlinarith only [Real.pi_gt_three, sq_nonneg (Real.pi-3)]
  · nlinarith only [Real.pi_lt_four, Real.pi_pos, mul_nonneg (sub_nonneg.mpr Real.pi_lt_four.le) (show 0 ≤ Real.pi+4 by positivity)]

private theorem referenceFourierWeight_eq_rationalModeSq (n : Index) :
    referenceFourierWeight n = 1 + fourierEnergyUnit*(rationalModeSq n : ℝ) := by
  simp only [referenceFourierWeight,modeWeight,momentum,Pi.zero_apply,add_zero,rationalModeSq,
    Rat.cast_sum,Rat.cast_pow,Rat.cast_intCast,mul_pow, ← Finset.mul_sum]
  congr 2
  unfold fourierEnergyUnit
  ring

private theorem rationalModeSq_outside_cube (N : ℕ) {n : Index} (hn : n ∉ modeCube N) :
    ((N : ℚ)+1)^2 ≤ rationalModeSq n := by
  obtain ⟨j,hj⟩ : ∃ j, n j ∉ Finset.Icc (-(N : ℤ)) (N : ℤ) := by
    simpa only [modeCube,Fintype.mem_piFinset,not_forall] using hn
  have hsize : (N : ℤ)+1 ≤ |n j| := by
    simp only [Finset.mem_Icc] at hj
    rcases le_or_gt 0 (n j) with hp | hp
    · rw [abs_of_nonneg hp]; omega
    · rw [abs_of_neg hp]; omega
  have hrat : (N : ℚ)+1 ≤ |(n j : ℚ)| := by exact_mod_cast hsize
  have hsq := pow_le_pow_left₀ (show (0 : ℚ) ≤ (N : ℚ)+1 by positivity) hrat 2
  exact (by simpa only [sq_abs] using hsq : ((N : ℚ)+1)^2 ≤ (n j : ℚ)^2).trans
    (Finset.single_le_sum (f := fun i : Fin 3 => (n i : ℚ)^2) (fun i _ => sq_nonneg _) (Finset.mem_univ j))

/-- Finite comparison with a prescribed positive rational chart floor.
The physical reference weight divided by the Fourier energy unit is
bounded above by `rationalModeSq n + 1/36`. -/
def exteriorComparisonPasses (a cap μ : ℚ) (k : Fin 3 → ℚ)
    (S : Finset Index) (N : ℕ) (K : ℚ) : Bool :=
  decide (0 < μ ∧ μ ≤ 1 ∧ μ ≤ a/4 ∧ 0 ≤ K ∧ (∀ j, |k j| ≤ K) ∧
    3*a*K^2+cap+μ/36 ≤ (a/2-μ)*((N : ℚ)+1)^2 ∧
    ∀ n : (RationalTensor.cube N \ S : Finset Index),
      μ*(rationalModeSq n.1+1/36) ≤ rationalSharpExteriorWeight a 0 cap k (fun _ => 0) n.1)

theorem exteriorComparisonPasses_scaled_sound (a cap μ : ℚ) (k : Fin 3 → ℚ)
    (S : Finset Index) (N : ℕ) (K : ℚ) (h : exteriorComparisonPasses a cap μ k S N K = true) :
    0 < μ ∧ μ ≤ 1 ∧ ∀ n ∉ S,
      μ*(rationalModeSq n+1/36) ≤ rationalSharpExteriorWeight a 0 cap k (fun _ => 0) n := by
  obtain ⟨hμ,hμ₁,hμa,hK,hk,hTail,hFinite⟩ := of_decide_eq_true h
  refine ⟨hμ,hμ₁,fun n hn => ?_⟩
  by_cases hN : n ∈ modeCube N
  · exact hFinite ⟨n,Finset.mem_sdiff.mpr ⟨(RationalTensor.cube_eq_modeCube N).symm ▸ hN,hn⟩⟩
  · have ha : 0 < a := by linarith
    have hphaseSq : ∑ j, (k j)^2 ≤ 3*K^2 := by
      calc
        _ ≤ ∑ _j : Fin 3, K^2 := Finset.sum_le_sum fun j _ =>
          by simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) (hk j) 2
        _ = _ := by norm_num
    have hMomentum : rationalModeSq n / 2 ≤ (∑ j, ((n j : ℚ)+k j)^2) + (∑ j, (k j)^2) := by
      apply (div_le_iff₀ (show (0 : ℚ) < 2 by norm_num)).mpr
      rw [rationalModeSq,← Finset.sum_add_distrib,Finset.sum_mul]
      apply Finset.sum_le_sum
      intro j _
      nlinarith only [sq_nonneg ((n j : ℚ)+2*k j)]
    have hE := mul_le_mul_of_nonneg_left hMomentum ha.le
    have hK' := mul_le_mul_of_nonneg_left hphaseSq ha.le
    have hc := mul_le_mul_of_nonneg_left (rationalModeSq_outside_cube N hN)
      (show 0 ≤ a/2-μ by linarith)
    unfold rationalSharpExteriorWeight
    simp only [zero_mul,sub_zero]
    nlinarith only [hE,hK',hc,hTail]

/-- The rational comparison implies the prescribed lower bound on the
physical sharp weight, with no unknown π in the finite checks. -/
theorem exteriorComparisonPasses_sound (a cap μ : ℚ) (k : Fin 3 → ℚ)
    (S : Finset Index) (N : ℕ) (K : ℚ) (h : exteriorComparisonPasses a cap μ k S N K = true) :
    ∀ n ∉ S, (μ : ℝ)*referenceFourierWeight n ≤
      fourierEnergyUnit*(rationalSharpExteriorWeight a 0 cap k (fun _ => 0) n : ℝ) := by
  obtain ⟨hμ,_,hcomparison⟩ := exteriorComparisonPasses_scaled_sound a cap μ k S N K h
  have hμ' : (0 : ℝ) < (μ : ℝ) := by exact_mod_cast hμ
  have hC := fourierEnergyUnit_bounds.1
  have hCm : (1 : ℝ) ≤ fourierEnergyUnit*(1/36) := by
    rw [mul_one_div]
    exact (le_div_iff₀ (show (0 : ℝ) < 36 by norm_num)).mpr (by simpa only [one_mul] using hC)
  intro n hn
  have hcomp : (μ : ℝ)*((rationalModeSq n : ℝ)+1/36) ≤
      (rationalSharpExteriorWeight a 0 cap k (fun _ => 0) n : ℝ) := by
    have h' : ((μ*(rationalModeSq n+1/36) : ℚ) : ℝ) ≤
        (rationalSharpExteriorWeight a 0 cap k (fun _ => 0) n : ℝ) := Rat.cast_le.mpr (hcomparison n hn)
    push_cast at h'
    exact h'
  rw [referenceFourierWeight_eq_rationalModeSq]
  calc
    _ ≤ (μ : ℝ)*(fourierEnergyUnit*(1/36)+fourierEnergyUnit*(rationalModeSq n : ℝ)) := by
      exact mul_le_mul_of_nonneg_left (add_le_add hCm le_rfl) hμ'.le
    _ = fourierEnergyUnit*((μ : ℝ)*((rationalModeSq n : ℝ)+1/36)) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hcomp fourierEnergyUnit_pos.le

/-- Every strictly positive sharp exterior weight admits a rational lower
comparison and a finite cube checking it. The comparison can be chosen
after the retained set and cap have been fixed. -/
theorem exists_exteriorComparisonPasses (a cap : ℚ) (k : Fin 3 → ℚ) (S : Finset Index)
    (ha : 0 < a) (hw : ∀ n ∉ S, 0 < rationalSharpExteriorWeight a 0 cap k (fun _ => 0) n) :
    ∃ μ : ℚ, ∃ N : ℕ, ∃ K : ℚ, exteriorComparisonPasses a cap μ k S N K = true := by
  classical
  let K := ∑ j, |k j|
  let t := a/4
  let B := 3*a*K^2+cap+t/36
  let R := max 1 (B/t+1)
  have ht : 0 < t := by dsimp only [t]; positivity
  have hK : 0 ≤ K := Finset.sum_nonneg fun _ _ => abs_nonneg _
  have hk (j : Fin 3) : |k j| ≤ K := Finset.single_le_sum (fun i _ => abs_nonneg (k i)) (Finset.mem_univ j)
  obtain ⟨N,hN⟩ := exists_nat_ge R
  have hR₂ : B/t+1 ≤ R := le_max_right _ _
  have hN₁ : (1 : ℚ) ≤ (N : ℚ)+1 := le_add_of_nonneg_left (Nat.cast_nonneg N)
  have hTail : B ≤ t*((N : ℚ)+1)^2 := by
    have hB : B/t ≤ (N : ℚ)+1 := by linarith only [hR₂,hN]
    have hB' := (div_le_iff₀ ht).mp hB
    have hsq : (N : ℚ)+1 ≤ ((N : ℚ)+1)^2 := by
      nlinarith only [mul_nonneg (show (0 : ℚ) ≤ (N : ℚ)+1 by positivity) (sub_nonneg.mpr hN₁)]
    exact (by simpa only [mul_comm t] using hB' : B ≤ t*((N : ℚ)+1)).trans
      (mul_le_mul_of_nonneg_left hsq ht.le)
  let F := insert 0 (RationalTensor.cube N \ S)
  have hF : F.Nonempty := ⟨0,Finset.mem_insert_self _ _⟩
  let r (n : Index) := if n ∈ S then 1 else
    rationalSharpExteriorWeight a 0 cap k (fun _ => 0) n/(rationalModeSq n+1/36)
  have hr (n : Index) : 0 < r n := by
    by_cases hn : n ∈ S
    · simp [r,hn]
    · simp only [r,ite_eq_right hn]
      exact div_pos (hw n hn) (by linarith [rationalModeSq_nonneg n])
  let m := F.inf' hF r
  have hm : 0 < m := (Finset.lt_inf'_iff hF).mpr (fun n _ => hr n)
  let μ := min 1 (min t m)
  have hμ : 0 < μ := lt_min zero_lt_one (lt_min ht hm)
  have hμ₁ : μ ≤ 1 := min_le_left _ _
  have hμt : μ ≤ t := (min_le_right _ _).trans (min_le_left _ _)
  have hμm : μ ≤ m := (min_le_right _ _).trans (min_le_right _ _)
  refine ⟨μ,N,K,decide_eq_true ⟨hμ,hμ₁,hμt,hK,hk,?_,?_⟩⟩
  · have hB' : 3*a*K^2+cap+μ/36 ≤ B := by dsimp only [B]; linarith only [hμt]
    have hta : t ≤ a/2-μ := by
      dsimp only [t] at hμt ⊢
      linarith only [hμt]
    exact hB'.trans (hTail.trans (mul_le_mul_of_nonneg_right hta (sq_nonneg _)))
  · intro n
    have hnS := (Finset.mem_sdiff.mp n.property).2
    have hnF : n.val ∈ F := Finset.mem_insert_of_mem n.property
    have ht' : μ ≤ r n.val := hμm.trans (Finset.inf'_le r hnF)
    simp only [r,ite_eq_right hnS] at ht'
    exact (le_div_iff₀ (by linarith [rationalModeSq_nonneg n.val])).mp ht'

/-- A positive comparison floor admits a rational chart norm budget above
any specified rational number. -/
theorem exists_rational_chart_budget {μ : ℚ} (hμ : 0 < μ) (D : ℚ) :
    ∃ d : ℚ, D < d ∧ 0 ≤ d ∧ 1 ≤ μ*d^2 := by
  have hμ' : (0 : ℝ) < (μ : ℝ) := by exact_mod_cast hμ
  obtain ⟨d,hd⟩ := exists_rat_gt (max (D : ℝ) (Real.sqrt ((μ : ℝ)⁻¹)))
  have hd₀ : (0 : ℝ) ≤ (d : ℝ) := (Real.sqrt_nonneg _).trans ((le_max_right _ _).trans hd.le)
  have hD : (D : ℝ) < (d : ℝ) := (le_max_left _ _).trans_lt hd
  have hs := (sq_le_sq₀ (Real.sqrt_nonneg ((μ : ℝ)⁻¹)) hd₀).mpr ((le_max_right _ _).trans hd.le)
  rw [Real.sq_sqrt (inv_nonneg.mpr hμ'.le), ← one_div, div_le_iff₀ hμ',mul_comm] at hs
  exact ⟨d,by exact_mod_cast hD,by exact_mod_cast hd₀,by exact_mod_cast hs⟩

/-- A rational lower comparison and a rational norm budget produce a
physical sharp chart with the specified bound on its synthesis norm. -/
theorem exists_sharpChart_of_exteriorComparisonPasses (a cap μ d : ℚ) (k : Fin 3 → ℚ)
    (S : Finset Index) (N : ℕ) (K : ℚ) (h : exteriorComparisonPasses a cap μ k S N K = true)
    (hd : 0 ≤ d) (hdSq : 1 ≤ μ*d^2) :
    ∃ W : ComparableFourierWeight, W.lower = (μ : ℝ) ∧
      (∀ n ∉ S, W.weight n = fourierEnergyUnit*(rationalSharpExteriorWeight a 0 cap k (fun _ => 0) n : ℝ)) ∧
      ‖weightedExteriorPhysicalMap W S‖ ≤ (d : ℝ) := by
  classical
  obtain ⟨hμ,hμ₁,_⟩ := exteriorComparisonPasses_scaled_sound a cap μ k S N K h
  have hμa := (of_decide_eq_true h).2.2.1
  have ha' : (0 : ℝ) < (a : ℝ) := by exact_mod_cast (show 0 < a by linarith)
  have hμ' : (0 : ℝ) < (μ : ℝ) := by exact_mod_cast hμ
  have hμ₁' : (μ : ℝ) ≤ 1 := by exact_mod_cast hμ₁
  let k' := physicalPhase (fun j => (k j : ℝ))
  let H := fourierEnergyUnit*(cap : ℝ)
  have hsharp (n : Index) : sharpExteriorFourierWeight (a : ℝ) k' 0 H n =
      fourierEnergyUnit*(rationalSharpExteriorWeight a 0 cap k (fun _ => 0) n : ℝ) := by
    simpa only [k',H,Rat.cast_zero,zero_mul] using rationalSharpExteriorWeight_eq_physical a 0 cap k (fun _ => 0) n
  have hPhysical := exteriorComparisonPasses_sound a cap μ k S N K h
  have hpos (n : Index) (hn : n ∉ S) : 0 < sharpExteriorFourierWeight (a : ℝ) k' 0 H n := by
    rw [hsharp]
    exact (mul_pos hμ' (referenceFourierWeight_pos n)).trans_le (hPhysical n hn)
  obtain ⟨W₀,hW₀⟩ := exists_comparable_sharpExteriorWeight ha' k' 0 H S hpos
  let W : ComparableFourierWeight :=
    ⟨fun n => if n ∈ S then referenceFourierWeight n else W₀.weight n,
      (μ : ℝ),max 1 W₀.upper,hμ',zero_lt_one.trans_le (le_max_left _ _),by
        intro n
        by_cases hn : n ∈ S
        · simp only [ite_eq_left hn]
          exact mul_le_of_le_one_left (referenceFourierWeight_pos n).le hμ₁'
        · simp only [ite_eq_right hn,hW₀ n hn,hsharp]
          exact hPhysical n hn,by
        intro n
        by_cases hn : n ∈ S
        · simp only [ite_eq_left hn]
          exact le_mul_of_one_le_left (referenceFourierWeight_pos n).le (le_max_left _ _)
        · simp only [ite_eq_right hn]
          exact (W₀.le_upper n).trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (referenceFourierWeight_pos n).le)⟩
  refine ⟨W,rfl,fun n hn => ?_,?_⟩
  · simp only [W,ite_eq_right hn,hW₀ n hn,hsharp]
  · apply (weightedExteriorPhysicalMap_norm_le W S).trans
    change Real.sqrt ((μ : ℝ)⁻¹) ≤ (d : ℝ)
    have hd' : (0 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
    apply (sq_le_sq₀ (Real.sqrt_nonneg _) hd').mp
    rw [Real.sq_sqrt (inv_nonneg.mpr hμ'.le), ← one_div, div_le_iff₀ hμ',mul_comm]
    exact_mod_cast hdSq

private def ratFromSignedCode (c : ℕ) : ℕ := Nat.pair c 1

private theorem primrec_ratFromSignedCode : Primrec ratFromSignedCode :=
  Primrec₂.natPair.comp Primrec.id (Primrec.const 1)

private theorem ratFromSignedCode_encode (m : ℤ) : ratFromSignedCode (encode m) = encode (m : ℚ) := by
  change Nat.pair (encode m) 1 = Nat.pair (encode ((m : ℚ).num)) (m : ℚ).den
  simp

private def ratFromNatCode (n : ℕ) : ℕ := ratFromSignedCode (2*n)

private theorem primrec_ratFromNatCode : Primrec ratFromNatCode :=
  primrec_ratFromSignedCode.comp (Primrec.nat_mul.comp (Primrec.const 2) Primrec.id)

private theorem ratFromNatCode_encode (n : ℕ) : ratFromNatCode n = encode (n : ℚ) := by
  change ratFromSignedCode (encode (n : ℤ)) = _
  simp only [ratFromSignedCode_encode,Int.cast_natCast]

private def squareRatCode (z : ℕ) : ℕ := ratMulCode z z

private theorem primrec_squareRatCode : Primrec squareRatCode := primrec_ratMulCode.comp Primrec.id Primrec.id

private theorem squareRatCode_encode (z : ℚ) : squareRatCode (encode z) = encode (z^2) := by
  simp only [squareRatCode,ratMulCode_encode,pow_two]

/-- The norm-squared function on signed machine mode triples. -/
def rationalModeSqCode (n : ModeCode) : ℕ :=
  let sq := fun c => squareRatCode (ratFromSignedCode c)
  ratAddCode (ratAddCode (sq n.1) (sq n.2.1)) (sq n.2.2)

theorem primrec_rationalModeSqCode : Primrec rationalModeSqCode := by
  have hs := primrec_squareRatCode.comp primrec_ratFromSignedCode
  exact primrec_ratAddCode.comp (primrec_ratAddCode.comp (hs.comp Primrec.fst)
    (hs.comp (Primrec.fst.comp Primrec.snd))) (hs.comp (Primrec.snd.comp Primrec.snd))

theorem rationalModeSqCode_encode (n : Index) : rationalModeSqCode (encodeMode n) = encode (rationalModeSq n) := by
  simp only [rationalModeSqCode,encodeMode,ratFromSignedCode_encode,squareRatCode_encode,
    ratAddCode_encode,rationalModeSq,Fin.sum_univ_three]

abbrev ExteriorComparisonInput := (ℕ × ℕ × ℕ × PhaseCode) × List ModeCode × ℕ × ℕ

private def exteriorComparisonTailCode (x : ExteriorComparisonInput) : Bool :=
  let ((a,cap,μ,_),_,N,K) := x
  let b := ratAddCode (ratAddCode (ratMulCode (ratMulCode (encode (3 : ℚ)) a) (squareRatCode K)) cap)
    (ratDivCode μ (encode (36 : ℚ)))
  let d := ratSubCode (ratDivCode a (encode (2 : ℚ))) μ
  let r := squareRatCode (ratAddCode (ratFromNatCode N) (encode (1 : ℚ)))
  ratLeCode b (ratMulCode d r)

private theorem primrec_exteriorComparisonTailCode : Primrec exteriorComparisonTailCode := by
  let X := ExteriorComparisonInput
  have h : Primrec (fun x : X => x.1) := Primrec.fst
  have ha := Primrec.fst.comp h
  have hc := Primrec.fst.comp (Primrec.snd.comp h)
  have hμ := Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp h))
  have hN : Primrec (fun x : X => x.2.2.1) := Primrec.fst.comp (Primrec.snd.comp Primrec.snd)
  have hK : Primrec (fun x : X => x.2.2.2) := Primrec.snd.comp (Primrec.snd.comp Primrec.snd)
  have hB := primrec_ratAddCode.comp
    (primrec_ratAddCode.comp (primrec_ratMulCode.comp (primrec_ratMulCode.comp (Primrec.const (encode (3 : ℚ))) ha)
      (primrec_squareRatCode.comp hK)) hc) (primrec_ratDivCode.comp hμ (Primrec.const (encode (36 : ℚ))))
  have hd := primrec_ratSubCode.comp (primrec_ratDivCode.comp ha (Primrec.const (encode (2 : ℚ)))) hμ
  have hr := primrec_squareRatCode.comp (primrec_ratAddCode.comp (primrec_ratFromNatCode.comp hN)
    (Primrec.const (encode (1 : ℚ))))
  exact primrec_ratLeCode.comp hB (primrec_ratMulCode.comp hd hr)

private theorem exteriorComparisonTailCode_encode (a cap μ : ℚ) (k : Fin 3 → ℚ) (S : List ModeCode) (N : ℕ) (K : ℚ) :
    exteriorComparisonTailCode ((encode a,encode cap,encode μ,encodePhase (fun j => QuadraticAlgebra.C (k j))),S,N,encode K) =
      decide (3*a*K^2+cap+μ/36 ≤ (a/2-μ)*((N : ℚ)+1)^2) := by
  simp only [exteriorComparisonTailCode,squareRatCode_encode,ratFromNatCode_encode,ratAddCode_encode,
    ratMulCode_encode,ratDivCode_encode,ratSubCode_encode,ratLeCode_encode]

private def exteriorComparisonAtCode (x : ExteriorComparisonInput) (n : ModeCode) : Bool :=
  let ((a,cap,μ,q),S,_,_) := x
  decide (n ∈ S) || ratLeCode
    (ratMulCode μ (ratAddCode (rationalModeSqCode n) (encode (1/36 : ℚ))))
    (etaExteriorWeightCode (a,cap,q,n))

private theorem primrec_exteriorComparisonAtCode : Primrec₂ exteriorComparisonAtCode := by
  let X := ExteriorComparisonInput × ModeCode
  have h : Primrec (fun x : X => x.1.1) := Primrec.fst.comp Primrec.fst
  have ha := Primrec.fst.comp h
  have hc := Primrec.fst.comp (Primrec.snd.comp h)
  have hμ := Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp h))
  have hq := Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp h))
  have hS : Primrec (fun x : X => x.1.2.1) := Primrec.fst.comp (Primrec.snd.comp Primrec.fst)
  have hn : Primrec (fun x : X => x.2) := Primrec.snd
  have hm := (primrec_mem_modeList.comp hn hS).decide
  have hr := primrec_ratAddCode.comp (primrec_rationalModeSqCode.comp hn) (Primrec.const (encode (1/36 : ℚ)))
  have hw := primrec_etaExteriorWeightCode.comp (ha.pair (hc.pair (hq.pair hn)))
  exact (Primrec.or.comp hm (primrec_ratLeCode.comp (primrec_ratMulCode.comp hμ hr) hw)).to₂

/-- Exact finite rational arithmetic for the real-phase lower weight
comparison. The imaginary phase coordinates in this input are unused. -/
def exteriorComparisonCode (x : ExteriorComparisonInput) : Bool :=
  let ((a,_,μ,q),_,N,K) := x
  (ratLtCode (encode (0 : ℚ)) μ && ratLeCode μ (encode (1 : ℚ)) &&
    ratLeCode μ (ratDivCode a (encode (4 : ℚ))) && ratLeCode (encode (0 : ℚ)) K &&
    ratLeCode (ratAbsCode q.1.1) K && ratLeCode (ratAbsCode q.2.1.1) K && ratLeCode (ratAbsCode q.2.2.1) K) &&
    exteriorComparisonTailCode x && (etaCubeModesCode N).all (exteriorComparisonAtCode x)

set_option maxHeartbeats 1200000 in
theorem primrec_exteriorComparisonCode : Primrec exteriorComparisonCode := by
  let X := ExteriorComparisonInput
  have h : Primrec (fun x : X => x.1) := Primrec.fst
  have ha := Primrec.fst.comp h
  have hμ := Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp h))
  have hq := Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp h))
  have hN : Primrec (fun x : X => x.2.2.1) := Primrec.fst.comp (Primrec.snd.comp Primrec.snd)
  have hK : Primrec (fun x : X => x.2.2.2) := Primrec.snd.comp (Primrec.snd.comp Primrec.snd)
  have hq₀ := Primrec.fst.comp (Primrec.fst.comp hq)
  have hq₁ := Primrec.fst.comp (Primrec.fst.comp (Primrec.snd.comp hq))
  have hq₂ := Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp hq))
  have hk {f : X → ℕ} (hf : Primrec f) := primrec_ratLeCode.comp (primrec_ratAbsCode.comp hf) hK
  have hbase := Primrec.and.comp
    (Primrec.and.comp (Primrec.and.comp (Primrec.and.comp (Primrec.and.comp
      (Primrec.and.comp (primrec_ratLtCode.comp (Primrec.const (encode (0 : ℚ))) hμ)
        (primrec_ratLeCode.comp hμ (Primrec.const (encode (1 : ℚ)))))
      (primrec_ratLeCode.comp hμ (primrec_ratDivCode.comp ha (Primrec.const (encode (4 : ℚ))))))
      (primrec_ratLeCode.comp (Primrec.const (encode (0 : ℚ))) hK)) (hk hq₀)) (hk hq₁)) (hk hq₂)
  have hfinite := primrec_listAll (primrec_etaCubeModesCode.comp hN) primrec_exteriorComparisonAtCode
  exact Primrec.and.comp (Primrec.and.comp hbase primrec_exteriorComparisonTailCode) hfinite

private theorem exteriorComparisonAtCode_encode (a cap μ : ℚ) (k : Fin 3 → ℚ) (S : List Index) (N : ℕ)
    (K : ℚ) (n : Index) : exteriorComparisonAtCode
      ((encode a,encode cap,encode μ,encodePhase (fun j => QuadraticAlgebra.C (k j))),S.map encodeMode,N,encode K)
      (encodeMode n) =
    (decide (n ∈ S) || decide (μ*(rationalModeSq n+1/36) ≤ rationalSharpExteriorWeight a 0 cap k (fun _ => 0) n)) := by
  simp only [exteriorComparisonAtCode,rationalModeSqCode_encode,ratAddCode_encode,ratMulCode_encode,
    etaExteriorWeightCode_encode,ratLeCode_encode]
  have he : encodeMode n ∈ S.map encodeMode ↔ n ∈ S := by
    simp only [List.mem_map,encodeMode_injective.eq_iff,exists_eq_right]
  simp only [he]

set_option maxHeartbeats 1700000 in
theorem exteriorComparisonCode_encode (a cap μ : ℚ) (k : Fin 3 → ℚ) (S : List Index) (N : ℕ) (K : ℚ) :
    exteriorComparisonCode
      ((encode a,encode cap,encode μ,encodePhase (fun j => QuadraticAlgebra.C (k j))),S.map encodeMode,N,encode K) =
      exteriorComparisonPasses a cap μ k S.toFinset N K := by
  let x : ExteriorComparisonInput :=
    ((encode a,encode cap,encode μ,encodePhase (fun j => QuadraticAlgebra.C (k j))),S.map encodeMode,N,encode K)
  have hfinite : (etaCubeModesCode N).all (exteriorComparisonAtCode x) = true ↔
      ∀ n : (RationalTensor.cube N \ S.toFinset : Finset Index),
        μ*(rationalModeSq n.1+1/36) ≤ rationalSharpExteriorWeight a 0 cap k (fun _ => 0) n.1 := by
    rw [List.all_eq_true]
    constructor
    · intro h n
      have hc : n.val ∈ RationalTensor.cube N := (Finset.mem_sdiff.mp n.property).1
      have hs : n.val ∉ S.toFinset := (Finset.mem_sdiff.mp n.property).2
      have hm : encodeMode n.val ∈ etaCubeModesCode N :=
        (etaCubeModesCode_mem_iff N _).mpr ⟨n.val,hc,rfl⟩
      have he := h (encodeMode n.val) hm
      simp only [x,exteriorComparisonAtCode_encode,Bool.or_eq_true_iff,decide_eq_true_eq] at he
      exact he.resolve_left (fun hn => hs (List.mem_toFinset.mpr hn))
    · intro h c hc
      obtain ⟨n,hn,rfl⟩ := (etaCubeModesCode_mem_iff N c).mp hc
      simp only [x,exteriorComparisonAtCode_encode,Bool.or_eq_true_iff,decide_eq_true_eq]
      by_cases hS : n ∈ S
      · exact Or.inl hS
      · exact Or.inr (h ⟨n,Finset.mem_sdiff.mpr ⟨hn,fun hm => hS (List.mem_toFinset.mp hm)⟩⟩)
  have hk : (|k (0 : Fin 3)| ≤ K ∧ |k (1 : Fin 3)| ≤ K ∧ |k (2 : Fin 3)| ≤ K) ↔ ∀ j, |k j| ≤ K := by
    constructor
    · rintro ⟨h₀,h₁,h₂⟩ j
      fin_cases j <;> assumption
    · intro h
      exact ⟨h 0,h 1,h 2⟩
  apply Bool.eq_iff_iff.mpr
  simp only [exteriorComparisonCode,exteriorComparisonPasses,
    encodePhase,encodeCode,QuadraticAlgebra.re_C,QuadraticAlgebra.im_C,ratAbsCode_encode,ratLeCode_encode,ratLtCode_encode,
    ratDivCode_encode,Bool.and_eq_true,decide_eq_true_eq,and_assoc]
  change (0 < μ ∧ μ ≤ 1 ∧ μ ≤ a/4 ∧ 0 ≤ K ∧ |k 0| ≤ K ∧ |k 1| ≤ K ∧ |k 2| ≤ K ∧
    exteriorComparisonTailCode x = true ∧ (etaCubeModesCode N).all (exteriorComparisonAtCode x) = true) ↔ _
  simp only [hfinite,exteriorComparisonTailCode_encode,decide_eq_true_eq,x,← hk,and_assoc]

/-- Rational upper weight for the norm of one physical graph mode. -/
def rationalGraphModeBound (n : Index) : ℚ := 1+64*rationalModeSq n

private theorem rationalGraphModeBound_nonneg (n : Index) : 0 ≤ rationalGraphModeBound n := by
  unfold rationalGraphModeBound
  linarith [rationalModeSq_nonneg n]

private theorem fourierGraphMode_norm_sq (n : Index) : ‖fourierGraphMode n‖^2 = referenceFourierWeight n := by
  have hmass : ‖formGraphValue 0 (fourierGraphMode n)‖ = 1 := by
    rw [fourierGraphMode_value]
    exact mFourierBasis.orthonormal.norm_eq_one n
  have ht (m : Index) : modeWeight 0 m * ‖mFourierCoeff (formGraphValue 0 (fourierGraphMode n)) m‖^2 =
      if m = n then modeWeight 0 n else 0 := by
    rw [fourierGraphMode_coeff]
    by_cases h : m = n <;> simp [h]
  rw [formGraph_kinetic_norm,hmass,referenceFourierWeight,kinetic]
  simp_rw [ht]
  simp

theorem fourierGraphMode_norm_le_rationalBound (n : Index) :
    ‖fourierGraphMode n‖ ≤ (rationalGraphModeBound n : ℝ) := by
  have hMode := fourierGraphMode_norm_sq n
  have hRef : 1 ≤ referenceFourierWeight n := by
    unfold referenceFourierWeight
    linarith only [modeWeight_nonneg 0 n]
  have hRef₀ : 0 ≤ referenceFourierWeight n := zero_le_one.trans hRef
  have hRef₂ : referenceFourierWeight n ≤ (referenceFourierWeight n)^2 := by
    nlinarith only [mul_nonneg hRef₀ (sub_nonneg.mpr hRef)]
  have hNorm := (sq_le_sq₀ (norm_nonneg (fourierGraphMode n)) hRef₀).mp (hMode.le.trans hRef₂)
  apply hNorm.trans
  rw [referenceFourierWeight_eq_rationalModeSq,rationalGraphModeBound]
  push_cast
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_right fourierEnergyUnit_bounds.2 (by exact_mod_cast rationalModeSq_nonneg n))

private def gaussianAbsBudget (z : GaussianRat) : ℚ := |z.re|+|z.im|

private theorem gaussianAbsBudget_nonneg (z : GaussianRat) : 0 ≤ gaussianAbsBudget z :=
  add_nonneg (abs_nonneg _) (abs_nonneg _)

private theorem gaussian_norm_le_absBudget (z : GaussianRat) :
    ‖GaussianRat.toComplex z‖ ≤ (gaussianAbsBudget z : ℝ) := by
  have h := Complex.norm_le_abs_re_add_abs_im (GaussianRat.toComplex z)
  simpa only [gaussianAbsBudget,Rat.cast_add,Rat.cast_abs,GaussianRat.toComplex_eq] using h

/-- A finite coefficient-sum upper bound on a corrected trial. This bound
uses 64 in place of the physical Fourier energy unit and has no square
roots or spectral constants. -/
def rationalRawTrialBudget {S F : Finset Index} (M : Matrix F S GaussianRat) : ℚ :=
  (∑ n : S, rationalGraphModeBound n.val) +
    ∑ n : F, rationalGraphModeBound n.val * ∑ j : S, gaussianAbsBudget (M n j)

theorem rationalRawTrialBudget_nonneg {S F : Finset Index} (M : Matrix F S GaussianRat) :
    0 ≤ rationalRawTrialBudget M := by
  unfold rationalRawTrialBudget
  exact add_nonneg (Finset.sum_nonneg fun i _ => rationalGraphModeBound_nonneg i.val)
    (Finset.sum_nonneg fun i _ => mul_nonneg (rationalGraphModeBound_nonneg i.val)
      (Finset.sum_nonneg fun j _ => gaussianAbsBudget_nonneg (M i j)))

private theorem finiteGraphSynthesis_norm_bound (T : Finset Index) (v : T → ℂ) :
    ‖finiteGraphSynthesis T v‖ ≤ ∑ n : T, ‖v n‖ * (rationalGraphModeBound n.val : ℝ) := by
  unfold finiteGraphSynthesis
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun n _ => ?_)
  rw [norm_smul]
  exact mul_le_mul_of_nonneg_left (fourierGraphMode_norm_le_rationalBound n.val) (norm_nonneg _)

private theorem coefficient_norm_le_euclidean {S : Finset Index} (v : EuclideanSpace ℂ S) (j : S) :
    ‖v.ofLp j‖ ≤ ‖v‖ := PiLp.norm_apply_le v j

private theorem gaussianTrialRow_norm_bound {S F : Finset Index} (M : Matrix F S GaussianRat)
    (v : EuclideanSpace ℂ S) (n : F) :
    ‖(GaussianRat.complexMatrix M *ᵥ v.ofLp) n‖ ≤ (∑ j : S, (gaussianAbsBudget (M n j) : ℝ))*‖v‖ := by
  change ‖∑ j : S, GaussianRat.toComplex (M n j) * v.ofLp j‖ ≤ _
  rw [Finset.sum_mul]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => ?_)
  rw [norm_mul]
  exact mul_le_mul (gaussian_norm_le_absBudget (M n j)) (coefficient_norm_le_euclidean v j)
    (norm_nonneg _) (by exact_mod_cast gaussianAbsBudget_nonneg (M n j))

set_option maxHeartbeats 1300000 in
theorem rawTrialDifference_norm_le_rationalBudget {S F : Finset Index}
    (R : EuclideanSpace ℂ S →L[ℂ] exteriorGraph 0 S) (M : Matrix F S GaussianRat)
    (hR : ∀ v, FourierGraphSupported F (R v).val)
    (hCoeff : ∀ v, finiteFourierCoefficients F (R v).val = GaussianRat.complexMatrix M *ᵥ v.ofLp) :
    ‖rawTrialDifference S R‖ ≤ (rationalRawTrialBudget M : ℝ) := by
  apply ContinuousLinearMap.opNorm_le_bound _ (by exact_mod_cast rationalRawTrialBudget_nonneg M)
  intro v
  have hLow : (lowMassChart S v).val = finiteGraphSynthesis S v.ofLp := by
    apply formGraph_eq_of_fourierCoefficients
    intro n
    rw [lowMassChart_coeff,finiteGraphSynthesis_coeff]
  have hExt : (R v).val = finiteGraphSynthesis F (GaussianRat.complexMatrix M *ᵥ v.ofLp) := by
    rw [← hCoeff v,finiteGraphSynthesis_coefficients F (hR v)]
  have hLBound : ‖finiteGraphSynthesis S v.ofLp‖ ≤
      (∑ j : S, (rationalGraphModeBound j.val : ℝ))*‖v‖ := by
    refine (finiteGraphSynthesis_norm_bound S _).trans ?_
    rw [Finset.sum_mul]
    apply Finset.sum_le_sum
    intro j _
    rw [mul_comm ‖v.ofLp j‖]
    exact mul_le_mul_of_nonneg_left (coefficient_norm_le_euclidean v j) (by exact_mod_cast rationalGraphModeBound_nonneg j.val)
  have hRBound : ‖finiteGraphSynthesis F (GaussianRat.complexMatrix M *ᵥ v.ofLp)‖ ≤
      (∑ n : F, (rationalGraphModeBound n.val : ℝ)*(∑ j : S, (gaussianAbsBudget (M n j) : ℝ)))*‖v‖ := by
    refine (finiteGraphSynthesis_norm_bound F _).trans ?_
    rw [Finset.sum_mul]
    apply Finset.sum_le_sum
    intro n _
    rw [mul_comm ‖(GaussianRat.complexMatrix M *ᵥ v.ofLp) n‖,mul_assoc]
    exact mul_le_mul_of_nonneg_left (gaussianTrialRow_norm_bound M v n) (by exact_mod_cast rationalGraphModeBound_nonneg n.val)
  rw [rawTrialDifference_apply,hLow,hExt]
  refine (norm_sub_le _ _).trans ((add_le_add hLBound hRBound).trans_eq ?_)
  simp only [rationalRawTrialBudget,Rat.cast_add,Rat.cast_sum,Rat.cast_mul,add_mul]

theorem rawRight_norm_le_rationalBudget {S F : Finset Index} (X : SchurTrial S F) (hFS : Disjoint F S) :
    ‖rawTrialDifference S (X.rawRight hFS)‖ ≤ (rationalRawTrialBudget X.right : ℝ) :=
  rawTrialDifference_norm_le_rationalBudget _ _ (X.rawRight_supported hFS) (X.rawRight_coefficients hFS)

theorem rawLeftAdjoint_norm_le_rationalBudget {S F : Finset Index} (X : SchurTrial S F) (hFS : Disjoint F S) :
    ‖rawTrialDifference S (X.rawLeftAdjoint hFS)‖ ≤ (rationalRawTrialBudget X.leftᴴ : ℝ) :=
  rawTrialDifference_norm_le_rationalBudget _ _ (X.rawLeftAdjoint_supported hFS) (X.rawLeftAdjoint_coefficients hFS)

private def graphModeBoundCode (n : ModeCode) : ℕ :=
  ratAddCode (encode (1 : ℚ)) (ratMulCode (encode (64 : ℚ)) (rationalModeSqCode n))

private theorem primrec_graphModeBoundCode : Primrec graphModeBoundCode :=
  primrec_ratAddCode.comp (Primrec.const _) (primrec_ratMulCode.comp (Primrec.const _) primrec_rationalModeSqCode)

private theorem graphModeBoundCode_encode (n : Index) : graphModeBoundCode (encodeMode n) =
    encode (rationalGraphModeBound n) := by
  simp only [graphModeBoundCode,rationalModeSqCode_encode,ratMulCode_encode,ratAddCode_encode,rationalGraphModeBound]

private def ratListSumCode (L : List ℕ) : ℕ := L.foldr ratAddCode (encode (0 : ℚ))

private theorem primrec_ratListSumCode : Primrec ratListSumCode :=
  Primrec.list_foldr Primrec.id (Primrec.const (encode (0 : ℚ)))
    (primrec_ratAddCode.comp₂ (Primrec.fst.comp₂ Primrec₂.right) (Primrec.snd.comp₂ Primrec₂.right))

private theorem ratListSumCode_encode (L : List ℚ) : ratListSumCode (L.map encode) = encode L.sum := by
  induction L with
  | nil => rfl
  | cons z L ih =>
    simpa only [ratListSumCode,List.map_cons,List.foldr_cons,List.sum_cons,← ratAddCode_encode] using
      congrArg (ratAddCode (encode z)) ih

private theorem ratListSumCode_ofFn {n : ℕ} (f : Fin n → ℚ) :
    ratListSumCode (List.ofFn (fun i => encode (f i))) = encode (∑ i, f i) := by
  change ratListSumCode (List.ofFn (encode ∘ f)) = _
  rw [← List.map_ofFn,ratListSumCode_encode,List.sum_ofFn]

private theorem primrec_rationalEntryCode : Primrec (fun x : Inertia.RationalFactor.MatrixCode × ℕ × ℕ =>
    Inertia.RationalFactor.entryCode x.1 x.2.1 x.2.2) := by
  let X := Inertia.RationalFactor.MatrixCode × ℕ × ℕ
  have hrow : Primrec (fun x : X => x.1.getD x.2.1 []) :=
    (Primrec.list_getD []).comp Primrec.fst (Primrec.fst.comp Primrec.snd)
  exact (Primrec.list_getD (encode (0 : ℚ))).comp hrow (Primrec.snd.comp Primrec.snd)

private def gaussianEntryBudgetCode (M : GaussianMatrixCode) (i j : ℕ) : ℕ :=
  ratAddCode (ratAbsCode (Inertia.RationalFactor.entryCode M.1 i j))
    (ratAbsCode (Inertia.RationalFactor.entryCode M.2 i j))

private theorem primrec_gaussianEntryBudgetCode : Primrec (fun x : GaussianMatrixCode × ℕ × ℕ =>
    gaussianEntryBudgetCode x.1 x.2.1 x.2.2) := by
  let X := GaussianMatrixCode × ℕ × ℕ
  have hr : Primrec (fun x : X => x.1.1) := Primrec.fst.comp Primrec.fst
  have hi : Primrec (fun x : X => x.1.2) := Primrec.snd.comp Primrec.fst
  exact primrec_ratAddCode.comp (primrec_ratAbsCode.comp (primrec_rationalEntryCode.comp (hr.pair Primrec.snd)))
    (primrec_ratAbsCode.comp (primrec_rationalEntryCode.comp (hi.pair Primrec.snd)))

private theorem gaussianEntryBudgetCode_encode {f s : ℕ} (M : Matrix (Fin f) (Fin s) GaussianRat)
    (i : Fin f) (j : Fin s) : gaussianEntryBudgetCode (encodeGaussianMatrix M) i j =
      encode (gaussianAbsBudget (M i j)) := by
  simp only [gaussianEntryBudgetCode,encodeGaussianMatrix,Inertia.RationalFactor.entryCode_encode,Matrix.map_apply,
    ratAbsCode_encode,ratAddCode_encode,gaussianAbsBudget]

private def trialRowBudgetCode (M : GaussianMatrixCode) (s i : ℕ) : ℕ :=
  ratListSumCode ((List.range s).map (gaussianEntryBudgetCode M i))

private theorem primrec_trialRowBudgetCode : Primrec (fun x : GaussianMatrixCode × ℕ × ℕ =>
    trialRowBudgetCode x.1 x.2.1 x.2.2) := by
  let X := GaussianMatrixCode × ℕ × ℕ
  have hs : Primrec (fun x : X => x.2.1) := Primrec.fst.comp Primrec.snd
  have hi : Primrec₂ (fun (x : X) j => gaussianEntryBudgetCode x.1 x.2.2 j) :=
    (primrec_gaussianEntryBudgetCode.comp
      ((Primrec.fst.comp Primrec.fst).pair ((Primrec.snd.comp (Primrec.snd.comp Primrec.fst)).pair Primrec.snd))).to₂
  exact primrec_ratListSumCode.comp (Primrec.list_map (Primrec.list_range.comp hs) hi)

private theorem list_ofFn_val_eq_range (n : ℕ) : List.ofFn (fun i : Fin n => i.val) = List.range n := by
  apply List.ext_getElem (by simp)
  intro i _ _
  simp

private theorem trialRowBudgetCode_encode {f s : ℕ} (M : Matrix (Fin f) (Fin s) GaussianRat) (i : Fin f) :
    trialRowBudgetCode (encodeGaussianMatrix M) s i = encode (∑ j, gaussianAbsBudget (M i j)) := by
  simp only [trialRowBudgetCode,← list_ofFn_val_eq_range,List.map_ofFn,Function.comp_def,gaussianEntryBudgetCode_encode]
  exact ratListSumCode_ofFn _

abbrev RawTrialBudgetInput := (List ModeCode × List ModeCode) × GaussianMatrixCode

private def trialWeightedRowBudgetCode (x : RawTrialBudgetInput) (i : ℕ) : ℕ :=
  ratMulCode (graphModeBoundCode (x.1.2.getD i (encodeMode 0))) (trialRowBudgetCode x.2 x.1.1.length i)

private theorem primrec_trialWeightedRowBudgetCode : Primrec₂ trialWeightedRowBudgetCode := by
  let X := RawTrialBudgetInput × ℕ
  have hlabels : Primrec (fun x : X => x.1.1) := Primrec.fst.comp Primrec.fst
  have hF := Primrec.snd.comp hlabels
  have hs := Primrec.list_length.comp (Primrec.fst.comp hlabels)
  have hM : Primrec (fun x : X => x.1.2) := Primrec.snd.comp Primrec.fst
  have hw := primrec_graphModeBoundCode.comp ((Primrec.list_getD (encodeMode 0)).comp hF Primrec.snd)
  exact (primrec_ratMulCode.comp hw (primrec_trialRowBudgetCode.comp (hM.pair (hs.pair Primrec.snd)))).to₂

/-- Compute a rational corrected-trial norm bound from normalized labels
and the two rational matrix arrays. -/
def rawTrialBudgetCode (x : RawTrialBudgetInput) : ℕ :=
  ratAddCode (ratListSumCode (x.1.1.map graphModeBoundCode))
    (ratListSumCode ((List.range x.1.2.length).map (trialWeightedRowBudgetCode x)))

theorem primrec_rawTrialBudgetCode : Primrec rawTrialBudgetCode := by
  let X := RawTrialBudgetInput
  have hS : Primrec (fun x : X => x.1.1) := Primrec.fst.comp Primrec.fst
  have hF : Primrec (fun x : X => x.1.2) := Primrec.snd.comp Primrec.fst
  exact primrec_ratAddCode.comp (primrec_ratListSumCode.comp (Primrec.list_map hS
    (primrec_graphModeBoundCode.comp Primrec.snd).to₂))
    (primrec_ratListSumCode.comp (Primrec.list_map (Primrec.list_range.comp (Primrec.list_length.comp hF))
      primrec_trialWeightedRowBudgetCode))

private theorem encodeModes_getD_budget {n : ℕ} (f : Fin n → Index) (i : Fin n) :
    (encodeModes f).getD i.val (encodeMode 0) = encodeMode (f i) := by
  simp [encodeModes,List.getD_eq_getElem?_getD,i.isLt]

set_option maxHeartbeats 1300000 in
theorem rawTrialBudgetCode_encode {S F : Finset Index} (M : Matrix F S GaussianRat)
    {s f : ℕ} (es : Fin s ≃ S) (ef : Fin f ≃ F) :
    rawTrialBudgetCode ((encodeModes (fun i => (es i).val),encodeModes (fun i => (ef i).val)),
      encodeGaussianMatrix (M.submatrix ef es)) = encode (rationalRawTrialBudget M) := by
  have hlen {n : ℕ} (m : Fin n → Index) : (encodeModes m).length = n := by simp [encodeModes]
  have hrow (i : Fin f) : trialWeightedRowBudgetCode ((encodeModes (fun i => (es i).val),
      encodeModes (fun i => (ef i).val)),encodeGaussianMatrix (M.submatrix ef es)) i.val =
      encode (rationalGraphModeBound (ef i).val * ∑ j : Fin s, gaussianAbsBudget (M (ef i) (es j))) := by
    simp only [trialWeightedRowBudgetCode,hlen,encodeModes_getD_budget,graphModeBoundCode_encode,
      trialRowBudgetCode_encode,Matrix.submatrix_apply,ratMulCode_encode]
  rw [rawTrialBudgetCode,hlen,← list_ofFn_val_eq_range,List.map_ofFn,Function.comp_def]
  simp only [hrow,ratListSumCode_ofFn]
  have hLow : (encodeModes (fun i => (es i).val)).map graphModeBoundCode =
      List.ofFn (fun i => encode (rationalGraphModeBound (es i).val)) := by
    simp only [encodeModes,List.map_ofFn,Function.comp_def,graphModeBoundCode_encode]
  rw [hLow,ratListSumCode_ofFn,ratAddCode_encode,rationalRawTrialBudget]
  congr 1
  have hS : (∑ i, rationalGraphModeBound (es i).val) = ∑ n : S, rationalGraphModeBound n.val :=
    Equiv.sum_comp es (fun n : S => rationalGraphModeBound n.val)
  have hr (i : Fin f) : ∑ j : Fin s, gaussianAbsBudget (M (ef i) (es j)) = ∑ j : S, gaussianAbsBudget (M (ef i) j) :=
    Equiv.sum_comp es (fun j : S => gaussianAbsBudget (M (ef i) j))
  have hF : (∑ i, rationalGraphModeBound (ef i).val * ∑ j, gaussianAbsBudget (M (ef i) (es j))) =
      ∑ n : F, rationalGraphModeBound n.val * ∑ j : S, gaussianAbsBudget (M n j) :=
    (Finset.sum_congr rfl (fun i _ => congrArg (fun x : ℚ => rationalGraphModeBound (ef i).val*x) (hr i))).trans
      (Equiv.sum_comp ef (fun n : F => rationalGraphModeBound n.val * ∑ j : S, gaussianAbsBudget (M n j)))
  exact congrArg₂ (fun x y : ℚ => x+y) hS hF

/-- A user-supplied trial norm budget passes when it is at least the
computed finite bound. Arbitrarily large rational budgets are allowed. -/
def rawTrialNormGuardCode (x : RawTrialBudgetInput × ℕ) : Bool :=
  ratLeCode (rawTrialBudgetCode x.1) x.2

theorem primrec_rawTrialNormGuardCode : Primrec rawTrialNormGuardCode :=
  primrec_ratLeCode.comp (primrec_rawTrialBudgetCode.comp Primrec.fst) Primrec.snd

theorem rawTrialNormGuardCode_encode {S F : Finset Index} (M : Matrix F S GaussianRat)
    {s f : ℕ} (es : Fin s ≃ S) (ef : Fin f ≃ F) (b : ℚ) :
    rawTrialNormGuardCode (((encodeModes (fun i => (es i).val),encodeModes (fun i => (ef i).val)),
      encodeGaussianMatrix (M.submatrix ef es)),encode b) = decide (rationalRawTrialBudget M ≤ b) := by
  simp only [rawTrialNormGuardCode,rawTrialBudgetCode_encode,ratLeCode_encode]

theorem rawRight_norm_le_of_guardCode {S F : Finset Index} (X : SchurTrial S F) (hFS : Disjoint F S)
    {s f : ℕ} (es : Fin s ≃ S) (ef : Fin f ≃ F) (b : ℚ)
    (h : rawTrialNormGuardCode (((encodeModes (fun i => (es i).val),encodeModes (fun i => (ef i).val)),
      encodeGaussianMatrix (X.right.submatrix ef es)),encode b) = true) :
    ‖rawTrialDifference S (X.rawRight hFS)‖ ≤ (b : ℝ) := by
  rw [rawTrialNormGuardCode_encode] at h
  exact (rawRight_norm_le_rationalBudget X hFS).trans (Rat.cast_le.mpr (of_decide_eq_true h))

/-- A left trial is encoded in its original orientation. The guard
transposes and conjugates it before applying the raw exterior budget. -/
def rawLeftTrialNormGuardCode (x : RawTrialBudgetInput × ℕ) : Bool :=
  let m := conjTransposeMatrixCode x.1.1.1.length x.1.1.2.length x.1.2
  rawTrialNormGuardCode ((x.1.1,m),x.2)

theorem primrec_rawLeftTrialNormGuardCode : Primrec rawLeftTrialNormGuardCode := by
  let X := RawTrialBudgetInput × ℕ
  have ho : Primrec (fun x : X => x.1.1) := Primrec.fst.comp Primrec.fst
  have hs := Primrec.list_length.comp (Primrec.fst.comp ho)
  have hf := Primrec.list_length.comp (Primrec.snd.comp ho)
  have hM : Primrec (fun x : X => x.1.2) := Primrec.snd.comp Primrec.fst
  exact primrec_rawTrialNormGuardCode.comp ((ho.pair (primrec_conjTransposeMatrixCodeComp hs hf hM)).pair Primrec.snd)

theorem rawLeftTrialNormGuardCode_encode {S F : Finset Index} (M : Matrix S F GaussianRat)
    {s f : ℕ} (es : Fin s ≃ S) (ef : Fin f ≃ F) (b : ℚ) :
    rawLeftTrialNormGuardCode (((encodeModes (fun i => (es i).val),encodeModes (fun i => (ef i).val)),
      encodeGaussianMatrix (M.submatrix es ef)),encode b) = decide (rationalRawTrialBudget Mᴴ ≤ b) := by
  have hlen {n : ℕ} (m : Fin n → Index) : (encodeModes m).length = n := by simp [encodeModes]
  simp only [rawLeftTrialNormGuardCode,hlen,conjTransposeMatrixCode_encode]
  exact rawTrialNormGuardCode_encode Mᴴ es ef b

theorem rawLeftAdjoint_norm_le_of_guardCode {S F : Finset Index} (X : SchurTrial S F) (hFS : Disjoint F S)
    {s f : ℕ} (es : Fin s ≃ S) (ef : Fin f ≃ F) (b : ℚ)
    (h : rawLeftTrialNormGuardCode (((encodeModes (fun i => (es i).val),encodeModes (fun i => (ef i).val)),
      encodeGaussianMatrix (X.left.submatrix es ef)),encode b) = true) :
    ‖rawTrialDifference S (X.rawLeftAdjoint hFS)‖ ≤ (b : ℝ) := by
  rw [rawLeftTrialNormGuardCode_encode] at h
  exact (rawLeftAdjoint_norm_le_rationalBudget X hFS).trans (Rat.cast_le.mpr (of_decide_eq_true h))

/-- Check the rational budget for the normalized exterior synthesis map. -/
def chartNormGuardCode (x : ℕ × ℕ) : Bool :=
  ratLeCode (encode (0 : ℚ)) x.2 && ratLeCode (encode (1 : ℚ)) (ratMulCode x.1 (squareRatCode x.2))

theorem primrec_chartNormGuardCode : Primrec chartNormGuardCode :=
  Primrec.and.comp (primrec_ratLeCode.comp (Primrec.const _) Primrec.snd)
    (primrec_ratLeCode.comp (Primrec.const _) (primrec_ratMulCode.comp Primrec.fst (primrec_squareRatCode.comp Primrec.snd)))

theorem chartNormGuardCode_encode (μ d : ℚ) : chartNormGuardCode (encode μ,encode d) = true ↔
    0 ≤ d ∧ 1 ≤ μ*d^2 := by
  simp only [chartNormGuardCode,squareRatCode_encode,ratLeCode_encode,ratMulCode_encode,Bool.and_eq_true,decide_eq_true_eq]

theorem exists_sharpChart_of_guardCodes (a cap μ d : ℚ) (k : Fin 3 → ℚ) (S : List Index) (N : ℕ) (K : ℚ)
    (h : exteriorComparisonCode
      ((encode a,encode cap,encode μ,encodePhase (fun j => QuadraticAlgebra.C (k j))),S.map encodeMode,N,encode K) = true)
    (hd : chartNormGuardCode (encode μ,encode d) = true) :
    ∃ W : ComparableFourierWeight, W.lower = (μ : ℝ) ∧
      (∀ n ∉ S.toFinset, W.weight n = fourierEnergyUnit*(rationalSharpExteriorWeight a 0 cap k (fun _ => 0) n : ℝ)) ∧
      ‖weightedExteriorPhysicalMap W S.toFinset‖ ≤ (d : ℝ) := by
  rw [exteriorComparisonCode_encode] at h
  obtain ⟨hd₀,hd₁⟩ := (chartNormGuardCode_encode μ d).mp hd
  exact exists_sharpChart_of_exteriorComparisonPasses a cap μ d k S.toFinset N K h hd₀ hd₁

theorem exists_generous_rawTrialBudget {S F : Finset Index} (M : Matrix F S GaussianRat) (b : ℚ) :
    ∃ z : ℚ, b < z ∧ rationalRawTrialBudget M ≤ z := by
  refine ⟨max b (rationalRawTrialBudget M)+1,?_,?_⟩
  · linarith only [le_max_left b (rationalRawTrialBudget M)]
  · linarith only [le_max_right b (rationalRawTrialBudget M)]

end PeriodicAcoustic.UniformAffineChecker
