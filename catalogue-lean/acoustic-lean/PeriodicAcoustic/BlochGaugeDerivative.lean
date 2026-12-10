import PeriodicAcoustic.TorusJacobian
import PeriodicAcoustic.LowModeMass
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Calculus.Deriv.Support

/-! The phase convention of the whole-space Bloch transform. Gauging the
periodized function gives ordinary periodicity and shifts D to D+k. -/

noncomputable section

open Filter Set Metric
open scoped Topology

namespace PeriodicAcoustic

def blochDot (k x : Phase) : ℝ := ∑ j, k j * x j

def blochGauge (k x : Phase) : ℂ := Complex.exp (-Complex.I * (blochDot k x : ℂ))

def blochWaveTerm (u : Phase → ℂ) (k y : Phase) (n : Index) : ℂ :=
  blochGauge k (y + latticeEmbedding n) * u (y + latticeEmbedding n)

def blochGaugedLift (u : Phase → ℂ) (k y : Phase) : ℂ :=
  ∑' n : Index, blochWaveTerm u k y n

def blochGaugedFinite (S : Finset Index) (u : Phase → ℂ) (k y : Phase) : ℂ :=
  ∑ n ∈ S, blochWaveTerm u k y n

/-- The gauge and the negative sign in the lattice Fourier transform make
the sum periodic on the spatial cell. -/
theorem blochGaugedLift_lattice_periodic (u : Phase → ℂ) (k y : Phase) (m : Index) :
    blochGaugedLift u k (latticeEmbedding m + y) = blochGaugedLift u k y := by
  have he (n : Index) : blochWaveTerm u k (latticeEmbedding m + y) n = blochWaveTerm u k y (n+m) := by
    have h : latticeEmbedding m + y + latticeEmbedding n = y + latticeEmbedding (n+m) := by
      rw [map_add]
      abel
    simp only [blochWaveTerm, h]
  simp_rw [blochGaugedLift, he]
  exact (Equiv.addRight m).tsum_eq _

private theorem blochDot_coordinate_line (k x : Phase) (j : Fin 3) (t : ℝ) :
    blochDot k (x + t • coordinateUnit j) = blochDot k x + k j * t := by
  unfold blochDot
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, mul_add, Finset.sum_add_distrib]
  congr 1
  rw [Finset.sum_eq_single j (fun i _ hi => by simp [coordinateUnit, Pi.single_eq_of_ne hi])
    (fun h => (h (Finset.mem_univ j)).elim)]
  simp [coordinateUnit]

private theorem blochGauge_hasDerivAt (k x : Phase) (j : Fin 3) :
    HasDerivAt (fun t : ℝ => blochGauge k (x + t • coordinateUnit j))
      (-Complex.I * (k j : ℂ) * blochGauge k x) 0 := by
  have h : HasDerivAt (fun s : ℝ => blochDot k x + k j * s) (k j) 0 := by
    simpa only [id_eq, mul_one] using ((hasDerivAt_id (0 : ℝ)).const_mul (k j)).const_add (blochDot k x)
  have hExp := (h.ofReal_comp.const_mul (-Complex.I)).cexp
  simpa only [blochGauge, blochDot_coordinate_line, mul_zero, add_zero, mul_comm] using hExp

private theorem blochWaveTerm_hasDerivAt {u : Phase → ℂ} (hu : Differentiable ℝ u)
    (k y : Phase) (n : Index) (j : Fin 3) :
    HasDerivAt (fun t : ℝ => blochWaveTerm u k (y + t • coordinateUnit j) n)
      ((-Complex.I * (k j : ℂ) * blochGauge k (y + latticeEmbedding n)) * u (y + latticeEmbedding n) +
        blochGauge k (y + latticeEmbedding n) * fderiv ℝ u (y + latticeEmbedding n) (coordinateUnit j)) 0 := by
  let x := y + latticeEmbedding n
  have hl : HasDerivAt (fun t : ℝ => x + t • coordinateUnit j) (coordinateUnit j) 0 := by
    simpa only [id_eq, one_smul] using ((hasDerivAt_id (0 : ℝ)).smul_const (coordinateUnit j)).const_add x
  have hU : HasDerivAt (fun t : ℝ => u (x + t • coordinateUnit j))
      (fderiv ℝ u x (coordinateUnit j)) 0 := by
    have hx : HasFDerivAt u (fderiv ℝ u x) (x + (0 : ℝ) • coordinateUnit j) := by
      simpa only [zero_smul, add_zero] using (hu x).hasFDerivAt
    exact hx.comp_hasDerivAt 0 hl
  have h := (blochGauge_hasDerivAt k x j).mul hU
  change HasDerivAt (fun t : ℝ => blochGauge k (x+t • coordinateUnit j) * u (x+t • coordinateUnit j)) _ 0 at h
  have heq (t : ℝ) : y + t • coordinateUnit j + latticeEmbedding n = x + t • coordinateUnit j := by
    unfold x
    abel
  simpa only [blochWaveTerm, heq, x, zero_smul, add_zero] using h

/-- On finite lattice sums, applying shifted momentum to the gauged sum
is the same as transforming the ordinary momentum of the original function. -/
theorem blochGaugedFinite_shifted_deriv (S : Finset Index) {u : Phase → ℂ}
    (hu : Differentiable ℝ u) (k y : Phase) (j : Fin 3) :
    -Complex.I * deriv (fun t : ℝ => blochGaugedFinite S u k (y + t • coordinateUnit j)) 0 +
      (k j : ℂ) * blochGaugedFinite S u k y =
    blochGaugedFinite S (fun x => -Complex.I * fderiv ℝ u x (coordinateUnit j)) k y := by
  let h := HasDerivAt.fun_sum (u := S) fun n _ => blochWaveTerm_hasDerivAt hu k y n j
  unfold blochGaugedFinite
  rw [h.deriv, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro n _
  let g := blochGauge k (y + latticeEmbedding n)
  let a := u (y + latticeEmbedding n)
  let b := fderiv ℝ u (y + latticeEmbedding n) (coordinateUnit j)
  change -Complex.I * ((-Complex.I * (k j : ℂ) * g) * a + g*b) + (k j : ℂ)*(g*a) =
    g * (-Complex.I*b)
  calc
    _ = ((Complex.I^2 + 1) * (k j : ℂ) * g * a) + g * (-Complex.I*b) := by ring
    _ = _ := by rw [Complex.I_sq]; simp

theorem exists_cube_for_bloch_support (u : Phase → ℂ) (h : HasCompactSupport u) (y : Phase) (r : ℝ) :
    ∃ N : ℕ, ∀ x ∈ ball y r, ∀ n ∉ modeCube N, x + latticeEmbedding n ∉ tsupport u := by
  have hcompact : IsCompact (tsupport u) := h
  obtain ⟨M, hM⟩ := (hcompact.image continuous_norm).bddAbove
  obtain ⟨N, hN⟩ := exists_nat_gt (M + (‖y‖+r))
  refine ⟨N, fun x hx n hn hu => hn ?_⟩
  have hz : ‖x-y‖ ≤ r := by simpa only [dist_eq_norm] using (show dist x y ≤ r from hx.le)
  have hx' : ‖x‖ ≤ ‖y‖ + r := by
    calc
      _ = ‖y + (x-y)‖ := congrArg norm (by abel)
      _ ≤ ‖y‖ + ‖x-y‖ := norm_add_le _ _
      _ ≤ _ := add_le_add (le_refl _) hz
  have hlat : ‖latticeEmbedding n‖ ≤ M + (‖y‖ + r) := by
    calc
      _ = ‖x + latticeEmbedding n - x‖ := congrArg norm (by abel)
      _ ≤ ‖x + latticeEmbedding n‖ + ‖x‖ := norm_sub_le _ _
      _ ≤ _ := add_le_add (hM (mem_image_of_mem norm hu)) hx'
  simp only [modeCube, Fintype.mem_piFinset, Finset.mem_Icc]
  intro i
  have hcoord : |(n i : ℝ)| ≤ (N : ℝ) := by
    calc
      _ = ‖(latticeEmbedding n) i‖ := (Real.norm_eq_abs _).symm
      _ ≤ ‖latticeEmbedding n‖ := norm_le_pi_norm (latticeEmbedding n) i
      _ ≤ _ := hlat.trans hN.le
  have hi := abs_le.mp hcoord
  exact ⟨by exact_mod_cast hi.1, by exact_mod_cast hi.2⟩

/-- The ordinary real-space momentum of a differentiable compactly supported
function becomes the shifted momentum on its periodic Bloch lift. -/
theorem blochGaugedLift_shifted_deriv {u : Phase → ℂ} (hu : Differentiable ℝ u)
    (hs : HasCompactSupport u) (k y : Phase) (j : Fin 3) :
    -Complex.I * deriv (fun t : ℝ => blochGaugedLift u k (y + t • coordinateUnit j)) 0 +
      (k j : ℂ) * blochGaugedLift u k y =
    blochGaugedLift (fun x => -Complex.I * fderiv ℝ u x (coordinateUnit j)) k y := by
  obtain ⟨N, hN⟩ := exists_cube_for_bloch_support u hs y 1
  let S := modeCube N
  have he (x : Phase) (hx : x ∈ ball y 1) : blochGaugedLift u k x = blochGaugedFinite S u k x := by
    apply tsum_eq_sum
    intro n hn
    have hz : u (x + latticeEmbedding n) = 0 := by
      by_contra hno
      exact hN x hx n hn (subset_tsupport u hno)
    simp only [blochWaveTerm, hz, mul_zero]
  have hb : ∀ᶠ t : ℝ in 𝓝 0, y + t • coordinateUnit j ∈ ball y 1 := by
    let f (t : ℝ) := y + t • coordinateUnit j
    have hf : Continuous f := continuous_const.add (continuous_id.smul continuous_const)
    have h₀ : f 0 ∈ ball y 1 := by simp [f, mem_ball]
    exact hf.continuousAt.tendsto.eventually (isOpen_ball.mem_nhds h₀)
  have ht : (fun t : ℝ => blochGaugedLift u k (y+t • coordinateUnit j)) =ᶠ[𝓝 0]
      (fun t : ℝ => blochGaugedFinite S u k (y+t • coordinateUnit j)) :=
    hb.mono fun _ hp => he _ hp
  let du := fun x => -Complex.I * fderiv ℝ u x (coordinateUnit j)
  have hdu : blochGaugedLift du k y = blochGaugedFinite S du k y := by
    apply tsum_eq_sum
    intro n hn
    have hfd : fderiv ℝ u (y+latticeEmbedding n) = 0 :=
      fderiv_of_notMem_tsupport ℝ (hN y (mem_ball_self zero_lt_one) n hn)
    simp only [blochWaveTerm, du, hfd, zero_apply, mul_zero]
  rw [ht.deriv_eq, he y (mem_ball_self zero_lt_one), hdu]
  exact blochGaugedFinite_shifted_deriv S hu k y j

end PeriodicAcoustic
