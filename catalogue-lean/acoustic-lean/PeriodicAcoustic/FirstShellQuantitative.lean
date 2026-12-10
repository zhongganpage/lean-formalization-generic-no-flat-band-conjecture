import PeriodicAcoustic.FirstShellSaturation
import PeriodicAcoustic.FreeShellExactSupport
import PeriodicAcoustic.AffineRellichInputs

/-! A quantitative lower bound on the first periodic Rayleigh threshold,
using a lower bound for the excess material form on the six first modes. -/

noncomputable section

open Set Filter MeasureTheory UnitAddTorus
open scoped BigOperators InnerProductSpace

namespace PeriodicAcoustic

attribute [local instance] circleHaarMeasureSpace

private abbrev V := formGraphValue 0
private abbrev freeFloor : ℝ := 4 * Real.pi^2

theorem identityField_bounded : BoundedField identityField := by
  refine ⟨fun i j => aestronglyMeasurable_const, ⟨1,fun i j => ?_⟩⟩
  exact Eventually.of_forall fun x => by by_cases h : i = j <;> simp [identityField,h]

private theorem identityField_energy (u : FormVector 0) :
    (weakForm identityField u u).re = kinetic 0 (mFourierCoeff u.val) := by
  have h : ∀ (x : Cell) (z : Phase),
      (∑ i, ∑ j, identityField x i j * (z i*z j)) = ∑ i, z i^2 := by
    intro x z
    simp [identityField,ite_mul,sq]
  have hupper := weakForm_ceiling (b := 1) identityField_bounded
    (fun x z => by rw [h,one_mul]) u
  have hlower := weakForm_floor (a := 1) identityField_bounded
    (fun x z => by rw [h,one_mul]) u
  rw [one_mul] at hupper hlower
  exact le_antisymm hupper hlower

theorem weakForm_affineIdentity_energy (D : Field) (hD : BoundedField D) (a : ℝ)
    (u : FormVector 0) :
    (weakForm (affineField D identityField a) u u).re =
      (weakForm D u u).re + a*kinetic 0 (mFourierCoeff u.val) := by
  simp only [affineField_weakForm D identityField hD identityField_bounded,Complex.add_re,Complex.mul_re,
    Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero,identityField_energy]

/-- Adding a constant scalar matrix to a nonnegative material field yields
the corresponding ellipticity floor. -/
theorem affineIdentity_realElliptic (D : Field) (hD : RealElliptic D 0) (a : ℝ) :
    RealElliptic (affineField D identityField a) a := by
  intro x z
  have h := hD x z
  simp only [zero_mul] at h
  have he : (∑ i, ∑ j, affineField D identityField a x i j * (z i*z j)) =
      (∑ i, ∑ j, D x i j * (z i*z j)) + a*∑ i, z i^2 := by
    simp only [affineField, add_mul, Finset.sum_add_distrib, mul_assoc, ← Finset.mul_sum]
    simp [identityField,ite_mul,sq]
  rw [he]
  linarith only [h]

private def excessGraphEnergy (D : Field) (hD : BoundedField D) (u : formGraph 0) : ℝ :=
  (inner ℂ u (formPencil D hD 0 0 u)).re

private theorem excessGraphEnergy_eq (D : Field) (hD : BoundedField D) (u : formGraph 0) :
    excessGraphEnergy D hD u = (weakForm D (formGraphEquiv 0 u) (formGraphEquiv 0 u)).re := by
  simp only [excessGraphEnergy,inner_formPencil,weakForm_eq_fieldEntryCLM D hD,shiftedFormGrad,
    Pi.zero_apply,Complex.ofReal_zero,zero_smul,add_zero,zero_mul,sub_zero]
  rfl

private theorem excessGraphEnergy_add_scaled (D : Field) (hD : BoundedField D)
    (u g : formGraph 0) (M c : ℝ) :
    excessGraphEnergy D hD ((M : ℂ) • u + (c : ℂ) • g) =
      M*(M+c)*excessGraphEnergy D hD u + c*(M+c)*excessGraphEnergy D hD g -
        M*c*excessGraphEnergy D hD (u-g) := by
  have hscale (s t : ℝ) (x y : formGraph 0) :
      (inner ℂ ((s : ℂ) • x) ((t : ℂ) • y)).re = s*t*(inner ℂ x y).re := by
    rw [inner_smul_left x _ (s : ℂ), inner_smul_right x y (t : ℂ), Complex.conj_ofReal]
    simp only [Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero,mul_assoc]
  simp only [excessGraphEnergy,map_add,map_sub,map_smul,inner_add_left,inner_add_right,
    inner_sub_left,inner_sub_right,Complex.add_re,Complex.sub_re,hscale]
  ring

/-- Weighted comparison of the excess energies of a vector and its
projection, using only positivity and the upper form bound. -/
private theorem weighted_excess_le (D : Field) (hD : BoundedField D) (hn : RealElliptic D 0)
    {M c : ℝ} (hM : 0 ≤ M) (hc : 0 < c)
    (hupper : ∀ x (z : Phase), (∑ i, ∑ j, D x i j * (z i*z j)) ≤ M*∑ i, z i^2)
    (u g : formGraph 0) :
    c/(c+M) * excessGraphEnergy D hD (u-g) ≤
      excessGraphEnergy D hD u + c * kinetic 0 (mFourierCoeff (V g)) := by
  let Q := excessGraphEnergy D hD
  let K := kinetic 0 (mFourierCoeff (V g))
  have qp (z : formGraph 0) : 0 ≤ Q z := by
    dsimp only [Q]
    rw [excessGraphEnergy_eq]
    simpa only [zero_mul] using weakForm_floor hD hn (formGraphEquiv 0 z)
  have qg : Q g ≤ M*K := by
    dsimp only [Q]
    rw [excessGraphEnergy_eq]
    exact weakForm_ceiling hD hupper (formGraphEquiv 0 g)
  have hden : 0 < c+M := add_pos_of_pos_of_nonneg hc hM
  change c/(c+M)*Q (u-g) ≤ Q u+c*K
  by_cases hm : M = 0
  · have qf : Q (u-g) ≤ 0 := by
      dsimp only [Q]
      rw [excessGraphEnergy_eq]
      simpa only [hm,zero_mul] using weakForm_ceiling hD hupper (formGraphEquiv 0 (u-g))
    have hK : 0 ≤ K := tsum_nonneg fun n => mul_nonneg (modeWeight_nonneg _ _) (sq_nonneg _)
    rw [hm,add_zero,div_self hc.ne',one_mul]
    exact qf.trans (add_nonneg (qp u) (mul_nonneg hc.le hK))
  · have hm' := lt_of_le_of_ne hM (Ne.symm hm)
    have hq := qp ((M : ℂ) • u + (c : ℂ) • g)
    change _ ≤ excessGraphEnergy D hD _ at hq
    rw [excessGraphEnergy_add_scaled] at hq
    have hq' : 0 ≤ M*(M+c)*Q u + c*(M+c)*Q g - M*c*Q (u-g) := hq
    have hcq := mul_le_mul_of_nonneg_left qg
      (mul_nonneg hc.le (add_nonneg hM hc.le))
    rw [div_mul_eq_mul_div]
    apply (div_le_iff₀ hden).mpr
    apply le_of_mul_le_mul_left _ hm'
    nlinarith only [hq',hcq]

private theorem graph_fourierCoeff_add (u v : formGraph 0) (n : Index) :
    mFourierCoeff (V (u+v)) n = mFourierCoeff (V u) n + mFourierCoeff (V v) n := by
  simp only [← coefficientCLM_apply,map_add]

private theorem shell_split_mass_and_kinetic (S : Finset Index)
    (u : lowGraph 0 S) (v : exteriorGraph 0 S) :
    ‖V ((u : formGraph 0)+v)‖^2 = ‖V u‖^2 + ‖V v‖^2 ∧
      kinetic 0 (mFourierCoeff (V ((u : formGraph 0)+v))) =
        kinetic 0 (mFourierCoeff (V u)) + kinetic 0 (mFourierCoeff (V v)) := by
  have hs (n : Index) : ‖mFourierCoeff (V ((u : formGraph 0)+v)) n‖^2 =
      ‖mFourierCoeff (V u) n‖^2 + ‖mFourierCoeff (V v) n‖^2 := by
    rw [graph_fourierCoeff_add]
    by_cases hn : n ∈ S
    · have hv := (mem_exteriorGraph 0 S v.1).mp v.property n hn
      change mFourierCoeff (V v.1) n = 0 at hv
      simp [hv]
    · have hu := (fourierGraphSupported_iff_mem_lowGraph S u.1).mpr u.property n hn
      simp [hu]
  have hk (z : formGraph 0) : Summable fun n =>
      modeWeight 0 n * ‖mFourierCoeff (V z) n‖^2 :=
    (gradient_parseval 0 _ _ (formGraphEquiv 0 z).grad_coeff).summable
  constructor
  · simp only [← mass_eq_norm,mass,hs,
      (hasSum_sq_mFourierCoeff (V u)).summable.tsum_add (hasSum_sq_mFourierCoeff (V v)).summable]
  · simp only [kinetic,hs,mul_add,(hk u).tsum_add (hk v)]

/-- Above the first periodic shell the next allowed squared frequency is
at least two in units of `4π²`. -/
theorem periodic_weight_above_firstShell (n : Index) (hn : n ≠ 0)
    (hnS : n ∉ firstPeriodicShellModes) : 2*freeFloor ≤ modeWeight 0 n := by
  let Q : ℤ := ∑ j : Fin 3, (n j)^2
  have hweight : modeWeight 0 n = freeFloor*(Q : ℝ) := by
    unfold modeWeight
    dsimp [Q]
    push_cast
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl (fun j _ => by simp only [momentum,Pi.zero_apply,add_zero]; ring)
  have hp : 0 < freeFloor := by positivity
  have h₁ : (1 : ℤ) ≤ Q := by
    have ht := periodic_mode_gap n hn
    rw [hweight] at ht
    exact_mod_cast (le_of_mul_le_mul_left (by simpa only [mul_one] using ht : freeFloor*1 ≤ freeFloor*(Q:ℝ)) hp)
  have hne : Q ≠ 1 := fun h => hnS ((mem_firstPeriodicShellModes_iff n).mpr (by simp [hweight,h]))
  have h₂ : (2 : ℤ) ≤ Q := by omega
  rw [hweight,mul_comm 2]
  exact mul_le_mul_of_nonneg_left (by exact_mod_cast h₂) hp.le

set_option maxHeartbeats 600000 in
/-- Quantitative first-shell improvement. Here `(affineField D identityField a)`
is `aI+D` and `δ` is any lower bound for the excess Rayleigh quotient
restricted to the six first shell modes. -/
theorem periodicRayleighThreshold_firstShell_lowerBound (D : Field) (hD : BoundedField D)
    (hDnonneg : RealElliptic D 0) {a M δ t : ℝ} (ha : 0 < a) (hM : 0 ≤ M)
    (hupper : ∀ x (z : Phase), (∑ i, ∑ j, D x i j * (z i*z j)) ≤ M*∑ i, z i^2)
    (hδ : ∀ u : FormVector 0,
      (∀ n ∉ firstPeriodicShellModes, mFourierCoeff u.val n = 0) →
      δ*‖u.val‖^2 ≤ (weakForm D u u).re)
    (ht₀ : 0 ≤ t) (ht₁ : t < freeFloor*a)
    (ht : t ≤ (a/2-t/(2*freeFloor))*δ/(a/2-t/(2*freeFloor)+M)) :
    freeFloor*a+t ≤ periodicRayleighThreshold (affineField D identityField a) := by
  let A := affineField D identityField a
  let c := a/2-t/(2*freeFloor)
  let E := freeFloor*a+t
  let S := firstPeriodicShellModes
  let Q := excessGraphEnergy D hD
  have hP : 0 < freeFloor := by positivity
  have hc : 0 < c := by
    dsimp [c]
    apply sub_pos.mpr
    apply (div_lt_iff₀ (by positivity)).mpr
    calc
      _ < freeFloor*a := ht₁
      _ = (a/2)*(2*freeFloor) := by ring
  have hbound : t ≤ c/(c+M)*δ := by
    simpa only [c,div_mul_eq_mul_div] using ht
  apply le_csInf (periodicRayleighSet_nonempty A)
  rintro _ ⟨u,hu,hu₀,rfl⟩
  apply (le_div_iff₀ (sq_pos_of_pos (norm_pos_iff.mpr hu))).mpr
  let z := (formGraphEquiv 0).symm u
  obtain ⟨⟨f,g⟩,hfg⟩ := (formGraphSplit 0 S).surjective z
  have hf (n : Index) (hn : n ∉ S) : mFourierCoeff (V f) n = 0 :=
    (fourierGraphSupported_iff_mem_lowGraph S f.1).mpr f.property n hn
  have hg (n : Index) (hn : n ∈ S) : mFourierCoeff (V g) n = 0 :=
    (mem_exteriorGraph 0 S g.1).mp g.property n hn
  change (f : formGraph 0) + g = z at hfg
  have hz : V z = u.val := by simpa only [z,Equiv.apply_symm_apply] using
    (show V z = (formGraphEquiv 0 z).val from rfl)
  have hzcoeff₀ : mFourierCoeff (V z) 0 = 0 := by rw [hz,hu₀]
  have hnotzero : (0 : Index) ∉ S := by decide +kernel
  have hg₀ : mFourierCoeff (V g) 0 = 0 := by
    rw [← hfg,graph_fourierCoeff_add,hf 0 hnotzero,zero_add] at hzcoeff₀
    exact hzcoeff₀
  have hKinF : kinetic 0 (mFourierCoeff (V f)) = freeFloor*‖V f‖^2 := by
    let y := formGraphEquiv 0 f.1
    have hweight (n : Index) (hn : mFourierCoeff y.val n ≠ 0) : modeWeight 0 n = freeFloor :=
      (mem_firstPeriodicShellModes_iff n).mp (by
        by_contra hnS
        exact hn (hf n hnS))
    exact (kinetic_eq_iff_modeWeight_on_nonzero 0 y freeFloor
      (Or.inl (fun n hn => (hweight n hn).le))).mpr hweight
  have hKinG : 2*freeFloor*‖V g‖^2 ≤ kinetic 0 (mFourierCoeff (V g)) := by
    classical
    apply kinetic_ge_of_fourier_exterior 0 (formGraphEquiv 0 g.1) (insert 0 S)
    · intro n hn
      exact periodic_weight_above_firstShell n
        (fun hn₀ => hn (Finset.mem_insert.mpr (Or.inl hn₀)))
        (fun hnS => hn (Finset.mem_insert_of_mem hnS))
    · intro n hn
      rcases Finset.mem_insert.mp hn with rfl | hnS
      · exact hg₀
      · exact hg n hnS
  have hδf : δ*‖V f‖^2 ≤ Q f := by
    dsimp only [Q]
    rw [excessGraphEnergy_eq]
    exact hδ (formGraphEquiv 0 f.1) hf
  have hgMass : E*‖V g‖^2 ≤ (a-c)*kinetic 0 (mFourierCoeff (V g)) := by
    have hcoef : (a-c)*(2*freeFloor) = E := by
      dsimp [c,E]
      field_simp; ring
    have hE : 0 ≤ E := by dsimp [E]; positivity
    have hc' : 0 ≤ a-c := by
      apply nonneg_of_mul_nonneg_left _ (by positivity : 0 < 2*freeFloor)
      rwa [hcoef]
    calc
      E*‖V g‖^2 = (a-c)*(2*freeFloor*‖V g‖^2) := by rw [← mul_assoc,hcoef]
      _ ≤ _ := mul_le_mul_of_nonneg_left hKinG hc'
  have hQ : t*‖V f‖^2 ≤ Q z+c*kinetic 0 (mFourierCoeff (V g)) := by
    have h := weighted_excess_le D hD hDnonneg hM hc hupper z g.1
    change c/(c+M)*Q (z-g.1) ≤ _ at h
    have hsub : z - g.1 = f.1 := by rw [← hfg,add_sub_cancel_right]
    rw [hsub] at h
    calc
      _ ≤ (c/(c+M)*δ)*‖V f‖^2 := mul_le_mul_of_nonneg_right hbound (sq_nonneg _)
      _ ≤ c/(c+M)*Q f := by
        simpa only [mul_assoc] using mul_le_mul_of_nonneg_left hδf (by positivity : 0 ≤ c/(c+M))
      _ ≤ _ := h
  have hsplit := shell_split_mass_and_kinetic S f g
  rw [hfg,hz] at hsplit
  have hshift : (weakForm A u u).re = Q z+a*kinetic 0 (mFourierCoeff u.val) := by
    simp only [A,weakForm_affineIdentity_energy D hD,Q,excessGraphEnergy_eq,
      z,Equiv.apply_symm_apply]
  change E*‖u.val‖^2 ≤ _
  rw [hshift,hsplit.1,hsplit.2,hKinF]
  dsimp [E] at hgMass ⊢
  nlinarith only [hQ,hgMass]

end PeriodicAcoustic
