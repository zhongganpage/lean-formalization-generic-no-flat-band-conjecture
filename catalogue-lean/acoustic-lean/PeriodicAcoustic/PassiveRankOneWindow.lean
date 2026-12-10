import PeriodicAcoustic.PassiveMeanPotential
import PeriodicAcoustic.PassiveRankOneThomas
import PeriodicAcoustic.PassiveSolenoidalSchurWindow

/-! The rank-one active hypothesis in the uniform Schur window is automatic
for actual bounded potential and mass multipliers of the active variable. -/

noncomputable section

open Filter MeasureTheory Set UnitAddTorus
open scoped BigOperators InnerProductSpace Matrix
namespace PeriodicAcoustic

attribute [local instance] circleHaarMeasureSpace

private theorem potential_re_weighted_integral (V : Cell → ℝ) (hV : BoundedPotential V) (f : CellL2) :
    Integrable (fun x => V x*‖f x‖^2) ∧
      (inner ℂ f (potentialOperator V hV f)).re = ∫ x, V x*‖f x‖^2 := by
  have hi : Integrable (fun x => inner ℂ (f x) ((V x : ℂ)*f x)) := by
    apply (L2.integrable_inner (𝕜 := ℂ) f (potentialOperator V hV f)).congr
    filter_upwards [potentialOperator_ae V hV f] with x hx
    rw [hx]
  have hpoint (x : Cell) : (inner ℂ (f x) ((V x : ℂ)*f x)).re = V x*‖f x‖^2 := by
    rw [← smul_eq_mul,inner_smul_right,inner_self_eq_norm_sq_to_K]
    simp only [Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero]
    norm_cast
  constructor
  · exact hi.re.congr (Eventually.of_forall hpoint)
  · rw [inner_potentialOperator]
    change RCLike.re (∫ x, inner ℂ (f x) ((V x : ℂ)*f x)) = _
    rw [← integral_re hi]
    exact integral_congr_ae (Eventually.of_forall hpoint)

/-- A pointwise lower bound for `V−Eρ` gives the exact physical weighted
zero-order form bound at the prescribed real energy, of either sign. -/
theorem physicalWeightedZeroOrderFloor {V ρ : Cell → ℝ} (hV : BoundedPotential V)
    (hρ : BoundedPotential ρ) {d E : ℝ}
    (hbound : ∀ᵐ x ∂(volume : Measure Cell), d ≤ V x-E*ρ x) (f : CellL2) :
    d*‖f‖^2 ≤ (inner ℂ f (potentialOperator V hV f) - (E : ℂ)*inner ℂ f (potentialOperator ρ hρ f)).re := by
  obtain ⟨hVi,hVe⟩ := potential_re_weighted_integral V hV f
  obtain ⟨hρi,hρe⟩ := potential_re_weighted_integral ρ hρ f
  have hnorm : ∫ x, ‖f x‖^2 = ‖f‖^2 := (mass_fourierCoeff _).symm.trans (mass_eq_norm _)
  have hi : Integrable (fun x => ‖f x‖^2) :=
    (Lp.memLp f).integrable_norm_pow (by decide : 2 ≠ 0)
  calc
    _ = ∫ x, d*‖f x‖^2 := by rw [integral_const_mul,hnorm]
    _ ≤ ∫ x, V x*‖f x‖^2 - E*(ρ x*‖f x‖^2) := by
      apply integral_mono_ae (hi.const_mul d) (hVi.sub (hρi.const_mul E))
      filter_upwards [hbound] with x hx
      change d*‖f x‖^2 ≤ V x*‖f x‖^2 - E*(ρ x*‖f x‖^2)
      rw [← mul_assoc,← sub_mul]
      exact mul_le_mul_of_nonneg_right hx (sq_nonneg _)
    _ = _ := by
      rw [integral_sub hVi (hρi.const_mul E),integral_const_mul,
        Complex.sub_re,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero,hVe,hρe]

/-- Rank-one active omission for physical bounded passive-invariant
potential and mass functions. -/
theorem TrigTensor.rankOne_active_physical_omission {A : TrigTensor} {j : Fin 3}
    (hA : A.PassiveSolenoidalData (passiveExcept j)) (hpos : ∀ x, 0 < A.field x j j)
    (V ρ : Cell → ℝ) (hV : BoundedPotential V) (hρ : BoundedPotential ρ)
    (hVi : PassiveInvariantScalar (passiveExcept j) V) (hρi : PassiveInvariantScalar (passiveExcept j) ρ)
    (E : ℝ) : ∃ k : Phase, (∀ i ∈ passiveExcept j, k i = 0) ∧
      ¬ PresentOnPassiveMean A.field (potentialOperator V hV) (potentialOperator ρ hρ) (passiveExcept j) k E := by
  obtain ⟨t,_,ht⟩ := A.rankOne_active_omitted_in_open hA hpos (potentialOperator V hV) (potentialOperator ρ hρ) E
    (passiveMeanL2_potentialOperator_commute _ V hV hVi)
    (passiveMeanL2_potentialOperator_commute _ ρ hρ hρi) univ isOpen_univ univ_nonempty
  exact ⟨rankOnePhase j t,rankOnePhase_passive_zero j t,ht⟩

/-- Exact omission in the full weighted rank-one Schur window. The cutoff
is driven by a uniform passive Schur floor and a lower bound on `V−Eρ`.
Within this window the full fibre has only countably many bad active phases. -/
theorem TrigTensor.rankOne_full_phase_countable_in_schur_window
    {r p : Type*} [Fintype r] [Fintype p] [DecidableEq r]
    {A : TrigTensor} {j : Fin 3} (hA : A.PassiveSolenoidalData (passiveExcept j))
    (hpos : ∀ x, 0 < A.field x j j)
    (e : r ⊕ p ≃ Fin 3) (hP : passiveExcept j = Finset.univ.image (fun l : p => e (Sum.inr l)))
    (A₀ : Cell → Matrix r r ℝ) (B : Cell → Matrix p r ℝ) (G : Cell → Matrix p p ℝ)
    (hblock : ∀ x i l,
      A.field x (e i) (e l) = Matrix.fromBlocks (A₀ x) (B x)ᵀ (B x) (G x) i l)
    (hA₀ : ∀ x, (A₀ x).PosDef) {a : ℝ} (ha : 0 ≤ a)
    (hSchur : ∀ x (y : p → ℝ),
      a*(y ⬝ᵥ y) ≤ y ⬝ᵥ ((passiveSchurComplement (A₀ x) (B x) (G x)) *ᵥ y))
    (V ρ : Cell → ℝ) (hV : BoundedPotential V) (hρ : BoundedPotential ρ)
    (hVi : PassiveInvariantScalar (passiveExcept j) V) (hρi : PassiveInvariantScalar (passiveExcept j) ρ)
    {d E : ℝ} (hbound : ∀ᵐ x ∂(volume : Measure Cell), d ≤ V x-E*ρ x)
    (hstrict : 0 < a*(2*Real.pi)^2+d) :
    {t : ℝ | PresentWithPotentialAndMass A.field (potentialOperator V hV) (potentialOperator ρ hρ)
      (rankOnePhase j t) E}.Countable := by
  let W := potentialOperator V hV
  let M := potentialOperator ρ hρ
  have hW := passiveMeanL2_potentialOperator_commute (passiveExcept j) V hV hVi
  have hM := passiveMeanL2_potentialOperator_commute (passiveExcept j) ρ hρ hρi
  apply (A.rankOne_active_phase_countable hA hpos W M E hW hM).mono
  intro t ht
  exact (A.presentWithPotentialAndMass_iff_passiveMean_of_floor hA
    (rankOnePhase_passive_zero j t) W M E hW hM ha
    (pairing_passive_floor_of_schur A.field (passiveExcept j) e hP A₀ B G hblock hA₀ hSchur)
    (physicalWeightedZeroOrderFloor hV hρ hbound) hstrict).mp ht

end PeriodicAcoustic
