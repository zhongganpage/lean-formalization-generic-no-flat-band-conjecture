import PeriodicAcoustic.Class42WoundPairing
import PeriodicAcoustic.Class42ResolventWindowTransfer

/-! Once the axial covariant derivatives of the shifted weak solutions
are bounded in the form domain, winding gives physical norm-resolvent
convergence uniformly in the real phase. -/

noncomputable section

open Filter MeasureTheory Set UnitAddTorus
open scoped InnerProductSpace Topology

namespace PeriodicAcoustic.Class42

open Class43

attribute [local instance] circleHaarMeasureSpace

/-- A common form-domain bound for the axial covariant derivative of
each weak solution shifted by one. -/
def AxialResolventRegularity (A : Field) (C : ℝ) : Prop :=
  ∀ (k : Phase) (f : CellL2) (u : FormVector k),
    (∀ v : FormVector k, weakForm A v u + inner ℂ v.val u.val = inner ℂ v.val f) →
    ∃ w : FormVector k, w.val = u.grad 0 ∧ ‖w.val‖ ≤ C*‖f‖ ∧
      ∀ j, ‖w.grad j‖ ≤ C*‖f‖

/-- With the same mixed and transverse parts, a two-fast-variable
winding converges in physical resolvent norm if the weak axial
regularity bounds are uniform. -/
theorem eventually_wound_fibreResolvent_opNorm_le
    (A₀ : Field) (hA₀ : BoundedField A₀)
    (hs₀ : ∀ x i j, A₀ x i j = A₀ x j i)
    (A : ℕ → Field) (hA : ∀ N, BoundedField (A N))
    {a₀ a : ℝ} (ha₀ : 0 < a₀) (ha : 0 < a)
    (hell₀ : RealElliptic A₀ a₀) (hell : ∀ N, RealElliptic (A N) a)
    (β : TransverseFastCell → ℝ) (hβ : Continuous β)
    (hMean : ∀ x : Cell, (∫ u : TransverseCell, β (transverseFastPoint x u)) = 0)
    (d : ℕ → Cell → ℝ) (hd : ∀ N, BoundedPotential (d N))
    (hWind : ∀ N x, d N x = β (transverseFastPoint x (N • transversePoint x)))
    (hReplace : ∀ N x i j, A N x i j = A₀ x i j + (if i = 0 ∧ j = 0 then d N x else 0))
    {C : ℝ} (hC : 0 < C) (hReg₀ : AxialResolventRegularity A₀ C)
    (hReg : ∀ N, AxialResolventRegularity (A N) C) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ N : ℕ in atTop, ∀ k : Phase,
      ‖fibreResolvent A₀ hA₀ a₀ ha₀ hell₀ k - fibreResolvent (A N) (hA N) a ha (hell N) k‖ ≤ ε := by
  filter_upwards [eventually_woundPairing_le β hβ hMean d hd hWind
    (div_pos hε (sq_pos_of_pos hC))] with N hN
  intro k
  apply fibreResolvent_axialReplacement_opNorm_le A₀ (A N) hA₀ (hA N) hs₀ ha₀ ha hell₀
    (hell N) (d N) (hd N) (hReplace N) k hε.le
  intro f g u v hu hv
  obtain ⟨u',hu',hU,hUU⟩ := hReg N k f u hu
  obtain ⟨v',hv',hV,hVV⟩ := hReg₀ k g v hv
  rw [← hu',← hv']
  refine (hN k v' u' (C*‖g‖) (C*‖f‖) hV hVV hU hUU).trans_eq ?_
  field_simp [hC.ne']

/-- The compact-window consequence uses a common finite panel of real
phases and keeps the same mixed and transverse parts. -/
theorem exists_wound_finite_omitting_panel
    (A₀ : Field) (hA₀ : BoundedField A₀)
    (hs₀ : ∀ x i j, A₀ x i j = A₀ x j i)
    (A : ℕ → Field) (hA : ∀ N, BoundedField (A N))
    {a₀ a : ℝ} (ha₀ : 0 < a₀) (ha : 0 < a)
    (hell₀ : RealElliptic A₀ a₀) (hell : ∀ N, RealElliptic (A N) a)
    (β : TransverseFastCell → ℝ) (hβ : Continuous β)
    (hMean : ∀ x : Cell, (∫ u : TransverseCell, β (transverseFastPoint x u)) = 0)
    (d : ℕ → Cell → ℝ) (hd : ∀ N, BoundedPotential (d N))
    (hWind : ∀ N x, d N x = β (transverseFastPoint x (N • transversePoint x)))
    (hReplace : ∀ N x i j, A N x i j = A₀ x i j + (if i = 0 ∧ j = 0 then d N x else 0))
    {C : ℝ} (hC : 0 < C) (hReg₀ : AxialResolventRegularity A₀ C)
    (hReg : ∀ N, AxialResolventRegularity (A N) C)
    (I : Set ℝ) (hI : IsCompact I) (hI₀ : I ⊆ Ici 0) (hbase : NoFlatOn A₀ I) :
    ∃ F : Finset Phase, ∀ᶠ N : ℕ in atTop, ∀ E ∈ I, ∃ k ∈ F, ¬ Present (A N) k E := by
  apply exists_finite_omitting_panel_of_fibreResolvent_tendsto atTop A₀ hA₀ A hA ha₀ ha hell₀
    hell I hI hI₀ hbase
  intro k
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  filter_upwards [eventually_wound_fibreResolvent_opNorm_le A₀ hA₀ hs₀ A hA ha₀ ha hell₀ hell
    β hβ hMean d hd hWind hReplace hC hReg₀ hReg (half_pos hε)] with N hN
  rw [dist_comm,dist_eq_norm]
  exact (hN k).trans_lt (by linarith)

end PeriodicAcoustic.Class42
