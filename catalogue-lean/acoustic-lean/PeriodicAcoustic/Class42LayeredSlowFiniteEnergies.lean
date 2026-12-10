import PeriodicAcoustic.Class42LayeredCoupledHighEnergy
import PeriodicAcoustic.FiniteFibreEnergies

/-! Slow coupled layered profiles have finitely many flat energies,
uniformly confined to a bounded window under small axial perturbations. -/

noncomputable section

open Filter MeasureTheory Set UnitAddTorus
open scoped ContDiff

namespace PeriodicAcoustic.Class42

open Class35 Class37 Class39 Class41 Class43

attribute [local instance] circleHaarMeasureSpace

private theorem finite_flat_energies_of_highTail
    (A : Field) (hA : BoundedField A)
    (hs : ∀ x i j, A x i j = A x j i) (a : ℝ) (ha : 0 < a) (hell : RealElliptic A a)
    (T : ℝ) (hTail : NoFlatOn A (Ici T)) : {E : ℝ | Flat A E}.Finite := by
  refine (finite_bounded_flat_energies A hA hs a ha hell T).subset ?_
  intro E hE
  refine ⟨le_of_not_ge ?_,hE⟩
  intro hET
  obtain ⟨k,hk⟩ := hTail E hET
  exact hk (hE k)

private theorem axialDerivativesBounded_zero (n : ℕ) {ε : ℝ} (hε : 0 ≤ ε) :
    AxialDerivativesBounded n ε (0 : Cell → ℝ) := by
  have hZero (k : ℕ) : (realCoordinateDeriv 0)^[k] (0 : Cell → ℝ) = 0 := by
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [Function.iterate_succ_apply',ih]
      funext x
      simp [realCoordinateDeriv]
  intro k _ x
  simpa only [hZero,Pi.zero_apply,abs_zero] using hε

/-- A positive smooth coupled slow profile and all its sufficiently
small smooth axial-norm perturbations have finitely many flat energies.
All these energies lie below the same high-energy threshold. -/
theorem exists_layeredCoupledSlow_finite_flat_energies_nearby
    (a₀ : ℝ → ℝ) (ha₀ : ContDiff ℝ ∞ a₀) (hper : Function.Periodic a₀ 1) (hpos : ∀ t, 0 < a₀ t)
    (a₁ B F : UnitAddCircle → ℝ)
    (ha₁ : ContDiff ℝ ∞ (fun z : ℝ => a₁ (z : UnitAddCircle)))
    (hBs : ContDiff ℝ ∞ (fun z : ℝ => B (z : UnitAddCircle)))
    (hFs : ContDiff ℝ ∞ (fun z : ℝ => F (z : UnitAddCircle)))
    (ha₁pos : ∀ z, 0 < a₁ z) (hBpos : ∀ z, 0 < B z) (hFpos : ∀ z, 0 < F z)
    (slow : Cell → ℝ) (hSlow : SmoothPeriodicScalar (fun x => (slow x : ℂ)))
    (hLast : ∀ x : Cell, slow ![x 0,x 1,0] = slow x)
    (hMean : ∀ t : UnitAddCircle, (∫ u : UnitAddCircle, slow ![t,u,0]) = 0)
    (hαpos : ∀ x, 0 < layeredCoupledSlowProfile a₀ a₁ B slow x) :
    ∃ ε > 0, ∃ T : ℝ, ∀ p : Cell → ℝ,
      SmoothPeriodicScalar (fun x => (p x : ℂ)) → AxialDerivativesBounded 4 ε p →
      let A := stationaryField (fun x => layeredCoupledSlowProfile a₀ a₁ B slow x+p x)
        (layeredTransverseMatrix B 0 F) 0
      NoFlatOn A (Ici T) ∧ {E : ℝ | Flat A E}.Finite := by
  let α := layeredCoupledSlowProfile a₀ a₁ B slow
  have hαs : SmoothPeriodicScalar (fun x => (α x : ℂ)) :=
    layeredCoupledSlowProfile_smooth a₀ ha₀ hper a₁ B ha₁ hBs slow hSlow
  have hαc : Continuous α := Complex.continuous_re.comp hαs.continuous
  obtain ⟨x₀,_,hx₀⟩ := isCompact_univ.exists_isMinOn (univ_nonempty : (univ : Set Cell).Nonempty)
    hαc.continuousOn
  let a := α x₀
  have ha : 0 < a := hαpos x₀
  have hαFloor (x : Cell) : a ≤ α x := hx₀ (mem_univ x)
  let β : UnitAddTorus (Fin 4) → ℝ := 0
  have hβ : ContDiff ℝ ∞ (β ∘ fastTorusProjection) := contDiff_const
  have hβMean (x : Cell) : (∫ u : UnitAddCircle, β (fastCirclePoint x u)) = 0 := by simp [β]
  have hFloor : ∀ᶠ N : ℕ in atTop, ∀ x : Cell, a ≤ α x+β (fastCirclePoint x (N • x 1)) :=
    Eventually.of_forall fun _ x => by simpa only [β,Pi.zero_apply,add_zero] using hαFloor x
  obtain ⟨ε,hε,T,hTail⟩ := exists_layeredCoupled_highEnergy_omission a₀ ha₀ hper hpos a₁ B F
    ha₁ hBs hFs ha₁pos hBpos hFpos slow hSlow hLast hMean β hβ hβMean ha hFloor
  obtain ⟨N,hN⟩ := eventually_atTop.mp hTail
  obtain ⟨g,hg,hBg,hFg⟩ := exists_layeredTransverse_common_floor B F hBs hFs hBpos hFpos
  let ε' := min ε (a/2)
  have hε' : 0 < ε' := lt_min hε (by positivity)
  let b := min (a/2) g
  have hb : 0 < b := lt_min (by positivity) hg
  refine ⟨ε',hε',T,?_⟩
  intro p hps hpb A
  have hpBudget : AxialDerivativesBounded 4 ε p := fun k hk x =>
    (hpb k hk x).trans (min_le_left _ _)
  have hNoFlat : NoFlatOn A (Ici T) := by
    simpa only [α,β,Pi.zero_apply,add_zero] using hN N le_rfl p hps hpBudget
  have hpBound (x : Cell) : |p x| ≤ a/2 :=
    (hpb 0 (by omega) x).trans (min_le_right _ _)
  have hFloor' (x : Cell) : b ≤ α x+p x := by
    refine (min_le_left _ _).trans ?_
    have := (abs_le.mp (hpBound x)).1
    linarith only [hαFloor x,this]
  have hEll : RealElliptic A b := layeredStationaryField_elliptic_of_floor _ B F hFloor'
    (fun z => (min_le_right _ _).trans (hBg z)) (fun z => (min_le_right _ _).trans (hFg z))
  let G := layeredTransverseMatrix B 0 F
  have hG := layeredTransverseMatrix_continuous B 0 F (continuous_of_smooth_circle hBs)
    continuous_const (continuous_of_smooth_circle hFs)
  have hGc := layeredTransverseMatrix_symmetric B 0 F
  have hpc : Continuous p := Complex.continuous_re.comp hps.continuous
  let hA := continuous_boundedField (stationaryField_continuous (α+p) G 0 (hαc.add hpc) hG)
  have hAs := stationaryField_symmetric (α+p) G 0 hGc
  exact ⟨hNoFlat,finite_flat_energies_of_highTail A hA hAs b hb hEll T hNoFlat⟩

/-- The unperturbed smooth slow layered tensor has finitely many flat
energies at its prescribed transverse scale. -/
theorem layeredCoupledSlow_finite_flat_energies
    (a₀ : ℝ → ℝ) (ha₀ : ContDiff ℝ ∞ a₀) (hper : Function.Periodic a₀ 1) (hpos : ∀ t, 0 < a₀ t)
    (a₁ B F : UnitAddCircle → ℝ)
    (ha₁ : ContDiff ℝ ∞ (fun z : ℝ => a₁ (z : UnitAddCircle)))
    (hBs : ContDiff ℝ ∞ (fun z : ℝ => B (z : UnitAddCircle)))
    (hFs : ContDiff ℝ ∞ (fun z : ℝ => F (z : UnitAddCircle)))
    (ha₁pos : ∀ z, 0 < a₁ z) (hBpos : ∀ z, 0 < B z) (hFpos : ∀ z, 0 < F z)
    (slow : Cell → ℝ) (hSlow : SmoothPeriodicScalar (fun x => (slow x : ℂ)))
    (hLast : ∀ x : Cell, slow ![x 0,x 1,0] = slow x)
    (hMean : ∀ t : UnitAddCircle, (∫ u : UnitAddCircle, slow ![t,u,0]) = 0)
    (hαpos : ∀ x, 0 < layeredCoupledSlowProfile a₀ a₁ B slow x) :
    {E : ℝ | Flat (stationaryField (layeredCoupledSlowProfile a₀ a₁ B slow)
      (layeredTransverseMatrix B 0 F) 0) E}.Finite := by
  obtain ⟨ε,hε,T,hNearby⟩ := exists_layeredCoupledSlow_finite_flat_energies_nearby
    a₀ ha₀ hper hpos a₁ B F ha₁ hBs hFs ha₁pos hBpos hFpos slow hSlow hLast hMean hαpos
  have hZero : SmoothPeriodicScalar (fun x => ((0 : Cell → ℝ) x : ℂ)) := by
    simpa only [Pi.zero_apply,Complex.ofReal_zero] using
      (show SmoothPeriodicScalar (fun _ : Cell => (0:ℂ)) from contDiff_const)
  simpa only [Pi.zero_apply,add_zero] using (hNearby 0 hZero (axialDerivativesBounded_zero 4 hε.le)).2

end PeriodicAcoustic.Class42
