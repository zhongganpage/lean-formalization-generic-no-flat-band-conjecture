import PeriodicAcoustic.Class70OpticalAnalyticTransport
import PeriodicAcoustic.Class70StripCompactBounds
import PeriodicAcoustic.Class70StripWeightedNorm

/-! The original additive error stays small in the anisotropic Fourier
norm after the two optical maps. The norm constant is chosen from the
fixed angular charts and fixed widths, independently of axial winding. -/

noncomputable section

open UnitAddTorus Set
open scoped BigOperators

namespace PeriodicAcoustic.Class70

open Class21
attribute [local instance] circleHaarMeasureSpace

theorem analyticOnNhd_independentOpticalPrincipalError
    (A G : Fin 2 → ℂ → ℂ) (r : ℝ) (a b : Fin 2 → ℝ)
    (hA : ∀ j, AnalyticOnNhd ℂ (A j) (opticalStrip (a j)))
    (hG : ∀ j, AnalyticOnNhd ℂ (G j) (opticalStrip (b j)))
    (hMaps : ∀ j, MapsTo (G j) (opticalStrip (b j)) (opticalStrip (a j)))
    (α : (Fin 3 → ℂ) → ℂ) (R : (Fin 3 → ℂ) → Fin 3 → Fin 3 → ℂ)
    (hα : AnalyticOnNhd ℂ α (coordinateStrip (angularStripWidths r a)))
    (hα₀ : ∀ z ∈ coordinateStrip (angularStripWidths r a), α z ≠ 0)
    (hR : ∀ i j, AnalyticOnNhd ℂ (fun z => R z i j) (coordinateStrip (angularStripWidths r a)))
    (i j : Fin 3) :
    AnalyticOnNhd ℂ (fun z => independentOpticalPrincipalError α R A G z i j)
      (coordinateStrip (angularStripWidths r b)) := by
  intro z hz
  have hzA := mapsTo_complexAngularLift G r a b hMaps hz
  have hC := analyticOnNhd_complexAngularLift G r b hG z hz
  have hJ (k : Fin 3) := analyticOnNhd_complexAngularJacobianEntries A G r a b hA hG hMaps k z hz
  have hRC : AnalyticAt ℂ (fun x => R (complexAngularLift G x) i j) z :=
    (hR i j _ hzA).comp hC
  have hαC : AnalyticAt ℂ (fun x => α (complexAngularLift G x)) z := (hα _ hzA).comp hC
  exact (((hJ i).mul hRC).mul (hJ j)).div hαC (hα₀ _ hzA)

private theorem complexAngularJacobianEntries_lattice_add
    (A G : Fin 2 → ℂ → ℂ) (r : ℝ) (a b : Fin 2 → ℝ)
    (hMaps : ∀ j, MapsTo (G j) (opticalStrip (b j)) (opticalStrip (a j)))
    (hAP : ∀ j z, z ∈ opticalStrip (a j) → ∀ n : ℤ, A j (z+(n : ℂ)) = A j z)
    (hGP : ∀ j z, z ∈ opticalStrip (b j) → ∀ n : ℤ, G j (z+(n : ℂ)) = G j z+(n : ℂ))
    (z : Fin 3 → ℂ) (hz : z ∈ coordinateStrip (angularStripWidths r b))
    (n : Fin 3 → ℤ) (i : Fin 3) :
    complexAngularJacobianEntries A G (z+(fun j => (n j : ℂ))) i =
      complexAngularJacobianEntries A G z i := by
  refine Fin.cases ?_ (fun j => ?_) i
  · rfl
  · have hzj : z j.succ ∈ opticalStrip (b j) := abs_lt.mp (hz j.succ)
    change A j (G j (z j.succ+(n j.succ : ℂ))) = A j (G j (z j.succ))
    rw [hGP j _ hzj,hAP j _ (hMaps j hzj)]

theorem independentOpticalPrincipalError_lattice_add
    (A G : Fin 2 → ℂ → ℂ) (r : ℝ) (a b : Fin 2 → ℝ)
    (hMaps : ∀ j, MapsTo (G j) (opticalStrip (b j)) (opticalStrip (a j)))
    (hAP : ∀ j z, z ∈ opticalStrip (a j) → ∀ n : ℤ, A j (z+(n : ℂ)) = A j z)
    (hGP : ∀ j z, z ∈ opticalStrip (b j) → ∀ n : ℤ, G j (z+(n : ℂ)) = G j z+(n : ℂ))
    (α : (Fin 3 → ℂ) → ℂ) (R : (Fin 3 → ℂ) → Fin 3 → Fin 3 → ℂ)
    (hαP : ∀ z (n : Fin 3 → ℤ), z ∈ coordinateStrip (angularStripWidths r a) →
      α (z+(fun j => (n j : ℂ))) = α z)
    (hRP : ∀ z (n : Fin 3 → ℤ), z ∈ coordinateStrip (angularStripWidths r a) →
      R (z+(fun j => (n j : ℂ))) = R z)
    (z : Fin 3 → ℂ) (hz : z ∈ coordinateStrip (angularStripWidths r b)) (n : Fin 3 → ℤ)
    (i j : Fin 3) :
    independentOpticalPrincipalError α R A G (z+(fun k => (n k : ℂ))) i j =
      independentOpticalPrincipalError α R A G z i j := by
  have hzA := mapsTo_complexAngularLift G r a b hMaps hz
  simp only [independentOpticalPrincipalError,
    complexAngularJacobianEntries_lattice_add A G r a b hMaps hAP hGP z hz n,
    complexAngularLift_add_int G r b hGP z hz n,hRP _ n hzA,hαP _ n hzA]

/-- A fixed width surplus yields a uniform linear bound for every
entry of the normalized, optically transported principal perturbation. -/
theorem exists_opticalPrincipalError_anisotropic_bound
    (A G : Fin 2 → ℂ → ℂ) (r : ℝ) (a b : Fin 2 → ℝ)
    (hA : ∀ j, AnalyticOnNhd ℂ (A j) (opticalStrip (a j)))
    (hG : ∀ j, AnalyticOnNhd ℂ (G j) (opticalStrip (b j)))
    (hMaps : ∀ j, MapsTo (G j) (opticalStrip (b j)) (opticalStrip (a j)))
    (hAP : ∀ j z, z ∈ opticalStrip (a j) → ∀ n : ℤ, A j (z+(n : ℂ)) = A j z)
    (hGP : ∀ j z, z ∈ opticalStrip (b j) → ∀ n : ℤ, G j (z+(n : ℂ)) = G j z+(n : ℂ))
    (α : (Fin 3 → ℂ) → ℂ) (m : ℝ) (hm : 0 < m)
    (hα : AnalyticOnNhd ℂ α (coordinateStrip (angularStripWidths r a)))
    (hαP : ∀ z (n : Fin 3 → ℤ), z ∈ coordinateStrip (angularStripWidths r a) →
      α (z+(fun j => (n j : ℂ))) = α z)
    (hαPos : ∀ z ∈ coordinateStrip (angularStripWidths r a), m ≤ (α z).re)
    (ρ : Fin 3 → ℝ) (w₀ : ℝ) (γ : Fin 2 → ℝ) (δ : ℝ) (hδ : 0 < δ)
    (hρ : ∀ j, 0 ≤ ρ j) (hWidth : ∀ j, ρ j < angularStripWidths r b j)
    (hw₀ : w₀+δ ≤ (2*Real.pi)*ρ 0) (hγ : ∀ j, γ j+δ ≤ (2*Real.pi)*ρ j.succ) :
    ∃ K ≥ 0, ∀ (R : (Fin 3 → ℂ) → Fin 3 → Fin 3 → ℂ) (ε : ℝ), 0 ≤ ε →
      (∀ i j, AnalyticOnNhd ℂ (fun z => R z i j) (coordinateStrip (angularStripWidths r a))) →
      (∀ z (n : Fin 3 → ℤ), z ∈ coordinateStrip (angularStripWidths r a) →
        R (z+(fun j => (n j : ℂ))) = R z) →
      (∀ z ∈ coordinateStrip (angularStripWidths r a), ∀ i j, ‖R z i j‖ ≤ ε) →
      ∀ (i j : Fin 3) (g : Cell → ℂ), Continuous g →
        (∀ t : Phase, independentOpticalPrincipalError α R A G (stripHeightLift 0 t) i j =
          g (torusProjection t)) →
        Summable (fun n => anisotropicAnalyticWeight w₀ γ n*‖mFourierCoeff g n‖) ∧
        anisotropicAnalyticNorm w₀ γ (mFourierCoeff g) ≤ K*ε := by
  let w := angularStripWidths r b
  have hα₀ (z : Fin 3 → ℂ) (hz : z ∈ coordinateStrip (angularStripWidths r a)) : α z ≠ 0 := by
    intro h
    have hp := hm.trans_le (hαPos z hz)
    simp only [h,Complex.zero_re,lt_self_iff_false] at hp
  have hEntry (i : Fin 3) := analyticOnNhd_complexAngularJacobianEntries A G r a b hA hG hMaps i
  have hBound (i : Fin 3) : ∃ k > 0, ∀ z : Fin 3 → ℂ, (∀ j, |(z j).im| ≤ ρ j) →
      ‖complexAngularJacobianEntries A G z i‖ ≤ k :=
    exists_norm_le_closed_coordinateStrip (fun z => complexAngularJacobianEntries A G z i)
      w ρ hWidth (fun z hz => (hEntry i z hz).continuousAt.continuousWithinAt)
      (fun z n hz => complexAngularJacobianEntries_lattice_add A G r a b hMaps hAP hGP z hz n i)
  choose k hk hK using hBound
  let T := ∑ i, k i
  have hT : 0 ≤ T := Finset.sum_nonneg fun i _ => (hk i).le
  have hTk (i : Fin 3) : k i ≤ T := Finset.single_le_sum (fun j _ => (hk j).le) (Finset.mem_univ i)
  obtain ⟨L,hL,hFourier⟩ := exists_anisotropicAnalyticNorm_le_of_coordinateStrip w ρ w₀ γ δ
    hδ hρ hWidth hw₀ hγ
  refine ⟨(T^2/m)*L,by positivity,fun R ε hε hR hRP hRcap i j g hg hReal => ?_⟩
  let S (z : Fin 3 → ℂ) := independentOpticalPrincipalError α R A G z i j
  have hSA : AnalyticOnNhd ℂ S (coordinateStrip w) :=
    analyticOnNhd_independentOpticalPrincipalError A G r a b hA hG hMaps α R hα hα₀ hR i j
  have hSP (l : Fin 3) (z : Fin 3 → ℂ) (hz : z ∈ coordinateStrip w) :
      S (z+Pi.single l 1) = S z := by
    let n : Fin 3 → ℤ := Pi.single l 1
    have he : (fun j => (n j : ℂ)) = Pi.single l 1 := by
      funext j
      by_cases hj : j = l <;> simp [n,hj]
    rw [← he]
    exact independentOpticalPrincipalError_lattice_add A G r a b hMaps hAP hGP α R hαP hRP z hz n i j
  have hSC (z : Fin 3 → ℂ) (hz : ∀ l, |(z l).im| ≤ ρ l) :
      ‖S z‖ ≤ (T^2/m)*ε := by
    have hzW : z ∈ coordinateStrip w := fun l => (hz l).trans_lt (hWidth l)
    have hzA := mapsTo_complexAngularLift G r a b hMaps hzW
    exact norm_independentOpticalPrincipalError_entry_le α R A G z i j T ε m
      hT hε hm (hαPos _ hzA) (fun l => (hK l z hz).trans (hTk l)) (hRcap _ hzA i j)
  obtain ⟨hSum,hNorm⟩ := hFourier g hg S ((T^2/m)*ε) (by positivity) hReal hSA hSP hSC
  exact ⟨hSum,hNorm.trans_eq (by ring)⟩

end PeriodicAcoustic.Class70

