import PeriodicAcoustic.Class70LayeredComplexDrift
import PeriodicAcoustic.Class70StretchedPrincipalReal
import PeriodicAcoustic.Class70StripCompactBounds

/-! The periodic holomorphic shear and its scaled Jacobian have
uniform bounds on fixed inner strips, independent of the stretch. -/

noncomputable section

open Set Matrix UnitAddTorus
open scoped BigOperators

namespace PeriodicAcoustic.Class70

theorem exists_norm_le_opticalStrip_of_periodic
    (F : ℂ → ℂ) (w ρ : ℝ) (hρ : 0 ≤ ρ) (hWidth : ρ < w)
    (hF : AnalyticOnNhd ℂ F (opticalStrip w))
    (hP : ∀ z ∈ opticalStrip w, ∀ n : ℤ, F (z+(n : ℂ)) = F z) :
    ∃ M > 0, ∀ z : ℂ, |z.im| ≤ ρ → ‖F z‖ ≤ M := by
  let G (z : Fin 3 → ℂ) := F (z 0)
  have hG : AnalyticOnNhd ℂ G (coordinateStrip (fun _ => w)) := by
    intro z hz
    have hCoord : AnalyticAt ℂ (fun y : Fin 3 → ℂ => y 0) z :=
      (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 3 => ℂ) (0 : Fin 3)).analyticAt z
    exact (hF _ (abs_lt.mp (hz 0))).comp (f := fun y : Fin 3 → ℂ => y 0) (x := z) hCoord
  have hGP (z : Fin 3 → ℂ) (n : Fin 3 → ℤ) (hz : z ∈ coordinateStrip (fun _ => w)) :
      G (z+(fun i => (n i : ℂ))) = G z := hP _ (abs_lt.mp (hz 0)) (n 0)
  obtain ⟨M,hM,hBound⟩ := exists_norm_le_closed_coordinateStrip G (fun _ => w) (fun _ => ρ)
    (fun _ => hWidth) hG.continuousOn hGP
  refine ⟨M,hM,fun z hz => ?_⟩
  let Z : Fin 3 → ℂ := Fin.cases z (fun _ => 0)
  have hZ (i : Fin 3) : |(Z i).im| ≤ ρ := by
    refine Fin.cases hz (fun _ => ?_) i
    simpa only [Z,Fin.cases_succ,Complex.zero_im,abs_zero] using hρ
  exact hBound Z hZ

def complexLayeredShearJacobian
    (A : ℂ → ℂ) (V : Fin 2 → ℂ → ℂ) (c : Fin 2 → ℝ)
    (z : Fin 3 → ℂ) (i j : Fin 3) : ℂ :=
  Fin.cases (Fin.cases 1 (fun _ => 0))
    (fun k => Fin.cases ((c k : ℂ)-V k (z 0)/A (z 0)) (fun l => if k = l then 1 else 0)) i j

theorem analyticOnNhd_complexLayeredShearJacobian
    (A : ℂ → ℂ) (V : Fin 2 → ℂ → ℂ) (c : Fin 2 → ℝ) (w : Fin 3 → ℝ)
    (hA : AnalyticOnNhd ℂ A (opticalStrip (w 0)))
    (hA₀ : ∀ z ∈ opticalStrip (w 0), A z ≠ 0)
    (hV : ∀ j, AnalyticOnNhd ℂ (V j) (opticalStrip (w 0))) (i j : Fin 3) :
    AnalyticOnNhd ℂ (fun z => complexLayeredShearJacobian A V c z i j) (coordinateStrip w) := by
  intro z hz
  refine Fin.cases ?_ (fun i => ?_) i <;> refine Fin.cases ?_ (fun j => ?_) j
  · exact analyticAt_const
  · exact analyticAt_const
  · have hz₀ : z 0 ∈ opticalStrip (w 0) := abs_lt.mp (hz 0)
    have hCoord : AnalyticAt ℂ (fun y : Fin 3 → ℂ => y 0) z :=
      (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 3 => ℂ) (0 : Fin 3)).analyticAt z
    have h : AnalyticAt ℂ (fun t => (c i : ℂ)-V i t/A t) (z 0) :=
      analyticAt_const.sub ((hV i _ hz₀).div (hA _ hz₀) (hA₀ _ hz₀))
    exact h.comp (f := fun y : Fin 3 → ℂ => y 0) (x := z) hCoord
  · exact analyticAt_const

theorem complexLayeredShearJacobian_lattice_add
    (A : ℂ → ℂ) (V : Fin 2 → ℂ → ℂ) (c : Fin 2 → ℝ) (w : Fin 3 → ℝ)
    (hA : ∀ z ∈ opticalStrip (w 0), ∀ n : ℤ, A (z+(n : ℂ)) = A z)
    (hV : ∀ j z, z ∈ opticalStrip (w 0) → ∀ n : ℤ, V j (z+(n : ℂ)) = V j z)
    (z : Fin 3 → ℂ) (n : Fin 3 → ℤ) (hz : z ∈ coordinateStrip w) :
    complexLayeredShearJacobian A V c (z+(fun k => (n k : ℂ))) =
      complexLayeredShearJacobian A V c z := by
  funext i j
  refine Fin.cases ?_ (fun i => ?_) i <;> refine Fin.cases ?_ (fun j => ?_) j
  · rfl
  · rfl
  · simp only [complexLayeredShearJacobian,Fin.cases_succ,Fin.cases_zero,Pi.add_apply,
      hA _ (abs_lt.mp (hz 0)),hV _ _ (abs_lt.mp (hz 0))]
  · rfl

theorem complexLayeredShearJacobian_agrees_real
    (A : ℂ → ℂ) (V : Fin 2 → ℂ → ℂ) (c : Fin 2 → ℝ)
    (a : UnitAddCircle → ℝ) (v : UnitAddCircle → Fin 2 → ℝ)
    (hA : ∀ t : ℝ, A t = (a t : ℂ)) (hV : ∀ j (t : ℝ), V j t = (v t j : ℂ))
    (x : Phase) (i j : Fin 3) :
    complexLayeredShearJacobian A V c (complexPhasePoint x) i j =
      (layeredShearMatrix (fun k => c k-v (torusProjection x 0) k/a (torusProjection x 0)) i j : ℂ) := by
  refine Fin.cases ?_ (fun i => ?_) i <;> refine Fin.cases ?_ (fun j => ?_) j
  · exact Complex.ofReal_one.symm
  · exact Complex.ofReal_zero.symm
  · simp only [complexLayeredShearJacobian,layeredShearMatrix,Fin.cases_succ,Fin.cases_zero,
      Complex.ofReal_sub,Complex.ofReal_div,complexPhasePoint,hA,hV,torusProjection]
  · by_cases hij : i = j <;> simp [complexLayeredShearJacobian,layeredShearMatrix,hij]

theorem exists_complexLayeredShearJacobian_entry_cap
    (A : ℂ → ℂ) (V : Fin 2 → ℂ → ℂ) (c : Fin 2 → ℝ) (w ρ : Fin 3 → ℝ)
    (hWidth : ∀ j, ρ j < w j)
    (hA : AnalyticOnNhd ℂ A (opticalStrip (w 0)))
    (hA₀ : ∀ z ∈ opticalStrip (w 0), A z ≠ 0)
    (hV : ∀ j, AnalyticOnNhd ℂ (V j) (opticalStrip (w 0)))
    (hAP : ∀ z ∈ opticalStrip (w 0), ∀ n : ℤ, A (z+(n : ℂ)) = A z)
    (hVP : ∀ j z, z ∈ opticalStrip (w 0) → ∀ n : ℤ, V j (z+(n : ℂ)) = V j z) :
    ∃ K ≥ 0, ∀ z ∈ coordinateStrip ρ, ∀ i j, ‖complexLayeredShearJacobian A V c z i j‖ ≤ K := by
  have hCap (i j : Fin 3) : ∃ K > 0, ∀ z : Fin 3 → ℂ, (∀ k, |(z k).im| ≤ ρ k) →
      ‖complexLayeredShearJacobian A V c z i j‖ ≤ K :=
    exists_norm_le_closed_coordinateStrip _ w ρ hWidth
      (analyticOnNhd_complexLayeredShearJacobian A V c w hA hA₀ hV i j).continuousOn
      (fun z n hz => congrArg (fun M : Matrix (Fin 3) (Fin 3) ℂ => M i j)
        (complexLayeredShearJacobian_lattice_add A V c w hAP hVP z n hz))
  choose K hK hBound using hCap
  refine ⟨∑ i, ∑ j, K i j,Finset.sum_nonneg (fun i _ => Finset.sum_nonneg fun j _ => (hK i j).le),?_⟩
  intro z hz i j
  exact (hBound i j z (fun k => (hz k).le)).trans
    ((Finset.single_le_sum (fun k _ => (hK i k).le) (Finset.mem_univ j)).trans
      (Finset.single_le_sum (fun k _ => Finset.sum_nonneg fun l _ => (hK k l).le) (Finset.mem_univ i)))

end PeriodicAcoustic.Class70
