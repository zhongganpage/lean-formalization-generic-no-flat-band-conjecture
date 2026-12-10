import PeriodicAcoustic.Class70StretchedPrincipalReal

/-! The complex stretched principal tensor restricts to the exact
normalized physical field, including the mixed layered drift. -/

noncomputable section

open UnitAddTorus Set Matrix

namespace PeriodicAcoustic.Class70

def complexNormalizedLayeredReference
    (A : ℂ → ℂ) (V : Fin 2 → ℂ → ℂ) (G : ℂ → Fin 2 → Fin 2 → ℂ)
    (c : Fin 2 → ℝ) (z : Fin 3 → ℂ) (i j : Fin 3) : ℂ :=
  Fin.cases (Fin.cases 1 (fun k => (c k : ℂ))) (fun k => Fin.cases (c k : ℂ)
    (fun l => (G (z 0) k l - V k (z 0)*V l (z 0)/A (z 0))/A (z 0)+(c k : ℂ)*(c l : ℂ))) i j

theorem analyticOnNhd_complexNormalizedLayeredReference
    (A : ℂ → ℂ) (V : Fin 2 → ℂ → ℂ) (G : ℂ → Fin 2 → Fin 2 → ℂ)
    (c : Fin 2 → ℝ) (w : Fin 3 → ℝ)
    (hA : AnalyticOnNhd ℂ A {z | |z.im| < w 0})
    (hA₀ : ∀ z : ℂ, |z.im| < w 0 → A z ≠ 0)
    (hV : ∀ j, AnalyticOnNhd ℂ (V j) {z | |z.im| < w 0})
    (hG : ∀ i j, AnalyticOnNhd ℂ (fun z => G z i j) {z | |z.im| < w 0})
    (i j : Fin 3) :
    AnalyticOnNhd ℂ (fun z => complexNormalizedLayeredReference A V G c z i j) (coordinateStrip w) := by
  intro z hz
  refine Fin.cases ?_ (fun i => ?_) i <;> refine Fin.cases ?_ (fun j => ?_) j
  · exact analyticAt_const
  · exact analyticAt_const
  · exact analyticAt_const
  · have hCoord : AnalyticAt ℂ (fun y : Fin 3 → ℂ => y 0) z :=
      (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 3 => ℂ) (0 : Fin 3)).analyticAt z
    have ha : AnalyticAt ℂ (fun y : Fin 3 → ℂ => A (y 0)) z := (hA _ (hz 0)).comp (f := fun y : Fin 3 → ℂ => y 0) (x := z) hCoord
    have hv (k : Fin 2) : AnalyticAt ℂ (fun y : Fin 3 → ℂ => V k (y 0)) z :=
      (hV k _ (hz 0)).comp (f := fun y : Fin 3 → ℂ => y 0) (x := z) hCoord
    have hg : AnalyticAt ℂ (fun y : Fin 3 → ℂ => G (y 0) i j) z := (hG i j _ (hz 0)).comp (f := fun y : Fin 3 → ℂ => y 0) (x := z) hCoord
    exact ((hg.sub (((hv i).mul (hv j)).div ha (hA₀ _ (hz 0)))).div ha (hA₀ _ (hz 0))).add
      analyticAt_const

theorem complexNormalizedLayeredReference_lattice_add
    (A : ℂ → ℂ) (V : Fin 2 → ℂ → ℂ) (G : ℂ → Fin 2 → Fin 2 → ℂ)
    (c : Fin 2 → ℝ) (w : Fin 3 → ℝ)
    (hA : ∀ z : ℂ, |z.im| < w 0 → ∀ n : ℤ, A (z+(n : ℂ)) = A z)
    (hV : ∀ j (z : ℂ), |z.im| < w 0 → ∀ n : ℤ, V j (z+(n : ℂ)) = V j z)
    (hG : ∀ (z : ℂ), |z.im| < w 0 → ∀ n : ℤ, G (z+(n : ℂ)) = G z)
    (z : Fin 3 → ℂ) (n : Fin 3 → ℤ) (hz : z ∈ coordinateStrip w) :
    complexNormalizedLayeredReference A V G c (z+(fun k => (n k : ℂ))) =
      complexNormalizedLayeredReference A V G c z := by
  funext i j
  refine Fin.cases ?_ (fun i => ?_) i <;> refine Fin.cases ?_ (fun j => ?_) j
  · rfl
  · rfl
  · rfl
  · simp only [complexNormalizedLayeredReference,Fin.cases_succ,Pi.add_apply,
      hA _ (hz 0),hV _ _ (hz 0),hG _ (hz 0)]

theorem complexNormalizedLayeredReference_agrees_real
    (A : ℂ → ℂ) (V : Fin 2 → ℂ → ℂ) (G : ℂ → Fin 2 → Fin 2 → ℂ)
    (a : UnitAddCircle → ℝ) (v : UnitAddCircle → Fin 2 → ℝ)
    (g : UnitAddCircle → Fin 2 → Fin 2 → ℝ) (c : Fin 2 → ℝ)
    (hA : ∀ t : ℝ, A t = (a t : ℂ)) (hV : ∀ j (t : ℝ), V j t = (v t j : ℂ))
    (hG : ∀ (t : ℝ) i j, G t i j = (g t i j : ℂ))
    (x : Phase) (i j : Fin 3) :
    complexNormalizedLayeredReference A V G c (complexPhasePoint x) i j =
      (normalizedLayeredReference a v g c (torusProjection x) i j : ℂ) := by
  refine Fin.cases ?_ (fun i => ?_) i <;> refine Fin.cases ?_ (fun j => ?_) j
  · exact Complex.ofReal_one.symm
  · rfl
  · rfl
  · simp only [complexNormalizedLayeredReference,normalizedLayeredReference,layeredBlock,
      Fin.cases_succ,Complex.ofReal_add,Complex.ofReal_mul,transverseSchurShape,Complex.ofReal_sub,
      Complex.ofReal_div,complexPhasePoint,hA,hV,hG,torusProjection]

def complexStretchedNormalizedField
    (d : ℝ) (B R : (Fin 3 → ℂ) → Matrix (Fin 3) (Fin 3) ℂ)
    (z : Fin 3 → ℂ) (i j : Fin 3) : ℂ :=
  let s : Fin 3 → ℂ := Fin.cases 1 (fun _ : Fin 2 => (d : ℂ))
  s i*(B z i j+R z i j)*s j

theorem analyticOnNhd_complexStretchedNormalizedField
    (d : ℝ) (B R : (Fin 3 → ℂ) → Matrix (Fin 3) (Fin 3) ℂ) (w : Fin 3 → ℝ)
    (hB : ∀ i j, AnalyticOnNhd ℂ (fun z => B z i j) (coordinateStrip w))
    (hR : ∀ i j, AnalyticOnNhd ℂ (fun z => R z i j) (coordinateStrip w))
    (i j : Fin 3) :
    AnalyticOnNhd ℂ (fun z => complexStretchedNormalizedField d B R z i j) (coordinateStrip w) :=
  fun z hz => (analyticAt_const.mul ((hB i j z hz).add (hR i j z hz))).mul analyticAt_const

theorem complexStretchedNormalizedField_agrees_real
    (d ν : ℝ) (B U : (Fin 3 → ℂ) → Matrix (Fin 3) (Fin 3) ℂ)
    (α : Cell → ℝ) (a : UnitAddCircle → ℝ) (v : UnitAddCircle → Fin 2 → ℝ)
    (g : UnitAddCircle → Fin 2 → Fin 2 → ℝ) (ψ : Fin 2 → UnitAddCircle → ℝ)
    (c : Fin 2 → ℝ) (R : Field)
    (ha : ∀ t, a t ≠ 0) (hα : ∀ x, α x+ν ≠ 0)
    (hSlope : ∀ (j : Fin 2) (y : Cell),
      realCoordinateDeriv 0 (fun z : Cell => ψ j (z 0)) y = c j-v (y 0) j/a (y 0))
    (hB : ∀ x : Phase, ∀ i j, B (complexPhasePoint x) i j =
      (normalizedLayeredReference a v g c (torusProjection x) i j : ℂ))
    (hU : ∀ x : Phase, ∀ i j, U (complexPhasePoint x) i j =
      (normalizedLayeredCorrection α a v ψ c d ν R (torusProjection x) i j : ℂ))
    (x : Phase) (i j : Fin 3) :
    complexStretchedNormalizedField d B U (complexPhasePoint x) i j =
      (stretchedLayeredNormalizedField α ψ d ν (stretchedLayeredMatchedField α a v g d ν R)
        (torusProjection x) i j : ℂ) := by
  have h := congrArg (fun M : Matrix (Fin 3) (Fin 3) ℝ => M i j)
    (stretchedLayeredNormalizedField_eq_reference_add α a v g ψ c d ν R ha hα hSlope
      (torusProjection x))
  let s : Fin 3 → ℝ := Fin.cases 1 (fun _ : Fin 2 => d)
  have hs (k : Fin 3) : Fin.cases 1 (fun _ : Fin 2 => (d : ℂ)) k = (s k : ℂ) := by
    refine Fin.cases ?_ (fun _ => ?_) k
    · exact Complex.ofReal_one.symm
    · rfl
  have he :
      stretchedLayeredNormalizedField α ψ d ν (stretchedLayeredMatchedField α a v g d ν R)
        (torusProjection x) i j =
      s i*(normalizedLayeredReference a v g c (torusProjection x) i j+
        normalizedLayeredCorrection α a v ψ c d ν R (torusProjection x) i j)*s j := by
    simpa only [Matrix.of_apply,transverseStretch,Matrix.diagonal_mul,Matrix.mul_diagonal,
      Matrix.add_apply,s,normalizedLayeredReference,normalizedLayeredCorrection] using h
  rw [he]
  simp only [complexStretchedNormalizedField,hs,hB,hU,Complex.ofReal_mul,Complex.ofReal_add]

end PeriodicAcoustic.Class70
