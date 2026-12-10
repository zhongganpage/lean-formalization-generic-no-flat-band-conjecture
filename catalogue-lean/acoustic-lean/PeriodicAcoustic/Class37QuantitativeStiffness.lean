import PeriodicAcoustic.Class37SmoothNoFlat

/-! Quantitative stiffness bounds at imaginary height N+1. -/

noncomputable section

open MeasureTheory Set UnitAddTorus
open scoped BigOperators ContDiff

namespace PeriodicAcoustic.Class37

open Class31 Class35 Class43
attribute [local instance] circleHaarMeasureSpace

/-- The coefficient of the quadratic axial budget at height N+1. -/
def smoothAxialQuadraticBudget (α : Cell → ℝ)
    (hs : SmoothPeriodicScalar (fun x => (α x : ℂ))) : ℝ :=
  ‖(⟨fun x => (α x : ℂ),hs.continuous⟩ : C(Cell,ℂ))‖*(2*Real.pi+1)^2 +
    ‖(⟨scalarMomentum 0 (fun x => (α x : ℂ)),(smooth_scalarMomentum hs 0).continuous⟩ :
      C(Cell,ℂ))‖*(2*Real.pi+1)

/-- The quadratic coefficient for the central perturbation and its
signed Schur correction. -/
def strongTransverseQuadraticConstant (α : Cell → ℝ)
    (hs : SmoothPeriodicScalar (fun x => (α x : ℂ))) (a : ℝ) : ℝ :=
  let K := smoothAxialQuadraticBudget α hs
  K+K^2/(2*Real.pi*a)

theorem smoothAxialSupBudget_height_le_quadratic
    (N : ℕ) (α : Cell → ℝ) (hs : SmoothPeriodicScalar (fun x => (α x : ℂ))) :
    smoothAxialSupBudget N ((((N : ℝ)+1 : ℝ) : ℂ)*Complex.I) α hs ≤
      smoothAxialQuadraticBudget α hs*((N : ℝ)+1)^2 := by
  let n : ℝ := (N : ℝ)+1
  let q : ℝ := 2*Real.pi+1
  let d : ℝ := 2*Real.pi*N+n
  let f : C(Cell,ℂ) := ⟨fun x => (α x : ℂ),hs.continuous⟩
  let f₁ : C(Cell,ℂ) := ⟨scalarMomentum 0 (fun x => (α x : ℂ)),(smooth_scalarMomentum hs 0).continuous⟩
  have hn : 1 ≤ n := le_add_of_nonneg_left (Nat.cast_nonneg _)
  have hn₀ : 0 ≤ n := zero_le_one.trans hn
  have hd₀ : 0 ≤ d := by dsimp [d]; positivity
  have hd : d ≤ q*n := by
    have hN : (N : ℝ) ≤ n := le_add_of_nonneg_right zero_le_one
    calc
      d ≤ 2*Real.pi*n+n := add_le_add
        (mul_le_mul_of_nonneg_left hN (show 0 ≤ 2*Real.pi by positivity)) le_rfl
      _ = q*n := by dsimp only [q]; ring
  have hq₀ : 0 ≤ q := by dsimp [q]; positivity
  have hNsq : n ≤ n^2 := by
    simpa only [one_mul,pow_two] using mul_le_mul_of_nonneg_right hn hn₀
  unfold smoothAxialSupBudget
  rw [norm_mul,Complex.norm_I,mul_one,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hn₀]
  change ‖f‖*d^2+‖f₁‖*d ≤ _
  calc
    _ ≤ ‖f‖*(q*n)^2+‖f₁‖*(q*n) :=
      add_le_add (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hd₀ hd 2) (norm_nonneg _))
        (mul_le_mul_of_nonneg_left hd (norm_nonneg _))
    _ ≤ ‖f‖*(q*n)^2+‖f₁‖*(q*n^2) :=
      add_le_add le_rfl (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hNsq hq₀) (norm_nonneg _))
    _ = _ := by
      change _ = (‖f‖*q^2+‖f₁‖*q)*n^2
      ring

theorem smoothAxialSchur_height_le_quadratic
    (N : ℕ) (α : Cell → ℝ) (hs : SmoothPeriodicScalar (fun x => (α x : ℂ))) {a : ℝ} (ha : 0 < a) :
    let s : ℂ := (((N : ℝ)+1 : ℝ) : ℂ)*Complex.I
    let B := smoothAxialSupBudget N s α hs
    B+B^2/(a*((N : ℝ)+1)*(2*Real.pi*((N : ℝ)+1))) ≤
      strongTransverseQuadraticConstant α hs a*((N : ℝ)+1)^2 := by
  let n : ℝ := (N : ℝ)+1
  let B := smoothAxialSupBudget N ((n : ℂ)*Complex.I) α hs
  let K := smoothAxialQuadraticBudget α hs
  let d := 2*Real.pi*a
  have hn : 0 < n := by dsimp [n]; positivity
  have hd : 0 < d := by dsimp [d]; positivity
  have hB : 0 ≤ B := by dsimp [B,smoothAxialSupBudget]; positivity
  have hBk : B ≤ K*n^2 := smoothAxialSupBudget_height_le_quadratic N α hs
  have hκ : a*n*(2*Real.pi*n) = d*n^2 := by dsimp only [d]; ring
  change B+B^2/(a*n*(2*Real.pi*n)) ≤ (K+K^2/d)*n^2
  rw [hκ]
  calc
    _ ≤ K*n^2+(K*n^2)^2/(d*n^2) :=
      add_le_add hBk (div_le_div_of_nonneg_right (pow_le_pow_left₀ hB hBk 2) (by positivity))
    _ = _ := by field_simp [hn.ne',hd.ne']

/-- A quantitative all-energy threshold uniform in the entire closed
slope. The actual central radius at the supplied cutoff may be used. -/
theorem closedSlopeField_allEnergy_of_smooth_quadratic_stiffness
    (α : Cell → ℝ) (hs : SmoothPeriodicScalar (fun x => (α x : ℂ)))
    {a A₀ A₄ : ℝ} (ha : 0 < a) (hfloor : ∀ x : Cell, a ≤ α x)
    (hA₀ : 0 ≤ A₀) (hA₄ : 0 ≤ A₄) (h₀ : ∀ x : Cell, |α x| ≤ A₀)
    (h₄ : ∀ x : Cell, ‖((scalarMomentum 0)^[4] (fun y => (α y : ℂ))) x‖ ≤ A₄)
    (G : TransverseCell → Fin 2 → Fin 2 → ℝ)
    (hG : ∀ i j, Continuous fun y => G y i j)
    (hGsym : ∀ y i j, G y i j = G y j i)
    (hGpos : ∀ y (z : Fin 2 → ℝ), z ≠ 0 → 0 < ∑ i, ∑ j, G y i j*(z i*z j))
    (N : ℕ) (hN : let e := axialDerivativeEnvelope A₀ A₄
      axialSameSignError N e + (∑' j, axialOuterCrossEnvelope N e j) ≤ a)
    {g : ℝ} (hg : 0 < g)
    (hcenter : ∀ (c : TransversePhase) (E : ℝ), ∃ b, CentralReferenceWeakGap G hG N b c E g) :
    ∀ R > strongTransverseQuadraticConstant α hs a*((N : ℝ)+1)^2/g,
      ∀ (c : TransversePhase) (ψ : Cell → ℝ),
        TransverseFunction ψ → ContDiff ℝ ∞ (ψ ∘ torusProjection) → ∀ E : ℝ,
          ¬ Flat (closedSlopeField α (scaleTransverseTensor G R) c ψ) E := by
  let n : ℝ := (N : ℝ)+1
  let κ := a*n*(2*Real.pi*n)
  let s : ℂ := (n : ℂ)*Complex.I
  have hκ : 0 < κ := by dsimp [κ,n]; positivity
  have hS (u : formGraph 0) (hu : axialBandGraphProjection N u = 0) :
      axialBandGraphProjection N (outerAxialSign u) = 0 ∧
        ‖formGraphValue 0 (outerAxialSign u)‖ ≤ ‖formGraphValue 0 u‖ :=
    ⟨outerAxialSign_preserves_outer hu,(outerAxialSign_value_norm hu).le⟩
  have houter (ψ : Cell → ℝ) (hp : TransverseFunction ψ) (hψ : ContDiff ℝ ∞ (ψ ∘ torusProjection)) :
      UniformLinkedOuterGap (transportedAxialProfile α ψ) (transportedAxialProfile_continuous α ψ hs hψ)
        G hG N s κ outerAxialSign :=
    uniformLinkedOuterGap_of_axial_derivative_budget α hs ha hfloor hA₀ hA₄ h₀ h₄ G hG hGsym N
      (τ := n) (le_add_of_nonneg_left (Nat.cast_nonneg _)) le_rfl hN ψ hp hψ
  intro R hR
  exact closedSlopeField_allEnergy_of_strongTransverse α hs (fun x => ha.trans_le (hfloor x))
    G hG hGsym hGpos N s outerAxialSign hg hκ hcenter hS houter R
    ((div_le_div_of_nonneg_right (smoothAxialSchur_height_le_quadratic N α hs ha) hg.le).trans_lt hR)

/-- With a constant transverse matrix, the sufficient stiffness is
cubic in the number of retained axial labels. -/
theorem closedSlopeField_allEnergy_of_smooth_cubic_stiffness_constantTransverse
    (α : Cell → ℝ) (hs : SmoothPeriodicScalar (fun x => (α x : ℂ)))
    {a A₀ A₄ : ℝ} (ha : 0 < a) (hfloor : ∀ x : Cell, a ≤ α x)
    (hA₀ : 0 ≤ A₀) (hA₄ : 0 ≤ A₄) (h₀ : ∀ x : Cell, |α x| ≤ A₀)
    (h₄ : ∀ x : Cell, ‖((scalarMomentum 0)^[4] (fun y => (α y : ℂ))) x‖ ≤ A₄)
    (C : Matrix (Fin 2) (Fin 2) ℝ) (hC : ∀ i j, C i j = C j i)
    {aT : ℝ} (haT : 0 < aT)
    (hell : ∀ x : TransversePhase, aT*(x 0^2+x 1^2) ≤ transverseQuadratic C x)
    (N : ℕ) (hN : let e := axialDerivativeEnvelope A₀ A₄
      axialSameSignError N e + (∑' j, axialOuterCrossEnvelope N e j) ≤ a) :
    ∀ R > (2*strongTransverseQuadraticConstant α hs a/(Real.pi*Real.sqrt C.det))*((N : ℝ)+1)^3,
      ∀ (c : TransversePhase) (ψ : Cell → ℝ),
        TransverseFunction ψ → ContDiff ℝ ∞ (ψ ∘ torusProjection) → ∀ E : ℝ,
          ¬ Flat (closedSlopeField α (scaleTransverseTensor (fun _ => C) R) c ψ) E := by
  have hdet := (transverseQuadratic_floor_diagonal_det_pos C hC haT hell).2
  have hg := constantTransverseCentralRadius_pos N C hdet
  have hcenter (c : TransversePhase) (E : ℝ) : ∃ b,
      CentralReferenceWeakGap (fun _ => C) (fun _ _ => continuous_const)
        N b c E (constantTransverseCentralRadius N C) := by
    obtain ⟨b,_,hb⟩ := exists_constantTransverse_centralReferenceWeakGap N C hC haT hell c E
    exact ⟨b,hb⟩
  have heq : strongTransverseQuadraticConstant α hs a*((N : ℝ)+1)^2/constantTransverseCentralRadius N C =
      (2*strongTransverseQuadraticConstant α hs a/(Real.pi*Real.sqrt C.det))*((N : ℝ)+1)^3 := by
    rw [constantTransverseCentralRadius,centralAxialCount_eq,div_div_eq_mul_div]
    push_cast
    ring
  rw [← heq]
  exact closedSlopeField_allEnergy_of_smooth_quadratic_stiffness α hs ha hfloor hA₀ hA₄ h₀ h₄
    (fun _ => C) (fun _ _ => continuous_const) (fun _ => hC) (constantTransverse_pointwisePositive C haT hell)
    N hN hg hcenter

/-- A transverse phase panel of radius gamma/(N+1)^2 gives a quartic
stiffness bound, as in the quantitative layered argument. -/
theorem closedSlopeField_allEnergy_of_smooth_quartic_stiffness
    (α : Cell → ℝ) (hs : SmoothPeriodicScalar (fun x => (α x : ℂ)))
    {a A₀ A₄ : ℝ} (ha : 0 < a) (hfloor : ∀ x : Cell, a ≤ α x)
    (hA₀ : 0 ≤ A₀) (hA₄ : 0 ≤ A₄) (h₀ : ∀ x : Cell, |α x| ≤ A₀)
    (h₄ : ∀ x : Cell, ‖((scalarMomentum 0)^[4] (fun y => (α y : ℂ))) x‖ ≤ A₄)
    (G : TransverseCell → Fin 2 → Fin 2 → ℝ)
    (hG : ∀ i j, Continuous fun y => G y i j)
    (hGsym : ∀ y i j, G y i j = G y j i)
    (hGpos : ∀ y (z : Fin 2 → ℝ), z ≠ 0 → 0 < ∑ i, ∑ j, G y i j*(z i*z j))
    (N : ℕ) (hN : let e := axialDerivativeEnvelope A₀ A₄
      axialSameSignError N e + (∑' j, axialOuterCrossEnvelope N e j) ≤ a)
    {γ : ℝ} (hγ : 0 < γ)
    (hcenter : ∀ (c : TransversePhase) (E : ℝ),
      ∃ b, CentralReferenceWeakGap G hG N b c E (γ/((N : ℝ)+1)^2)) :
    ∀ R > (strongTransverseQuadraticConstant α hs a/γ)*((N : ℝ)+1)^4,
      ∀ (c : TransversePhase) (ψ : Cell → ℝ),
        TransverseFunction ψ → ContDiff ℝ ∞ (ψ ∘ torusProjection) → ∀ E : ℝ,
          ¬ Flat (closedSlopeField α (scaleTransverseTensor G R) c ψ) E := by
  have hn : 0 < (N : ℝ)+1 := by positivity
  have hg : 0 < γ/((N : ℝ)+1)^2 := div_pos hγ (sq_pos_of_pos hn)
  have heq : strongTransverseQuadraticConstant α hs a*((N : ℝ)+1)^2/(γ/((N : ℝ)+1)^2) =
      (strongTransverseQuadraticConstant α hs a/γ)*((N : ℝ)+1)^4 := by
    rw [div_div_eq_mul_div]
    ring
  rw [← heq]
  exact closedSlopeField_allEnergy_of_smooth_quadratic_stiffness α hs ha hfloor hA₀ hA₄ h₀ h₄
    G hG hGsym hGpos N hN hg hcenter

end PeriodicAcoustic.Class37
