import PeriodicAcoustic.R068ChiralCoframe
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.Analysis.Calculus.MeanValue

/-! The scalar alternative in the calibrated normal form has a spatially
constant coefficient on a connected chart. -/

noncomputable section

open Set

namespace PeriodicAcoustic.Remark068

def kineticSymbol (V W : LocalPlane → LocalPlane) (w : LocalPhase) : ℝ :=
  linearMomentum V w^2 + linearMomentum W w^2

private theorem canonicalPoisson_add_right {F G H : LocalPhase → ℝ} {w : LocalPhase}
    (hG : DifferentiableAt ℝ G w) (hH : DifferentiableAt ℝ H w) :
    canonicalPoisson F (G+H) w = canonicalPoisson F G w+canonicalPoisson F H w := by
  unfold canonicalPoisson
  rw [fderiv_add hG hH]
  simp only [add_apply]
  ring

private theorem canonicalPoisson_momentum_base {V : LocalPlane → LocalPlane}
    {A : LocalPlane → ℝ} {x p : LocalPlane} (hV : DifferentiableAt ℝ V x)
    (hA : DifferentiableAt ℝ A x) :
    canonicalPoisson (linearMomentum V) (fun w : LocalPhase => A w.1) (x,p) =
      fderiv ℝ A x (V x) := by
  let E := ContinuousLinearMap.fst ℝ LocalPlane LocalPlane
  have hBase (d : LocalPhase) :
      fderiv ℝ (fun w : LocalPhase => A w.1) (x,p) d = fderiv ℝ A x d.1 := by
    have h := hA.hasFDerivAt.comp (x,p) E.hasFDerivAt
    change HasFDerivAt (fun w : LocalPhase => A w.1) _ (x,p) at h
    rw [h.fderiv]
    rfl
  have hExpand : fderiv ℝ A x (V x) =
      (V x).1 * fderiv ℝ A x (1,0) + (V x).2 * fderiv ℝ A x (0,1) := by
    simp only [← smul_eq_mul,← map_smul,← map_add]
    congr 1
    ext <;> simp
  unfold canonicalPoisson
  simp only [linearMomentum_fderiv (w := (x,p)) hV,hBase,map_zero,Prod.fst_zero,
    Prod.snd_zero,zero_mul,mul_zero,zero_add,add_zero,sub_zero,mul_one,hExpand]

private theorem kinetic_bracket_with_base {V W : LocalPlane → LocalPlane}
    {A : LocalPlane → ℝ} {x p : LocalPlane} (hV : DifferentiableAt ℝ V x)
    (hW : DifferentiableAt ℝ W x) (hA : DifferentiableAt ℝ A x) :
    canonicalPoisson (kineticSymbol V W) (fun w : LocalPhase => A w.1) (x,p) =
      2*linearMomentum V (x,p)*fderiv ℝ A x (V x) +
      2*linearMomentum W (x,p)*fderiv ℝ A x (W x) := by
  have hPV := differentiableAt_linearMomentum (w := (x,p)) hV
  have hPW := differentiableAt_linearMomentum (w := (x,p)) hW
  have hV' : DifferentiableAt ℝ (fun z => linearMomentum V z^2) (x,p) := hPV.pow 2
  have hW' : DifferentiableAt ℝ (fun z => linearMomentum W z^2) (x,p) := hPW.pow 2
  rw [canonicalPoisson_swap]
  change -canonicalPoisson (fun w : LocalPhase => A w.1)
    ((fun z => linearMomentum V z^2) + (fun z => linearMomentum W z^2)) (x,p) = _
  rw [canonicalPoisson_add_right hV' hW', canonicalPoisson_sq_right hPV,
    canonicalPoisson_sq_right hPW, canonicalPoisson_swap (fun w : LocalPhase => A w.1),
    canonicalPoisson_swap (fun w : LocalPhase => A w.1),
    canonicalPoisson_momentum_base hV hA, canonicalPoisson_momentum_base hW hA]
  ring

theorem scalar_calibrated_gradient_zero {A : LocalPlane → ℝ}
    {V W : LocalPlane → LocalPlane} {x : LocalPlane}
    (hA : DifferentiableAt ℝ A x) (hV : DifferentiableAt ℝ V x)
    (hW : DifferentiableAt ℝ W x)
    (hPos : ∀ p : LocalPlane, p ≠ 0 → 0 < kineticSymbol V W (x,p))
    (hPoisson : ∀ p : LocalPlane, canonicalPoisson (kineticSymbol V W)
      (fun w => A w.1 * kineticSymbol V W w) (x,p) = 0) :
    fderiv ℝ A x = 0 := by
  have hFrame (p : LocalPlane) (hp : p ≠ 0) :
      linearMomentum V (x,p)*fderiv ℝ A x (V x) +
      linearMomentum W (x,p)*fderiv ℝ A x (W x) = 0 := by
    have h := hPoisson p
    have ha : DifferentiableAt ℝ (fun w : LocalPhase => A w.1) (x,p) := hA.comp _ differentiableAt_fst
    have hq : DifferentiableAt ℝ (kineticSymbol V W) (x,p) :=
      ((differentiableAt_linearMomentum (w := (x,p)) hV).pow 2).add
        ((differentiableAt_linearMomentum (w := (x,p)) hW).pow 2)
    have hself : canonicalPoisson (kineticSymbol V W) (kineticSymbol V W) (x,p) = 0 := by
      linarith only [canonicalPoisson_swap (kineticSymbol V W) (kineticSymbol V W) (x,p)]
    change canonicalPoisson (kineticSymbol V W)
      ((fun w : LocalPhase => A w.1) * kineticSymbol V W) (x,p) = 0 at h
    rw [canonicalPoisson_mul_right ha hq,hself,mul_zero,zero_add,
      kinetic_bracket_with_base hV hW hA] at h
    have h₁ := (mul_eq_zero.mp h).resolve_left (hPos p hp).ne'
    linarith
  let M : LocalPlane →ₗ[ℝ] LocalPlane := {
    toFun := fun p => (linearMomentum V (x,p),linearMomentum W (x,p))
    map_add' := fun p q => by ext <;> simp [linearMomentum] <;> ring
    map_smul' := fun a p => by
      ext
      · change (V x).1 * (a*p.1) + (V x).2 * (a*p.2) =
          a * ((V x).1*p.1+(V x).2*p.2)
        ring
      · change (W x).1 * (a*p.1) + (W x).2 * (a*p.2) =
          a * ((W x).1*p.1+(W x).2*p.2)
        ring }
  have hZero (p : LocalPlane) (hp : M p = 0) : p = 0 := by
    by_contra hn
    have h := hPos p hn
    have h₁ : linearMomentum V (x,p) = 0 := congrArg Prod.fst hp
    have h₂ : linearMomentum W (x,p) = 0 := congrArg Prod.snd hp
    simp [kineticSymbol,h₁,h₂] at h
  have hInj : Function.Injective M := by
    intro p q h
    apply sub_eq_zero.mp
    apply hZero
    rw [map_sub,h,sub_self]
  have hSurj := LinearMap.injective_iff_surjective.mp hInj
  obtain ⟨p,hp⟩ := hSurj (1,0)
  obtain ⟨q,hq⟩ := hSurj (0,1)
  have hDeriv (p : LocalPlane) (h : M p = (1,0) ∨ M p = (0,1)) : p ≠ 0 := by
    intro he
    rw [he,map_zero] at h
    rcases h with h | h
    · exact zero_ne_one (show (0 : ℝ) = 1 from congrArg Prod.fst h)
    · exact zero_ne_one (show (0 : ℝ) = 1 from congrArg Prod.snd h)
  have hV₀ : fderiv ℝ A x (V x) = 0 := by
    have hp₁ : linearMomentum V (x,p) = 1 := congrArg Prod.fst hp
    have hp₂ : linearMomentum W (x,p) = 0 := congrArg Prod.snd hp
    simpa only [hp₁,hp₂,one_mul,zero_mul,add_zero] using hFrame p (hDeriv p (Or.inl hp))
  have hW₀ : fderiv ℝ A x (W x) = 0 := by
    have hq₁ : linearMomentum V (x,q) = 0 := congrArg Prod.fst hq
    have hq₂ : linearMomentum W (x,q) = 1 := congrArg Prod.snd hq
    simpa only [hq₁,hq₂,zero_mul,one_mul,zero_add] using hFrame q (hDeriv q (Or.inr hq))
  apply ContinuousLinearMap.ext
  intro u
  obtain ⟨a,b,rfl⟩ := momentum_frame_spans_of_pos V W x hPos u
  simp [map_add,map_smul,hV₀,hW₀]

theorem scalar_calibrated_coefficient_constant {A : LocalPlane → ℝ}
    {V W : LocalPlane → LocalPlane} {s : Set LocalPlane}
    (hOpen : IsOpen s) (hConn : IsPreconnected s)
    (hA : DifferentiableOn ℝ A s) (hV : DifferentiableOn ℝ V s)
    (hW : DifferentiableOn ℝ W s)
    (hPos : ∀ x ∈ s, ∀ p : LocalPlane, p ≠ 0 → 0 < kineticSymbol V W (x,p))
    (hPoisson : ∀ x ∈ s, ∀ p : LocalPlane, canonicalPoisson (kineticSymbol V W)
      (fun w => A w.1 * kineticSymbol V W w) (x,p) = 0) :
    ∃ c : ℝ, ∀ x ∈ s, A x = c := by
  apply hOpen.exists_is_const_of_fderiv_eq_zero hConn hA
  intro x hx
  have hN := hOpen.mem_nhds hx
  exact scalar_calibrated_gradient_zero ((hA x hx).differentiableAt hN)
    ((hV x hx).differentiableAt hN) ((hW x hx).differentiableAt hN) (hPos x hx) (hPoisson x hx)

end PeriodicAcoustic.Remark068
