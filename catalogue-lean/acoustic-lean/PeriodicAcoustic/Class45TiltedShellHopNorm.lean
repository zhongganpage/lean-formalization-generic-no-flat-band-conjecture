import PeriodicAcoustic.Class45PhysicalTiltedShell
import PeriodicAcoustic.Class38LayeredPhysicalBridgeNorm

/-! Orthogonality of the physical horizontal channels promotes the
compensated pairing estimate to the norm of one full shell-compressed hop. -/

noncomputable section

open MeasureTheory UnitAddTorus Set
open scoped InnerProductSpace BigOperators ContDiff

namespace PeriodicAcoustic.Class45

open Class37 Class38 Class43

attribute [local instance] circleHaarMeasureSpace

private theorem lastCharacter_firstChannel_commute (s m : ℤ) (u : CellL2) :
    firstChannelL2Projection m (characterL2Mul ![0,0,s] u) =
      characterL2Mul ![0,0,s] (firstChannelL2Projection m u) := by
  apply mFourierBasis.repr.injective
  apply lp.ext
  funext n
  rw [mFourierBasis_repr,mFourierBasis_repr,firstChannelL2Projection_coeff,
    characterL2Mul_coeff,characterL2Mul_coeff,firstChannelL2Projection_coeff]
  have he : (n-(![0,0,s] : Index)) 1 = n 1 := by
    change n 1-(0:ℤ) = n 1
    simp
  rw [he]

private theorem splitCharacter (r s : ℤ) (u : CellL2) :
    characterL2Mul ![0,0,s] (characterL2Mul (firstChannelCharacter r) u) =
      characterL2Mul ![0,r,s] u := by
  apply mFourierBasis.repr.injective
  apply lp.ext
  funext n
  rw [mFourierBasis_repr,mFourierBasis_repr,characterL2Mul_coeff,characterL2Mul_coeff,
    characterL2Mul_coeff]
  congr 1
  funext j
  fin_cases j <;> simp [firstChannelCharacter,Matrix.cons_val_two,Matrix.tail_cons,Matrix.head_cons] <;> rfl

private theorem lastSmoothMultiplier_firstChannel_commute
    (e : Cell → ℂ) (he : SmoothPeriodicScalar e)
    (hinv : ∀ x y : Cell, x 2 = y 2 → e x = e y) (m : ℤ) (u : CellL2) :
    firstChannelL2Projection m (smoothL2Mul e he u) =
      smoothL2Mul e he (firstChannelL2Projection m u) := by
  let er (x : Cell) := (e x).re
  let ei (x : Cell) := (e x).im
  let hr := continuous_boundedPotential (Complex.continuous_re.comp he.continuous)
  let hi := continuous_boundedPotential (Complex.continuous_im.comp he.continuous)
  let R := potentialOperator er hr
  let I := potentialOperator ei hi
  have hInv : ∀ (j : Fin 3), j ∈ ({1} : Finset (Fin 3)) → ∀ t : UnitAddCircle,
      ∀ x : Cell, e (x+Pi.single j t) = e x := by
    intro j hj t x
    have hj1 : j = 1 := Finset.mem_singleton.mp hj
    subst j
    apply hinv
    simp
  have hR : PassiveInvariantScalar {1} er := fun j hj t =>
    Filter.Eventually.of_forall (fun x => congrArg Complex.re (hInv j hj t x))
  have hI : PassiveInvariantScalar {1} ei := fun j hj t =>
    Filter.Eventually.of_forall (fun x => congrArg Complex.im (hInv j hj t x))
  have hdecomp (w : CellL2) : smoothL2Mul e he w = R w+Complex.I • I w := by
    apply Lp.ext
    filter_upwards [continuousScalarL2Mul_ae ⟨e,he.continuous⟩ w,
      potentialOperator_ae er hr w,potentialOperator_ae ei hi w,
      Lp.coeFn_add (R w) (Complex.I • I w),Lp.coeFn_smul Complex.I (I w)] with x h₁ h₂ h₃ h₄ h₅
    change continuousScalarL2Mul ⟨e,he.continuous⟩ w x =
      (R w+Complex.I • I w : CellL2) x
    rw [h₁,h₄]
    change e x*w x = R w x+(Complex.I • I w : CellL2) x
    rw [h₅,Pi.smul_apply,h₂,h₃]
    change e x*w x = (↑(e x).re : ℂ)*w x+Complex.I*((↑(e x).im : ℂ)*w x)
    nth_rw 1 [← Complex.re_add_im (e x)]
    ring
  rw [hdecomp,hdecomp,map_add,map_smul,
    firstChannelL2Projection_potential_commute er hr hR,firstChannelL2Projection_potential_commute ei hi hI]

set_option maxHeartbeats 1200000 in
/-- A uniform bound for one full physical shell-compressed hop. Only
channels carrying nonzero source-shell vectors require separation. -/
theorem tiltedLayered_shell_compensatedHop_opNorm_le
    (d : ℝ) (B F : UnitAddCircle → ℝ) (c : ℝ)
    (hA : BoundedField (tiltedLayeredField (fun _ => d) B F c))
    (hA0 : BoundedField (tiltedLayeredField (fun _ => d) B F 0))
    {a a0 : ℝ} (ha : 0 < a) (ha0 : 0 < a0)
    (hell : RealElliptic (tiltedLayeredField (fun _ => d) B F c) a)
    (hell0 : RealElliptic (tiltedLayeredField (fun _ => d) B F 0) a0)
    (hAs : ∀ x i j, tiltedLayeredField (fun _ => d) B F c x i j =
      tiltedLayeredField (fun _ => d) B F c x j i)
    (h e : Cell → ℂ) (hs : SmoothPeriodicScalar h) (he : SmoothPeriodicScalar e)
    (hfrac : ∀ x, (tiltedLayeredField (fun _ => d) B F 0 x 1 1 : ℂ)*h x = e x)
    (hstationary : ∀ (i : Fin 3), i ≠ 2 → ∀ x t, h (x+coordinateShift i t) = h x)
    (hEinv : ∀ x y : Cell, x 2 = y 2 → e x = e y)
    (k : Phase) (r s : ℤ) (E : ℝ) {L ρ : ℝ}
    (hL : 0 ≤ L) (hEL : 0 ≤ E+L) (hρ : 0 < ρ)
    {Hmax Dmax Fmax : ℝ} (hH : ∀ x, ‖h x‖ ≤ Hmax) (hD : ∀ x, ‖scalarMomentum 2 h x‖ ≤ Dmax)
    (hF : ‖fieldEntryCLM (tiltedLayeredField (fun _ => d) B F 0) hA0 2 2‖ ≤ Fmax)
    (hgood : ∀ m : ℤ,
      ρ ≤ |2*Real.pi*(r:ℝ)*(2*(2*Real.pi*(m:ℝ)+k 1)+2*Real.pi*r)| ∨
      ∀ u : CellL2,
        u ∈ realFibreSpectralShell (tiltedLayeredField (fun _ => d) B F c)
          hA a ha hell hAs k (E-L) (E+L) → physicalFirstChannel m u → u = 0) :
    let P := realFibreSpectralShellProjection (tiltedLayeredField (fun _ => d) B F c)
      hA a ha hell hAs k (E-L) (E+L)
    let δ := c*(2*Real.pi*(r:ℝ))+2*Real.pi*s
    ‖P.comp ((smoothL2Mul e he).comp ((characterL2Mul ![0,r,s]).comp P))‖ ≤
      (2*L*Hmax+2*Real.sqrt ((E+L)/a0)*Fmax*(Dmax + |δ| * Hmax))/ρ := by
  dsimp only
  let A := tiltedLayeredField (fun _ => d) B F c
  let W := realFibreSpectralShell A hA a ha hell hAs k (E-L) (E+L)
  let P := realFibreSpectralShellProjection A hA a ha hell hAs k (E-L) (E+L)
  let T := (smoothL2Mul e he).comp (characterL2Mul ![0,0,s])
  let δ := c*(2*Real.pi*(r:ℝ))+2*Real.pi*s
  let C := 2*L*Hmax+2*Real.sqrt ((E+L)/a0)*Fmax*(Dmax + |δ| * Hmax)
  have hH0 : 0 ≤ Hmax := (norm_nonneg _).trans (hH 0)
  have hD0 : 0 ≤ Dmax := (norm_nonneg _).trans (hD 0)
  have hF0 : 0 ≤ Fmax := (norm_nonneg _).trans hF
  have hC : 0 ≤ C := by dsimp only [C]; positivity
  have hinv (i j : Fin 3) : PassiveInvariantScalar {1} (fun x => A x i j) :=
    stationary_layered_passiveInvariant_first
      (fun z => B z+c^2*F z) (fun z => c*F z) F d i j
  have hP (m : ℤ) (u : CellL2) : firstChannelL2Projection m (P u) = P (firstChannelL2Projection m u) :=
    (firstChannelL2Projection_realFibreSpectralShell_commute A hA hinv a ha hell hAs k (E-L) (E+L) m u).symm
  have hT (m : ℤ) (u : CellL2) : firstChannelL2Projection m (T u) = T (firstChannelL2Projection m u) := by
    change firstChannelL2Projection m (smoothL2Mul e he (characterL2Mul ![0,0,s] u)) =
      smoothL2Mul e he (characterL2Mul ![0,0,s] (firstChannelL2Projection m u))
    rw [lastSmoothMultiplier_firstChannel_commute e he hEinv,lastCharacter_firstChannel_commute]
  have hPn : ‖P‖ ≤ 1 := by
    apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
    intro u
    rw [one_mul]
    exact W.norm_starProjection_apply_le u
  have hFactor : P.comp ((smoothL2Mul e he).comp ((characterL2Mul ![0,r,s]).comp P)) =
      P.comp (T.comp ((characterL2Mul (firstChannelCharacter r)).comp P)) := by
    ext1 u
    simp only [T,ContinuousLinearMap.comp_apply,splitCharacter]
  change ‖P.comp ((smoothL2Mul e he).comp ((characterL2Mul ![0,r,s]).comp P))‖ ≤ C/ρ
  rw [hFactor]
  apply opNorm_layeredFirstChannel_sandwich_le P P T r (div_nonneg hC hρ.le) hP hP hT
    (fun u v => W.starProjection_isSymmetric u v) hPn hPn
  intro m u v
  let U := P (firstChannelL2Projection m u)
  let V := P (firstChannelL2Projection (m+r) v)
  have hUs : U ∈ W := W.starProjection_apply_mem _
  have hVs : V ∈ W := W.starProjection_apply_mem _
  have hUc : physicalFirstChannel m U := (firstChannelL2Projection_eq_self_iff _ _).mp (by
    dsimp only [U]
    rw [hP,firstChannelL2Projection_idempotent])
  have hVc : physicalFirstChannel (m+r) V := (firstChannelL2Projection_eq_self_iff _ _).mp (by
    dsimp only [V]
    rw [hP,firstChannelL2Projection_idempotent])
  change ‖inner ℂ V (smoothL2Mul e he
    (characterL2Mul ![0,0,s] (characterL2Mul (firstChannelCharacter r) U)))‖ ≤ (C/ρ)*‖V‖*‖U‖
  rw [splitCharacter]
  rcases hgood m with hsep | hempty
  · have hPair := tiltedLayered_shell_compensatedPairing_norm_le d B F c hA hA0 ha ha0
      hell hell0 hAs h e hs he hfrac hstationary k m r s E hL hEL hUs hVs hUc hVc hH hD hF
    dsimp only at hPair
    calc
      _ ≤ (C*‖V‖*‖U‖)/ρ := (le_div_iff₀ hρ).mpr (by
        rw [mul_comm]
        exact (mul_le_mul_of_nonneg_right hsep (norm_nonneg _)).trans hPair)
      _ = _ := by ring
  · simp only [hempty U hUs hUc,map_zero,inner_zero_right,norm_zero,mul_zero,le_refl]

end PeriodicAcoustic.Class45

