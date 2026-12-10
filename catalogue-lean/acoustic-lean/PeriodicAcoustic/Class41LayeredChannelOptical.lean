import PeriodicAcoustic.Class41AxialChannelSwap
import PeriodicAcoustic.Class41PhysicalChannelReduction
import PeriodicAcoustic.Class41NormalizedChannelWidth
import PeriodicAcoustic.Class38PaddedTraceTails

/-! An actual eigenspace of the diagonal layered channel supplies a
padded circle state and therefore an energy-dependent optical
free-phase witness. -/

noncomputable section

open Filter MeasureTheory Set UnitAddTorus
open scoped BigOperators ContDiff InnerProductSpace

namespace PeriodicAcoustic.Class41

open Class35 Class37 Class38 Class43

attribute [local instance] circleHaarMeasureSpace

/-- Extract the padded circle equation from a nonzero physical
eigenstate with both frozen Fourier labels. -/
theorem layered_physicalChannel_present_rankOne
    (B F : UnitAddCircle → ℝ) (hB : Continuous B) (hF : Continuous F)
    (d : ℝ) (k : Phase) (m : ℤ) (l : ℝ)
    (u : FormVector k) (huNZ : u.val ≠ 0) (hu0 : u.grad 0 = 0)
    (huChannel : firstChannelL2Projection m u.val = u.val)
    (hEq : ∀ v : FormVector k, weakForm (stationaryField (fun _ => d)
      (layeredTransverseMatrix B 0 F) 0) v u = (l : ℂ)*inner ℂ v.val u.val) :
    let q := 2*Real.pi*(m:ℝ)+k 1
    let V : Cell → ℝ := fun x => q^2*B (x 0)
    ∃ hV : BoundedPotential V,
      PresentWithPotential (rankOneAxialField (fun x => F (x 0))) (potentialOperator V hV)
        (swapAxialLast k) l := by
  dsimp only
  let q := 2*Real.pi*(m:ℝ)+k 1
  let V : Cell → ℝ := fun x => q^2*B (x 2)
  let hV : BoundedPotential V :=
    continuous_boundedPotential (continuous_const.mul (hB.comp (continuous_apply 2)))
  let W : Cell → ℝ := fun x => q^2*B (x 0)
  let hW : BoundedPotential W :=
    continuous_boundedPotential (continuous_const.mul (hB.comp (continuous_apply 0)))
  have hW_eq : V ∘ swapAxialLast = W := by funext x; simp [V,W,Function.comp_apply]
  have hW' : BoundedPotential (V ∘ swapAxialLast) := hW_eq.symm ▸ hW
  have hLast : PresentWithPotential (rankOneLastField (fun x => F (x 2))) (potentialOperator V hV) k l := by
    refine ⟨u,huNZ,fun v => ?_⟩
    exact (layered_physicalChannel_weakForm_split B F hB hF d m v u hu0 huChannel).symm.trans (hEq v)
  have hSwap := presentWithPotential_swapAxialLast_rankOne (fun x : Cell => F (x 2))
    V hV hW' k l hLast
  refine ⟨hW,?_⟩
  have hα_eq : ((fun x : Cell => F (x 2)) ∘ swapAxialLast) = fun x : Cell => F (x 0) := by
    funext x
    simp only [Function.comp_apply,swapAxialLast_two]
  rw [hα_eq] at hSwap
  have hcongr {C D : Cell → ℝ} (hC : BoundedPotential C) (hD : BoundedPotential D)
      (h : C = D) : potentialOperator C hC = potentialOperator D hD := by
    subst D
    rfl
  rwa [hcongr hW' hW hW_eq] at hSwap

private theorem grad_zero_of_axialZero_fixed {k : Phase} (hk : k 0 = 0)
    (u : FormVector k) (hu : axialL2Projection 0 u.val = u.val) : u.grad 0 = 0 := by
  apply mFourierBasis.repr.injective
  apply lp.ext
  funext n
  simp only [mFourierBasis_repr,u.grad_coeff,map_zero,lp.coeFn_zero,Pi.zero_apply]
  by_cases h : n 0 = 0
  · simp [momentum,h,hk]
  · have hn := axialL2Projection_coeff 0 u.val n
    rw [hu,ite_eq_right h] at hn
    rw [hn,mul_zero]

/-- If a padded physical shell has a nonzero channel component, one of
its actual eigenstates has a nonzero component in that channel. The
padding puts it in axial label zero on the whole shell window. -/
theorem exists_layeredPhysicalChannel_eigenstate_of_shell
    (B F : UnitAddCircle → ℝ) (d : ℝ)
    (hG : ∀ i j, Continuous (fun y => layeredTransverseMatrix B 0 F y i j))
    (hGsym : ∀ y i j, layeredTransverseMatrix B 0 F y i j = layeredTransverseMatrix B 0 F y j i)
    (hG₀ : ∀ y (z : TransversePhase), 0 ≤ ∑ i, ∑ j, layeredTransverseMatrix B 0 F y i j*(z i*z j))
    {a₀ : ℝ} (hd : 0 ≤ d) (ha₀ : 0 < a₀)
    (hell : RealElliptic (stationaryField (fun _ => d) (layeredTransverseMatrix B 0 F) 0) a₀)
    (b : TransversePhase) {E L : ℝ} (hhi : E+L < d*(2*Real.pi)^2)
    (m : ℤ) {x : CellL2}
    (hx : x ∈ paddedTransverseRowShell (layeredTransverseMatrix B 0 F) hG hGsym d ha₀ hell b 0 E L 0)
    (hm : firstChannelL2Projection m x ≠ 0) :
    let k := linkedPhase (shiftedTransversePhase b 0 0) 0 0
    ∃ l : ℝ, |l-E| ≤ L ∧ ∃ u : FormVector k, u.val ≠ 0 ∧ u.grad 0 = 0 ∧
      firstChannelL2Projection m u.val = u.val ∧
      ∀ v : FormVector k, weakForm (stationaryField (fun _ => d)
        (layeredTransverseMatrix B 0 F) 0) v u = (l : ℂ)*inner ℂ v.val u.val := by
  classical
  let G := layeredTransverseMatrix B 0 F
  let A := stationaryField (fun _ => d) G 0
  let hA := continuous_boundedField (stationaryField_continuous (fun _ => d) G 0 continuous_const hG)
  let hAs := stationaryField_symmetric (fun _ => d) G 0 hGsym
  let k := linkedPhase (shiftedTransversePhase b 0 0) 0 0
  let Label := {l // l ∈ realFibreShellEnergies A hA a₀ ha₀ hell hAs k (E-L) (E+L)}
  obtain ⟨c,hc⟩ := hx
  change (∑ j : Label, (c j : CellL2)) = x at hc
  have hNonzero : ∃ j : Label, firstChannelL2Projection m (c j : CellL2) ≠ 0 := by
    by_contra! hn
    apply hm
    rw [← hc,map_sum]
    simp only [hn,Finset.sum_const_zero]
  obtain ⟨j,hj⟩ := hNonzero
  let l : ℝ := j.1
  let y : CellL2 := firstChannelL2Projection m (c j : CellL2)
  have hl := (mem_realFibreShellEnergies A hA a₀ ha₀ hell hAs k (E-L) (E+L) l).mp j.2
  have hg : ((c j : CellL2),(l : ℂ) • (c j : CellL2)) ∈ (realFibreOperator A hA a₀ ha₀ hell k).graph :=
    (fibreEigenTest_eq_zero_iff_graph A hA a₀ ha₀ hell l k _).mp (c j).2
  have hgy : (y,(l : ℂ) • y) ∈ (realFibreOperator A hA a₀ ha₀ hell k).graph := by
    simpa only [y,map_smul] using firstChannelL2Projection_mem_graph A hA
      (stationary_layered_passiveInvariant_first B 0 F d) a₀ ha₀ hell k m hg
  have hyKer := (fibreEigenTest_eq_zero_iff_graph A hA a₀ ha₀ hell l k _).mpr hgy
  have hyMem : y ∈ paddedTransverseRowShell G hG hGsym d ha₀ hell b 0 E L 0 :=
    fibreEigenTest_ker_le_realFibreSpectralShell A hA a₀ ha₀ hell hAs k (E-L) (E+L) hl.1 hl.2 hyKer
  have hy0 := paddedTransverseRowShell_axialZero_fixed G hG hGsym hG₀ hd ha₀ hell b 0 hhi 0 hyMem
  obtain ⟨u,hu,hweak⟩ := (realFibreOperator_mem_graph_iff_weak A hA a₀ ha₀ hell k _ _).mp hgy
  refine ⟨l,abs_le.mpr ⟨by linarith only [hl.1.1],by linarith only [hl.1.2]⟩,
    u,hu.symm ▸ hj,grad_zero_of_axialZero_fixed (by simp [k]) u (hu.symm ▸ hy0),?_,?_⟩
  · rw [hu]
    exact firstChannelL2Projection_idempotent _ _
  · intro v
    rw [hweak,inner_smul_right,hu]

/-- Every nonvanishing first-channel component of the actual physical
shell has a folded free-phase witness. The radius is independent of
the physical energy, the frozen channel and the padding. -/
theorem exists_layeredPhysicalShell_freeRadius
    (B F : UnitAddCircle → ℝ) (hB : Continuous B) (hF : Continuous F)
    (hBs : ContDiff ℝ ∞ (fun z : ℝ => B (z : UnitAddCircle)))
    (hFs : ContDiff ℝ ∞ (fun z : ℝ => F (z : UnitAddCircle)))
    {Bmax Flo Fhi L : ℝ}
    (hFlo : 0 < Flo) (hFbounds : ∀ z, Flo ≤ F z ∧ F z ≤ Fhi)
    (hBmaxPos : 0 < Bmax) (hB0 : ∀ z, 0 ≤ B z) (hBmax : ∀ z, B z ≤ Bmax)
    (hL : 0 ≤ L)
    (hG : ∀ i j, Continuous (fun y => layeredTransverseMatrix B 0 F y i j))
    (hGsym : ∀ y i j, layeredTransverseMatrix B 0 F y i j = layeredTransverseMatrix B 0 F y j i)
    (hG₀ : ∀ y (z : TransversePhase), 0 ≤ ∑ i, ∑ j, layeredTransverseMatrix B 0 F y i j*(z i*z j)) :
    ∃ K : ℝ, 0 < K ∧ ∀ E : ℝ, 0 < E → ∀ (b : TransversePhase) (m : ℤ),
      let q := b 0+2*Real.pi*(m:ℝ)
      let e := E*opticalLength (fun z : ℝ => F (z : UnitAddCircle))
        (layeredEnergyWeight (fun z : ℝ => B (z : UnitAddCircle)) (q^2/E))^2
      q^2*Bmax ≤ E/2 →
      ∀ (d : ℝ) (_hd : 0 ≤ d) (a₀ : ℝ) (ha₀ : 0 < a₀)
      (hell : RealElliptic (stationaryField (fun _ => d) (layeredTransverseMatrix B 0 F) 0) a₀),
      E+L < d*(2*Real.pi)^2 →
      ∀ x ∈ paddedTransverseRowShell (layeredTransverseMatrix B 0 F) hG hGsym d ha₀ hell b 0 E L 0,
        firstChannelL2Projection m x ≠ 0 →
        ∃ j : ℤ, |(b 1+2*Real.pi*(j:ℝ))^2-e| ≤ K := by
  let F' (z : ℝ) := F (z : UnitAddCircle)
  let B' (z : ℝ) := B (z : UnitAddCircle)
  have hper (V : UnitAddCircle → ℝ) : Function.Periodic (fun z : ℝ => V (z : UnitAddCircle)) 1 :=
    fun z => by simp only [AddCircle.coe_add,AddCircle.coe_period,add_zero]
  obtain ⟨K,hK,hRadius⟩ := exists_rankOneEnergy_freeRadius F' B' hFs hBs (hper F) (hper B)
    hFlo (fun z => hFbounds _) hBmaxPos (fun z => hB0 _) (fun z => hBmax _) hL
  refine ⟨K,hK,?_⟩
  intro E hE b m
  dsimp only
  intro hq d hd a₀ ha₀ hell hhi x hx hm
  let k := linkedPhase (shiftedTransversePhase b 0 0) 0 0
  obtain ⟨l,hl,u,huNZ,hu0,huChannel,hEq⟩ := exists_layeredPhysicalChannel_eigenstate_of_shell
    B F d hG hGsym hG₀ hd ha₀ hell b hhi m hx hm
  obtain ⟨hV,hRank⟩ := layered_physicalChannel_present_rankOne B F hB hF d k m l u huNZ hu0 huChannel hEq
  let q := b 0+2*Real.pi*(m:ℝ)
  have hShift : shiftedTransversePhase b 0 0 = b := by simp [shiftedTransversePhase_eq_add_smul]
  have hk1 : k 1 = b 0 := by
    change linkedPhase (shiftedTransversePhase b 0 0) 0 0 (0 : Fin 2).succ = b 0
    rw [hShift,linkedPhase,Fin.cases_succ]
    simp
  have hk2 : (swapAxialLast k) 0 = b 1 := by
    rw [swapAxialLast_zero]
    change linkedPhase (shiftedTransversePhase b 0 0) 0 0 (1 : Fin 2).succ = b 1
    rw [hShift,linkedPhase,Fin.cases_succ]
    simp
  have hα : axialProfile F' = fun x => F (x 0) := by
    funext x
    obtain ⟨y,rfl⟩ := torusProjection_quotient.surjective x
    rw [axialProfile_lift F' (hper F)]
    rfl
  have hvfun : axialProfile (fun z => q^2*B' z) =
      fun x : Cell => (2*Real.pi*(m:ℝ)+k 1)^2*B (x 0) := by
    funext x
    obtain ⟨y,rfl⟩ := torusProjection_quotient.surjective x
    have hp : Function.Periodic (fun z => q^2*B' z) 1 := fun z => congrArg (q^2*·) (hper B z)
    rw [axialProfile_lift _ hp]
    simp only [q,B',hk1,torusProjection,add_comm]
  have hV₁ : BoundedPotential (axialProfile (fun z => q^2*B' z)) := hvfun.symm ▸ hV
  have hCong {C D : Cell → ℝ} (hC : BoundedPotential C) (hD : BoundedPotential D)
      (h : C = D) : potentialOperator C hC = potentialOperator D hD := by subst D; rfl
  have hRank' : PresentWithPotential (rankOneAxialField (axialProfile F'))
      (potentialOperator _ hV₁) (swapAxialLast k) l := by
    rw [hα,hCong hV₁ hV hvfun]
    exact hRank
  simpa only [hk2] using hRadius q E hE hq l hl (swapAxialLast k) hV₁ hRank'

end PeriodicAcoustic.Class41
