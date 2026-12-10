import PeriodicAcoustic.Class43FibreSpectralTail
import PeriodicAcoustic.Class43EllipseCounting
import PeriodicAcoustic.Class35Crossing
import PeriodicAcoustic.Class35TransverseFibre

/-! An omitted closed window supplies the exact physical (L^2)
lower bound for every weak solution with an (L^2) right hand side. -/

noncomputable section

open MeasureTheory Set UnitAddTorus
open scoped BigOperators InnerProductSpace

namespace PeriodicAcoustic.Class37

open Class35 Class43
attribute [local instance] circleHaarMeasureSpace

theorem realFibreSpectralShell_eq_bot_of_omitted
    (A : Field) (hA : BoundedField A) {a : ℝ} (ha : 0 < a) (hell : RealElliptic A a)
    (hs : ∀ x i j, A x i j = A x j i) (k : Phase) (lo hi : ℝ)
    (homit : ∀ F ∈ Icc lo hi, ¬ Present A k F) :
    realFibreSpectralShell A hA a ha hell hs k lo hi = ⊥ := by
  let energies := realFibreShellEnergies A hA a ha hell hs k lo hi
  let hEmpty : IsEmpty {F // F ∈ energies} := ⟨fun F => by
    obtain ⟨hF,hp⟩ := (mem_realFibreShellEnergies A hA a ha hell hs k lo hi F.val).mp F.property
    exact homit F.val hF hp⟩
  apply le_antisymm _ bot_le
  rintro _ ⟨v,rfl⟩
  rw [Submodule.mem_bot]
  change (∑ F : {F // F ∈ energies}, (v F : CellL2)) = 0
  exact Finset.sum_of_isEmpty _

/-- The omitted-window estimate on the genuine form domain. -/
theorem realFibre_weak_residual_lower_of_omitted
    (A : Field) (hA : BoundedField A) {a : ℝ} (ha : 0 < a) (hell : RealElliptic A a)
    (hs : ∀ x i j, A x i j = A x j i) (k : Phase) (E : ℝ) {g : ℝ} (hg : 0 < g)
    (homit : ∀ F ∈ Icc (E-g) (E+g), ¬ Present A k F)
    (u : FormVector k) (f : CellL2)
    (hweak : ∀ v : FormVector k, weakForm A v u = inner ℂ v.val (f+(E : ℂ) • u.val)) :
    g*‖u.val‖ ≤ ‖f‖ := by
  have hzero := realFibreSpectralShell_eq_bot_of_omitted A hA ha hell hs k _ _ homit
  have hmem : u.val ∈ (realFibreSpectralShell A hA a ha hell hs k (E-g) (E+g))ᗮ := by
    simp only [hzero,Submodule.bot_orthogonal_eq_top,Submodule.mem_top]
  have hgraph : (u.val,f+(E : ℂ) • u.val) ∈ (realFibreOperator A hA a ha hell k).graph :=
    (realFibreOperator_mem_graph_iff_weak A hA a ha hell k _ _).mpr ⟨u,rfl,hweak⟩
  simpa only [add_sub_cancel_right] using
    realFibreSpectralTail_residual_lower A hA a ha hell hs k E g hg hmem hgraph

/-- The transverse gap controls the physical weak residual for a general
positive transverse matrix. A positive constant axial padding with a
large first nonzero axial energy transfers the estimate to the plane. -/
theorem transverseWeak_residual_lower_of_omitted
    (G : TransverseCell → Fin 2 → Fin 2 → ℝ)
    (hG : ∀ i j, Continuous fun y => G y i j)
    (hGsym : ∀ y i j, G y i j = G y j i)
    (hGpos : ∀ y (x : Fin 2 → ℝ), x ≠ 0 → 0 < ∑ i, ∑ j, G y i j*(x i*x j))
    (b : TransversePhase) (E : ℝ) {g : ℝ} (hg : 0 < g)
    (homit : ∀ F ∈ Icc (E-g) (E+g), ¬ TransverseWeakPresent G b F)
    (u : TransverseFormVector b) (f : TransverseL2)
    (hweak : ∀ v : TransverseFormVector b,
      transverseWeakForm G v u = inner ℂ v.val (f+(E : ℂ) • u.val)) :
    g*‖u.val‖ ≤ ‖f‖ := by
  let d := (2*Real.pi)^2
  have hd : 0 < d := by unfold d; positivity
  let a₀ := (|E+g|+1)/d
  have ha₀ : 0 < a₀ := div_pos (by positivity) hd
  have hbelow : E+g < a₀*d := by
    dsimp only [a₀]
    rw [div_mul_cancel₀ _ hd.ne']
    linarith only [le_abs_self (E+g)]
  have hG₀ (y : TransverseCell) (x : Fin 2 → ℝ) : 0 ≤ ∑ i, ∑ j, G y i j*(x i*x j) := by
    by_cases hx : x = 0
    · simp [hx]
    · exact (hGpos y x hx).le
  let α : Cell → ℝ := fun _ => a₀
  let A := stationaryField α G 0
  let k := linkedPhase b 0 0
  let P := passiveMeanGraph {0} 0
  have hcont := stationaryField_continuous α G 0 continuous_const hG
  let hA := continuous_boundedField hcont
  have hsym := stationaryField_symmetric α G 0 hGsym
  obtain ⟨γ,hγ,hγell⟩ := (positiveField_iff_uniform hcont).mp
    (stationaryField_positive α G 0 (fun _ => ha₀) hGpos)
  have homit₃ (F : ℝ) (hF : F ∈ Icc (E-g) (E+g)) : ¬ Present A k F := by
    intro h
    apply homit F hF
    apply (transversePresent_iff_transverseWeakPresent G hG b F).mp
    exact (stationaryField_present_iff_transverse_below α G b 0 continuous_const (fun _ => ha₀.le) hG
      hGsym hG₀ (fun t => axialSliceThreshold_ge continuous_const ha₀.le (fun _ => le_rfl) t)
      (hF.2.trans_lt hbelow)).mp h
  let u₃ := transverseFormLift b u
  let f₃ := transverseL2Lift f
  let w := (fibreChart k).symm u₃
  have hw : fibreChart k w = u₃ := (fibreChart k).apply_symm_apply u₃
  have hwP : P w = w := (transverseFibreChart_range b w).mpr ⟨u,hw⟩
  have hf₃ : passiveMeanL2 {0} f₃ = f₃ :=
    (passiveMeanL2_eq_self_iff {0} f₃).mpr
      fun n hn => transverseL2Lift_coeff_off_axial_zero f (fun hn' => hn ((passiveMeanMode_axial_iff n).mpr hn'))
  have hweak₃ (v : FormVector k) : weakForm A v u₃ = inner ℂ v.val (f₃+(E : ℂ) • u₃.val) := by
    let z := (fibreChart k).symm v
    have hz : fibreChart k z = v := (fibreChart k).apply_symm_apply v
    have hzP : P (P z) = P z := passiveMeanGraph_idempotent {0} 0 z
    obtain ⟨v₂,hv₂⟩ := (transverseFibreChart_range b (P z)).mp hzP
    have hh : weakForm A (fibreChart k (P z)) (fibreChart k w) =
        inner ℂ (formGraphValue 0 (P z)) (f₃+(E : ℂ) • formGraphValue 0 w) := by
      rw [stationaryField_weakForm_axialZero_eq_transverse α G b 0 hzP hwP,hw,hv₂,transverseWeakForm_lift G hG]
      rw [← chart_value k (P z),hv₂,← chart_value k w,hw]
      change transverseWeakForm G v₂ u =
        inner ℂ (transverseL2Lift v₂.val) (transverseL2Lift f+(E : ℂ) • transverseL2Lift u.val)
      rw [← map_smul,← map_add,transverseL2Lift.inner_map_map]
      exact hweak v₂
    have hp : inner ℂ (P z) (formPencil A hA E k w) =
        inner ℂ (formGraphValue 0 (P z)) f₃ := by
      rw [inner_formPencil_physical]
      change weakForm A (fibreChart k (P z)) (fibreChart k w) -
        (E : ℂ)*inner ℂ (formGraphValue 0 (P z)) (formGraphValue 0 w) = _
      rw [hh,inner_add_right,inner_smul_right,add_sub_cancel_right]
    rw [passiveMeanGraph_inner,← stationaryField_formPencil_axialMean_reduce α G b 0 hGsym hA E w,hwP,
      passiveMeanGraph_value,passiveMeanL2_inner,hf₃,inner_formPencil_physical] at hp
    change weakForm A (fibreChart k z) (fibreChart k w) -
      (E : ℂ)*inner ℂ (formGraphValue 0 z) (formGraphValue 0 w) = _ at hp
    rw [← chart_value k z,← chart_value k w,hz,hw] at hp
    rw [inner_add_right,inner_smul_right]
    exact sub_eq_iff_eq_add.mp hp
  simpa only [u₃,transverseFormLift,f₃,transverseL2Lift.norm_map] using
    realFibre_weak_residual_lower_of_omitted A hA hγ hγell hsym k E hg homit₃ u₃ f₃ hweak₃

end PeriodicAcoustic.Class37
