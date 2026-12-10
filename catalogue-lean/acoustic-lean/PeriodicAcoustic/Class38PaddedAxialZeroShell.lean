import PeriodicAcoustic.Class38AxialRowShellTail
import PeriodicAcoustic.Class43StationaryBottom

/-! The padded physical spectral shell lies in axial label zero when its
upper endpoint is below the first nonzero axial energy. -/

noncomputable section

open Set MeasureTheory UnitAddTorus
open scoped BigOperators InnerProductSpace

namespace PeriodicAcoustic.Class38

open Class35 Class43
attribute [local instance] circleHaarMeasureSpace

/-- A stationary eigenstate below a uniform slice floor is itself axially
constant. This is a statement about each state, including degenerate eigenspaces. -/
theorem stationaryField_eigenstate_axialMean_fixed_below
    (α : Cell → ℝ) (G : TransverseCell → Fin 2 → Fin 2 → ℝ) (b c : TransversePhase)
    (hα : Continuous α) (hα₀ : ∀ x, 0 ≤ α x)
    (hG : ∀ i j, Continuous fun y => G y i j)
    (hGsym : ∀ y i j, G y i j = G y j i)
    (hG₀ : ∀ y (z : TransversePhase), 0 ≤ ∑ i, ∑ j, G y i j*(z i*z j))
    {E d : ℝ} (hfloor : ∀ t, d ≤ axialSliceThreshold α t) (hE : E < d)
    (u : FormVector (linkedPhase b c 0))
    (hweak : ∀ v : FormVector (linkedPhase b c 0),
      weakForm (stationaryField α G c) v u = inner ℂ v.val ((E : ℂ) • u.val)) :
    passiveMeanL2 {0} u.val = u.val := by
  let k := linkedPhase b c 0
  let A := stationaryField α G c
  let hA := continuous_boundedField (stationaryField_continuous α G c hα hG)
  let P := passiveMeanGraph {0} 0
  let v := (fibreChart k).symm u
  have hv : fibreChart k v = u := (fibreChart k).apply_symm_apply u
  let T := formPencil A hA E k
  have hTv : T v = 0 := by
    apply (inner_self_eq_zero (𝕜 := ℂ)).mp
    rw [inner_formPencil_physical]
    change weakForm A (fibreChart k (T v)) (fibreChart k v) -
      (E : ℂ)*inner ℂ (formGraphValue 0 (T v)) (formGraphValue 0 v) = 0
    rw [← chart_value k (T v),← chart_value k v,hv,hweak,inner_smul_right,sub_self]
  let w := v-P v
  have hwP : P w = 0 := by
    rw [show w = v-P v from rfl,map_sub,passiveMeanGraph_idempotent,sub_self]
  have hwT : T w = 0 := by
    rw [show w = v-P v from rfl,map_sub]
    change T v - formPencil A hA E k (passiveMeanGraph {0} 0 v) = 0
    rw [stationaryField_formPencil_axialMean_reduce α G b c hGsym hA E,hTv,map_zero,sub_self]
  have hw : w = 0 := by
    by_contra hn
    have hval : formGraphValue 0 w ≠ 0 := fun h => hn (formGraph_zero_of_value_zero 0 w h)
    let z := fibreChart k w
    have hzP : passiveMeanL2 {0} z.val = 0 := by
      rw [show z.val = formGraphValue 0 w from chart_value k w,← passiveMeanGraph_value,hwP,map_zero]
    have hlow := stationaryField_weakForm_axialMeanZero_floor α G b c hα hα₀ hG hG₀ hfloor z hzP
    have hform := inner_formPencil_physical A hA E k w w
    change inner ℂ w (T w) = weakForm A z z -
      (E : ℂ)*inner ℂ (formGraphValue 0 w) (formGraphValue 0 w) at hform
    rw [hwT,inner_zero_right] at hform
    have heq := congrArg Complex.re (sub_eq_zero.mp hform.symm)
    rw [inner_self_eq_norm_sq_to_K] at heq
    have heq' : (weakForm A z z).re = E*‖z.val‖^2 := by
      rw [chart_value]
      change (weakForm A z z).re =
        ((E : ℂ)*(‖formGraphValue 0 w‖ : ℂ)^2).re at heq
      rwa [← Complex.ofReal_pow,← Complex.ofReal_mul,Complex.ofReal_re] at heq
    rw [heq'] at hlow
    have hz : 0 < ‖z.val‖^2 := by rw [chart_value]; exact sq_pos_of_pos (norm_pos_iff.mpr hval)
    exact (not_le_of_gt (mul_lt_mul_of_pos_right hE hz)) hlow
  have hp : P v = v := (sub_eq_zero.mp hw).symm
  rw [← hv,chart_value,← passiveMeanGraph_value,hp]

/-- Padding puts every vector of the physical finite spectral shell on the
zero axial row. The padding may be chosen separately for each energy window. -/
theorem paddedSpectralShell_axialMean_fixed
    (G : TransverseCell → Fin 2 → Fin 2 → ℝ) (b : TransversePhase)
    (hG : ∀ i j, Continuous fun y => G y i j)
    (hGsym : ∀ y i j, G y i j = G y j i)
    (hG₀ : ∀ y (z : TransversePhase), 0 ≤ ∑ i, ∑ j, G y i j*(z i*z j))
    {a a₀ : ℝ} (ha : 0 ≤ a) (ha₀ : 0 < a₀)
    (hell : RealElliptic (stationaryField (fun _ => a) G 0) a₀)
    (lo hi : ℝ) (hhi : hi < a*(2*Real.pi)^2) :
    let A := stationaryField (fun _ => a) G 0
    let hA := continuous_boundedField (stationaryField_continuous (fun _ => a) G 0 continuous_const hG)
    let k := linkedPhase b 0 0
    let W := realFibreSpectralShell A hA a₀ ha₀ hell (stationaryField_symmetric (fun _ => a) G 0 hGsym) k lo hi
    ∀ x ∈ W, passiveMeanL2 {0} x = x := by
  dsimp only
  let A := stationaryField (fun _ => a) G 0
  let hA := continuous_boundedField (stationaryField_continuous (fun _ => a) G 0 continuous_const hG)
  let k := linkedPhase b 0 0
  let hsym := stationaryField_symmetric (fun _ => a) G 0 hGsym
  rintro _ ⟨u,rfl⟩
  change passiveMeanL2 {0} (∑ i, (u i : CellL2)) = _
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro i _
  have hg := (fibreEigenTest_eq_zero_iff_graph A hA a₀ ha₀ hell i.val k (u i : CellL2)).mp (u i).property
  obtain ⟨v,hv,hweak⟩ := (realFibreOperator_mem_graph_iff_weak A hA a₀ ha₀ hell k _ _).mp hg
  have hb := ((mem_realFibreShellEnergies A hA a₀ ha₀ hell hsym k lo hi i.val).mp i.property).1.2
  rw [← hv]
  exact stationaryField_eigenstate_axialMean_fixed_below (fun _ => a) G b 0 continuous_const (fun _ => ha)
    hG hGsym hG₀ (axialSliceThreshold_ge continuous_const ha (fun _ => le_rfl))
    (hb.trans_lt hhi) v (fun w => by rw [hweak,hv])

end PeriodicAcoustic.Class38
