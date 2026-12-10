import PeriodicAcoustic.Class41LayeredChannelOptical
import PeriodicAcoustic.Class41EnergyPhaseJoint

/-! The high-energy simultaneous bad-phase estimate for actual physical
layered shells, obtained by a measurable optical free-channel majorant. -/

noncomputable section

open MeasureTheory Set UnitAddTorus
open scoped BigOperators ContDiff ENNReal

namespace PeriodicAcoustic.Class41

open Class35 Class37 Class38 Class43

attribute [local instance] circleHaarMeasureSpace

/-- For all shell windows and all dangerous momentum sets in the
admissible high-energy range, the physical bad phases have area at most
a uniform section width times the unfolded momentum measure. -/
theorem exists_layeredPhysicalHighEnergy_measure_bound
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
    ∃ K : ℝ, 0 < K ∧ ∀ E : ℝ, 0 < E → 4*Fhi*K ≤ E →
      ∀ (J : Set ℝ), MeasurableSet J → (∀ q ∈ J, q^2*Bmax ≤ E/2) →
      ∀ S : Set (ℝ × ℝ),
        (∀ z ∈ S, z.1 ∈ Ioc 0 (2*Real.pi) ∧ z.2 ∈ Ioc 0 (2*Real.pi) ∧
          ∃ m : ℤ, z.1+2*Real.pi*(m:ℝ) ∈ J ∧
            ∃ (d : ℝ) (_hd : 0 ≤ d) (a₀ : ℝ) (ha₀ : 0 < a₀)
              (hell : RealElliptic (stationaryField (fun _ => d) (layeredTransverseMatrix B 0 F) 0) a₀),
              E+L < d*(2*Real.pi)^2 ∧ ∃ x ∈ paddedTransverseRowShell
                (layeredTransverseMatrix B 0 F) hG hGsym d ha₀ hell ![z.1,z.2] 0 E L 0,
                firstChannelL2Projection m x ≠ 0) →
          volume S ≤ ENNReal.ofReal (2*K/Real.sqrt (E/(4*Fhi)))*volume J := by
  obtain ⟨K,hK,hWitness⟩ := exists_layeredPhysicalShell_freeRadius B F hB hF hBs hFs
    hFlo hFbounds hBmaxPos hB0 hBmax hL hG hGsym hG₀
  refine ⟨K,hK,?_⟩
  intro E hE hLarge J hJ hRange S hS
  let F' (z : ℝ) := F (z : UnitAddCircle)
  let B' (z : ℝ) := B (z : UnitAddCircle)
  have hp : 0 < 2*Real.pi := by positivity
  refine (measure_mono ?_).trans
    (volume_folded_layeredEnergyPhaseEnvelope_le F' B' hFs.continuous hBs.continuous
      hFlo (fun z => hFbounds _) (fun z => hB0 _) (fun z => hBmax _) hp hE hK.le hLarge hJ hRange)
  intro z hz
  obtain ⟨h₁,h₂,m,hm,d,hd,a₀,ha₀,hell,hhi,x,hx,hxm⟩ := hS z hz
  obtain ⟨j,hj⟩ := hWitness E hE ![z.1,z.2] m (hRange _ hm) d hd a₀ ha₀ hell hhi x hx hxm
  exact ⟨h₁,h₂,m,hm,h₂,j,hj⟩

/-- Multiplying the optical section bound by the dangerous interval
length gives the uniform reciprocal-winding estimate. -/
theorem opticalWidth_mul_dangerousInterval_le {E Fhi K D N L w : ℝ}
    (hE : 0 < E) (hFhi : 0 < Fhi) (hK : 0 ≤ K) (hD : 0 ≤ D)
    (hN : 0 < N) (hEL : L+1 ≤ E) :
    ENNReal.ofReal (2*K/Real.sqrt (E/(4*Fhi))) *
      volume {q : ℝ | |q+w/2| ≤ D*Real.sqrt (E+L+1)/N} ≤
      ENNReal.ofReal (16*K*D*Real.sqrt Fhi/N) := by
  let δ := D*Real.sqrt (E+L+1)/N
  have hδ : 0 ≤ δ := by dsimp only [δ]; positivity
  have hInterval : {q : ℝ | |q+w/2| ≤ δ} = Icc (-w/2-δ) (-w/2+δ) := by
    ext q
    change |q+w/2| ≤ δ ↔ _ ∧ _
    rw [abs_le]
    constructor <;> intro h <;> constructor <;> linarith only [h.1,h.2]
  have hVol : volume {q : ℝ | |q+w/2| ≤ D*Real.sqrt (E+L+1)/N} = ENNReal.ofReal (2*δ) := by
    change volume {q : ℝ | |q+w/2| ≤ δ} = _
    rw [hInterval,Real.volume_Icc]
    congr 1
    ring
  have hSqrt : Real.sqrt (E/(4*Fhi)) = Real.sqrt E/(2*Real.sqrt Fhi) := by
    rw [Real.sqrt_div hE.le,Real.sqrt_mul (by norm_num : (0:ℝ) ≤ 4)]
    norm_num
  have hUpper : Real.sqrt (E+L+1) ≤ 2*Real.sqrt E := by
    rw [← Real.sqrt_sq (show 0 ≤ 2*Real.sqrt E by positivity)]
    apply Real.sqrt_le_sqrt
    rw [mul_pow,Real.sq_sqrt hE.le]
    linarith
  have hLen : 2*δ ≤ 4*D*Real.sqrt E/N := by
    dsimp only [δ]
    rw [← mul_div_assoc]
    apply div_le_div_of_nonneg_right _ hN.le
    calc
      _ = (2*D)*Real.sqrt (E+L+1) := by ring
      _ ≤ (2*D)*(2*Real.sqrt E) := mul_le_mul_of_nonneg_left hUpper (by positivity)
      _ = _ := by ring
  have hRewrite : (2*K/Real.sqrt (E/(4*Fhi)))*(4*D*Real.sqrt E/N) =
      16*K*D*Real.sqrt Fhi/N := by
    rw [hSqrt]
    field_simp [Real.sqrt_ne_zero'.mpr hE,hN.ne']
    all_goals ring
  rw [hVol,← ENNReal.ofReal_mul (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  rw [← hRewrite]
  exact mul_le_mul_of_nonneg_left hLen (by positivity)

end PeriodicAcoustic.Class41
