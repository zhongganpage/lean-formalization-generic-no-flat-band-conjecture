import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Order.Filter.AtTopBot.Basic

/-! An eventual assertion in the two-rate filter is equivalent to its
holding on one entire small linear range of integer winding pairs. -/

open Filter Set
open scoped Topology

noncomputable section

namespace PeriodicAcoustic.Class45

private def fastScaleRatio (j : ℕ × ℕ) : ℝ := (j.2:ℝ)/(j.1:ℝ)

/-- The joint filter of a large first scale and a small second-to-first ratio. -/
def twoFastScaleFilter : Filter (ℕ × ℕ) :=
  comap Prod.fst atTop ⊓ comap fastScaleRatio (𝓝 0)

theorem eventually_twoFastScaleFilter_iff (P : ℕ × ℕ → Prop) :
    (∀ᶠ j in twoFastScaleFilter, P j) ↔
      ∃ η > (0:ℝ), ∃ N₀ : ℕ, ∀ N M : ℕ, N₀ ≤ N → (M:ℝ) ≤ η*N → P (N,M) := by
  rw [twoFastScaleFilter,eventually_inf]
  constructor
  · rintro ⟨S,hS,T,hT,hP⟩
    obtain ⟨N₀,hN₀⟩ := eventually_atTop.mp (eventually_comap.mp hS)
    obtain ⟨r,hr,hT₀⟩ := Metric.mem_nhds_iff.mp (eventually_comap.mp hT)
    refine ⟨r/2,by positivity,max 1 N₀,?_⟩
    intro N M hN hM
    have hp : 0 < (N:ℝ) := by exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one ((le_max_left _ _).trans hN))
    have hratio : fastScaleRatio (N,M) ≤ r/2 := (div_le_iff₀ hp).mpr hM
    have hratio₀ : 0 ≤ fastScaleRatio (N,M) := div_nonneg (Nat.cast_nonneg M) hp.le
    have hball : fastScaleRatio (N,M) ∈ Metric.ball (0:ℝ) r := by
      rw [Metric.mem_ball,Real.dist_eq,sub_zero,abs_of_nonneg hratio₀]
      linarith only [hratio,hr]
    exact hP (N,M) ⟨hN₀ N ((le_max_right _ _).trans hN) (N,M) rfl,hT₀ hball (N,M) rfl⟩
  · rintro ⟨η,hη,N₀,hP⟩
    refine ⟨{j | max 1 N₀ ≤ j.1},?_,{j | fastScaleRatio j < η},?_,?_⟩
    · exact eventually_comap.mpr ((eventually_ge_atTop (max 1 N₀)).mono
        fun n hn j hj => by rwa [hj])
    · have hlt : ∀ᶠ q : ℝ in 𝓝 0, q < η := Iio_mem_nhds hη
      exact eventually_comap.mpr (hlt.mono
        fun q hq j hj => by rwa [hj])
    · rintro ⟨N,M⟩ ⟨hN,hM⟩
      have hp : 0 < (N:ℝ) := by exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one ((le_max_left _ _).trans hN))
      exact hP N M ((le_max_right _ _).trans hN) ((div_lt_iff₀ hp).mp hM).le

end PeriodicAcoustic.Class45
