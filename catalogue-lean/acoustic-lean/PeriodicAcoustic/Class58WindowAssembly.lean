import PeriodicAcoustic.Class52WindowAssembly
import PeriodicAcoustic.Class52IntervalPanelInertia
import PeriodicAcoustic.Class52IntervalKernelPanels
import PeriodicAcoustic.Class54WideEndpointReplay
import PeriodicAcoustic.Class58CachedEndpointReplay

/-! Literal arithmetic checks for the entire connected real-fibre window. -/

noncomputable section

namespace PeriodicAcoustic.Class58

open Set

def EarlierWindowChecks : Prop :=
  (∀ i : Fin 14,
    Class52.IntervalReplay.Kernel.panelAccepted (Class52.windowRow i) false = true ∧
    Class52.IntervalReplay.Kernel.panelAccepted (Class52.windowRow i) true = true) ∧
  (∀ i : Fin 5, (Class52.class54WindowRow i).cachedEndpointAccepted false = true ∧
    (Class52.class54WindowRow i).cachedEndpointAccepted true = true) ∧
  (Class52.class55WindowRow 1).cachedEndpointAccepted false = true ∧
    (Class52.class55WindowRow 1).cachedEndpointAccepted true = true

def WindowChecks : Prop :=
  ∀ i : Fin 6, cachedEndpointAccepted (windowRow i) false = true ∧
    cachedEndpointAccepted (windowRow i) true = true

theorem noFlatOn_throughClass55_of_literalChecks (h : EarlierWindowChecks) :
    NoFlatOn Class49.tensor.field (Icc 0 (((2070 : ℝ)/100)*Real.pi^2)) := by
  have h52 := Class52.noFlatOn_Class52_of_certified_endpointInertias
    (Class52.windowRow_endpointInertia_of_panelAccepted fun i =>
      ⟨(Class52.IntervalReplay.Kernel.panelAccepted_eq _ _).symm ▸ (h.1 i).1,
        (Class52.IntervalReplay.Kernel.panelAccepted_eq _ _).symm ▸ (h.1 i).2⟩)
  have h52' : NoFlatOn Class49.tensor.field (Icc 0 (((1490 : ℝ)/100)*Real.pi^2)) := by
    simpa only [show (1490 : ℝ)/100 = 149/10 by norm_num] using h52
  exact Class52.noFlatOn_Class55_of_cachedReplay
    (Class52.noFlatOn_Class54_of_cachedReplay h52' h.2.1) h.2.2.1 h.2.2.2

theorem noFlatOn_throughClass58_of_literalChecks (hEarlier : EarlierWindowChecks)
    (h58 : WindowChecks) :
    NoFlatOn Class49.tensor.field (Icc 0 (((2614 : ℝ)/100)*Real.pi^2)) :=
  noFlatOn_Class58_of_cachedReplay (noFlatOn_throughClass55_of_literalChecks hEarlier) h58

end PeriodicAcoustic.Class58
