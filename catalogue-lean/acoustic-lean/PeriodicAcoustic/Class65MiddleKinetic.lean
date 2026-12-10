import PeriodicAcoustic.Class65MiddleWindowSchema

/-! Exact lattice and energy scaling for the archived Class 65 annulus.
Energies use denominator 12800 in the source coefficient construction. -/

namespace PeriodicAcoustic.Class65

namespace MiddleWindowRow

def kineticNumerator (r : MiddleWindowRow) (m : Fin 2 → ℤ) : ℤ :=
  (8*m 0+(r.phaseEighths.1 : ℤ))^2 + (8*m 1+(r.phaseEighths.2 : ℤ))^2

def midpointNumerator (r : MiddleWindowRow) : ℤ :=
  64*((r.lowerHundredths : ℤ)+r.upperHundredths)

def radiusNumerator (r : MiddleWindowRow) : ℤ :=
  64*((r.upperHundredths : ℤ)-r.lowerHundredths)

def detuningNumerator (r : MiddleWindowRow) (m : Fin 2 → ℤ) : ℤ :=
  |200*r.kineticNumerator m-r.midpointNumerator|-r.radiusNumerator

def energySide (r : MiddleWindowRow) (m : Fin 2 → ℤ) : ℤ :=
  if 200*r.kineticNumerator m < r.midpointNumerator then -1 else 1

noncomputable def kineticEnergy (r : MiddleWindowRow) (m : Fin 2 → ℤ) : ℝ :=
  ((m 0 : ℝ)+(r.phaseEighths.1 : ℝ)/8)^2 +
    ((m 1 : ℝ)+(r.phaseEighths.2 : ℝ)/8)^2

theorem kineticNumerator_cast (r : MiddleWindowRow) (m : Fin 2 → ℤ) :
    (r.kineticNumerator m : ℝ)/64 = r.kineticEnergy m := by
  unfold kineticNumerator kineticEnergy
  push_cast
  ring

theorem midpointNumerator_cast (r : MiddleWindowRow) :
    (r.midpointNumerator : ℝ)/12800 = (r.lowerEnergy+r.upperEnergy)/2 := by
  unfold midpointNumerator lowerEnergy upperEnergy
  push_cast
  ring

theorem radiusNumerator_cast (r : MiddleWindowRow) :
    (r.radiusNumerator : ℝ)/12800 = (r.upperEnergy-r.lowerEnergy)/2 := by
  unfold radiusNumerator lowerEnergy upperEnergy
  push_cast
  ring

/-- The source side is fixed by the midpoint and its exact detuning
numerator bounds the signed physical kinetic row on the whole interval. -/
theorem detuningNumerator_le_signed_energy (r : MiddleWindowRow) (m : Fin 2 → ℤ)
    {e : ℝ} (he : e ∈ r.energies) :
    (r.detuningNumerator m : ℝ)/12800 ≤
      (r.energySide m : ℝ)*(r.kineticEnergy m-e) := by
  obtain ⟨hl,hu⟩ := he
  change r.lowerEnergy ≤ e at hl
  change e ≤ r.upperEnergy at hu
  let d := 200*r.kineticNumerator m-r.midpointNumerator
  have hd : (d : ℝ)/12800 = r.kineticEnergy m-(r.lowerEnergy+r.upperEnergy)/2 := by
    unfold d
    push_cast
    calc
      _ = (r.kineticNumerator m : ℝ)/64-(r.midpointNumerator : ℝ)/12800 := by ring
      _ = _ := by rw [kineticNumerator_cast, midpointNumerator_cast]
  have hRad := r.radiusNumerator_cast
  change ((↑(|d|-r.radiusNumerator) : ℝ)/12800) ≤ _
  rw [Int.cast_sub,sub_div]
  unfold energySide
  split
  · rename_i hn
    have hn' : d ≤ 0 := by dsimp only [d]; omega
    rw [abs_of_nonpos hn',Int.cast_neg,neg_div,hd,hRad]
    norm_num
    linarith only [hl]
  · rename_i hn
    have hn' : 0 ≤ d := by dsimp only [d]; omega
    rw [abs_of_nonneg hn',hd,hRad]
    norm_num
    linarith only [hu]

/-- Modes beyond the source's coarse annulus satisfy the exterior
margin test using only the global fourteen-unit row cap. -/
theorem margin_guard_outside_coarse_annulus (r : MiddleWindowRow) (m : Fin 2 → ℤ)
    (hPad : r.pad ≤ 23) (hAnnulus : 37*12800 < r.detuningNumerator m)
    (rho : ℤ) (hRho : rho ≤ 14*6689280000) :
    rho*12800 < (r.detuningNumerator m-(r.pad : ℤ)*12800)*6689280000 := by
  omega

end MiddleWindowRow
end PeriodicAcoustic.Class65
