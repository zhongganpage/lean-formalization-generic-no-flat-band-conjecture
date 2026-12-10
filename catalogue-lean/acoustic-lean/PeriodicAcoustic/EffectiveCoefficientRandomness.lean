import PeriodicAcoustic.FiniteFourierNoFlat
import PeriodicAcoustic.RationalComplexFourier
import Mathlib.Computability.Primrec.List
import Mathlib.Computability.Partrec
import Mathlib.Data.List.GetD
import Mathlib.Data.Rat.Encodable

/-! Effective closed null sets in the finite real coefficient space. -/

open Set MeasureTheory Encodable

namespace PeriodicAcoustic.EffectiveCoefficients

/-- A cut in a named real coefficient, with a rational endpoint code.
The Boolean chooses whether the coefficient is greater or less than the endpoint. -/
abbrev Cut (n : ℕ) := Fin n × (Bool × ℕ)

def Cut.holds {n : ℕ} (c : Cut n) (v : Fin n → ℝ) : Prop :=
  (decode (α := ℚ) c.2.2).elim False fun a =>
    if c.2.1 then (a : ℝ) < v c.1 else v c.1 < (a : ℝ)

/-- Finite intersections of rational cuts include bounded rational open
boxes and the open halfspaces needed for their closed counterparts. -/
def openRegion {n : ℕ} (C : List (Cut n)) : Set (Fin n → ℝ) :=
  {v | ∀ c ∈ C, Cut.holds c v}

def listedRegion {n : ℕ} (C : Option (List (Cut n))) : Set (Fin n → ℝ) :=
  C.elim ∅ openRegion

/-- An effective open set is a computable enumeration of rational open
regions. A missing output denotes the empty region for that index. -/
def EffectivelyOpen {n : ℕ} (U : Set (Fin n → ℝ)) : Prop :=
  ∃ f : ℕ → Option (List (Cut n)), Computable f ∧ U = ⋃ k, listedRegion (f k)

def EffectivelyClosed {n : ℕ} (C : Set (Fin n → ℝ)) : Prop :=
  EffectivelyOpen Cᶜ

/-- Kurtz randomness for the ambient finite-dimensional Lebesgue measure. -/
def KurtzRandom {n : ℕ} (v : Fin n → ℝ) : Prop :=
  ∀ C, EffectivelyClosed C → volume C = 0 → v ∉ C

def closedBox {n : ℕ} (l u : Fin n → ℚ) : Set (Fin n → ℝ) :=
  {v | ∀ j, (l j : ℝ) ≤ v j ∧ v j ≤ (u j : ℝ)}

theorem EffectivelyOpen.union {n : ℕ} {U V : Set (Fin n → ℝ)}
    (hU : EffectivelyOpen U) (hV : EffectivelyOpen V) :
    EffectivelyOpen (U ∪ V) := by
  obtain ⟨f, hf, rfl⟩ := hU
  obtain ⟨g, hg, rfl⟩ := hV
  let enum (k : ℕ) := if k.unpair.2 = 0 then f k.unpair.1 else g k.unpair.1
  have htest : Computable (fun k : ℕ => decide (k.unpair.2 = 0)) :=
    (Primrec.eq.comp (Primrec.snd.comp Primrec.unpair) (Primrec.const 0)).decide.to_comp
  have hfirst := Computable.fst.comp Computable.unpair
  refine ⟨enum, ?_, ?_⟩
  · have hcode := Computable.cond htest (hf.comp hfirst) (hg.comp hfirst)
    exact hcode.of_eq fun k => by by_cases h : k.unpair.2 = 0 <;> simp [enum, h]
  · ext v
    simp only [mem_union, mem_iUnion]
    constructor
    · rintro (⟨k, hk⟩ | ⟨k, hk⟩)
      · exact ⟨Nat.pair k 0, by simpa [enum] using hk⟩
      · exact ⟨Nat.pair k 1, by simpa [enum] using hk⟩
    · rintro ⟨k, hk⟩
      by_cases h : k.unpair.2 = 0
      · exact Or.inl ⟨k.unpair.1, by simpa [enum, h] using hk⟩
      · exact Or.inr ⟨k.unpair.1, by simpa [enum, h] using hk⟩

theorem effectivelyOpen_closedBox_compl {n : ℕ} (l u : Fin n → ℚ) :
    EffectivelyOpen (closedBox l u)ᶜ := by
  classical
  let cuts : List (Cut n) :=
    (List.ofFn fun j => (j, (false, encode (l j)))) ++ (List.ofFn fun j => (j, (true, encode (u j))))
  let regions : List (Option (List (Cut n))) := cuts.map fun c => some [c]
  refine ⟨fun k => regions.getD k none,
    ((Primrec.list_getD none).comp (Primrec.const regions) Primrec.id).to_comp, ?_⟩
  ext v
  have hsingle (c : Cut n) : v ∈ listedRegion (some [c]) ↔ Cut.holds c v := by
    simp [listedRegion, openRegion]
  constructor
  · intro hv
    have hbad : ∃ j : Fin n, v j < (l j : ℝ) ∨ (u j : ℝ) < v j := by
      simpa only [mem_compl_iff, closedBox, mem_ofPred_eq, not_forall, not_and_or, not_le] using hv
    obtain ⟨j, hj | hj⟩ := hbad
    · have hc : (j, (false, encode (l j))) ∈ cuts := by
        simp only [cuts, List.mem_append, List.mem_ofFn]
        exact Or.inl ⟨j, rfl⟩
      have hs : some [(j, (false, encode (l j)))] ∈ regions := List.mem_map.mpr ⟨_, hc, rfl⟩
      obtain ⟨k, hk, hget⟩ := List.mem_iff_getElem.mp hs
      apply mem_iUnion.mpr
      refine ⟨k, ?_⟩
      change v ∈ listedRegion (regions.getD k none)
      rw [List.getD_eq_getElem regions none hk, hget]
      exact (hsingle _).mpr (by simpa [Cut.holds, encodek] using hj)
    · have hc : (j, (true, encode (u j))) ∈ cuts := by
        simp only [cuts, List.mem_append, List.mem_ofFn]
        exact Or.inr ⟨j, rfl⟩
      have hs : some [(j, (true, encode (u j)))] ∈ regions := List.mem_map.mpr ⟨_, hc, rfl⟩
      obtain ⟨k, hk, hget⟩ := List.mem_iff_getElem.mp hs
      apply mem_iUnion.mpr
      refine ⟨k, ?_⟩
      change v ∈ listedRegion (regions.getD k none)
      rw [List.getD_eq_getElem regions none hk, hget]
      exact (hsingle _).mpr (by simpa [Cut.holds, encodek] using hj)
  · intro hv hclosed
    obtain ⟨k, hk⟩ := mem_iUnion.mp hv
    change v ∈ listedRegion (regions.getD k none) at hk
    by_cases hidx : k < regions.length
    · have hmem : regions.getD k none ∈ regions := by
        rw [List.getD_eq_getElem regions none hidx]
        exact List.getElem_mem hidx
      obtain ⟨c, hc, heq⟩ := List.mem_map.mp hmem
      rw [← heq] at hk
      have hcut := (hsingle c).mp hk
      simp only [cuts, List.mem_append, List.mem_ofFn] at hc
      obtain ⟨j, rfl⟩ | ⟨j, rfl⟩ := hc
      · exact (not_lt_of_ge (hclosed j).1) (by simpa [Cut.holds, encodek] using hcut)
      · exact (not_lt_of_ge (hclosed j).2) (by simpa [Cut.holds, encodek] using hcut)
    · rw [List.getD_eq_default regions none (le_of_not_gt hidx)] at hk
      exact hk

theorem exists_closedBox_subset_open {n : ℕ} {O : Set (Fin n → ℝ)} (hO : IsOpen O)
    {v : Fin n → ℝ} (hv : v ∈ O) :
    ∃ l u : Fin n → ℚ, v ∈ closedBox l u ∧ closedBox l u ⊆ O := by
  obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp hO v hv
  have hex (j : Fin n) :
      ∃ l u : ℚ, v j - δ < (l : ℝ) ∧ (l : ℝ) < v j ∧
        v j < (u : ℝ) ∧ (u : ℝ) < v j + δ := by
    obtain ⟨l, hl₁, hl₂⟩ := exists_rat_btwn (sub_lt_self (v j) hδ)
    obtain ⟨u, hu₁, hu₂⟩ := exists_rat_btwn (lt_add_of_pos_right (v j) hδ)
    exact ⟨l, u, hl₁, hl₂, hu₁, hu₂⟩
  choose l u h using hex
  refine ⟨l, u, fun j => ⟨(h j).2.1.le, (h j).2.2.1.le⟩, ?_⟩
  intro w hw
  apply hball
  rw [Metric.mem_ball, dist_pi_lt_iff hδ]
  intro j
  rw [Real.dist_eq, abs_lt]
  have hl := (h j).1.trans_le (hw j).1
  have hu := (hw j).2.trans_lt (h j).2.2.2
  constructor <;> linarith only [hl, hu]

/-- Local enumerability on every rational box in the admissible region is
the certificate obligation used for the random-coefficient argument. -/
def HasEffectiveGoodWindows {n : ℕ} (P : (Fin n → ℝ) → Field) (D : Set (Fin n → ℝ)) : Prop :=
  ∀ (m : ℕ) (l u : Fin n → ℚ), closedBox l u ⊆ D →
    ∃ G : Set (Fin n → ℝ), EffectivelyOpen G ∧
      ∀ v ∈ closedBox l u, v ∈ G ↔
        ∀ e ∈ Icc 0 (m : ℝ), ¬ Flat (P v) (fourierEnergyUnit * e)

/-- Effective good windows put every bad vector in an effectively closed
null set inside a rational box in the admissible domain. -/
theorem exists_effectivelyClosed_null_of_flat {n : ℕ}
    (P : (Fin n → ℝ) → Field) (D : Set (Fin n → ℝ)) (hD : IsOpen D)
    (hnull : volume {v ∈ D | ¬ NoFlatOn (P v) univ} = 0)
    (hcode : HasEffectiveGoodWindows P D)
    {v : Fin n → ℝ} (hv : v ∈ D) {E : ℝ} (hE : 0 ≤ E) (hf : Flat (P v) E) :
    ∃ C, EffectivelyClosed C ∧ volume C = 0 ∧ v ∈ C := by
  classical
  obtain ⟨l, u, hbox, ha⟩ := exists_closedBox_subset_open hD hv
  let e := E / fourierEnergyUnit
  have he : 0 ≤ e := div_nonneg hE fourierEnergyUnit_pos.le
  have hscale : fourierEnergyUnit * e = E := by
    dsimp [e]
    rw [mul_comm, div_mul_cancel₀ _ fourierEnergyUnit_pos.ne']
  obtain ⟨m, hm⟩ := exists_nat_ge e
  obtain ⟨G, hG, hwin⟩ := hcode m l u ha
  let C := closedBox l u \ G
  have hC : EffectivelyClosed C := by
    have heq : Cᶜ = (closedBox l u)ᶜ ∪ G := by
      ext w
      by_cases hw : w ∈ closedBox l u <;> simp [C, hw]
    rw [EffectivelyClosed, heq]
    exact (effectivelyOpen_closedBox_compl l u).union hG
  have hsub : C ⊆ {w ∈ D | ¬ NoFlatOn (P w) univ} := by
    intro w hw
    refine ⟨ha hw.1, fun h => hw.2 ((hwin w hw.1).mpr ?_)⟩
    intro e _
    exact (noFlatOn_iff_not_flat _ _).mp h _ (mem_univ _)
  have hCnull : volume C = 0 := le_antisymm ((measure_mono hsub).trans_eq hnull) bot_le
  exact ⟨C, hC, hCnull, hbox, fun h => (hwin v hbox).mp h e ⟨he, hm⟩ (hscale ▸ hf)⟩

/-- The random-coefficient conclusion applies to any physical family
with effective good windows and a null exceptional set. -/
theorem noFlatOn_of_kurtzRandom {n : ℕ}
    (P : (Fin n → ℝ) → Field) (D : Set (Fin n → ℝ)) (hD : IsOpen D)
    (hnull : volume {v ∈ D | ¬ NoFlatOn (P v) univ} = 0)
    (hcode : HasEffectiveGoodWindows P D)
    {v : Fin n → ℝ} (hv : v ∈ D) (hE : ∀ E, Flat (P v) E → 0 ≤ E)
    (hrandom : KurtzRandom v) : NoFlatOn (P v) univ := by
  refine (noFlatOn_iff_not_flat _ _).mpr fun E _ hf => ?_
  obtain ⟨C, hC, hCnull, hmem⟩ := exists_effectivelyClosed_null_of_flat P D hD hnull hcode hv (hE E hf) hf
  exact hrandom C hC hCnull hmem

end PeriodicAcoustic.EffectiveCoefficients

namespace PeriodicAcoustic.FourierArrayFamily

open EffectiveCoefficients

abbrev HasEffectiveGoodWindows {n : ℕ} (F : FourierArrayFamily (Fin n)) : Prop :=
  EffectiveCoefficients.HasEffectiveGoodWindows (fun v => (F.tensor v).field) F.admissible

/-- The nullity of bad fixed-mean arrays converts finite certificates
into an effectively closed null set around each bad vector. -/
theorem exists_effectivelyClosed_null_of_flat {n : ℕ} (F : FourierArrayFamily (Fin n))
    (hcode : F.HasEffectiveGoodWindows) {v : Fin n → ℝ} (hv : v ∈ F.admissible)
    {E : ℝ} (hf : Flat (F.tensor v).field E) :
    ∃ C, EffectivelyClosed C ∧ volume C = 0 ∧ v ∈ C := by
  classical
  obtain ⟨a, ha₀, hell⟩ := (positiveField_iff_uniform (F.tensor v).field_continuous).mp hv
  have hmean (w : Phase) (hw : w ≠ 0) : 0 < ∑ i, ∑ j, F.background i j * (w i * w j) := by
    have hbound := (F.tensor v).meanMatrix_elliptic hell 0 w
    obtain ⟨j, hj⟩ : ∃ j, w j ≠ 0 := by
      by_contra! h
      exact hw (funext h)
    have hsum : 0 < ∑ i, w i ^ 2 := (sq_pos_of_ne_zero hj).trans_le
      (Finset.single_le_sum (fun i _ => sq_nonneg (w i)) (Finset.mem_univ j))
    simpa only [F.tensor_meanMatrix] using (mul_pos ha₀ hsum).trans_le hbound
  have hE := present_nonneg ha₀.le (F.tensor v).boundedField hell (hf 0)
  exact EffectiveCoefficients.exists_effectivelyClosed_null_of_flat (fun v => (F.tensor v).field)
    F.admissible F.admissible_open (F.generic_noFlat hmean).2.1 hcode hv hE hf

/-- Kurtz randomness of the whole vector of real Fourier coordinates
excludes flat bands, given the effective compact-window enumeration. -/
theorem noFlat_of_kurtzRandom_of_effectiveGoodWindows {n : ℕ} (F : FourierArrayFamily (Fin n))
    (hcode : F.HasEffectiveGoodWindows) {v : Fin n → ℝ} (hv : v ∈ F.admissible)
    (hrandom : KurtzRandom v) : NoFlatOn (F.tensor v).field univ := by
  refine (noFlatOn_iff_not_flat _ _).mpr fun E _ hf => ?_
  obtain ⟨C, hC, hnull, hmem⟩ := F.exists_effectivelyClosed_null_of_flat hcode hv hf
  exact hrandom C hC hnull hmem

end PeriodicAcoustic.FourierArrayFamily
