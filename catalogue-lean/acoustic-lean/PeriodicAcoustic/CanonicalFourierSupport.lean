import PeriodicAcoustic.EtaFourierPencilCode
import PeriodicAcoustic.EtaTrialSetCode
import Mathlib.Computability.Partrec

/-! A deterministic ordering of Fourier supports, shared by finite sets of
mode labels and primitive-recursive lists of coded labels. -/

namespace PeriodicAcoustic

open Encodable Inertia.R159
open scoped BigOperators

/-- The natural number representing a coded Fourier mode. -/
def fourierModeNumber (n : Index) : ℕ := encode (encodeMode n)

theorem fourierModeNumber_injective : Function.Injective fourierModeNumber :=
  (encode_injective : Function.Injective (encode : ModeCode → ℕ)).comp encodeMode_injective

/-- Compare Fourier labels by their distinct natural codes. -/
def FourierModeLE (n m : Index) : Prop := fourierModeNumber n ≤ fourierModeNumber m

instance : DecidableRel FourierModeLE := fun n m =>
  inferInstanceAs (Decidable (fourierModeNumber n ≤ fourierModeNumber m))

instance : IsTrans Index FourierModeLE where
  trans _ _ _ := Nat.le_trans

instance : Std.Antisymm FourierModeLE where
  antisymm _ _ h₁ h₂ := fourierModeNumber_injective (Nat.le_antisymm h₁ h₂)

instance : Std.Total FourierModeLE where
  total n m := Nat.le_total (fourierModeNumber n) (fourierModeNumber m)

/-- List the elements of a finite Fourier support in increasing code order. -/
def canonicalFourierSupport (S : Finset Index) : List Index := S.sort FourierModeLE

@[simp]
theorem canonicalFourierSupport_toFinset (S : Finset Index) :
    (canonicalFourierSupport S).toFinset = S :=
  Finset.sort_toFinset S FourierModeLE

theorem canonicalFourierSupport_perm_toList (S : Finset Index) :
    (canonicalFourierSupport S).Perm S.toList :=
  Finset.sort_perm_toList S FourierModeLE

@[simp]
theorem mem_canonicalFourierSupport {S : Finset Index} {n : Index} :
    n ∈ canonicalFourierSupport S ↔ n ∈ S :=
  Finset.mem_sort FourierModeLE

theorem canonicalFourierSupport_nodup (S : Finset Index) :
    (canonicalFourierSupport S).Nodup :=
  Finset.sort_nodup S FourierModeLE

/-- Summing over the canonical list agrees with summing over the support. -/
theorem sum_map_canonicalFourierSupport {α : Type*} [AddCommMonoid α]
    (S : Finset Index) (f : Index → α) :
    ((canonicalFourierSupport S).map f).sum = ∑ n ∈ S, f n := by
  rw [((canonicalFourierSupport_perm_toList S).map f).sum_eq, Finset.sum_map_toList]

/-- Sort raw Fourier mode codes by the same order, keeping their triple format. -/
def sortFourierModeCodes (raw : List ModeCode) : List ModeCode :=
  (List.insertionSort (· ≤ ·) (raw.map encode)).map (Denumerable.ofNat ModeCode)

theorem sortFourierModeCodes_eq_canonicalFourierSupport (S : Finset Index)
    (raw : List ModeCode) (hraw : raw.Perm (S.toList.map encodeMode)) :
    sortFourierModeCodes raw = (canonicalFourierSupport S).map encodeMode := by
  have hsorted : ((canonicalFourierSupport S).map fourierModeNumber).SortedLE := by
    apply List.sortedLE_iff_pairwise.mpr
    exact (Finset.pairwise_sort S FourierModeLE).map fourierModeNumber (fun _ _ h => h)
  have hperm : (List.insertionSort (· ≤ ·) (raw.map encode)).Perm
      ((canonicalFourierSupport S).map fourierModeNumber) := by
    refine (List.perm_insertionSort _ _).trans ((hraw.map encode).trans ?_)
    rw [List.map_map]
    exact ((canonicalFourierSupport_perm_toList S).map fourierModeNumber).symm
  have hsort := List.Perm.eq_of_sortedLE List.sortedLE_insertionSort hsorted hperm
  rw [sortFourierModeCodes, hsort, List.map_map]
  apply List.map_congr_left
  intro n _
  exact Denumerable.ofNat_encode _

/-- A duplicate-free list represents the support exactly when its coded
membership agrees with the support. Its input order is immaterial. -/
theorem sortFourierModeCodes_eq_canonicalFourierSupport_of_mem (S : Finset Index)
    (raw : List ModeCode) (hnodup : raw.Nodup)
    (hmem : ∀ c, c ∈ raw ↔ ∃ n ∈ S, encodeMode n = c) :
    sortFourierModeCodes raw = (canonicalFourierSupport S).map encodeMode := by
  apply sortFourierModeCodes_eq_canonicalFourierSupport
  apply (List.perm_ext_iff_of_nodup hnodup (S.nodup_toList.map encodeMode_injective)).mpr
  intro c
  simpa only [List.mem_map, Finset.mem_toList] using hmem c

/-- Sorting a raw support name requires only primitive-recursive operations. -/
theorem primrec_sortFourierModeCodes : Primrec sortFourierModeCodes := by
  have hencode : Primrec (fun raw : List ModeCode => raw.map encode) :=
    Primrec.list_map Primrec.id (Primrec.encode.comp Primrec.snd).to₂
  exact Primrec.list_map (primrec_sortNat.comp hencode)
    ((Primrec.ofNat ModeCode).comp Primrec.snd).to₂

/-- Canonicalization preserves computability for support names that may
use a different ordering at every input. -/
theorem computable_canonicalFourierSupport_codes {S : ℕ → Finset Index}
    {raw : ℕ → List ModeCode} (hr : Computable raw)
    (hraw : ∀ b, (raw b).Perm ((S b).toList.map encodeMode)) :
    Computable (fun b => (canonicalFourierSupport (S b)).map encodeMode) :=
  (primrec_sortFourierModeCodes.to_comp.comp hr).of_eq
    (fun b => sortFourierModeCodes_eq_canonicalFourierSupport (S b) (raw b) (hraw b))

end PeriodicAcoustic
