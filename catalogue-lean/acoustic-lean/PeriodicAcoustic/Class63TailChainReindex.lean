import PeriodicAcoustic.Class63DominantPhysicalRows
import Mathlib.Topology.Algebra.InfiniteSum.NatInt

/-! Every label on either literal exterior belongs to precisely one
of its two step-two chains. -/

noncomputable section

namespace PeriodicAcoustic.Class63

theorem tailChainLabel_mem_axialExteriorSide (positive : Bool) (offset k : ℕ) :
    tailChainLabel positive offset k ∈ axialExteriorSide positive := by
  cases positive <;> simp [tailChainLabel,axialExteriorSide] <;> omega

def tailChainLabelInSide (positive : Bool) (p : Fin 2 × ℕ) : axialExteriorSide positive :=
  ⟨tailChainLabel positive p.1.val p.2,tailChainLabel_mem_axialExteriorSide positive p.1.val p.2⟩

theorem tailChainLabelInSide_injective (positive : Bool) : Function.Injective (tailChainLabelInSide positive) := by
  rintro ⟨a,k⟩ ⟨b,l⟩ h
  have h' := congrArg Subtype.val h
  change tailChainLabel positive a.val k = tailChainLabel positive b.val l at h'
  have ha := a.isLt
  have hb := b.isLt
  have hab : a.val = b.val := by cases positive <;> simp [tailChainLabel] at h' <;> omega
  have hkl : k = l := by cases positive <;> simp [tailChainLabel] at h' <;> omega
  exact Prod.ext (Fin.ext hab) hkl

private theorem tailChainLabelInSide_surjective (positive : Bool) : Function.Surjective (tailChainLabelInSide positive) := by
  rintro ⟨r,hr⟩
  cases positive with
  | true =>
    have hr' : (2:ℤ) ≤ r := hr
    let d := (r-2).toNat
    have hd : (d:ℤ)=r-2 := Int.toNat_of_nonneg (by omega)
    have hmod : d % 2+2*(d/2)=d := Nat.mod_add_div d 2
    refine ⟨(⟨d%2,Nat.mod_lt _ (by decide)⟩,d/2),Subtype.ext ?_⟩
    change 2+((d%2:ℕ):ℤ)+2*((d/2:ℕ):ℤ) = r
    omega
  | false =>
    have hr' : r ≤ (-3:ℤ) := hr
    let d := (-3-r).toNat
    have hd : (d:ℤ)=-3-r := Int.toNat_of_nonneg (by omega)
    have hmod : d % 2+2*(d/2)=d := Nat.mod_add_div d 2
    refine ⟨(⟨d%2,Nat.mod_lt _ (by decide)⟩,d/2),Subtype.ext ?_⟩
    change -3-((d%2:ℕ):ℤ)-2*((d/2:ℕ):ℤ) = r
    omega

def tailChainEquiv (positive : Bool) : Fin 2 × ℕ ≃ axialExteriorSide positive :=
  Equiv.ofBijective (tailChainLabelInSide positive)
    ⟨tailChainLabelInSide_injective positive,tailChainLabelInSide_surjective positive⟩

theorem tsum_axialExteriorSide_eq_chain_sums (positive : Bool) (f : ℤ → ℝ)
    (hf : Summable f) (hs : ∀ r, r ∉ axialExteriorSide positive → f r = 0) :
    (∑' r : ℤ, f r) = (∑' k : ℕ, f (tailChainLabel positive 0 k))+
      (∑' k : ℕ, f (tailChainLabel positive 1 k)) := by
  have hSub : (∑' (r : axialExteriorSide positive), f r) = ∑' r : ℤ, f r := by
    rw [tsum_subtype]
    apply tsum_congr
    intro r
    by_cases hr : r ∈ axialExteriorSide positive <;> simp [Set.indicator,hr,hs]
  have hProd : Summable fun p : Fin 2 × ℕ => f (tailChainLabel positive p.1.val p.2) :=
    hf.comp_injective (Subtype.val_injective.comp (tailChainEquiv positive).injective)
  rw [← hSub,← (tailChainEquiv positive).tsum_eq (fun r => f r)]
  change (∑' p : Fin 2 × ℕ, f (tailChainLabel positive p.1.val p.2)) = _
  rw [hProd.tsum_prod,tsum_fintype,Fin.sum_univ_two]
  rfl

end PeriodicAcoustic.Class63
