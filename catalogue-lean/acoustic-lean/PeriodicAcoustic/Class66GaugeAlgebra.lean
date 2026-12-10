import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic

/-! The exact scalar two-sided conjugation follows from the product
rule and symmetry, independently of the Bloch phase. -/

open scoped BigOperators

namespace PeriodicAcoustic.Class66

variable {R ι : Type*} [CommRing R]

def shiftedDiff (d : ι → R →+ R) (k : ι → R) (i : ι) (u : R) : R :=
  d i u+k i*u

private theorem shiftedDiff_mul (d : ι → R →+ R) (k : ι → R)
    (hProd : ∀ i x y, d i (x*y) = d i x*y+x*d i y) (i : ι) (x y : R) :
    shiftedDiff d k i (x*y) = x*shiftedDiff d k i y+d i x*y := by
  unfold shiftedDiff
  rw [hProd]
  ring

private theorem shiftedDiff_sub (d : ι → R →+ R) (k : ι → R) (i : ι) (x y : R) :
    shiftedDiff d k i (x-y) = shiftedDiff d k i x-shiftedDiff d k i y := by
  unfold shiftedDiff
  rw [map_sub]
  ring

private theorem derivative_inv_of_mul_eq_one (d : ι → R →+ R)
    (hProd : ∀ i x y, d i (x*y) = d i x*y+x*d i y)
    {f g : R} (hInv : f*g = 1) (i : ι) :
    d i g = -(g^2*d i f) := by
  have hOne := hProd i (1:R) 1
  rw [one_mul,mul_one,one_mul] at hOne
  have hD₁ : d i 1 = 0 := by
    have h : d i 1+0 = d i 1+d i 1 := by simpa using hOne
    exact (add_left_cancel h).symm
  have hZero : d i f*g+f*d i g = 0 := by rw [← hProd,hInv,hD₁]
  have hCancel : g*f = 1 := by rwa [mul_comm]
  calc
    d i g = g*(f*d i g) := by rw [← mul_assoc,hCancel,one_mul]
    _ = -(g^2*d i f) := by linear_combination g*hZero

private theorem matchedGauge_entry (d : ι → R →+ R) (k : ι → R)
    (hProd : ∀ i x y, d i (x*y) = d i x*y+x*d i y)
    {f g : R} (hInv : f*g = 1) (i j : ι) (b u : R) :
    g*shiftedDiff d k i (f^2*b*shiftedDiff d k j (g*u)) =
      shiftedDiff d k i (b*shiftedDiff d k j u)+
        g*(d i f*b*shiftedDiff d k j u-b*d j f*shiftedDiff d k i u-d i (b*d j f)*u) := by
  have hf₂g : f^2*g = f := by
    calc
      f^2*g = f*(f*g) := by ring
      _ = f := by rw [hInv,mul_one]
  have hf₂g₂ : f^2*g^2 = 1 := by rw [← mul_pow,hInv,one_pow]
  have hInner : f^2*b*shiftedDiff d k j (g*u) =
      f*(b*shiftedDiff d k j u)-(b*d j f)*u := by
    rw [shiftedDiff_mul d k hProd,derivative_inv_of_mul_eq_one d hProd hInv j]
    calc
      _ = (f^2*g)*b*shiftedDiff d k j u-(f^2*g^2)*b*d j f*u := by ring
      _ = _ := by rw [hf₂g,hf₂g₂,one_mul]; ring
  have hCancel : g*f = 1 := by rwa [mul_comm]
  rw [hInner,shiftedDiff_sub,
    shiftedDiff_mul d k hProd i f (b*shiftedDiff d k j u),
    shiftedDiff_mul d k hProd i (b*d j f) u]
  calc
    _ = (g*f)*shiftedDiff d k i (b*shiftedDiff d k j u)+
        g*(d i f*b*shiftedDiff d k j u-b*d j f*shiftedDiff d k i u-d i (b*d j f)*u) := by ring
    _ = _ := by rw [hCancel,one_mul]

/-- Exact gauge identity for a symmetric transformed principal tensor.
Taking the derivations to be (-ipartial_i) turns the sign of the
last term into the source divergence potential. -/
theorem matchedGauge_divergence_identity [Fintype ι]
    (d : ι → R →+ R) (k : ι → R)
    (hProd : ∀ i x y, d i (x*y) = d i x*y+x*d i y)
    (B : ι → ι → R) (hSym : ∀ i j, B i j = B j i)
    {f g : R} (hInv : f*g = 1) (u : R) :
    g*(∑ i, ∑ j, shiftedDiff d k i (f^2*B i j*shiftedDiff d k j (g*u))) =
      (∑ i, ∑ j, shiftedDiff d k i (B i j*shiftedDiff d k j u)) -
        g*(∑ i, ∑ j, d i (B i j*d j f))*u := by
  have hCross :
      (∑ i, ∑ j, d i f*B i j*shiftedDiff d k j u) =
        ∑ i, ∑ j, B i j*d j f*shiftedDiff d k i u := by
    conv_rhs => rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [hSym j i]
    ring
  calc
    _ = ∑ i, ∑ j, (shiftedDiff d k i (B i j*shiftedDiff d k j u)+
        g*(d i f*B i j*shiftedDiff d k j u-B i j*d j f*shiftedDiff d k i u-
          d i (B i j*d j f)*u)) := by
      simp only [Finset.mul_sum,matchedGauge_entry d k hProd hInv]
    _ = (∑ i, ∑ j, shiftedDiff d k i (B i j*shiftedDiff d k j u)) +
        g*((∑ i, ∑ j, d i f*B i j*shiftedDiff d k j u) -
          (∑ i, ∑ j, B i j*d j f*shiftedDiff d k i u) -
          (∑ i, ∑ j, d i (B i j*d j f))*u) := by
      simp only [mul_sub,Finset.mul_sum,Finset.sum_add_distrib,Finset.sum_sub_distrib,
        Finset.sum_mul,← mul_assoc]
    _ = _ := by rw [hCross,sub_self,zero_sub]; ring

end PeriodicAcoustic.Class66
