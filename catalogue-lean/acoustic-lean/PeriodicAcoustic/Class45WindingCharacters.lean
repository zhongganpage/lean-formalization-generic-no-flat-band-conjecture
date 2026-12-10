import PeriodicAcoustic.Class43FastTransverseApproximation

/-! Exact Fourier sampling with independent horizontal and last
winding rates. -/

noncomputable section

open Filter UnitAddTorus
open scoped BigOperators

namespace PeriodicAcoustic.Class45

open Class43

/-- Sample the two fast variables with independent rates. -/
def compensatedFastPoint (N M : ℕ) (k : ℤ) (x : Cell) : TransverseFastCell :=
  transverseFastPoint x ![N • x 1 + k • x 2,M • x 2]

/-- The exact Fourier index of a sampled five-torus character. -/
def compensatedCharacterIndex (N M : ℕ) (k : ℤ) (n : TransverseFastIndex) : Index :=
  (n ∘ Sum.inr) +
    ![0,(N : ℤ)*n (Sum.inl 0),k*n (Sum.inl 0)+(M : ℤ)*n (Sum.inl 1)]

theorem compensatedCharacterIndex_first (N M : ℕ) (k : ℤ) (n : TransverseFastIndex) :
    compensatedCharacterIndex N M k n 1 = n (Sum.inr 1)+(N:ℤ)*n (Sum.inl 0) := rfl

theorem compensatedCharacterIndex_last (N M : ℕ) (k : ℤ) (n : TransverseFastIndex) :
    compensatedCharacterIndex N M k n 2 =
      n (Sum.inr 2)+ (k*n (Sum.inl 0)+(M : ℤ)*n (Sum.inl 1)) := rfl

private theorem fourier_add_point (n : ℤ) (u v : UnitAddCircle) :
    fourier n (u+v) = fourier n u * fourier n v := by
  simp only [fourier_apply,smul_add,AddCircle.toCircle_add,Circle.coe_mul]

private theorem fourier_zsmul_point (n k : ℤ) (x : UnitAddCircle) :
    fourier n (k • x) = fourier (k*n) x := by
  rw [fourier_apply,fourier_apply,mul_comm k n,mul_smul]

private theorem fourier_nsmul_point (n : ℤ) (N : ℕ) (x : UnitAddCircle) :
    fourier n (N • x) = fourier ((N:ℤ)*n) x := by
  rw [← natCast_zsmul,fourier_zsmul_point]

theorem mFourier_compensatedFastPoint (N M : ℕ) (k : ℤ)
    (n : TransverseFastIndex) (x : Cell) :
    mFourier n (compensatedFastPoint N M k x) =
      mFourier (compensatedCharacterIndex N M k n) x := by
  have hthree (a b : ℤ) : mFourier (![0,a,b] : Index) x =
      fourier a (x 1)*fourier b (x 2) := by
    simp only [mFourier,ContinuousMap.coe_mk,Fin.prod_univ_three]
    change fourier 0 (x 0) * fourier a (x 1) * fourier b (x 2) = _
    simp
  unfold compensatedFastPoint compensatedCharacterIndex
  rw [mFourier_add,hthree,fourier_add]
  simp only [mFourier,ContinuousMap.coe_mk,Fintype.prod_sum_type, Fin.prod_univ_two,
    Fin.prod_univ_three,transverseFastPoint,Sum.elim_inl,Sum.elim_inr,Function.comp_apply,
    Matrix.cons_val_zero,Matrix.cons_val_one,fourier_add_point,fourier_zsmul_point,
    fourier_nsmul_point]
  ring

/-- For a fixed finite list with nonzero first fast labels, every
horizontal hop has physical size comparable to N uniformly in the
second rate and the compensating integer. -/
theorem eventually_compensatedCharacter_firstMomentum_bounds
    (S : Finset TransverseFastIndex) (hS : ∀ n ∈ S, n (Sum.inl 0) ≠ 0) :
    ∃ W > 0, ∀ᶠ N : ℕ in atTop, ∀ n ∈ S, ∀ (M : ℕ) (k : ℤ),
      Real.pi*(N:ℝ) ≤ |2*Real.pi*(compensatedCharacterIndex N M k n 1 : ℝ)| ∧
      |2*Real.pi*(compensatedCharacterIndex N M k n 1 : ℝ)| ≤ W*N := by
  classical
  let p (n : TransverseFastIndex) : Fin 4 → ℤ := Fin.cases (n (Sum.inl 0)) (n ∘ Sum.inr)
  let R := S.image p
  have hR : ∀ j ∈ R, j 0 ≠ 0 := by
    intro j hj
    obtain ⟨n,hn,rfl⟩ := Finset.mem_image.mp hj
    exact hS n hn
  obtain ⟨A,hA,h⟩ := Class41.eventually_linear_windingCharacterIndex_bounds R hR
  refine ⟨2*Real.pi*A,by positivity,?_⟩
  filter_upwards [h] with N hN
  intro n hn M k
  obtain ⟨hlo,hhi⟩ := hN (p n) (Finset.mem_image_of_mem p hn)
  have hidx : compensatedCharacterIndex N M k n 1 = Class41.windingCharacterIndex N (p n) 1 := by
    rw [compensatedCharacterIndex_first]
    simp [Class41.windingCharacterIndex,p,add_comm]
  rw [hidx,abs_mul,abs_of_pos (by positivity : 0 < 2*Real.pi)]
  constructor
  · calc
      Real.pi*(N:ℝ) = (2*Real.pi)*((N:ℝ)/2) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hlo (by positivity)
  · simpa only [mul_assoc] using mul_le_mul_of_nonneg_left hhi (by positivity : 0 ≤ 2*Real.pi)

end PeriodicAcoustic.Class45
