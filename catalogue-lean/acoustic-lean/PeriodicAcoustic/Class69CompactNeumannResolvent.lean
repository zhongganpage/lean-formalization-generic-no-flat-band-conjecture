import PeriodicAcoustic.Class69WeightedTransverseSpace
import Mathlib.Analysis.Normed.Algebra.Spectrum

/-! A compact free resolvent perturbed by a small bounded real potential
gives an injective self-adjoint resolvent on the same value space. -/

noncomputable section

open scoped InnerProductSpace

namespace PeriodicAcoustic.Class69

section HilbertResolvent

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- The exact resolvent identity, while compactness and symmetry follow
from one compact resolvent and the Neumann norm bound. -/
theorem exists_compact_selfAdjoint_neumann_resolvent (R W : H →L[ℂ] H)
    (hR : IsCompactOperator R) (hRS : IsSelfAdjoint R) (hWS : IsSelfAdjoint W)
    (hRI : Function.Injective R) (hSmall : ‖R‖*‖W‖ < 1) :
    ∃ V : H →L[ℂ] H, IsCompactOperator V ∧ IsSelfAdjoint V ∧ Function.Injective V ∧
      ∀ f : H, V f = R (f-W (V f)) := by
  let A := 1+R*W
  have hNorm : ‖R*W‖ < 1 := (norm_mul_le R W).trans_lt hSmall
  have hA : IsUnit A := by
    have h := isUnit_one_sub_of_norm_lt_one (x := -(R*W)) (by rwa [norm_neg])
    simpa only [A,sub_neg_eq_add] using h
  let Y := Ring.inverse A
  let V := Y*R
  have hAY : A*Y = 1 := Ring.mul_inverse_cancel A hA
  have hYA : Y*A = 1 := Ring.inverse_mul_cancel A hA
  have hAV : A*V = R := by rw [show V = Y*R from rfl,← mul_assoc,hAY,one_mul]
  have hRstar : star R = R := hRS
  have hWstar : star W = W := hWS
  have hStar : star A = 1+W*R := by simp only [A,star_add,star_one,star_mul,hRstar,hWstar]
  have hAR : A*R = R*star A := by rw [hStar]; dsimp only [A]; noncomm_ring
  have hStarYA : star A*star Y = 1 := by
    have h := congrArg star hYA
    simpa only [star_mul,star_one] using h
  have hAVstar : A*star V = R := by
    rw [show V = Y*R from rfl,star_mul,hRstar,← mul_assoc,hAR,mul_assoc,hStarYA,mul_one]
  have hV : IsSelfAdjoint V := by
    change star V = V
    calc
      star V = Y*(A*star V) := by rw [← mul_assoc,hYA,one_mul]
      _ = V := by rw [hAVstar]
  have hVa (f : H) : V f+R (W (V f)) = R f :=
    congrArg (fun T : H →L[ℂ] H => T f) hAV
  refine ⟨V,hR.clm_comp Y,hV,?_,fun f => ?_⟩
  · intro f g hfg
    apply hRI
    have hh := congrArg A hfg
    change (A*V) f = (A*V) g at hh
    rwa [hAV] at hh
  · rw [map_sub]
    exact eq_sub_of_add_eq (hVa f)

end HilbertResolvent

end PeriodicAcoustic.Class69

