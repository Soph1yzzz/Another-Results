import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Algebra.Algebra.Rat
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

theorem integer_model_preserves_zero {ι : Type} [Fintype ι]
    (xs : List ℝ) (f : ℝ →ₗ[ℚ] ℚ) (D : Nat) (g : ℝ → Int)
    (hg : ∀ x∈xs, (g x : ℚ) = (D : ℚ) * f x)
    (a : ι → ℝ) (ha : ∀ i, a i ∈ xs) (k : ι → ℤ)
    (hzero : (∑ i, k i • a i) = 0) :
    (∑ i, k i * g (a i)) = 0 := by
  classical
  have hf : (∑ i, k i • f (a i)) = 0 := by
    have h := congrArg f hzero
    simpa only [map_sum, map_zsmul, map_zero] using h
  have hh : (∑ i, (k i : ℚ) * f (a i)) = 0 := by
    simpa only [zsmul_eq_mul] using hf
  have hr : (∑ i, (k i : ℚ) * (g (a i) : ℚ)) = 0 := by
    calc
      (∑ i, (k i : ℚ) * (g (a i) : ℚ)) =
          ∑ i, (D : ℚ) * ((k i : ℚ) * f (a i)) := by
            apply Finset.sum_congr rfl
            intro i hi
            rw [hg (a i) (ha i)]
            ring
      _ = (D : ℚ) * (∑ i, (k i : ℚ) * f (a i)) := by
        rw [Finset.mul_sum]
      _ = 0 := by rw [hh, mul_zero]
  exact_mod_cast hr
