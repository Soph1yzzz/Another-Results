import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring
import Mathlib.Data.Int.Basic
import Std

private theorem odd_dot_mod {n : Nat} (w y : Fin n → ℤ)
    (hy : ∀ i, y i % 2 = 1) :
    (∑ i, w i * y i) % 2 = (∑ i, w i) % 2 := by
  have hy' (i : Fin n) : y i = 2 * (y i / 2) + 1 := by
    have h := hy i
    omega
  have heq : (∑ i, w i * y i) = 2 * (∑ i, w i * (y i / 2)) + ∑ i, w i := by
    calc
      (∑ i, w i * y i) = ∑ i, (2 * (w i * (y i / 2)) + w i) := by
        apply Finset.sum_congr rfl
        intro i _
        conv_lhs => rw [hy' i]
        ring
      _ = _ := by rw [Finset.sum_add_distrib, Finset.mul_sum]
  omega

theorem odd_pivot_kernel_step {n m : Nat} (w : Fin n → ℤ) (R : Fin m → Fin n → ℤ)
    (j : Fin n) (hj : w j % 2 = 1) (hs : (∑ i, w i) % 2 = 0) :
    (∃ x : Fin n → ℤ, (∀ i, x i % 2 = 1) ∧
      (∑ i, w i * x i) = 0 ∧ (∀ k, (∑ i, R k i * x i) = 0)) ↔
    (∃ y : Fin n → ℤ, (∀ i, y i % 2 = 1) ∧
      ∀ k, (∑ i, (w j * R k i - R k j * w i) * y i) = 0) := by
  have ht (k : Fin m) (t : Fin n → ℤ) :
      (∑ i, (w j * R k i - R k j * w i) * t i) =
      w j * (∑ i, R k i * t i) - R k j * (∑ i, w i * t i) := by
    calc
      (∑ i, (w j * R k i - R k j * w i) * t i) =
          ∑ i, (w j * (R k i * t i) - R k j * (w i * t i)) := by
        apply Finset.sum_congr rfl
        intro i _
        ring
      _ = _ := by rw [Finset.sum_sub_distrib, Finset.mul_sum, Finset.mul_sum]
  constructor
  · rintro ⟨x, hx, hw, hr⟩
    refine ⟨x, hx, ?_⟩
    intro k
    rw [ht, hw, hr k] <;> ring
  · rintro ⟨y, hy, h⟩
    let S : ℤ := ∑ i, w i * y i
    have hS : S % 2 = 0 := by
      change (∑ i, w i * y i) % 2 = 0
      rw [odd_dot_mod w y hy, hs]
    let x : Fin n → ℤ := fun i => w j * y i - (if i = j then S else 0)
    have hd (v : Fin n → ℤ) :
        (∑ i, v i * x i) = w j * (∑ i, v i * y i) - v j * S := by
      calc
        (∑ i, v i * x i) = ∑ i, (w j * (v i * y i) - (if i = j then v i * S else 0)) := by
          apply Finset.sum_congr rfl
          intro i _
          by_cases hi : i = j <;> simp [x, hi] <;> ring
        _ = _ := by
          rw [Finset.sum_sub_distrib, ← Finset.mul_sum] <;> simp
    refine ⟨x, ?_, ?_, ?_⟩
    · intro i
      have hm : (w j * y i) % 2 = 1 := by
        rw [Int.mul_emod, hj, hy i] <;> decide
      change (w j * y i - (if i = j then S else 0)) % 2 = 1
      by_cases hi : i = j
      · rw [if_pos hi]
        omega
      · rw [if_neg hi] <;> simpa using hm
    · rw [hd]
      change w j * S - w j * S = 0
      ring
    · intro k
      rw [hd]
      have hk := h k
      rw [ht] at hk
      exact hk
