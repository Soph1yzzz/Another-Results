import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Tactic.Ring

theorem cramerTwoSpan (n : ℕ) (r s w : Fin n → ℚ) (i j : Fin n)
    (hdet : r i * s j - r j * s i ≠ 0) :
    ((∀ k, (r i * s j - r j * s i) * w k =
        (w i * s j - w j * s i) * r k + (r i * w j - r j * w i) * s k) ↔
      ∃ a b : ℚ, ∀ k, w k = a * r k + b * s k) := by
  constructor
  · intro h
    refine ⟨(w i * s j - w j * s i) / (r i * s j - r j * s i),
      (r i * w j - r j * w i) / (r i * s j - r j * s i), ?_⟩
    intro k
    rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div]
    apply (eq_div_iff hdet).2
    rw [mul_comm (w k)]
    exact h k
  · rintro ⟨a, b, h⟩ k
    rw [h i, h j, h k]
    ring
