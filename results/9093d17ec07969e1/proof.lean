import Mathlib.Algebra.Order.Ring.Int
import Mathlib.Algebra.Order.Group.Abs

theorem rankTwoTerminal (b1 b2 b3 b4 b5 b6 : ℤ) (h1 : 0 < b1) (h12 : b1 < b2) (h23 : b2 < b3)
    (h34 : b3 < b4) (h45 : b4 < b5) (h56 : b5 < b6) (hR : b1 + b2 + b3 + b4 - 2*b5 = 0)
    (hS : b3 + 2*b5 - b6 = 0) : b1 ≤ |b6-b1-b2| := by
  have hnonneg : 0 ≤ b6 - b1 - b2 := by omega
  rw [abs_of_nonneg hnonneg]
  omega
