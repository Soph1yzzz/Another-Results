import Mathlib.Tactic

theorem mixed_repair_coefficient_cases
    (c h q s t e : ℤ)
    (hc3 : c % 3 ≠ 0) (hc2 : c % 2 = 1)
    (hh : h % 2 = 0) (hq : q % 2 = 1)
    (hslo : -6 ≤ s) (hshi : s ≤ 6)
    (helo : -1 ≤ e) (hehi : e ≤ 1)
    (hr : c*s + 3*h*t + 3*q*e = 0) :
    (s = 0 ∧ e = 0) ∨
    ((s = 3 ∨ s = -3) ∧ (e = 1 ∨ e = -1)) ∨
    ((s = 6 ∨ s = -6) ∧ e = 0) := by
  have hht : (h*t) % 2 = 0 := by
    rw [Int.mul_emod, hh]
    simp
  have hr' : c*s + 3*(h*t) + 3*q*e = 0 := by
    linear_combination hr
  interval_cases s <;> interval_cases e <;> omega
