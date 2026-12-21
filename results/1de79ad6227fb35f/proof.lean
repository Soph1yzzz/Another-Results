import HubDep_8c1fb2d3ae6f7b92334f2b32f972fb8871a51d70447d47aaab0450d297a5dbcb

theorem exact_sixteen_chambers_formal (a b c d e : ℝ)
    (ha : 0 < a) (hab : a < b) (hbc : b < c) (hcd : c < d) (hde : d < e)
    (ht2 : a + b - e ≠ 0) (ht4 : a + c - e ≠ 0) (ht5 : a + d - e ≠ 0)
    (ht7 : b + c - e ≠ 0) (ht8 : b + d - e ≠ 0) (ht9 : c + d - e ≠ 0)
    (hs0 : e + a - b - c - d ≠ 0) (hs1 : e - a + b - c - d ≠ 0)
    (hs2 : e - a - b + c - d ≠ 0) (hs3 : e - a - b - c + d ≠ 0)
    (hs0_lb : -a < e + a - b - c - d) (hs3_ub : e - a - b - c + d < a) :
    (d < 2 * a ∧ 0 < a + b - c ∧ 0 < a + b - d ∧ 0 < a + c - d ∧ 0 < b + c - d) ∧
    ( ((0 < a + b - e ∧ 0 < a + c - e ∧ 0 < a + d - e ∧ 0 < b + c - e ∧ 0 < b + d - e ∧ 0 < c + d - e) ∧
       (e + a - b - c - d < 0 ∧ e - a + b - c - d < 0 ∧ e - a - b + c - d < 0 ∧ 0 < e - a - b - c + d)) ∨
      ((0 < a + b - e ∧ 0 < a + c - e ∧ 0 < a + d - e ∧ 0 < b + c - e ∧ 0 < b + d - e ∧ 0 < c + d - e) ∧
       (e + a - b - c - d < 0 ∧ e - a + b - c - d < 0 ∧ e - a - b + c - d < 0 ∧ e - a - b - c + d < 0)) ∨
      ((a + b - e < 0 ∧ 0 < a + c - e ∧ 0 < a + d - e ∧ 0 < b + c - e ∧ 0 < b + d - e ∧ 0 < c + d - e) ∧
       (e + a - b - c - d < 0 ∧ e - a + b - c - d < 0 ∧ 0 < e - a - b + c - d ∧ 0 < e - a - b - c + d)) ∨
      ((a + b - e < 0 ∧ 0 < a + c - e ∧ 0 < a + d - e ∧ 0 < b + c - e ∧ 0 < b + d - e ∧ 0 < c + d - e) ∧
       (e + a - b - c - d < 0 ∧ e - a + b - c - d < 0 ∧ e - a - b + c - d < 0 ∧ 0 < e - a - b - c + d)) ∨
      ((a + b - e < 0 ∧ a + c - e < 0 ∧ 0 < a + d - e ∧ 0 < b + c - e ∧ 0 < b + d - e ∧ 0 < c + d - e) ∧
       (e + a - b - c - d < 0 ∧ e - a + b - c - d < 0 ∧ 0 < e - a - b + c - d ∧ 0 < e - a - b - c + d)) ∨
      ((a + b - e < 0 ∧ a + c - e < 0 ∧ 0 < a + d - e ∧ 0 < b + c - e ∧ 0 < b + d - e ∧ 0 < c + d - e) ∧
       (e + a - b - c - d < 0 ∧ e - a + b - c - d < 0 ∧ e - a - b + c - d < 0 ∧ 0 < e - a - b - c + d)) ∨
      ((a + b - e < 0 ∧ a + c - e < 0 ∧ 0 < a + d - e ∧ b + c - e < 0 ∧ 0 < b + d - e ∧ 0 < c + d - e) ∧
       (e + a - b - c - d < 0 ∧ e - a + b - c - d < 0 ∧ 0 < e - a - b + c - d ∧ 0 < e - a - b - c + d)) ∨
      ((a + b - e < 0 ∧ a + c - e < 0 ∧ 0 < a + d - e ∧ b + c - e < 0 ∧ 0 < b + d - e ∧ 0 < c + d - e) ∧
       (e + a - b - c - d < 0 ∧ e - a + b - c - d < 0 ∧ e - a - b + c - d < 0 ∧ 0 < e - a - b - c + d)) ∨
      ((a + b - e < 0 ∧ a + c - e < 0 ∧ a + d - e < 0 ∧ 0 < b + c - e ∧ 0 < b + d - e ∧ 0 < c + d - e) ∧
       (e + a - b - c - d < 0 ∧ 0 < e - a + b - c - d ∧ 0 < e - a - b + c - d ∧ 0 < e - a - b - c + d)) ∨
      ((a + b - e < 0 ∧ a + c - e < 0 ∧ a + d - e < 0 ∧ 0 < b + c - e ∧ 0 < b + d - e ∧ 0 < c + d - e) ∧
       (e + a - b - c - d < 0 ∧ e - a + b - c - d < 0 ∧ 0 < e - a - b + c - d ∧ 0 < e - a - b - c + d)) ∨
      ((a + b - e < 0 ∧ a + c - e < 0 ∧ a + d - e < 0 ∧ b + c - e < 0 ∧ 0 < b + d - e ∧ 0 < c + d - e) ∧
       (e + a - b - c - d < 0 ∧ 0 < e - a + b - c - d ∧ 0 < e - a - b + c - d ∧ 0 < e - a - b - c + d)) ∨
      ((a + b - e < 0 ∧ a + c - e < 0 ∧ a + d - e < 0 ∧ b + c - e < 0 ∧ 0 < b + d - e ∧ 0 < c + d - e) ∧
       (e + a - b - c - d < 0 ∧ e - a + b - c - d < 0 ∧ 0 < e - a - b + c - d ∧ 0 < e - a - b - c + d)) ∨
      ((a + b - e < 0 ∧ a + c - e < 0 ∧ a + d - e < 0 ∧ b + c - e < 0 ∧ b + d - e < 0 ∧ 0 < c + d - e) ∧
       (e + a - b - c - d < 0 ∧ 0 < e - a + b - c - d ∧ 0 < e - a - b + c - d ∧ 0 < e - a - b - c + d)) ∨
      ((a + b - e < 0 ∧ a + c - e < 0 ∧ a + d - e < 0 ∧ b + c - e < 0 ∧ b + d - e < 0 ∧ 0 < c + d - e) ∧
       (e + a - b - c - d < 0 ∧ e - a + b - c - d < 0 ∧ 0 < e - a - b + c - d ∧ 0 < e - a - b - c + d)) ∨
      ((a + b - e < 0 ∧ a + c - e < 0 ∧ a + d - e < 0 ∧ b + c - e < 0 ∧ b + d - e < 0 ∧ c + d - e < 0) ∧
       (0 < e + a - b - c - d ∧ 0 < e - a + b - c - d ∧ 0 < e - a - b + c - d ∧ 0 < e - a - b - c + d)) ∨
      ((a + b - e < 0 ∧ a + c - e < 0 ∧ a + d - e < 0 ∧ b + c - e < 0 ∧ b + d - e < 0 ∧ c + d - e < 0) ∧
       (e + a - b - c - d < 0 ∧ 0 < e - a + b - c - d ∧ 0 < e - a - b + c - d ∧ 0 < e - a - b - c + d)) ) :=
  Odd19Coverage.exact_sixteen_chambers a b c d e ha hab hbc hcd hde ht2 ht4 ht5 ht7 ht8 ht9 hs0 hs1 hs2 hs3 hs0_lb hs3_ub
