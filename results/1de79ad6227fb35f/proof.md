import Mathlib.Tactic.Linarith
import Mathlib.Data.Real.Basic

namespace Odd19Coverage

theorem exact_sixteen_chambers (a b c d e : ℝ)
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
       (e + a - b - c - d < 0 ∧ 0 < e - a + b - c - d ∧ 0 < e - a - b + c - d ∧ 0 < e - a - b - c + d)) ) := by
  have hneg : ∀ x : ℝ, x ≠ 0 → ¬ (0 < x) → x < 0 := fun x hne hnot =>
    lt_of_le_of_ne (not_lt.mp hnot) hne
  refine ⟨⟨by linarith, by linarith, by linarith, by linarith, by linarith⟩, ?_⟩
  by_cases h2 : 0 < a + b - e
  · by_cases h3s : 0 < e - a - b - c + d
    · left
      exact ⟨⟨by linarith, by linarith, by linarith, by linarith, by linarith, by linarith⟩,
        ⟨by linarith, by linarith, by linarith, h3s⟩⟩
    · have h3sn := hneg _ hs3 h3s
      right; left
      exact ⟨⟨by linarith, by linarith, by linarith, by linarith, by linarith, by linarith⟩,
        ⟨by linarith, by linarith, by linarith, h3sn⟩⟩
  · have h2n := hneg _ ht2 h2
    by_cases h4 : 0 < a + c - e
    · by_cases h2s : 0 < e - a - b + c - d
      · right; right; left
        exact ⟨⟨h2n, h4, by linarith, by linarith, by linarith, by linarith⟩,
          ⟨by linarith, by linarith, h2s, by linarith⟩⟩
      · have h2sn := hneg _ hs2 h2s
        right; right; right; left
        exact ⟨⟨h2n, h4, by linarith, by linarith, by linarith, by linarith⟩,
          ⟨by linarith, by linarith, h2sn, by linarith⟩⟩
    · have h4n := hneg _ ht4 h4
      by_cases h5 : 0 < a + d - e
      · by_cases h7 : 0 < b + c - e
        · by_cases h2s : 0 < e - a - b + c - d
          · right; right; right; right; left
            exact ⟨⟨h2n, h4n, h5, h7, by linarith, by linarith⟩,
              ⟨by linarith, by linarith, h2s, by linarith⟩⟩
          · have h2sn := hneg _ hs2 h2s
            right; right; right; right; right; left
            exact ⟨⟨h2n, h4n, h5, h7, by linarith, by linarith⟩,
              ⟨by linarith, by linarith, h2sn, by linarith⟩⟩
        · have h7n := hneg _ ht7 h7
          by_cases h2s : 0 < e - a - b + c - d
          · right; right; right; right; right; right; left
            exact ⟨⟨h2n, h4n, h5, h7n, by linarith, by linarith⟩,
              ⟨by linarith, by linarith, h2s, by linarith⟩⟩
          · have h2sn := hneg _ hs2 h2s
            right; right; right; right; right; right; right; left
            exact ⟨⟨h2n, h4n, h5, h7n, by linarith, by linarith⟩,
              ⟨by linarith, by linarith, h2sn, by linarith⟩⟩
      · have h5n := hneg _ ht5 h5
        by_cases h7 : 0 < b + c - e
        · by_cases h1s : 0 < e - a + b - c - d
          · right; right; right; right; right; right; right; right; left
            exact ⟨⟨h2n, h4n, h5n, h7, by linarith, by linarith⟩,
              ⟨by linarith, h1s, by linarith, by linarith⟩⟩
          · have h1sn := hneg _ hs1 h1s
            right; right; right; right; right; right; right; right; right; left
            exact ⟨⟨h2n, h4n, h5n, h7, by linarith, by linarith⟩,
              ⟨by linarith, h1sn, by linarith, by linarith⟩⟩
        · have h7n := hneg _ ht7 h7
          by_cases h8 : 0 < b + d - e
          · by_cases h1s : 0 < e - a + b - c - d
            · right; right; right; right; right; right; right; right; right; right; left
              exact ⟨⟨h2n, h4n, h5n, h7n, h8, by linarith⟩,
                ⟨by linarith, h1s, by linarith, by linarith⟩⟩
            · have h1sn := hneg _ hs1 h1s
              right; right; right; right; right; right; right; right; right; right; right; left
              exact ⟨⟨h2n, h4n, h5n, h7n, h8, by linarith⟩,
                ⟨by linarith, h1sn, by linarith, by linarith⟩⟩
          · have h8n := hneg _ ht8 h8
            by_cases h9 : 0 < c + d - e
            · by_cases h1s : 0 < e - a + b - c - d
              · right; right; right; right; right; right; right; right; right; right; right; right; left
                exact ⟨⟨h2n, h4n, h5n, h7n, h8n, h9⟩,
                  ⟨by linarith, h1s, by linarith, by linarith⟩⟩
              · have h1sn := hneg _ hs1 h1s
                right; right; right; right; right; right; right; right; right; right; right; right; right; left
                exact ⟨⟨h2n, h4n, h5n, h7n, h8n, h9⟩,
                  ⟨by linarith, h1sn, by linarith, by linarith⟩⟩
            · have h9n := hneg _ ht9 h9
              by_cases h0s : 0 < e + a - b - c - d
              · right; right; right; right; right; right; right; right; right; right; right; right; right; right; left
                exact ⟨⟨h2n, h4n, h5n, h7n, h8n, h9n⟩,
                  ⟨h0s, by linarith, by linarith, by linarith⟩⟩
              · have h0sn := hneg _ hs0 h0s
                right; right; right; right; right; right; right; right; right; right; right; right; right; right; right
                exact ⟨⟨h2n, h4n, h5n, h7n, h8n, h9n⟩,
                  ⟨h0sn, by linarith, by linarith, by linarith⟩⟩

end Odd19Coverage
