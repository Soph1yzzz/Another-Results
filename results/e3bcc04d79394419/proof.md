import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith

theorem affine_eight_ordered_four_tests (x0 x1 x2 x3 x4 x5 x6 x7 : ℝ)
    (h0 : x0 < x1) (h1 : x1 < x2) (h2 : x2 < x3) (h3 : x3 < x4) (h4 : x4 < x5) (h5 : x5 < x6) (h6 : x6 < x7) :
    ¬ (
      (x0+x6 = x4+x5 ∨ x0+x7 = x4+x5 ∨ x0+x7 = x4+x6 ∨ x0+x7 = x5+x6 ∨ x4+x7 = x5+x6) ∧
      (x0+x6 = x3+x5 ∨ x0+x7 = x3+x5 ∨ x0+x7 = x3+x6 ∨ x0+x7 = x5+x6 ∨ x3+x7 = x5+x6) ∧
      (x0+x4 = x1+x3 ∨ x0+x7 = x1+x3 ∨ x0+x7 = x1+x4 ∨ x0+x7 = x3+x4 ∨ x1+x7 = x3+x4) ∧
      (x0+x4 = x1+x2 ∨ x0+x7 = x1+x2 ∨ x0+x7 = x1+x4 ∨ x0+x7 = x2+x4 ∨ x1+x7 = x2+x4)
    ) := by
  intro h
  rcases h with ⟨c34, c33, c12, c6⟩
  rcases c34 with e0_0 | e0_1 | e0_2 | e0_3 | e0_4
  · rcases c12 with e1_0 | e1_1 | e1_2 | e1_3 | e1_4
    · rcases c6 with e2_0 | e2_1 | e2_2 | e2_3 | e2_4
      · linarith only [h0, h1, h2, h3, h4, h5, h6, e0_0, e1_0, e2_0]
      · linarith only [h0, h1, h2, h3, h4, h5, h6, e0_0, e1_0, e2_1]
      · linarith only [h0, h1, h2, h3, h4, h5, h6, e0_0, e1_0, e2_2]
      · linarith only [h0, h1, h2, h3, h4, h5, h6, e0_0, e1_0, e2_3]
      · linarith only [h0, h1, h2, h3, h4, h5, h6, e0_0, e1_0, e2_4]
    · linarith only [h0, h1, h2, h3, h4, h5, h6, e0_0, e1_1]
    · linarith only [h0, h1, h2, h3, h4, h5, h6, e0_0, e1_2]
    · linarith only [h0, h1, h2, h3, h4, h5, h6, e0_0, e1_3]
    · linarith only [h0, h1, h2, h3, h4, h5, h6, e0_0, e1_4]
  · rcases c12 with e1_0 | e1_1 | e1_2 | e1_3 | e1_4
    · rcases c6 with e2_0 | e2_1 | e2_2 | e2_3 | e2_4
      · linarith only [h0, h1, h2, h3, h4, h5, h6, e0_1, e1_0, e2_0]
      · linarith only [h0, h1, h2, h3, h4, h5, h6, e0_1, e1_0, e2_1]
      · linarith only [h0, h1, h2, h3, h4, h5, h6, e0_1, e1_0, e2_2]
      · linarith only [h0, h1, h2, h3, h4, h5, h6, e0_1, e1_0, e2_3]
      · linarith only [h0, h1, h2, h3, h4, h5, h6, e0_1, e1_0, e2_4]
    · linarith only [h0, h1, h2, h3, h4, h5, h6, e0_1, e1_1]
    · linarith only [h0, h1, h2, h3, h4, h5, h6, e0_1, e1_2]
    · linarith only [h0, h1, h2, h3, h4, h5, h6, e0_1, e1_3]
    · linarith only [h0, h1, h2, h3, h4, h5, h6, e0_1, e1_4]
  · rcases c12 with e1_0 | e1_1 | e1_2 | e1_3 | e1_4
    · rcases c6 with e2_0 | e2_1 | e2_2 | e2_3 | e2_4
      · linarith only [h0, h1, h2, h3, h4, h5, h6, e0_2, e1_0, e2_0]
      · linarith only [h0, h1, h2, h3, h4, h5, h6, e0_2, e1_0, e2_1]
      · linarith only [h0, h1, h2, h3, h4, h5, h6, e0_2, e1_0, e2_2]
      · linarith only [h0, h1, h2, h3, h4, h5, h6, e0_2, e1_0, e2_3]
      · linarith only [h0, h1, h2, h3, h4, h5, h6, e0_2, e1_0, e2_4]
    · linarith only [h0, h1, h2, h3, h4, h5, h6, e0_2, e1_1]
    · linarith only [h0, h1, h2, h3, h4, h5, h6, e0_2, e1_2]
    · linarith only [h0, h1, h2, h3, h4, h5, h6, e0_2, e1_3]
    · linarith only [h0, h1, h2, h3, h4, h5, h6, e0_2, e1_4]
  · rcases c12 with e1_0 | e1_1 | e1_2 | e1_3 | e1_4
    · rcases c6 with e2_0 | e2_1 | e2_2 | e2_3 | e2_4
      · linarith only [h0, h1, h2, h3, h4, h5, h6, e0_3, e1_0, e2_0]
      · linarith only [h0, h1, h2, h3, h4, h5, h6, e0_3, e1_0, e2_1]
      · linarith only [h0, h1, h2, h3, h4, h5, h6, e0_3, e1_0, e2_2]
      · linarith only [h0, h1, h2, h3, h4, h5, h6, e0_3, e1_0, e2_3]
      · linarith only [h0, h1, h2, h3, h4, h5, h6, e0_3, e1_0, e2_4]
    · linarith only [h0, h1, h2, h3, h4, h5, h6, e0_3, e1_1]
    · linarith only [h0, h1, h2, h3, h4, h5, h6, e0_3, e1_2]
    · linarith only [h0, h1, h2, h3, h4, h5, h6, e0_3, e1_3]
    · linarith only [h0, h1, h2, h3, h4, h5, h6, e0_3, e1_4]
  · rcases c33 with e1_0 | e1_1 | e1_2 | e1_3 | e1_4
    · rcases c12 with e2_0 | e2_1 | e2_2 | e2_3 | e2_4
      · rcases c6 with e3_0 | e3_1 | e3_2 | e3_3 | e3_4
        · linarith only [h0, h1, h2, h3, h4, h5, h6, e0_4, e1_0, e2_0, e3_0]
        · linarith only [h0, h1, h2, h3, h4, h5, h6, e0_4, e1_0, e2_0, e3_1]
        · linarith only [h0, h1, h2, h3, h4, h5, h6, e0_4, e1_0, e2_0, e3_2]
        · linarith only [h0, h1, h2, h3, h4, h5, h6, e0_4, e1_0, e2_0, e3_3]
        · linarith only [h0, h1, h2, h3, h4, h5, h6, e0_4, e1_0, e2_0, e3_4]
      · linarith only [h0, h1, h2, h3, h4, h5, h6, e0_4, e1_0, e2_1]
      · linarith only [h0, h1, h2, h3, h4, h5, h6, e0_4, e1_0, e2_2]
      · linarith only [h0, h1, h2, h3, h4, h5, h6, e0_4, e1_0, e2_3]
      · linarith only [h0, h1, h2, h3, h4, h5, h6, e0_4, e1_0, e2_4]
    · rcases c12 with e2_0 | e2_1 | e2_2 | e2_3 | e2_4
      · rcases c6 with e3_0 | e3_1 | e3_2 | e3_3 | e3_4
        · linarith only [h0, h1, h2, h3, h4, h5, h6, e0_4, e1_1, e2_0, e3_0]
        · linarith only [h0, h1, h2, h3, h4, h5, h6, e0_4, e1_1, e2_0, e3_1]
        · linarith only [h0, h1, h2, h3, h4, h5, h6, e0_4, e1_1, e2_0, e3_2]
        · linarith only [h0, h1, h2, h3, h4, h5, h6, e0_4, e1_1, e2_0, e3_3]
        · linarith only [h0, h1, h2, h3, h4, h5, h6, e0_4, e1_1, e2_0, e3_4]
      · linarith only [h0, h1, h2, h3, h4, h5, h6, e0_4, e1_1, e2_1]
      · linarith only [h0, h1, h2, h3, h4, h5, h6, e0_4, e1_1, e2_2]
      · linarith only [h0, h1, h2, h3, h4, h5, h6, e0_4, e1_1, e2_3]
      · linarith only [h0, h1, h2, h3, h4, h5, h6, e0_4, e1_1, e2_4]
    · rcases c12 with e2_0 | e2_1 | e2_2 | e2_3 | e2_4
      · rcases c6 with e3_0 | e3_1 | e3_2 | e3_3 | e3_4
        · linarith only [h0, h1, h2, h3, h4, h5, h6, e0_4, e1_2, e2_0, e3_0]
        · linarith only [h0, h1, h2, h3, h4, h5, h6, e0_4, e1_2, e2_0, e3_1]
        · linarith only [h0, h1, h2, h3, h4, h5, h6, e0_4, e1_2, e2_0, e3_2]
        · linarith only [h0, h1, h2, h3, h4, h5, h6, e0_4, e1_2, e2_0, e3_3]
        · linarith only [h0, h1, h2, h3, h4, h5, h6, e0_4, e1_2, e2_0, e3_4]
      · linarith only [h0, h1, h2, h3, h4, h5, h6, e0_4, e1_2, e2_1]
      · linarith only [h0, h1, h2, h3, h4, h5, h6, e0_4, e1_2, e2_2]
      · linarith only [h0, h1, h2, h3, h4, h5, h6, e0_4, e1_2, e2_3]
      · linarith only [h0, h1, h2, h3, h4, h5, h6, e0_4, e1_2, e2_4]
    · linarith only [h0, h1, h2, h3, h4, h5, h6, e0_4, e1_3]
    · linarith only [h0, h1, h2, h3, h4, h5, h6, e0_4, e1_4]
