import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Int.Basic
import Mathlib.Algebra.Order.Group.Abs
import Lean.Elab.Tactic.Omega

theorem abs_ternary_relation_transfer (n : ℕ) (z f : Fin n → ℤ)
    (hf : ∀ i, f i = -1 ∨ f i = 0 ∨ f i = 1)
    (hnz : ∃ i, f i ≠ 0)
    (hs : ∑ i, f i * |z i| = 0) :
    ∃ g : Fin n → ℤ, (∀ i, g i = -1 ∨ g i = 0 ∨ g i = 1) ∧
      (∀ i, g i ≠ 0 ↔ f i ≠ 0) ∧ (∃ i, g i ≠ 0) ∧ ∑ i, g i * z i = 0 := by
  classical
  let g : Fin n → ℤ := fun i => if 0 ≤ z i then f i else -f i
  have hg : ∀ i, g i = -1 ∨ g i = 0 ∨ g i = 1 := by
    intro i
    dsimp [g]
    split <;> rcases hf i with h | h | h <;> simp [h]
  have he : ∀ i, g i ≠ 0 ↔ f i ≠ 0 := by
    intro i
    dsimp [g]
    split <;> omega
  have heq : ∀ i, g i * z i = f i * |z i| := by
    intro i
    dsimp [g]
    split
    · rename_i h
      rw [abs_of_nonneg h]
    · rename_i h
      rw [abs_of_nonpos (by omega),neg_mul,mul_neg]
  refine ⟨g,hg,he,?_,?_⟩
  · obtain ⟨i,hi⟩ := hnz
    exact ⟨i,(he i).2 hi⟩
  · calc
      ∑ i, g i * z i = ∑ i, f i * |z i| := by
        apply Finset.sum_congr rfl
        intro i hi
        exact heq i
      _ = 0 := hs
