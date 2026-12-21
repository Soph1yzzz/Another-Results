import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Finset.Basic
import Mathlib.Data.Int.Basic
import Mathlib.Tactic.Ring
import Std

theorem odd_extension_preserves_ternary_free (S : Finset ℤ) (o : ℤ)
    (he : ∀ z ∈ S, z % 2 = 0) (ho : o % 2 = 1)
    (hS : ∀ w : ℤ → ℤ, (∀ z ∈ S, w z = -1 ∨ w z = 0 ∨ w z = 1) →
      (∑ z ∈ S, w z * z) = 0 → ∀ z ∈ S, w z = 0) :
    ∀ w : ℤ → ℤ, (∀ z ∈ insert o S, w z = -1 ∨ w z = 0 ∨ w z = 1) →
      (∑ z ∈ insert o S, w z * z) = 0 → ∀ z ∈ insert o S, w z = 0 := by
  classical
  have hon : o ∉ S := by
    intro h
    have h0 := he o h
    omega
  intro w hw hsum z hz
  rw [Finset.sum_insert hon] at hsum
  have hE : (∑ x ∈ S, w x * x) = 2 * (∑ x ∈ S, w x * (x / 2)) := by
    calc
      (∑ x ∈ S, w x * x) = ∑ x ∈ S, 2 * (w x * (x / 2)) := by
        apply Finset.sum_congr rfl
        intro x hx
        have hx2 : x = 2 * (x / 2) := by
          have h0 := he x hx
          omega
        calc
          w x * x = w x * (2 * (x / 2)) := congrArg (fun y => w x * y) hx2
          _ = 2 * (w x * (x / 2)) := by ring
      _ = _ := by rw [Finset.mul_sum]
  have hwo : w o = 0 := by
    rcases hw o (Finset.mem_insert_self o S) with h | h | h
    · rw [h, hE] at hsum
      omega
    · exact h
    · rw [h, hE] at hsum
      omega
  have hs : (∑ x ∈ S, w x * x) = 0 := by simpa [hwo] using hsum
  rcases Finset.mem_insert.mp hz with rfl | hz
  · exact hwo
  · exact hS w (fun x hx => hw x (Finset.mem_insert_of_mem hx)) hs z hz
