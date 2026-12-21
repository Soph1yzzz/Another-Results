import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Finset.Card
import Mathlib.Data.Int.Basic
import Mathlib.Tactic.Ring
import Std

theorem odd_greedy_rejection_support (B : Finset ℤ) (x : ℤ) (f : ℤ → ℤ)
    (hx : 0 < x) (hxo : x % 2 = 1) (hBo : ∀ z ∈ B, z % 2 = 1)
    (hB : B.card ≤ 5)
    (hf : ∀ z ∈ B, f z = -1 ∨ f z = 0 ∨ f z = 1)
    (hl : ∀ z ∈ B, f z ≠ 0 → x < z)
    (heq : x = ∑ z ∈ B, f z * z) :
    (B.filter (fun z => f z ≠ 0)).card = 3 ∨
    (B.filter (fun z => f z ≠ 0)).card = 5 := by
  classical
  let T := B.filter (fun z => f z ≠ 0)
  have hTB : T ⊆ B := Finset.filter_subset _ _
  have hcard : T.card ≤ 5 := (Finset.card_le_card hTB).trans hB
  have hsum : x = ∑ z ∈ T, f z * z := by
    rw [heq]
    symm
    apply Finset.sum_subset hTB
    intro z hz hzt
    have hz0 : f z = 0 := by
      by_contra h
      exact hzt (Finset.mem_filter.mpr ⟨hz,h⟩)
    rw [hz0,zero_mul]
  have hmod : ∀ z ∈ T, (f z * z) % 2 = 1 := by
    intro z hz
    have hzB := hTB hz
    have hodd := hBo z hzB
    have hne := (Finset.mem_filter.mp hz).2
    rcases hf z hzB with h | h | h
    · rw [h,neg_one_mul]; omega
    · exact False.elim (hne h)
    · rw [h,one_mul]; exact hodd
  have hsum2 : (∑ z ∈ T, f z * z) =
      2 * (∑ z ∈ T, (f z * z)/2) + (T.card : ℤ) := by
    calc
      (∑ z ∈ T, f z * z) = ∑ z ∈ T, (2 * ((f z*z)/2) + 1) := by
        apply Finset.sum_congr rfl
        intro z hz
        have hh := hmod z hz
        omega
      _ = _ := by rw [Finset.sum_add_distrib,Finset.mul_sum]; simp
  have hpar : T.card % 2 = 1 := by omega
  have hnot1 : T.card ≠ 1 := by
    intro h
    obtain ⟨z,hz⟩ := Finset.card_eq_one.mp h
    have hzT : z ∈ T := by rw [hz]; simp
    have hzB := hTB hzT
    have hne := (Finset.mem_filter.mp hzT).2
    have hlt := hl z hzB hne
    have hs := hsum
    rw [hz,Finset.sum_singleton] at hs
    rcases hf z hzB with he | he | he
    · rw [he,neg_one_mul] at hs
      omega
    · exact hne he
    · rw [he,one_mul] at hs
      omega
  change T.card = 3 ∨ T.card = 5
  omega
