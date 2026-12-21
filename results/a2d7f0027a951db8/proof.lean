import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Ring.Int
import Mathlib.Tactic.Ring
import Mathlib.Algebra.BigOperators.Ring.Finset

open scoped BigOperators

theorem astra3_full_witness_norm150
    (S : Finset ℤ) (V : ℤ → Fin 6 → ℤ) (w : Fin 6 → ℤ) (g : ℤ)
    (hs : S.card ≤ 6)
    (hn : ∀ x ∈ S, ∑ i, V x i ^ 2 ≤ 5)
    (hi : Set.InjOn V ↑S)
    (hg : 1 ≤ g)
    (hw : ∀ i, g * w i = ∑ x ∈ S, V x i) :
    (∑ i, w i ^ 2) ≤ 150 := by
  classical
  let Z : Fin 6 → ℤ := fun i => ∑ x ∈ S, V x i
  have pair (x : ℤ) (hx : x ∈ S) (y : ℤ) (hy : y ∈ S) :
      (∑ i, V x i * V y i) ≤ 4 + (if y = x then 1 else 0) := by
    by_cases he : y = x
    · subst y; simpa [sq] using hn x hx
    rw [if_neg he, add_zero]
    have diff : 0 < ∑ i, (V x i - V y i) ^ 2 := by
      obtain ⟨i, hne⟩ : ∃ i, V x i ≠ V y i := by
        by_contra h
        apply he
        apply hi hy hx
        funext i
        by_contra hne
        exact h ⟨i, Ne.symm hne⟩
      have hpos : 0 < (V x i - V y i) ^ 2 := by
        have hne' : V x i - V y i ≠ 0 := by omega
        have hmul : 0 < (V x i - V y i) * (V x i - V y i) := by
          cases lt_or_gt_of_ne hne' with
          | inl hlt => exact mul_pos_of_neg_of_neg hlt hlt
          | inr hgt => exact mul_pos hgt hgt
        simpa [sq] using hmul
      exact Finset.sum_pos' (fun j _ => sq_nonneg _) ⟨i, Finset.mem_univ i, hpos⟩
    have expand : (∑ i, (V x i - V y i) ^ 2) =
        (∑ i, V x i ^ 2) + (∑ i, V y i ^ 2) - 2 * (∑ i, V x i * V y i) := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun i _ => by ring
    have a := hn x hx
    have b := hn y hy
    omega
  have one (x : ℤ) (hx : x ∈ S) : (∑ i, V x i * Z i) ≤ 25 := by
    calc
      (∑ i, V x i * Z i) = ∑ y ∈ S, ∑ i, V x i * V y i := by
        simp only [Z, Finset.mul_sum]
        exact Finset.sum_comm
      _ ≤ ∑ y ∈ S, (4 + if y = x then 1 else 0 : ℤ) :=
        Finset.sum_le_sum (fun y hy => pair x hx y hy)
      _ ≤ 25 := by
        simp [Finset.sum_add_distrib, hx, nsmul_eq_mul]
        omega
  have zsq : (∑ i, Z i ^ 2) ≤ 150 := by
    calc
      (∑ i, Z i ^ 2) = ∑ x ∈ S, ∑ i, V x i * Z i := by
        simp only [Z, sq, Finset.sum_mul]
        exact Finset.sum_comm
      _ ≤ ∑ _x ∈ S, (25 : ℤ) := Finset.sum_le_sum one
      _ ≤ 150 := by
        simp [nsmul_eq_mul]
        omega
  have hgg : 1 ≤ g ^ 2 := by
    rw [sq]
    have h0 : (0 : ℤ) ≤ g := by omega
    calc (1 : ℤ) = 1 * 1 := by omega
      _ ≤ g * g := mul_le_mul hg hg (by omega) h0
  calc
    (∑ i, w i ^ 2) ≤ ∑ i, g ^ 2 * w i ^ 2 := by
      apply Finset.sum_le_sum
      intro i _
      simpa only [one_mul] using mul_le_mul_of_nonneg_right hgg (sq_nonneg (w i))
    _ = ∑ i, Z i ^ 2 := by
      apply Finset.sum_congr rfl
      intro i _
      rw [show Z i = g * w i from (hw i).symm]
      ring
    _ ≤ 150 := zsq
