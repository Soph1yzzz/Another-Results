import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

theorem farkas_strict_gap_certificate {ι κ ν : Type}
    [DecidableEq ι] [DecidableEq κ] [DecidableEq ν]
    (I : Finset ι) (K : Finset κ) (J : Finset ν)
    (C : ι → ν → ℤ) (E : κ → ν → ℤ)
    (y : ι → ℤ) (l : κ → ℤ) (g : ν → ℤ)
    (hg : ∀ j ∈ J, 0 < g j)
    (hy : ∀ i ∈ I, 0 ≤ y i)
    (hc : ∀ i ∈ I, 0 < ∑ j ∈ J, C i j * g j)
    (he : ∀ k ∈ K, (∑ j ∈ J, E k j * g j) = 0)
    (hcol : ∀ j ∈ J, (∑ i ∈ I, y i * C i j) + (∑ k ∈ K, l k * E k j) ≤ 0)
    (hstrict : (∃ i ∈ I, 0 < y i) ∨
      (∃ j ∈ J, (∑ i ∈ I, y i * C i j) + (∑ k ∈ K, l k * E k j) < 0)) :
    False := by
  let S : ι → ℤ := fun i => ∑ j ∈ J, C i j * g j
  let T : ν → ℤ := fun j => (∑ i ∈ I, y i * C i j) + (∑ k ∈ K, l k * E k j)
  have hleft : (∑ i ∈ I, y i * S i) =
      ∑ j ∈ J, (∑ i ∈ I, y i * C i j) * g j := by
    calc
      (∑ i ∈ I, y i * S i) = ∑ i ∈ I, ∑ j ∈ J, (y i * C i j) * g j := by
        apply Finset.sum_congr rfl
        intro i hi
        simp only [S, Finset.mul_sum, mul_assoc]
      _ = ∑ j ∈ J, ∑ i ∈ I, (y i * C i j) * g j := by
        rw [Finset.sum_comm]
      _ = _ := by
        apply Finset.sum_congr rfl
        intro j hj
        rw [Finset.sum_mul]
  have hright : (∑ j ∈ J, (∑ k ∈ K, l k * E k j) * g j) = 0 := by
    calc
      (∑ j ∈ J, (∑ k ∈ K, l k * E k j) * g j) =
          ∑ j ∈ J, ∑ k ∈ K, (l k * E k j) * g j := by
        apply Finset.sum_congr rfl
        intro j hj
        rw [Finset.sum_mul]
      _ = ∑ k ∈ K, ∑ j ∈ J, (l k * E k j) * g j := by
        rw [Finset.sum_comm]
      _ = ∑ k ∈ K, l k * (∑ j ∈ J, E k j * g j) := by
        apply Finset.sum_congr rfl
        intro k hk
        simp only [Finset.mul_sum, mul_assoc]
      _ = 0 := by
        apply Finset.sum_eq_zero
        intro k hk
        simp [he k hk]
  have hid : (∑ j ∈ J, T j * g j) = ∑ i ∈ I, y i * S i := by
    simp only [T, add_mul, Finset.sum_add_distrib]
    rw [← hleft, hright, add_zero]
  have hnonl : 0 ≤ ∑ i ∈ I, y i * S i :=
    Finset.sum_nonneg (fun i hi => mul_nonneg (hy i hi) (hc i hi).le)
  have hnonr : (∑ j ∈ J, T j * g j) ≤ 0 :=
    Finset.sum_nonpos (fun j hj => mul_nonpos_of_nonpos_of_nonneg (hcol j hj) (hg j hj).le)
  rcases hstrict with ⟨i,hi,hyi⟩ | ⟨j,hj,hTj⟩
  · have hpos : 0 < y i * S i := mul_pos hyi (hc i hi)
    have hle : y i * S i ≤ ∑ k ∈ I, y k * S k :=
      Finset.single_le_sum (fun k hk => mul_nonneg (hy k hk) (hc k hk).le) hi
    linarith
  · have hpos : 0 < -(T j * g j) := by
      have hn : T j * g j < 0 := mul_neg_of_neg_of_pos hTj (hg j hj)
      linarith
    have hle : -(T j * g j) ≤ ∑ k ∈ J, -(T k * g k) :=
      Finset.single_le_sum (fun k hk => neg_nonneg.mpr
        (mul_nonpos_of_nonpos_of_nonneg (hcol k hk) (hg k hk).le)) hj
    rw [Finset.sum_neg_distrib] at hle
    linarith
