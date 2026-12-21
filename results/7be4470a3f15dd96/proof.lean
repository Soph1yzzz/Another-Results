import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Int.Basic
import Lean.Elab.Tactic.Omega

theorem odd_ternary_zero_support_even_ge4 (n : ℕ) (z f : Fin n → ℤ)
    (hp : ∀ i, 0 < z i) (ho : ∀ i, z i % 2 = 1)
    (hinj : Function.Injective z)
    (hf : ∀ i, f i = -1 ∨ f i = 0 ∨ f i = 1)
    (hnz : ∃ i, f i ≠ 0)
    (hs : ∑ i, f i * z i = 0) :
    4 ≤ (Finset.univ.filter (fun i => f i ≠ 0)).card ∧
      (Finset.univ.filter (fun i => f i ≠ 0)).card % 2 = 0 := by
  classical
  let T := Finset.univ.filter (fun i => f i ≠ 0)
  change 4 ≤ T.card ∧ T.card % 2 = 0
  have hsum : ∑ i ∈ T, f i * z i = 0 := by
    rw [← hs]
    apply Finset.sum_subset
    · exact Finset.subset_univ _
    · intro i hi hit
      have h0 : f i = 0 := by
        by_contra h
        exact hit (Finset.mem_filter.mpr ⟨hi,h⟩)
      rw [h0,zero_mul]
  have hmod : ∀ i ∈ T, (f i * z i) % 2 = 1 := by
    intro i hi
    have hn := (Finset.mem_filter.mp hi).2
    have hodd := ho i
    rcases hf i with h | h | h
    · rw [h,neg_one_mul]; omega
    · exact False.elim (hn h)
    · rw [h,one_mul]; exact hodd
  have hs2 : (∑ i ∈ T, f i*z i) =
      2 * (∑ i ∈ T, (f i*z i)/2) + (T.card : ℤ) := by
    calc
      _ = ∑ i ∈ T, (2 * ((f i*z i)/2) + 1) := by
        apply Finset.sum_congr rfl
        intro i hi
        have hh := hmod i hi
        omega
      _ = _ := by rw [Finset.sum_add_distrib,Finset.mul_sum]; simp
  have heven : T.card % 2 = 0 := by omega
  have hpositive : 0 < T.card := by
    obtain ⟨i,hi⟩ := hnz
    exact Finset.card_pos.mpr ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hi⟩⟩
  have hnot2 : T.card ≠ 2 := by
    intro h2
    obtain ⟨i,j,hij,hT⟩ := Finset.card_eq_two.mp h2
    have hi : i ∈ T := by rw [hT]; simp
    have hj : j ∈ T := by rw [hT]; simp
    have hfi := (Finset.mem_filter.mp hi).2
    have hfj := (Finset.mem_filter.mp hj).2
    have hzi := hp i
    have hzj := hp j
    have hzneq : z i ≠ z j := fun h => hij (hinj h)
    have hh := hsum
    rw [hT,Finset.sum_insert (show i ∉ ({j} : Finset (Fin n)) by simpa using hij),Finset.sum_singleton] at hh
    rcases hf i with h | h | h <;> rcases hf j with h' | h' | h' <;>
      simp only [h,h',neg_one_mul,one_mul,zero_mul] at hh <;> omega
  exact ⟨by omega,heven⟩
