import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Int.Basic
import Lean.Elab.Tactic.Omega

theorem normalize_first_nonzero_ternary (n : ℕ) (z f : Fin n → ℤ)
    (hf : ∀ i, f i = -1 ∨ f i = 0 ∨ f i = 1)
    (hnz : ∃ i, f i ≠ 0) (hs : ∑ i, f i * z i = 0) :
    ∃ g : Fin n → ℤ, (∀ i, g i = -1 ∨ g i = 0 ∨ g i = 1) ∧
      (∀ i, g i ≠ 0 ↔ f i ≠ 0) ∧
      (∃ j, g j = 1 ∧ ∀ i, i < j → g i = 0) ∧
      ∑ i, g i * z i = 0 := by
  classical
  let T := Finset.univ.filter (fun i => f i ≠ 0)
  have hT : T.Nonempty := by
    obtain ⟨i,hi⟩ := hnz
    exact ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hi⟩⟩
  let j := T.min' hT
  have hj : j ∈ T := Finset.min'_mem _ _
  have hfj : f j ≠ 0 := (Finset.mem_filter.mp hj).2
  have hfirst : ∀ i, i < j → f i = 0 := by
    intro i hi
    by_contra h
    have hm : i ∈ T := Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩
    have hl : j ≤ i := Finset.min'_le _ _ hm
    exact (not_le_of_gt hi) hl
  have hjsgn : f j = 1 ∨ f j = -1 := by
    rcases hf j with h | h | h
    · exact Or.inr h
    · exact False.elim (hfj h)
    · exact Or.inl h
  rcases hjsgn with h | h
  · exact ⟨f,hf,(fun _ => Iff.rfl),⟨j,h,hfirst⟩,hs⟩
  · let g : Fin n → ℤ := fun i => -f i
    refine ⟨g,?_,?_,?_,?_⟩
    · intro i
      dsimp [g]
      rcases hf i with hi | hi | hi <;> simp [hi]
    · intro i
      dsimp [g]
      omega
    · refine ⟨j,?_,?_⟩
      · dsimp [g]; omega
      · intro i hi
        simp [g,hfirst i hi]
    · calc
        ∑ i, g i * z i = ∑ i, -(f i*z i) := by
          apply Finset.sum_congr rfl
          intro i hi
          simp [g,neg_mul]
        _ = -(∑ i, f i*z i) := Finset.sum_neg_distrib (fun i => f i*z i)
        _ = 0 := by rw [hs,neg_zero]
