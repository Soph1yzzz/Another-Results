import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Fin

theorem matching_omission_bound {α : Type*} [DecidableEq α] {n : ℕ}
    (U S : Finset α) (A B : Fin n → α)
    (hS : S ⊆ U)
    (hA : ∀ i, A i ∈ U) (hB : ∀ i, B i ∈ U)
    (hAA : Function.Injective A) (hBB : Function.Injective B)
    (hAB : ∀ i j, A i ≠ B j)
    (hpair : ∀ i, ¬ (A i ∈ S ∧ B i ∈ S)) :
    S.card + n ≤ U.card := by
  let f : Fin n → α := fun i => if A i ∈ S then B i else A i
  have hf : Function.Injective f := by
    intro i j hij
    dsimp only [f] at hij
    by_cases hi : A i ∈ S <;> by_cases hj : A j ∈ S
    · simp [hi, hj] at hij
      exact hBB hij
    · simp [hi, hj] at hij
      exact False.elim (hAB j i hij.symm)
    · simp [hi, hj] at hij
      exact False.elim (hAB i j hij)
    · simp [hi, hj] at hij
      exact hAA hij
  have hsub : (Finset.univ.image f) ⊆ U \ S := by
    intro x hx
    cases Finset.mem_image.mp hx with
    | intro i h =>
      cases h with
      | intro _ hfx =>
        rw [← hfx]
        apply Finset.mem_sdiff.mpr
        dsimp only [f]
        by_cases hi : A i ∈ S
        · rw [if_pos hi]
          exact And.intro (hB i) (fun hb => hpair i ⟨hi, hb⟩)
        · rw [if_neg hi]
          exact And.intro (hA i) hi
  have hh := Finset.card_le_card hsub
  rw [Finset.card_image_of_injective _ hf, Finset.card_univ, Fintype.card_fin] at hh
  have hi : S ∩ U = S := Finset.inter_eq_left.mpr hS
  rw [Finset.card_sdiff, hi] at hh
  have hcard := Finset.card_le_card hS
  omega
