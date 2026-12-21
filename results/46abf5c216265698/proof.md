import Mathlib.Tactic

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
    by_cases hi : A i ∈ S <;> by_cases hj : A j ∈ S
    · exact hBB (by simpa [f, hi, hj] using hij)
    · exfalso
      exact hAB j i (by simpa [f, hi, hj] using hij.symm)
    · exfalso
      exact hAB i j (by simpa [f, hi, hj] using hij)
    · exact hAA (by simpa [f, hi, hj] using hij)
  have hsub : (Finset.univ.image f) ⊆ U \ S := by
    intro x hx
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hx
    apply Finset.mem_sdiff.mpr
    by_cases hi : A i ∈ S
    · have hb : B i ∉ S := fun hb => hpair i ⟨hi, hb⟩
      simpa [f, hi] using And.intro (hB i) hb
    · simpa [f, hi] using And.intro (hA i) hi
  have hh := Finset.card_le_card hsub
  rw [Finset.card_image_of_injective _ hf, Finset.card_univ, Fintype.card_fin] at hh
  have hi : S ∩ U = S := Finset.inter_eq_left.mpr hS
  rw [Finset.card_sdiff, hi] at hh
  have hcard := Finset.card_le_card hS
  omega
