import HubDep_f1962e436c67a36175c4d61161e91a46b7a1186563d9860774bb6b3629a6a4ab

theorem exists_evenFree_seven_of_card_ge_51_formal (O : Finset ℝ) (hpos : ∀ x ∈ O, 0 < x) (hcard : 51 ≤ O.card) : ∃ B ⊆ O, B.card = 7 ∧ ∀ A C : Finset ℝ, A ⊆ B → C ⊆ B → Disjoint A C → (A ∪ C).Nonempty → Even (A.card + C.card) → A.sum id ≠ C.sum id :=
  EvenFree7Envelope.exists_evenFree_seven_of_card_ge_51 O hpos hcard
