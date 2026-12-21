import Mathlib.Tactic

theorem rref_plane_nonpivot_test {K : Type*} [Field K] {n : ℕ}
    (u v w : Fin n → K) (i j : Fin n) (hij : i ≠ j)
    (hui : u i = 1) (huj : u j = 0) (hvi : v i = 0) (hvj : v j = 1) :
    (∃ a b : K, ∀ k : Fin n, w k = a * u k + b * v k) ↔
      (∀ k : Fin n, k ≠ i → k ≠ j → w k = w i * u k + w j * v k) := by
  constructor
  · rintro ⟨a,b,h⟩ k _ _
    have hi : w i = a := by simpa [hui,hvi] using h i
    have hj : w j = b := by simpa [huj,hvj] using h j
    rw [hi,hj]
    exact h k
  · intro h
    refine ⟨w i,w j,?_⟩
    intro k
    by_cases hki : k = i
    · subst k
      simp [hui,hvi]
    · by_cases hkj : k = j
      · subst k
        simp [huj,hvj]
      · exact h k hki hkj
