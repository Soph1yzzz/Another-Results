import Mathlib.Algebra.Field.Defs

theorem rref_plane_nonpivot_test {K : Type*} [Field K] {n : ℕ}
    (u v w : Fin n → K) (i j : Fin n) (hij : i ≠ j)
    (hui : u i = 1) (huj : u j = 0) (hvi : v i = 0) (hvj : v j = 1) :
    (∃ a b : K, ∀ k : Fin n, w k = a * u k + b * v k) ↔
      (∀ k : Fin n, k ≠ i → k ≠ j → w k = w i * u k + w j * v k) := by
  constructor
  · intro ⟨a, b, h⟩ k _ _
    have hi : w i = a := by
      have h1 := h i
      rw [hui, hvi, mul_one, mul_zero, add_zero] at h1
      exact h1
    have hj : w j = b := by
      have h2 := h j
      rw [huj, hvj, mul_zero, mul_one, zero_add] at h2
      exact h2
    rw [hi, hj]
    exact h k
  · intro h
    refine ⟨w i, w j, ?_⟩
    intro k
    by_cases hki : k = i
    · subst hki
      rw [hui, hvi, mul_one, mul_zero, add_zero]
    · by_cases hkj : k = j
      · subst hkj
        rw [huj, hvj, mul_zero, mul_one, zero_add]
      · exact h k hki hkj
