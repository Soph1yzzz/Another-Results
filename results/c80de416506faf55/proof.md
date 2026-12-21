import Mathlib.Data.Finset.Sort

theorem descending_greedy
    (Good : Finset ℤ → Prop) (xs : List ℤ)
    (hs : xs.Pairwise (fun x y => y < x))
    (B₀ : Finset ℤ) (hg : Good B₀)
    (hgt : ∀ x ∈ xs, ∀ y ∈ B₀, x < y) :
    ∃ B : Finset ℤ, Good B ∧ B₀ ⊆ B ∧
      B ⊆ B₀ ∪ xs.toFinset ∧
      ∀ x ∈ xs, x ∉ B →
        ∃ C : Finset ℤ, C ⊆ B ∧ (∀ y ∈ C, x < y) ∧ ¬ Good (insert x C) := by
  classical
  induction xs generalizing B₀ with
  | nil =>
    refine ⟨B₀, hg, fun _ h => h, ?_, ?_⟩
    · intro z hz
      exact Finset.mem_union.mpr (Or.inl hz)
    · simp
  | cons a xs ih =>
    have hpair := List.pairwise_cons.mp hs
    have htail : ∀ x ∈ xs, ∀ y ∈ B₀, x < y := by
      intro x hx y hy
      exact hgt x (List.mem_cons_of_mem a hx) y hy
    by_cases ha : Good (insert a B₀)
    · have htail' : ∀ x ∈ xs, ∀ y ∈ insert a B₀, x < y := by
        intro x hx y hy
        rcases Finset.mem_insert.mp hy with rfl | hy
        · exact hpair.1 x hx
        · exact htail x hx y hy
      obtain ⟨B, hB, hinc, hsub, hrej⟩ := ih hpair.2 (insert a B₀) ha htail'
      refine ⟨B, hB, ?_, ?_, ?_⟩
      · intro z hz
        exact hinc (Finset.mem_insert_of_mem hz)
      · intro z hz
        rcases Finset.mem_union.mp (hsub hz) with hz | hz
        · rcases Finset.mem_insert.mp hz with rfl | hz
          · exact Finset.mem_union.mpr (Or.inr (by simp))
          · exact Finset.mem_union.mpr (Or.inl hz)
        · exact Finset.mem_union.mpr (Or.inr (by
            exact List.mem_toFinset.mpr (List.mem_cons_of_mem a (List.mem_toFinset.mp hz))))
      · intro x hx hnot
        rcases List.mem_cons.mp hx with rfl | hx
        · exact False.elim (hnot (hinc (Finset.mem_insert_self x B₀)))
        · exact hrej x hx hnot
    · obtain ⟨B, hB, hinc, hsub, hrej⟩ := ih hpair.2 B₀ hg htail
      refine ⟨B, hB, hinc, ?_, ?_⟩
      · intro z hz
        rcases Finset.mem_union.mp (hsub hz) with hz | hz
        · exact Finset.mem_union.mpr (Or.inl hz)
        · exact Finset.mem_union.mpr (Or.inr (by
            exact List.mem_toFinset.mpr (List.mem_cons_of_mem a (List.mem_toFinset.mp hz))))
      · intro x hx hnot
        rcases List.mem_cons.mp hx with rfl | hx
        · exact ⟨B₀, hinc, hgt x (by simp), ha⟩
        · exact hrej x hx hnot
