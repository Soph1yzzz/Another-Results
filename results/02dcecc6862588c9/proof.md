import Std
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Range

theorem finite_coloring_certificate_clique_bound (S : Finset ℕ) (n k : ℕ)
    (adj : ℕ → ℕ → Bool) (color : ℕ → ℕ)
    (hs : ∀ i ∈ S, i < n)
    (hcheck : (List.range n).all (fun i =>
      decide (color i < k) && (List.range n).all (fun j =>
        !adj i j || decide (color i ≠ color j))) = true)
    (hclique : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → adj i j = true) :
    S.card ≤ k := by
  classical
  have hcol : ∀ i, i < n → color i < k ∧ ∀ j, j < n → adj i j = true → color i ≠ color j := by
    intro i hi
    have hh := List.all_eq_true.mp hcheck i (List.mem_range.mpr hi)
    simp only [Bool.and_eq_true,decide_eq_true_eq] at hh
    refine ⟨hh.1,?_⟩
    intro j hj hadj
    have h := List.all_eq_true.mp hh.2 j (List.mem_range.mpr hj)
    simpa [hadj] using h
  have hinj : Set.InjOn color ↑S := by
    intro i hi j hj heq
    by_contra hne
    exact ((hcol i (hs i hi)).2 j (hs j hj) (hclique i hi j hj hne)) heq
  have hsub : S.image color ⊆ Finset.range k := by
    intro c hc
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hc
    exact Finset.mem_range.mpr (hcol i (hs i hi)).1
  have h := Finset.card_le_card hsub
  rwa [Finset.card_image_of_injOn hinj,Finset.card_range] at h
