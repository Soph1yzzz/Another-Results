import Mathlib.Data.Finset.Sort
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Int.Basic
import Std

private theorem list_length_three (l : List ℤ) (h : l.length=3) :
    ∃ a b c, l=[a,b,c] := by
  rcases l with _ | ⟨a,l⟩
  · simp at h
  rcases l with _ | ⟨b,l⟩
  · simp at h
  rcases l with _ | ⟨c,l⟩
  · simp at h
  rcases l with _ | ⟨d,l⟩
  · exact ⟨a,b,c,rfl⟩
  · simp at h

theorem sorted_triple_from_ternary_support (B : Finset ℤ) (x : ℤ) (f : ℤ → ℤ)
    (hx : 0 < x) (hf : ∀ z ∈ B, f z = -1 ∨ f z = 0 ∨ f z = 1)
    (hl : ∀ z ∈ B, f z ≠ 0 → x < z)
    (heq : x = ∑ z ∈ B, f z * z)
    (hc : (B.filter (fun z => f z ≠ 0)).card = 3) :
    ∃ u v w s t r : ℤ, u∈B ∧ v∈B ∧ w∈B ∧ 0<x ∧ x<u ∧ u<v ∧ v<w ∧
      (s = -1 ∨ s = 1) ∧ (t = -1 ∨ t = 1) ∧ (r = -1 ∨ r = 1) ∧ x = s*u+t*v+r*w := by
  classical
  let T := B.filter (fun z => f z ≠ 0)
  let L := T.sort (fun x y : ℤ => x≤y)
  have hs : L.Pairwise (fun x y => x<y) := List.sortedLT_iff_pairwise.mp (Finset.sortedLT_sort T)
  have hlen : L.length=3 := by simpa [L,T] using hc
  obtain ⟨u,v,w,hL⟩ := list_length_three L hlen
  have hu : u ∈ T := by
    have hu : u ∈ L := by rw [hL]; simp
    simpa [L] using hu
  have hv : v ∈ T := by
    have hv : v ∈ L := by rw [hL]; simp
    simpa [L] using hv
  have hw : w ∈ T := by
    have hw : w ∈ L := by rw [hL]; simp
    simpa [L] using hw
  rw [hL] at hs
  have huv : u<v := (List.pairwise_cons.mp hs).1 _ (by simp)
  have hvw : v<w := (List.pairwise_cons.mp (List.pairwise_cons.mp hs).2).1 _ (by simp)
  have huB := (Finset.mem_filter.mp hu).1
  have hvB := (Finset.mem_filter.mp hv).1
  have hwB := (Finset.mem_filter.mp hw).1
  have sign : ∀ y∈T, f y = -1 ∨ f y = 1 := by
    intro y hy
    rcases hf y (Finset.mem_filter.mp hy).1 with h|h|h
    · exact Or.inl h
    · exact False.elim ((Finset.mem_filter.mp hy).2 h)
    · exact Or.inr h
  have hT : T = {u,v,w} := by
    ext y
    have hmem : y ∈ L ↔ y ∈ T := by simp [L]
    rw [hL] at hmem
    simpa using hmem.symm
  have hsum : x = ∑ z ∈ T, f z * z := by
    rw [heq]
    symm
    apply Finset.sum_subset (Finset.filter_subset _ _)
    intro z hz hzt
    have hf0 : f z = 0 := by
      by_contra h
      exact hzt (Finset.mem_filter.mpr ⟨hz,h⟩)
    simp [hf0]
  rw [hT, Finset.sum_insert (by simp; omega), Finset.sum_insert (by simp; omega), Finset.sum_singleton] at hsum
  exact ⟨u,v,w,f u,f v,f w,huB,hvB,hwB,hx,hl u huB (Finset.mem_filter.mp hu).2,huv,hvw,sign u hu,sign v hv,sign w hw,by omega⟩
