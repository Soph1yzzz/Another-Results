import Mathlib.Data.Finset.Sort
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Finset.Basic
import Std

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


namespace GreedyRepr

def Tfree (S : Finset ℤ) : Prop :=
  ∀ w : ℤ → ℤ, (∀ z ∈ S, w z = -1 ∨ w z = 0 ∨ w z = 1) →
    (∑ z ∈ S, w z * z) = 0 → ∀ z ∈ S, w z = 0

private theorem mono (B C : Finset ℤ) (hCB : C ⊆ B) (hB : Tfree B) : Tfree C := by
  classical
  intro w hw hs z hz
  let f : ℤ → ℤ := fun x => if x∈C then w x else 0
  have hf : ∀ x ∈ B, f x = -1 ∨ f x = 0 ∨ f x = 1 := by
    intro x hx
    by_cases h : x∈C
    · simpa [f,h] using hw x h
    · simp [f,h]
  have hsum : (∑ x ∈ B, f x*x) = ∑ x ∈ C, w x*x := by
    symm
    calc
      (∑ x ∈ C, w x*x) = ∑ x ∈ C, f x*x := by
        apply Finset.sum_congr rfl
        intro x hx
        simp [f,hx]
      _ = ∑ x ∈ B, f x*x := by
        apply Finset.sum_subset hCB
        intro x hx hn
        simp [f,hn]
  have hzero := hB f hf (hsum.trans hs) z (hCB hz)
  simpa [f,hz] using hzero

theorem rejected_signed_representation (B C : Finset ℤ) (x : ℤ)
    (hCB : C ⊆ B) (hx : x ∉ B)
    (hB : Tfree B) (hbad : ¬ Tfree (insert x C)) :
    ∃ f : ℤ → ℤ, (∀ z ∈ C, f z = -1 ∨ f z = 0 ∨ f z = 1) ∧
      x = ∑ z ∈ C, f z * z := by
  classical
  have hC := mono B C hCB hB
  have hxc : x∉C := fun h => hx (hCB h)
  have hex : ∃ w : ℤ → ℤ,
      (∀ z ∈ insert x C, w z = -1 ∨ w z = 0 ∨ w z = 1) ∧
      (∑ z ∈ insert x C, w z*z) = 0 ∧
      ∃ z ∈ insert x C, w z ≠ 0 := by
    by_contra h
    apply hbad
    intro w hw hs z hz
    by_contra hn
    exact h ⟨w,hw,hs,z,hz,hn⟩
  obtain ⟨w, hw, hs, z, hz, hn⟩ := hex
  have hwC : ∀ z ∈ C, w z = -1 ∨ w z = 0 ∨ w z = 1 :=
    fun z hz => hw z (Finset.mem_insert_of_mem hz)
  rw [Finset.sum_insert hxc] at hs
  have hwx : w x ≠ 0 := by
    intro h
    have hsC : (∑ z ∈ C, w z*z) = 0 := by simpa [h] using hs
    rcases Finset.mem_insert.mp hz with he | hzC
    · exact hn (by simpa [he] using h)
    · exact hn (hC w hwC hsC z hzC)
  rcases hw x (Finset.mem_insert_self x C) with h | h | h
  · refine ⟨w,hwC,?_⟩
    rw [h] at hs
    omega
  · exact False.elim (hwx h)
  · refine ⟨fun z => -w z, ?_, ?_⟩
    · intro z hz
      rcases hwC z hz with he | he | he <;> simp [he]
    · have heq : (∑ z ∈ C, (-w z)*z) = -(∑ z ∈ C, w z*z) := by
        simp only [neg_mul, Finset.sum_neg_distrib]
      rw [heq]
      rw [h] at hs
      omega

end GreedyRepr

theorem strict_larger_signed_basis (xs : List ℤ)
    (hs : xs.Pairwise (fun x y => y < x)) :
    ∃ B : Finset ℤ, B ⊆ xs.toFinset ∧
      (∀ w : ℤ → ℤ, (∀ z ∈ B, w z = -1 ∨ w z = 0 ∨ w z = 1) →
        (∑ z ∈ B, w z * z) = 0 → ∀ z ∈ B, w z = 0) ∧
      ∀ x ∈ xs, x ∉ B → ∃ f : ℤ → ℤ,
        (∀ z ∈ B, f z = -1 ∨ f z = 0 ∨ f z = 1) ∧
        (∀ z ∈ B, f z ≠ 0 → x < z) ∧
        x = ∑ z ∈ B, f z * z := by
  classical
  have he : GreedyRepr.Tfree ∅ := by simp [GreedyRepr.Tfree]
  obtain ⟨B, hB, _, hsub, hrej⟩ := descending_greedy GreedyRepr.Tfree xs hs ∅ he (by simp)
  refine ⟨B, by simpa using hsub, hB, ?_⟩
  intro x hx hnot
  obtain ⟨C, hCB, hgt, hbad⟩ := hrej x hx hnot
  obtain ⟨f, hf, hsum⟩ := GreedyRepr.rejected_signed_representation B C x hCB hnot hB hbad
  let g : ℤ → ℤ := fun z => if z ∈ C then f z else 0
  refine ⟨g, ?_, ?_, ?_⟩
  · intro z hz
    by_cases hc : z ∈ C
    · simpa [g,hc] using hf z hc
    · simp [g,hc]
  · intro z hz hn
    by_cases hc : z ∈ C
    · exact hgt z hc
    · exact False.elim (hn (by simp [g,hc]))
  · calc
      x = ∑ z ∈ C, f z * z := hsum
      _ = ∑ z ∈ C, g z * z := by
        apply Finset.sum_congr rfl
        intro z hz
        simp [g,hz]
      _ = ∑ z ∈ B, g z * z := by
        apply Finset.sum_subset hCB
        intro z hz hn
        simp [g,hn]
