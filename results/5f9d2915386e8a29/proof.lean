import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Finset.Basic
import Std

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
    (hB : ∀ w : ℤ → ℤ, (∀ z ∈ B, w z = -1 ∨ w z = 0 ∨ w z = 1) → (∑ z ∈ B, w z * z) = 0 → ∀ z ∈ B, w z = 0)
    (hbad : ¬ (∀ w : ℤ → ℤ, (∀ z ∈ insert x C, w z = -1 ∨ w z = 0 ∨ w z = 1) → (∑ z ∈ insert x C, w z * z) = 0 → ∀ z ∈ insert x C, w z = 0)) :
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
