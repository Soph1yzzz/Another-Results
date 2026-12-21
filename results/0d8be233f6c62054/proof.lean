import Mathlib.Basic.Real.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Image

theorem positiveMagnitudeCount (A : Finset ℝ) :
    2 * ((A.image abs).erase 0).card + 1 ≥ A.card ∧
      ∀ x ∈ (A.image abs).erase 0, 0 < x := by
  let P : Finset ℝ := (A.image abs).erase 0
  change 2 * P.card + 1 ≥ A.card ∧ ∀ x ∈ P, 0 < x
  have hsubset : A ⊆ (P ∪ (P.image Neg.neg)) ∪ ({0} : Finset ℝ) := by
    intro a ha
    rcases Classical.em (a = 0) with h0 | h0
    · simp [h0]
    · have hP : |a| ∈ P := by
        change |a| ∈ (A.image abs).erase 0
        exact Finset.mem_erase.mpr ⟨abs_ne_zero.mpr h0, Finset.mem_image.mpr ⟨a, ha, rfl⟩⟩
      apply Finset.mem_union_left
      rcases le_total 0 a with hpos | hneg
      · rw [abs_of_nonneg hpos] at hP
        exact Finset.mem_union_left _ hP
      · apply Finset.mem_union_right
        exact Finset.mem_image.mpr ⟨|a|, hP, by rw [abs_of_nonpos hneg, neg_neg]⟩
  have h1 := Finset.card_le_card hsubset
  have h2 := Finset.card_union_le (P ∪ P.image Neg.neg) ({0} : Finset ℝ)
  have h3 := Finset.card_union_le P (P.image Neg.neg)
  have h4 : (P.image Neg.neg).card ≤ P.card := Finset.card_image_le
  rw [Finset.card_singleton] at h2
  constructor
  · omega
  · intro x hx
    change x ∈ (A.image abs).erase 0 at hx
    have hn := (Finset.mem_erase.mp hx).1
    obtain ⟨a, _, he⟩ := Finset.mem_image.mp (Finset.mem_erase.mp hx).2
    rw [← he]
    exact lt_of_le_of_ne (abs_nonneg a) (Ne.symm (fun hz => hn (he.symm.trans hz)))

theorem rank128AtLeast64PositiveMagnitudes (A : Finset ℝ) (h : 128 ≤ A.card) :
    64 ≤ ((A.image abs).erase 0).card := by
  have hh := (positiveMagnitudeCount A).1
  omega
