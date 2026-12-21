import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Finset.Card
import Mathlib.Data.Int.Basic
import Mathlib.Tactic.Ring
import Std

theorem odd_extension_preserves_ternary_free (S : Finset ℤ) (o : ℤ)
    (he : ∀ z ∈ S, z % 2 = 0) (ho : o % 2 = 1)
    (hS : ∀ w : ℤ → ℤ, (∀ z ∈ S, w z = -1 ∨ w z = 0 ∨ w z = 1) →
      (∑ z ∈ S, w z * z) = 0 → ∀ z ∈ S, w z = 0) :
    ∀ w : ℤ → ℤ, (∀ z ∈ insert o S, w z = -1 ∨ w z = 0 ∨ w z = 1) →
      (∑ z ∈ insert o S, w z * z) = 0 → ∀ z ∈ insert o S, w z = 0 := by
  classical
  have hon : o ∉ S := by
    intro h
    have h0 := he o h
    omega
  intro w hw hsum z hz
  rw [Finset.sum_insert hon] at hsum
  have hE : (∑ x ∈ S, w x * x) = 2 * (∑ x ∈ S, w x * (x / 2)) := by
    calc
      (∑ x ∈ S, w x * x) = ∑ x ∈ S, 2 * (w x * (x / 2)) := by
        apply Finset.sum_congr rfl
        intro x hx
        have hx2 : x = 2 * (x / 2) := by
          have h0 := he x hx
          omega
        calc
          w x * x = w x * (2 * (x / 2)) := congrArg (fun y => w x * y) hx2
          _ = 2 * (w x * (x / 2)) := by ring
      _ = _ := by rw [Finset.mul_sum]
  have hwo : w o = 0 := by
    rcases hw o (Finset.mem_insert_self o S) with h | h | h
    · rw [h, hE] at hsum
      omega
    · exact h
    · rw [h, hE] at hsum
      omega
  have hs : (∑ x ∈ S, w x * x) = 0 := by simpa [hwo] using hsum
  rcases Finset.mem_insert.mp hz with rfl | hz
  · exact hwo
  · exact hS w (fun x hx => hw x (Finset.mem_insert_of_mem hx)) hs z hz


theorem parity_cardinality_transfer (P : Finset ℤ) (a b k : ℕ)
    (hcard : a + b ≤ P.card + 1)
    (hn : ∃ o ∈ P, o % 2 = 1)
    (hOdd : ∀ O : Finset ℤ, O ⊆ P → (∀ o ∈ O, o % 2 = 1) →
      a ≤ O.card → ∃ S : Finset ℤ, S ⊆ O ∧ S.card = k ∧
        ∀ w : ℤ → ℤ, (∀ z ∈ S, w z = -1 ∨ w z = 0 ∨ w z = 1) →
          (∑ z ∈ S, w z * z) = 0 → ∀ z ∈ S, w z = 0)
    (hEven : ∀ E : Finset ℤ, E ⊆ P → (∀ e ∈ E, e % 2 = 0) →
      b ≤ E.card → ∃ S : Finset ℤ, S ⊆ E ∧ S.card + 1 = k ∧
        ∀ w : ℤ → ℤ, (∀ z ∈ S, w z = -1 ∨ w z = 0 ∨ w z = 1) →
          (∑ z ∈ S, w z * z) = 0 → ∀ z ∈ S, w z = 0) :
    ∃ S : Finset ℤ, S ⊆ P ∧ S.card = k ∧
      ∀ w : ℤ → ℤ, (∀ z ∈ S, w z = -1 ∨ w z = 0 ∨ w z = 1) →
        (∑ z ∈ S, w z * z) = 0 → ∀ z ∈ S, w z = 0 := by
  classical
  let O := P.filter (fun z => z % 2 = 1)
  let E := P.filter (fun z => z % 2 = 0)
  have hOP : O ⊆ P := fun _ h => (Finset.mem_filter.mp h).1
  have hEP : E ⊆ P := fun _ h => (Finset.mem_filter.mp h).1
  have ho : ∀ z ∈ O, z % 2 = 1 := fun _ h => (Finset.mem_filter.mp h).2
  have he : ∀ z ∈ E, z % 2 = 0 := fun _ h => (Finset.mem_filter.mp h).2
  have hdis : Disjoint O E := by
    apply Finset.disjoint_left.mpr
    intro z hzO hzE
    have h1 := ho z hzO
    have h0 := he z hzE
    omega
  have hu : O ∪ E = P := by
    ext z
    constructor
    · intro hz
      rcases Finset.mem_union.mp hz with h | h
      · exact hOP h
      · exact hEP h
    · intro hz
      apply Finset.mem_union.mpr
      by_cases h : z % 2 = 1
      · left
        exact Finset.mem_filter.mpr ⟨hz,h⟩
      · right
        exact Finset.mem_filter.mpr ⟨hz,by omega⟩
  have hsum : O.card + E.card = P.card := by
    rw [← Finset.card_union_of_disjoint hdis, hu]
  by_cases hA : a ≤ O.card
  · obtain ⟨S,hS,hk,hd⟩ := hOdd O hOP ho hA
    exact ⟨S, hS.trans hOP, hk, hd⟩
  · have hB : b ≤ E.card := by omega
    obtain ⟨S,hS,hk,hd⟩ := hEven E hEP he hB
    obtain ⟨o,hop,hoo⟩ := hn
    have hsEven : ∀ z ∈ S, z % 2 = 0 := fun z hz => he z (hS hz)
    have hon : o ∉ S := by
      intro hm
      have h := hsEven o hm
      omega
    refine ⟨insert o S, ?_, ?_, odd_extension_preserves_ternary_free S o hsEven hoo hd⟩
    · intro z hz
      rcases Finset.mem_insert.mp hz with rfl | hm
      · exact hop
      · exact hEP (hS hm)
    · rw [Finset.card_insert_of_notMem hon]
      exact hk
