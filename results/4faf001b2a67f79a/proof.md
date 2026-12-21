import Mathlib.Data.Finset.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic

namespace BinaryHyperplaneCore

open Finset

private def IsDissoc {α : Type*} [AddCommMonoid α] (T : Finset α) : Prop :=
  ∀ A ⊆ T, ∀ B ⊆ T, A.sum id = B.sum id → A = B

private lemma sum_mod_two_of_additive {r : ℕ} (χ : (Fin r → ℤ) → ℤ)
    (h0 : χ 0 % 2 = 0) (hadd : ∀ x y, χ (x + y) % 2 = (χ x + χ y) % 2)
    (S : Finset (Fin r → ℤ)) :
    χ (S.sum id) % 2 = (S.sum χ) % 2 := by
  induction S using Finset.induction_on with
  | empty => simp [h0]
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    change χ (a + s.sum id) % 2 = (χ a + s.sum χ) % 2
    have h1 := hadd a (s.sum id)
    omega

private lemma sum_mod_two_zero_of_all {α : Type*} [DecidableEq α] (f : α → ℤ) (S : Finset α)
    (h : ∀ x ∈ S, f x % 2 = 0) : S.sum f % 2 = 0 := by
  induction S using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha]
    have ha0 : f a % 2 = 0 := h a (Finset.mem_insert_self a s)
    have hs0 : s.sum f % 2 = 0 := ih (fun x hx => h x (Finset.mem_insert_of_mem hx))
    change (f a + s.sum f) % 2 = 0
    omega

private lemma hyperplane_extension {r : ℕ} (χ : (Fin r → ℤ) → ℤ)
    (h0 : χ 0 % 2 = 0) (hadd : ∀ x y, χ (x + y) % 2 = (χ x + χ y) % 2)
    (T : Finset (Fin r → ℤ)) (hT : IsDissoc T)
    (hT0 : ∀ x ∈ T, χ x % 2 = 0) (u : Fin r → ℤ) (hu : χ u % 2 = 1) :
    IsDissoc (insert u T) ∧ (insert u T).card = T.card + 1 := by
  have hu_not_mem : u ∉ T := fun hmem => by have := hT0 u hmem; omega
  refine ⟨?_, Finset.card_insert_of_notMem hu_not_mem⟩
  intro A hA B hB hsum
  have hAe_sub : A.erase u ⊆ T := by
    intro x hx
    have h1 := Finset.mem_erase.mp hx
    rcases Finset.mem_insert.mp (hA h1.2) with rfl | h2
    · exact absurd rfl h1.1
    · exact h2
  have hBe_sub : B.erase u ⊆ T := by
    intro x hx
    have h1 := Finset.mem_erase.mp hx
    rcases Finset.mem_insert.mp (hB h1.2) with rfl | h2
    · exact absurd rfl h1.1
    · exact h2
  have hAe_mod : χ ((A.erase u).sum id) % 2 = 0 := by
    rw [sum_mod_two_of_additive χ h0 hadd]
    exact sum_mod_two_zero_of_all χ (A.erase u) (fun x hx => hT0 x (hAe_sub hx))
  have hBe_mod : χ ((B.erase u).sum id) % 2 = 0 := by
    rw [sum_mod_two_of_additive χ h0 hadd]
    exact sum_mod_two_zero_of_all χ (B.erase u) (fun x hx => hT0 x (hBe_sub hx))
  by_cases huA : u ∈ A <;> by_cases huB : u ∈ B
  · have hA_eq : u + (A.erase u).sum id = A.sum id := Finset.add_sum_erase A id huA
    have hB_eq : u + (B.erase u).sum id = B.sum id := Finset.add_sum_erase B id huB
    have heq_sum : (A.erase u).sum id = (B.erase u).sum id :=
      add_left_cancel (by rw [hA_eq, hB_eq, hsum])
    have heq : A.erase u = B.erase u := hT _ hAe_sub _ hBe_sub heq_sum
    rw [← Finset.insert_erase huA, ← Finset.insert_erase huB, heq]
  · have hA_eq : u + (A.erase u).sum id = A.sum id := Finset.add_sum_erase A id huA
    have hB_eq : B.erase u = B := Finset.erase_eq_of_notMem huB
    rw [hB_eq] at hBe_mod
    have hA_mod : χ (A.sum id) % 2 = 1 := by
      rw [← hA_eq, hadd]; omega
    rw [hsum] at hA_mod
    omega
  · have hB_eq : u + (B.erase u).sum id = B.sum id := Finset.add_sum_erase B id huB
    have hA_eq : A.erase u = A := Finset.erase_eq_of_notMem huA
    rw [hA_eq] at hAe_mod
    have hB_mod : χ (B.sum id) % 2 = 1 := by
      rw [← hB_eq, hadd]; omega
    rw [← hsum] at hB_mod
    omega
  · have hA_eq : A.erase u = A := Finset.erase_eq_of_notMem huA
    have hB_eq : B.erase u = B := Finset.erase_eq_of_notMem huB
    rw [hA_eq] at hAe_sub
    rw [hB_eq] at hBe_sub
    exact hT A hAe_sub B hBe_sub hsum

private lemma sum_apply_fin {r : ℕ} (S : Finset (Fin r → ℤ)) (i : Fin r) :
    (S.sum id) i = S.sum (fun x => x i) := by
  induction S using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    simp [ih]

private lemma binary_indep_extension {r : ℕ}
    (T₀ V : Finset (Fin r → ℤ))
    (hT₀ : IsDissoc T₀)
    (hT₀_even : ∀ x ∈ T₀, ∀ i : Fin r, x i % 2 = 0)
    (hV_indep : ∀ A ⊆ V, A.Nonempty → ∃ i : Fin r, (A.sum id) i % 2 ≠ 0) :
    IsDissoc (T₀ ∪ V) ∧ (T₀ ∪ V).card = T₀.card + V.card := by
  have hdisj : Disjoint T₀ V := by
    rw [Finset.disjoint_left]
    intro x hxT hxV
    have hsub : ({x} : Finset (Fin r → ℤ)) ⊆ V := Finset.singleton_subset_iff.mpr hxV
    obtain ⟨i, hi⟩ := hV_indep {x} hsub (Finset.singleton_nonempty x)
    simp only [Finset.sum_singleton, id_eq] at hi
    exact hi (hT₀_even x hxT i)
  refine ⟨?_, Finset.card_union_of_disjoint hdisj⟩
  intro A hA B hB hsum
  let A₀ := A ∩ T₀
  let AV := A ∩ V
  let B₀ := B ∩ T₀
  let BV := B ∩ V
  have hA_split : A = A₀ ∪ AV := by
    ext x
    simp only [A₀, AV, Finset.mem_union, Finset.mem_inter]
    constructor
    · intro hx
      rcases Finset.mem_union.mp (hA hx) with h1 | h2
      · exact Or.inl ⟨hx, h1⟩
      · exact Or.inr ⟨hx, h2⟩
    · rintro (⟨hx, _⟩ | ⟨hx, _⟩) <;> exact hx
  have hB_split : B = B₀ ∪ BV := by
    ext x
    simp only [B₀, BV, Finset.mem_union, Finset.mem_inter]
    constructor
    · intro hx
      rcases Finset.mem_union.mp (hB hx) with h1 | h2
      · exact Or.inl ⟨hx, h1⟩
      · exact Or.inr ⟨hx, h2⟩
    · rintro (⟨hx, _⟩ | ⟨hx, _⟩) <;> exact hx
  have hA_disj : Disjoint A₀ AV := by
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    exact Finset.disjoint_left.mp hdisj (Finset.mem_inter.mp hx1).2 (Finset.mem_inter.mp hx2).2
  have hB_disj : Disjoint B₀ BV := by
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    exact Finset.disjoint_left.mp hdisj (Finset.mem_inter.mp hx1).2 (Finset.mem_inter.mp hx2).2
  have hA_sum : A.sum id = A₀.sum id + AV.sum id := by
    rw [hA_split, Finset.sum_union hA_disj]
  have hB_sum : B.sum id = B₀.sum id + BV.sum id := by
    rw [hB_split, Finset.sum_union hB_disj]
  let D := (AV \ BV) ∪ (BV \ AV)
  have hD_sub : D ⊆ V :=
    Finset.union_subset
      (Finset.Subset.trans Finset.sdiff_subset Finset.inter_subset_right)
      (Finset.Subset.trans Finset.sdiff_subset Finset.inter_subset_right)
  have hD_even : ∀ i : Fin r, (D.sum id) i % 2 = 0 := by
    intro i
    have hA₀_i : (A₀.sum id) i % 2 = 0 := by
      rw [sum_apply_fin]
      exact sum_mod_two_zero_of_all (fun x => x i) A₀ (fun x hx => hT₀_even x (Finset.mem_inter.mp hx).2 i)
    have hB₀_i : (B₀.sum id) i % 2 = 0 := by
      rw [sum_apply_fin]
      exact sum_mod_two_zero_of_all (fun x => x i) B₀ (fun x hx => hT₀_even x (Finset.mem_inter.mp hx).2 i)
    have hsum_i : (A₀.sum id) i + (AV.sum id) i = (B₀.sum id) i + (BV.sum id) i := by
      have h1 : (A.sum id) i = (B.sum id) i := congrArg (fun f => f i) hsum
      rw [hA_sum, hB_sum] at h1
      simpa using h1
    have hD_disj : Disjoint (AV \ BV) (BV \ AV) := by
      rw [Finset.disjoint_left]
      intro x hx1 hx2
      exact (Finset.mem_sdiff.mp hx1).2 (Finset.mem_sdiff.mp hx2).1
    have hAV_split : (AV \ BV) ∪ (AV ∩ BV) = AV := Finset.sdiff_union_inter AV BV
    have hAV_disj : Disjoint (AV \ BV) (AV ∩ BV) := by
      rw [Finset.disjoint_left]
      intro x hx1 hx2
      exact (Finset.mem_sdiff.mp hx1).2 (Finset.mem_inter.mp hx2).2
    have hBV_split : (BV \ AV) ∪ (AV ∩ BV) = BV := by
      rw [Finset.inter_comm]; exact Finset.sdiff_union_inter BV AV
    have hBV_disj : Disjoint (BV \ AV) (AV ∩ BV) := by
      rw [Finset.disjoint_left]
      intro x hx1 hx2
      exact (Finset.mem_sdiff.mp hx1).2 (Finset.mem_inter.mp hx2).1
    have hAV_sum_i : (AV.sum id) i = ((AV \ BV).sum id) i + ((AV ∩ BV).sum id) i := by
      conv_lhs => rw [← hAV_split]
      rw [Finset.sum_union hAV_disj]; rfl
    have hBV_sum_i : (BV.sum id) i = ((BV \ AV).sum id) i + ((AV ∩ BV).sum id) i := by
      conv_lhs => rw [← hBV_split]
      rw [Finset.sum_union hBV_disj]; rfl
    have hD_sum_i : (D.sum id) i = ((AV \ BV).sum id) i + ((BV \ AV).sum id) i := by
      simp only [D]
      rw [Finset.sum_union hD_disj]; rfl
    omega
  have hD_empty : D = ∅ := by
    by_contra hne
    obtain ⟨i, hi⟩ := hV_indep D hD_sub (Finset.nonempty_iff_ne_empty.mpr hne)
    exact hi (hD_even i)
  have hAV_eq_BV : AV = BV := by
    ext x
    have hxD : x ∉ D := by rw [hD_empty]; simp
    simp only [D, Finset.mem_union, Finset.mem_sdiff, not_or, not_and, not_not] at hxD
    exact ⟨hxD.1, hxD.2⟩
  have hA₀_eq_B₀ : A₀ = B₀ := by
    have h0 : A₀.sum id = B₀.sum id := by
      rw [hA_sum, hB_sum, hAV_eq_BV] at hsum
      exact add_right_cancel hsum
    exact hT₀ A₀ Finset.inter_subset_right B₀ Finset.inter_subset_right h0
  rw [hA_split, hB_split, hA₀_eq_B₀, hAV_eq_BV]

private lemma three_hyperplane_codim2 {α : Type*} [DecidableEq α]
    (S : Finset α) (χ₁ χ₂ : α → ℤ) :
    S.card + 2 * (S.filter (fun x => χ₁ x % 2 = 0 ∧ χ₂ x % 2 = 0)).card =
      (S.filter (fun x => χ₁ x % 2 = 0)).card +
      (S.filter (fun x => χ₂ x % 2 = 0)).card +
      (S.filter (fun x => (χ₁ x + χ₂ x) % 2 = 0)).card := by
  let S00 := S.filter (fun x => χ₁ x % 2 = 0 ∧ χ₂ x % 2 = 0)
  let S01 := S.filter (fun x => χ₁ x % 2 = 0 ∧ χ₂ x % 2 ≠ 0)
  let S10 := S.filter (fun x => χ₁ x % 2 ≠ 0 ∧ χ₂ x % 2 = 0)
  let S11 := S.filter (fun x => χ₁ x % 2 ≠ 0 ∧ χ₂ x % 2 ≠ 0)
  have hH1 : S.filter (fun x => χ₁ x % 2 = 0) = S00 ∪ S01 := by
    ext x; simp only [S00, S01, Finset.mem_union, Finset.mem_filter]
    by_cases h2 : χ₂ x % 2 = 0 <;> tauto
  have hH2 : S.filter (fun x => χ₂ x % 2 = 0) = S00 ∪ S10 := by
    ext x; simp only [S00, S10, Finset.mem_union, Finset.mem_filter]
    by_cases h1 : χ₁ x % 2 = 0 <;> tauto
  have hH3 : S.filter (fun x => (χ₁ x + χ₂ x) % 2 = 0) = S00 ∪ S11 := by
    ext x; simp only [S00, S11, Finset.mem_union, Finset.mem_filter]
    constructor
    · intro ⟨hx, h12⟩
      by_cases h1 : χ₁ x % 2 = 0
      · exact Or.inl ⟨hx, h1, by omega⟩
      · exact Or.inr ⟨hx, h1, by omega⟩
    · rintro (⟨hx, h1, h2⟩ | ⟨hx, h1, h2⟩)
      · exact ⟨hx, by omega⟩
      · exact ⟨hx, by omega⟩
  have hS : S = (S00 ∪ S01) ∪ (S10 ∪ S11) := by
    ext x; simp only [S00, S01, S10, S11, Finset.mem_union, Finset.mem_filter]
    by_cases h1 : χ₁ x % 2 = 0 <;> by_cases h2 : χ₂ x % 2 = 0 <;> tauto
  have hd00_01 : Disjoint S00 S01 := by
    rw [Finset.disjoint_left]; intro x h1 h2
    exact (Finset.mem_filter.mp h2).2.2 (Finset.mem_filter.mp h1).2.2
  have hd00_10 : Disjoint S00 S10 := by
    rw [Finset.disjoint_left]; intro x h1 h2
    exact (Finset.mem_filter.mp h2).2.1 (Finset.mem_filter.mp h1).2.1
  have hd00_11 : Disjoint S00 S11 := by
    rw [Finset.disjoint_left]; intro x h1 h2
    exact (Finset.mem_filter.mp h2).2.1 (Finset.mem_filter.mp h1).2.1
  have hd10_11 : Disjoint S10 S11 := by
    rw [Finset.disjoint_left]; intro x h1 h2
    exact (Finset.mem_filter.mp h2).2.2 (Finset.mem_filter.mp h1).2.2
  have hd_LR : Disjoint (S00 ∪ S01) (S10 ∪ S11) := by
    rw [Finset.disjoint_left]; intro x h1 h2
    simp only [S00, S01, S10, S11, Finset.mem_union, Finset.mem_filter] at h1 h2
    tauto
  have hcS : S.card = S00.card + S01.card + S10.card + S11.card := by
    conv_lhs => rw [hS]
    rw [Finset.card_union_of_disjoint hd_LR, Finset.card_union_of_disjoint hd00_01,
      Finset.card_union_of_disjoint hd10_11]
    omega
  have hc1 : (S.filter (fun x => χ₁ x % 2 = 0)).card = S00.card + S01.card := by
    rw [hH1, Finset.card_union_of_disjoint hd00_01]
  have hc2 : (S.filter (fun x => χ₂ x % 2 = 0)).card = S00.card + S10.card := by
    rw [hH2, Finset.card_union_of_disjoint hd00_10]
  have hc3 : (S.filter (fun x => (χ₁ x + χ₂ x) % 2 = 0)).card = S00.card + S11.card := by
    rw [hH3, Finset.card_union_of_disjoint hd00_11]
  change S.card + 2 * S00.card = _
  omega

private lemma exists_min_int (S : Finset ℤ) (hne : S.Nonempty) :
    ∃ m ∈ S, ∀ x ∈ S, m ≤ x := by
  induction S using Finset.induction_on with
  | empty => exact absurd hne Finset.not_nonempty_empty
  | @insert a s ha ih =>
    rcases s.eq_empty_or_nonempty with rfl | hs
    · exact ⟨a, by simp, fun x hx => by simp at hx; omega⟩
    · obtain ⟨m, hm, hle⟩ := ih hs
      by_cases ham : a ≤ m
      · refine ⟨a, by simp, fun x hx => ?_⟩
        rcases Finset.mem_insert.mp hx with rfl | hxs
        · exact le_rfl
        · exact le_trans ham (hle x hxs)
      · refine ⟨m, Finset.mem_insert_of_mem hm, fun x hx => ?_⟩
        rcases Finset.mem_insert.mp hx with rfl | hxs
        · omega
        · exact hle x hxs

private lemma triple_dissoc_of_ne (a b c : ℤ) (ha : 0 < a) (hab : a < b) (hbc : b < c)
    (hne : a + b ≠ c) :
    IsDissoc ({a, b, c} : Finset ℤ) ∧ ({a, b, c} : Finset ℤ).card = 3 := by
  have hcard : ({a, b, c} : Finset ℤ).card = 3 := by
    rw [Finset.card_insert_of_notMem (by simp; omega),
      Finset.card_insert_of_notMem (by simp; omega), Finset.card_singleton]
  refine ⟨?_, hcard⟩
  intro A hA B hB hsum
  have hsum_A : A.sum id = (if a ∈ A then a else 0) + (if b ∈ A then b else 0) + (if c ∈ A then c else 0) := by
    have h1 : A ⊆ {a, b, c} := hA
    have hpart : ∀ X : Finset ℤ, X ⊆ ({a, b, c} : Finset ℤ) →
        X.sum id = (if a ∈ X then a else 0) + (if b ∈ X then b else 0) + (if c ∈ X then c else 0) := by
      intro X hX
      have hsub_eq : X = (if a ∈ X then {a} else ∅) ∪ ((if b ∈ X then {b} else ∅) ∪ (if c ∈ X then {c} else ∅)) := by
        ext x
        simp only [Finset.mem_union]
        by_cases hxa : a ∈ X <;> by_cases hxb : b ∈ X <;> by_cases hxc : c ∈ X <;>
          simp only [hxa, hxb, hxc, ↓reduceIte, Finset.mem_singleton, Finset.notMem_empty, or_false, false_or]
        all_goals
          constructor
          · intro hx
            have := hX hx
            simp only [Finset.mem_insert, Finset.mem_singleton] at this
            rcases this with rfl | rfl | rfl <;> first | tauto | exact absurd hx ‹_›
          · intro hx
            rcases hx with rfl | rfl | rfl <;> assumption
      conv_lhs => rw [hsub_eq]
      have hd2 : Disjoint (if b ∈ X then ({b} : Finset ℤ) else ∅) (if c ∈ X then {c} else ∅) := by
        split_ifs <;> simp [Finset.disjoint_singleton_left, show b ≠ c by omega]
      have hd1 : Disjoint (if a ∈ X then ({a} : Finset ℤ) else ∅)
          ((if b ∈ X then {b} else ∅) ∪ (if c ∈ X then {c} else ∅)) := by
        rw [Finset.disjoint_left]; intro x hx1 hx2
        split_ifs at hx1 hx2 <;> simp at hx1 hx2 <;> omega
      rw [Finset.sum_union hd1, Finset.sum_union hd2]
      split_ifs <;> simp <;> ring
    exact hpart A h1
  have hsum_B : B.sum id = (if a ∈ B then a else 0) + (if b ∈ B then b else 0) + (if c ∈ B then c else 0) := by
    have h1 : B ⊆ {a, b, c} := hB
    have hsub_eq : B = (if a ∈ B then {a} else ∅) ∪ ((if b ∈ B then {b} else ∅) ∪ (if c ∈ B then {c} else ∅)) := by
      ext x
      simp only [Finset.mem_union]
      by_cases hxa : a ∈ B <;> by_cases hxb : b ∈ B <;> by_cases hxc : c ∈ B <;>
        simp only [hxa, hxb, hxc, ↓reduceIte, Finset.mem_singleton, Finset.notMem_empty, or_false, false_or]
      all_goals
        constructor
        · intro hx
          have := h1 hx
          simp only [Finset.mem_insert, Finset.mem_singleton] at this
          rcases this with rfl | rfl | rfl <;> first | tauto | exact absurd hx ‹_›
        · intro hx
          rcases hx with rfl | rfl | rfl <;> assumption
    conv_lhs => rw [hsub_eq]
    have hd2 : Disjoint (if b ∈ B then ({b} : Finset ℤ) else ∅) (if c ∈ B then {c} else ∅) := by
      split_ifs <;> simp [Finset.disjoint_singleton_left, show b ≠ c by omega]
    have hd1 : Disjoint (if a ∈ B then ({a} : Finset ℤ) else ∅)
        ((if b ∈ B then {b} else ∅) ∪ (if c ∈ B then {c} else ∅)) := by
      rw [Finset.disjoint_left]; intro x hx1 hx2
      split_ifs at hx1 hx2 <;> simp at hx1 hx2 <;> omega
    rw [Finset.sum_union hd1, Finset.sum_union hd2]
    split_ifs <;> simp <;> ring
  rw [hsum_A, hsum_B] at hsum
  have hiff : (a ∈ A ↔ a ∈ B) ∧ (b ∈ A ↔ b ∈ B) ∧ (c ∈ A ↔ c ∈ B) := by
    by_cases haA : a ∈ A <;> by_cases hbA : b ∈ A <;> by_cases hcA : c ∈ A <;>
      by_cases haB : a ∈ B <;> by_cases hbB : b ∈ B <;> by_cases hcB : c ∈ B <;>
      simp only [haA, hbA, hcA, haB, hbB, hcB, ↓reduceIte, iff_true, iff_false, true_and, and_true] at hsum ⊢ <;>
      omega
  ext x
  constructor
  · intro hx
    have := hA hx; simp only [Finset.mem_insert, Finset.mem_singleton] at this
    rcases this with rfl | rfl | rfl
    · exact hiff.1.mp hx
    · exact hiff.2.1.mp hx
    · exact hiff.2.2.mp hx
  · intro hx
    have := hB hx; simp only [Finset.mem_insert, Finset.mem_singleton] at this
    rcases this with rfl | rfl | rfl
    · exact hiff.1.mpr hx
    · exact hiff.2.1.mpr hx
    · exact hiff.2.2.mpr hx

private lemma pos4_dissoc3 (S : Finset ℤ) (hpos : ∀ x ∈ S, 0 < x) (hcard : 4 ≤ S.card) :
    ∃ T ⊆ S, T.card = 3 ∧ IsDissoc T := by
  obtain ⟨a, haS, ha_min⟩ := exists_min_int S (Finset.card_pos.mp (by omega))
  let S1 := S.erase a
  have hS1_card : S1.card = S.card - 1 := Finset.card_erase_of_mem haS
  obtain ⟨b, hbS1, hb_min⟩ := exists_min_int S1 (Finset.card_pos.mp (by omega))
  let S2 := S1.erase b
  have hS2_card : S2.card = S1.card - 1 := Finset.card_erase_of_mem hbS1
  obtain ⟨c, hcS2, hc_min⟩ := exists_min_int S2 (Finset.card_pos.mp (by omega))
  let S3 := S2.erase c
  have hS3_card : S3.card = S2.card - 1 := Finset.card_erase_of_mem hcS2
  obtain ⟨d, hdS3, _⟩ := exists_min_int S3 (Finset.card_pos.mp (by omega))
  have hbS : b ∈ S := (Finset.mem_erase.mp hbS1).2
  have hcS1 : c ∈ S1 := (Finset.mem_erase.mp hcS2).2
  have hcS : c ∈ S := (Finset.mem_erase.mp hcS1).2
  have hdS2 : d ∈ S2 := (Finset.mem_erase.mp hdS3).2
  have hdS1 : d ∈ S1 := (Finset.mem_erase.mp hdS2).2
  have hdS : d ∈ S := (Finset.mem_erase.mp hdS1).2
  have hab : a < b := lt_of_le_of_ne (ha_min b hbS) (Finset.mem_erase.mp hbS1).1.symm
  have hbc : b < c := lt_of_le_of_ne (hb_min c hcS1) (Finset.mem_erase.mp hcS2).1.symm
  have hcd : c < d := lt_of_le_of_ne (hc_min d hdS2) (Finset.mem_erase.mp hdS3).1.symm
  have ha0 : 0 < a := hpos a haS
  by_cases hsum : a + b = c
  · obtain ⟨hdiss, hcard3⟩ := triple_dissoc_of_ne a b d ha0 hab (by omega) (by omega)
    refine ⟨{a, b, d}, ?_, hcard3, hdiss⟩
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl <;> assumption
  · obtain ⟨hdiss, hcard3⟩ := triple_dissoc_of_ne a b c ha0 hab hbc hsum
    refine ⟨{a, b, c}, ?_, hcard3, hdiss⟩
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl <;> assumption

private lemma zero_class_le_three {r : ℕ} (S : Finset (Fin r → ℤ))
    (val : (Fin r → ℤ) → ℤ)
    (hval0 : val 0 = 0)
    (hval_add : ∀ x y, val (x + y) = val x + val y)
    (hval_pos : ∀ x ∈ S, 0 < val x)
    (hval_inj : Set.InjOn val S)
    (h7free : ∀ T ⊆ S, T.card = 7 → ¬ IsDissoc T)
    (V : Finset (Fin r → ℤ)) (hV_sub : V ⊆ S) (hV_card : V.card = 4)
    (hV_indep : ∀ A ⊆ V, A.Nonempty → ∃ i : Fin r, (A.sum id) i % 2 ≠ 0) :
    (S.filter (fun x => ∀ i : Fin r, x i % 2 = 0)).card ≤ 3 := by
  by_contra hgt
  let Z := S.filter (fun x => ∀ i : Fin r, x i % 2 = 0)
  have hZ_sub : Z ⊆ S := Finset.filter_subset _ _
  have hZ_card : 4 ≤ Z.card := by change ¬ Z.card ≤ 3 at hgt; omega
  have hval_sum : ∀ X : Finset (Fin r → ℤ), val (X.sum id) = X.sum val := by
    intro X
    induction X using Finset.induction_on with
    | empty => simp [hval0]
    | @insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha]
      change val (a + s.sum id) = val a + s.sum val
      rw [hval_add, ih]
  have hZ_img_card : (Z.image val).card = Z.card :=
    Finset.card_image_of_injOn (fun x hx y hy hxy => hval_inj (hZ_sub hx) (hZ_sub hy) hxy)
  have hZ_img_pos : ∀ y ∈ Z.image val, 0 < y := by
    intro y hy
    obtain ⟨x, hxZ, rfl⟩ := Finset.mem_image.mp hy
    exact hval_pos x (hZ_sub hxZ)
  obtain ⟨T', hT'_sub, hT'_card, hT'_diss⟩ := pos4_dissoc3 (Z.image val) hZ_img_pos (by omega)
  let T₀ := Z.filter (fun x => val x ∈ T')
  have hT₀_sub_Z : T₀ ⊆ Z := Finset.filter_subset _ _
  have hT₀_img : T₀.image val = T' := by
    ext y
    simp only [T₀, Finset.mem_image, Finset.mem_filter]
    constructor
    · rintro ⟨x, ⟨_, hx⟩, rfl⟩; exact hx
    · intro hy
      obtain ⟨x, hxZ, rfl⟩ := Finset.mem_image.mp (hT'_sub hy)
      exact ⟨x, ⟨hxZ, hy⟩, rfl⟩
  have hT₀_inj : Set.InjOn val T₀ :=
    fun x hx y hy hxy => hval_inj (hZ_sub (hT₀_sub_Z hx)) (hZ_sub (hT₀_sub_Z hy)) hxy
  have hT₀_card : T₀.card = 3 := by
    have := Finset.card_image_of_injOn hT₀_inj
    rw [hT₀_img, hT'_card] at this
    exact this.symm
  have hT₀_diss : IsDissoc T₀ := by
    intro A hA B hB hsum
    have hA_img_sub : A.image val ⊆ T' := by
      rw [← hT₀_img]; exact Finset.image_subset_image hA
    have hB_img_sub : B.image val ⊆ T' := by
      rw [← hT₀_img]; exact Finset.image_subset_image hB
    have hsum_img : (A.image val).sum id = (B.image val).sum id := by
      rw [Finset.sum_image (fun x hx y hy hxy => hT₀_inj (hA hx) (hA hy) hxy),
        Finset.sum_image (fun x hx y hy hxy => hT₀_inj (hB hx) (hB hy) hxy)]
      change A.sum val = B.sum val
      rw [← hval_sum, ← hval_sum, hsum]
    have heq_img : A.image val = B.image val := hT'_diss _ hA_img_sub _ hB_img_sub hsum_img
    ext x
    constructor
    · intro hx
      have hmem : val x ∈ B.image val := by
        rw [← heq_img]; exact Finset.mem_image_of_mem val hx
      obtain ⟨y, hyB, hyx⟩ := Finset.mem_image.mp hmem
      have : y = x := hT₀_inj (hB hyB) (hA hx) hyx
      rwa [← this]
    · intro hx
      have hmem : val x ∈ A.image val := by
        rw [heq_img]; exact Finset.mem_image_of_mem val hx
      obtain ⟨y, hyA, hyx⟩ := Finset.mem_image.mp hmem
      have : y = x := hT₀_inj (hA hyA) (hB hx) hyx
      rwa [← this]
  obtain ⟨hdiss7, hcard7⟩ := binary_indep_extension T₀ V hT₀_diss
    (fun x hx => (Finset.mem_filter.mp (hT₀_sub_Z hx)).2) hV_indep
  exact h7free (T₀ ∪ V) (Finset.union_subset (Finset.Subset.trans hT₀_sub_Z hZ_sub) hV_sub)
    (by omega) hdiss7

theorem main :
    (∀ r : ℕ, ∀ χ : (Fin r → ℤ) → ℤ, χ 0 % 2 = 0 → (∀ x y, χ (x + y) % 2 = (χ x + χ y) % 2) →
      ∀ T : Finset (Fin r → ℤ), (∀ A ⊆ T, ∀ B ⊆ T, A.sum id = B.sum id → A = B) →
      (∀ x ∈ T, χ x % 2 = 0) → ∀ u : Fin r → ℤ, χ u % 2 = 1 →
      (∀ A ⊆ insert u T, ∀ B ⊆ insert u T, A.sum id = B.sum id → A = B) ∧
      (insert u T).card = T.card + 1) ∧
    (∀ r : ℕ, ∀ T₀ V : Finset (Fin r → ℤ),
      (∀ A ⊆ T₀, ∀ B ⊆ T₀, A.sum id = B.sum id → A = B) →
      (∀ x ∈ T₀, ∀ i : Fin r, x i % 2 = 0) →
      (∀ A ⊆ V, A.Nonempty → ∃ i : Fin r, (A.sum id) i % 2 ≠ 0) →
      (∀ A ⊆ T₀ ∪ V, ∀ B ⊆ T₀ ∪ V, A.sum id = B.sum id → A = B) ∧
      (T₀ ∪ V).card = T₀.card + V.card) ∧
    (∀ r : ℕ, ∀ S : Finset (Fin r → ℤ), ∀ χ₁ χ₂ : (Fin r → ℤ) → ℤ,
      S.card + 2 * (S.filter (fun x => χ₁ x % 2 = 0 ∧ χ₂ x % 2 = 0)).card =
        (S.filter (fun x => χ₁ x % 2 = 0)).card +
        (S.filter (fun x => χ₂ x % 2 = 0)).card +
        (S.filter (fun x => (χ₁ x + χ₂ x) % 2 = 0)).card) ∧
    (∀ S : Finset ℤ, (∀ x ∈ S, 0 < x) → 4 ≤ S.card →
      ∃ T ⊆ S, T.card = 3 ∧ (∀ A ⊆ T, ∀ B ⊆ T, A.sum id = B.sum id → A = B)) ∧
    (∀ r : ℕ, ∀ S : Finset (Fin r → ℤ), ∀ val : (Fin r → ℤ) → ℤ,
      val 0 = 0 → (∀ x y, val (x + y) = val x + val y) →
      (∀ x ∈ S, 0 < val x) → Set.InjOn val S →
      (∀ T ⊆ S, T.card = 7 → ¬ (∀ A ⊆ T, ∀ B ⊆ T, A.sum id = B.sum id → A = B)) →
      ∀ V : Finset (Fin r → ℤ), V ⊆ S → V.card = 4 →
      (∀ A ⊆ V, A.Nonempty → ∃ i : Fin r, (A.sum id) i % 2 ≠ 0) →
      (S.filter (fun x => ∀ i : Fin r, x i % 2 = 0)).card ≤ 3) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro r χ h0 hadd T hT hT0 u hu
    exact hyperplane_extension χ h0 hadd T hT hT0 u hu
  · intro r T₀ V hT₀ hT₀_even hV_indep
    exact binary_indep_extension T₀ V hT₀ hT₀_even hV_indep
  · intro r S χ₁ χ₂
    exact three_hyperplane_codim2 S χ₁ χ₂
  · intro S hpos hcard
    exact pos4_dissoc3 S hpos hcard
  · intro r S val hval0 hval_add hval_pos hval_inj h7free V hV_sub hV_card hV_indep
    exact zero_class_le_three S val hval0 hval_add hval_pos hval_inj h7free V hV_sub hV_card hV_indep

end BinaryHyperplaneCore
