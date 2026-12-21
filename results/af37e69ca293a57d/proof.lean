import Mathlib.Data.Finset.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic

namespace ExactK3K4Thresholds

open Finset

private def IsDissoc (T : Finset ℤ) : Prop :=
  ∀ A ⊆ T, ∀ B ⊆ T, A.sum id = B.sum id → A = B

private def PosOdd (O : Finset ℤ) : Prop :=
  ∀ x ∈ O, 0 < x ∧ x % 2 = 1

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

private lemma extract_three (S : Finset ℤ) (hcard : 3 ≤ S.card) :
    ∃ a b c : ℤ, a ∈ S ∧ b ∈ S ∧ c ∈ S ∧ a < b ∧ b < c ∧
      (S.card = 3 → S = {a, b, c}) := by
  obtain ⟨a, haS, ha_min⟩ := exists_min_int S (Finset.card_pos.mp (by omega))
  let S1 := S.erase a
  have hS1_card : S1.card = S.card - 1 := Finset.card_erase_of_mem haS
  obtain ⟨b, hbS1, hb_min⟩ := exists_min_int S1 (Finset.card_pos.mp (by omega))
  let S2 := S1.erase b
  have hS2_card : S2.card = S1.card - 1 := Finset.card_erase_of_mem hbS1
  obtain ⟨c, hcS2, _⟩ := exists_min_int S2 (Finset.card_pos.mp (by omega))
  have hbS : b ∈ S := (Finset.mem_erase.mp hbS1).2
  have hcS1 : c ∈ S1 := (Finset.mem_erase.mp hcS2).2
  have hcS : c ∈ S := (Finset.mem_erase.mp hcS1).2
  have hab : a < b := lt_of_le_of_ne (ha_min b hbS) (Finset.mem_erase.mp hbS1).1.symm
  have hbc : b < c := lt_of_le_of_ne (hb_min c hcS1) (Finset.mem_erase.mp hcS2).1.symm
  refine ⟨a, b, c, haS, hbS, hcS, hab, hbc, ?_⟩
  intro h3
  have hsub : ({a, b, c} : Finset ℤ) ⊆ S := by
    intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl <;> assumption
  have hcard3 : ({a, b, c} : Finset ℤ).card = 3 := by
    rw [Finset.card_insert_of_notMem (by simp; omega),
      Finset.card_insert_of_notMem (by simp; omega), Finset.card_singleton]
  exact (Finset.eq_of_subset_of_card_le hsub (by omega)).symm

private lemma extract_four (S : Finset ℤ) (hcard : 4 ≤ S.card) :
    ∃ a b c d : ℤ, a ∈ S ∧ b ∈ S ∧ c ∈ S ∧ d ∈ S ∧ a < b ∧ b < c ∧ c < d ∧
      (S.card = 4 → S = {a, b, c, d}) := by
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
  refine ⟨a, b, c, d, haS, hbS, hcS, hdS, hab, hbc, hcd, ?_⟩
  intro h4
  have hsub : ({a, b, c, d} : Finset ℤ) ⊆ S := by
    intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl | rfl <;> assumption
  have hcard4 : ({a, b, c, d} : Finset ℤ).card = 4 := by
    rw [Finset.card_insert_of_notMem (by simp; omega),
      Finset.card_insert_of_notMem (by simp; omega),
      Finset.card_insert_of_notMem (by simp; omega), Finset.card_singleton]
  exact (Finset.eq_of_subset_of_card_le hsub (by omega)).symm

private lemma extract_five (S : Finset ℤ) (hcard : 5 ≤ S.card) :
    ∃ a b c d e : ℤ, a ∈ S ∧ b ∈ S ∧ c ∈ S ∧ d ∈ S ∧ e ∈ S ∧
      a < b ∧ b < c ∧ c < d ∧ d < e := by
  obtain ⟨a, haS, ha_min⟩ := exists_min_int S (Finset.card_pos.mp (by omega))
  let S1 := S.erase a
  have hS1_card : S1.card = S.card - 1 := Finset.card_erase_of_mem haS
  obtain ⟨b, hbS1, hb_min⟩ := exists_min_int S1 (Finset.card_pos.mp (by omega))
  let S2 := S1.erase b
  have hS2_card : S2.card = S1.card - 1 := Finset.card_erase_of_mem hbS1
  obtain ⟨c, hcS2, hc_min⟩ := exists_min_int S2 (Finset.card_pos.mp (by omega))
  let S3 := S2.erase c
  have hS3_card : S3.card = S2.card - 1 := Finset.card_erase_of_mem hcS2
  obtain ⟨d, hdS3, hd_min⟩ := exists_min_int S3 (Finset.card_pos.mp (by omega))
  let S4 := S3.erase d
  have hS4_card : S4.card = S3.card - 1 := Finset.card_erase_of_mem hdS3
  obtain ⟨e, heS4, _⟩ := exists_min_int S4 (Finset.card_pos.mp (by omega))
  have hbS : b ∈ S := (Finset.mem_erase.mp hbS1).2
  have hcS1 : c ∈ S1 := (Finset.mem_erase.mp hcS2).2
  have hcS : c ∈ S := (Finset.mem_erase.mp hcS1).2
  have hdS2 : d ∈ S2 := (Finset.mem_erase.mp hdS3).2
  have hdS1 : d ∈ S1 := (Finset.mem_erase.mp hdS2).2
  have hdS : d ∈ S := (Finset.mem_erase.mp hdS1).2
  have heS3 : e ∈ S3 := (Finset.mem_erase.mp heS4).2
  have heS2 : e ∈ S2 := (Finset.mem_erase.mp heS3).2
  have heS1 : e ∈ S1 := (Finset.mem_erase.mp heS2).2
  have heS : e ∈ S := (Finset.mem_erase.mp heS1).2
  have hab : a < b := lt_of_le_of_ne (ha_min b hbS) (Finset.mem_erase.mp hbS1).1.symm
  have hbc : b < c := lt_of_le_of_ne (hb_min c hcS1) (Finset.mem_erase.mp hcS2).1.symm
  have hcd : c < d := lt_of_le_of_ne (hc_min d hdS2) (Finset.mem_erase.mp hdS3).1.symm
  have hde : d < e := lt_of_le_of_ne (hd_min e heS3) (Finset.mem_erase.mp heS4).1.symm
  exact ⟨a, b, c, d, e, haS, hbS, hcS, hdS, heS, hab, hbc, hcd, hde⟩

private lemma dissoc_scale (c : ℤ) (hc : c ≠ 0) {T : Finset ℤ} (hT : IsDissoc T) :
    IsDissoc (T.image (c * ·)) := by
  intro A hA B hB hsum
  have hinj : Function.Injective (fun x : ℤ => c * x) := fun x y hxy => mul_left_cancel₀ hc hxy
  let A0 := T.filter (fun x => c * x ∈ A)
  let B0 := T.filter (fun x => c * x ∈ B)
  have hA0_img : A0.image (c * ·) = A := by
    ext y
    simp only [A0, Finset.mem_image, Finset.mem_filter]
    constructor
    · rintro ⟨x, ⟨_, hxA⟩, rfl⟩; exact hxA
    · intro hyA
      obtain ⟨x, hxT, rfl⟩ := Finset.mem_image.mp (hA hyA)
      exact ⟨x, ⟨hxT, hyA⟩, rfl⟩
  have hB0_img : B0.image (c * ·) = B := by
    ext y
    simp only [B0, Finset.mem_image, Finset.mem_filter]
    constructor
    · rintro ⟨x, ⟨_, hxB⟩, rfl⟩; exact hxB
    · intro hyB
      obtain ⟨x, hxT, rfl⟩ := Finset.mem_image.mp (hB hyB)
      exact ⟨x, ⟨hxT, hyB⟩, rfl⟩
  have hA_sum : A.sum id = c * A0.sum id := by
    rw [← hA0_img, Finset.sum_image (fun x _ y _ hxy => hinj hxy)]
    simp only [id_eq, Finset.mul_sum]
  have hB_sum : B.sum id = c * B0.sum id := by
    rw [← hB0_img, Finset.sum_image (fun x _ y _ hxy => hinj hxy)]
    simp only [id_eq, Finset.mul_sum]
  have h0 : A0.sum id = B0.sum id := mul_left_cancel₀ hc (by linarith)
  have heq : A0 = B0 := hT A0 (Finset.filter_subset _ _) B0 (Finset.filter_subset _ _) h0
  rw [← hA0_img, ← hB0_img, heq]

private lemma dissoc_neg {T : Finset ℤ} (hT : IsDissoc T) :
    IsDissoc (T.image (fun x => -x)) := by
  have h : (fun x : ℤ => -x) = (fun x : ℤ => (-1 : ℤ) * x) := by funext x; ring
  rw [h]
  exact dissoc_scale (-1) (by omega) hT

private lemma dissoc_sign_flip {T : Finset ℤ} (hT : IsDissoc T)
    (g : ℤ → ℤ) (hg : ∀ x ∈ T, g x = x ∨ g x = -x) (hinj : Set.InjOn g T) :
    IsDissoc (T.image g) := by
  intro A' hA' B' hB' hsum
  let A := T.filter (fun x => g x ∈ A')
  let B := T.filter (fun x => g x ∈ B')
  have hA_sub : A ⊆ T := Finset.filter_subset _ _
  have hB_sub : B ⊆ T := Finset.filter_subset _ _
  have hA_img : A.image g = A' := by
    ext y
    simp only [A, Finset.mem_image, Finset.mem_filter]
    constructor
    · rintro ⟨x, ⟨_, hx⟩, rfl⟩; exact hx
    · intro hy
      obtain ⟨x, hxT, rfl⟩ := Finset.mem_image.mp (hA' hy)
      exact ⟨x, ⟨hxT, hy⟩, rfl⟩
  have hB_img : B.image g = B' := by
    ext y
    simp only [B, Finset.mem_image, Finset.mem_filter]
    constructor
    · rintro ⟨x, ⟨_, hx⟩, rfl⟩; exact hx
    · intro hy
      obtain ⟨x, hxT, rfl⟩ := Finset.mem_image.mp (hB' hy)
      exact ⟨x, ⟨hxT, hy⟩, rfl⟩
  have hA_sum : A'.sum id = A.sum g := by
    rw [← hA_img, Finset.sum_image (fun x hx y hy hxy => hinj (hA_sub hx) (hA_sub hy) hxy)]
    simp only [id_eq]
  have hB_sum : B'.sum id = B.sum g := by
    rw [← hB_img, Finset.sum_image (fun x hx y hy hxy => hinj (hB_sub hx) (hB_sub hy) hxy)]
    simp only [id_eq]
  let A_pos := A.filter (fun x => g x = x)
  let A_neg := A.filter (fun x => g x ≠ x)
  let B_pos := B.filter (fun x => g x = x)
  let B_neg := B.filter (fun x => g x ≠ x)
  have hA_union : A_pos ∪ A_neg = A := Finset.filter_union_filter_not_eq _ _
  have hB_union : B_pos ∪ B_neg = B := Finset.filter_union_filter_not_eq _ _
  have hA_disj : Disjoint A_pos A_neg := Finset.disjoint_filter.mpr (fun _ _ h1 h2 => h2 h1)
  have hB_disj : Disjoint B_pos B_neg := Finset.disjoint_filter.mpr (fun _ _ h1 h2 => h2 h1)
  have hA_split : A.sum g = A_pos.sum id - A_neg.sum id := by
    rw [← hA_union, Finset.sum_union hA_disj]
    have h1 : A_pos.sum g = A_pos.sum id :=
      Finset.sum_congr rfl (fun x hx => (Finset.mem_filter.mp hx).2)
    have h2 : A_neg.sum g = -(A_neg.sum id) := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl (fun x hx => ?_)
      have hxA := (Finset.mem_filter.mp hx).1
      have hne := (Finset.mem_filter.mp hx).2
      rcases hg x (hA_sub hxA) with heq | hneg
      · exact absurd heq hne
      · simp [hneg]
    rw [h1, h2]; ring
  have hB_split : B.sum g = B_pos.sum id - B_neg.sum id := by
    rw [← hB_union, Finset.sum_union hB_disj]
    have h1 : B_pos.sum g = B_pos.sum id :=
      Finset.sum_congr rfl (fun x hx => (Finset.mem_filter.mp hx).2)
    have h2 : B_neg.sum g = -(B_neg.sum id) := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl (fun x hx => ?_)
      have hxB := (Finset.mem_filter.mp hx).1
      have hne := (Finset.mem_filter.mp hx).2
      rcases hg x (hB_sub hxB) with heq | hneg
      · exact absurd heq hne
      · simp [hneg]
    rw [h1, h2]; ring
  have hAB_disj : Disjoint A_pos B_neg := by
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    exact (Finset.mem_filter.mp hx2).2 (Finset.mem_filter.mp hx1).2
  have hBA_disj : Disjoint B_pos A_neg := by
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    exact (Finset.mem_filter.mp hx2).2 (Finset.mem_filter.mp hx1).2
  have hsum_union : (A_pos ∪ B_neg).sum id = (B_pos ∪ A_neg).sum id := by
    rw [Finset.sum_union hAB_disj, Finset.sum_union hBA_disj]
    linarith
  have hsub1 : A_pos ∪ B_neg ⊆ T :=
    Finset.union_subset (Finset.Subset.trans (Finset.filter_subset _ _) hA_sub)
      (Finset.Subset.trans (Finset.filter_subset _ _) hB_sub)
  have hsub2 : B_pos ∪ A_neg ⊆ T :=
    Finset.union_subset (Finset.Subset.trans (Finset.filter_subset _ _) hB_sub)
      (Finset.Subset.trans (Finset.filter_subset _ _) hA_sub)
  have hunion_eq : A_pos ∪ B_neg = B_pos ∪ A_neg := hT _ hsub1 _ hsub2 hsum_union
  have hAB_eq : A = B := by
    ext x
    rw [← hA_union, ← hB_union, Finset.mem_union, Finset.mem_union]
    by_cases hgx : g x = x
    · have h1 : x ∉ A_neg := fun h => (Finset.mem_filter.mp h).2 hgx
      have h2 : x ∉ B_neg := fun h => (Finset.mem_filter.mp h).2 hgx
      have hmem : x ∈ A_pos ∪ B_neg ↔ x ∈ B_pos ∪ A_neg := by rw [hunion_eq]
      simp only [Finset.mem_union, h1, h2, or_false] at hmem ⊢
      exact hmem
    · have h1 : x ∉ A_pos := fun h => hgx (Finset.mem_filter.mp h).2
      have h2 : x ∉ B_pos := fun h => hgx (Finset.mem_filter.mp h).2
      have hmem : x ∈ A_pos ∪ B_neg ↔ x ∈ B_pos ∪ A_neg := by rw [hunion_eq]
      simp only [Finset.mem_union, h1, h2, false_or] at hmem ⊢
      exact hmem.symm
  rw [← hA_img, ← hB_img, hAB_eq]

private lemma sum_mod_two_zero {S : Finset ℤ} (hS : ∀ x ∈ S, x % 2 = 0) :
    S.sum id % 2 = 0 := by
  induction S using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha]
    have ha2 : a % 2 = 0 := hS a (Finset.mem_insert_self a s)
    have hs2 : s.sum id % 2 = 0 := ih (fun x hx => hS x (Finset.mem_insert_of_mem hx))
    simp only [id_eq] at hs2 ⊢
    omega

private lemma dissoc_add_odd {T : Finset ℤ} (hT : IsDissoc T)
    (hTeven : ∀ x ∈ T, x % 2 = 0) (u : ℤ) (hu : u % 2 = 1) :
    IsDissoc (insert u T) ∧ (insert u T).card = T.card + 1 := by
  have hu_not_mem : u ∉ T := fun h => by have := hTeven u h; omega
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
  have hAe_mod : (A.erase u).sum id % 2 = 0 :=
    sum_mod_two_zero (fun x hx => hTeven x (hAe_sub hx))
  have hBe_mod : (B.erase u).sum id % 2 = 0 :=
    sum_mod_two_zero (fun x hx => hTeven x (hBe_sub hx))
  by_cases huA : u ∈ A <;> by_cases huB : u ∈ B
  · have hA_eq : A.sum id = u + (A.erase u).sum id := by
      have := Finset.add_sum_erase A id huA; simpa [id_eq] using this.symm
    have hB_eq : B.sum id = u + (B.erase u).sum id := by
      have := Finset.add_sum_erase B id huB; simpa [id_eq] using this.symm
    have heq : A.erase u = B.erase u := hT _ hAe_sub _ hBe_sub (by linarith)
    rw [← Finset.insert_erase huA, ← Finset.insert_erase huB, heq]
  · have hA_eq : A.sum id = u + (A.erase u).sum id := by
      have := Finset.add_sum_erase A id huA; simpa [id_eq] using this.symm
    have hB_eq : B.erase u = B := Finset.erase_eq_of_notMem huB
    rw [hB_eq] at hBe_mod
    omega
  · have hB_eq : B.sum id = u + (B.erase u).sum id := by
      have := Finset.add_sum_erase B id huB; simpa [id_eq] using this.symm
    have hA_eq : A.erase u = A := Finset.erase_eq_of_notMem huA
    rw [hA_eq] at hAe_mod
    omega
  · have hA_eq : A.erase u = A := Finset.erase_eq_of_notMem huA
    have hB_eq : B.erase u = B := Finset.erase_eq_of_notMem huB
    rw [hA_eq] at hAe_sub; rw [hB_eq] at hBe_sub
    exact hT A hAe_sub B hBe_sub hsum

private lemma sum_natAbs_div2_lt {S : Finset ℤ}
    (hne : S.Nonempty) (hpos : ∀ x ∈ S, 0 < x) (hdiv : ∀ x ∈ S, x % 2 = 0) :
    (S.image (· / 2)).sum (fun x => x.natAbs) < S.sum (fun x => x.natAbs) := by
  have hinj : Set.InjOn (fun x : ℤ => x / 2) S := by
    intro x hx y hy hxy
    have hx2 := hdiv x hx
    have hy2 := hdiv y hy
    dsimp only at hxy
    omega
  rw [Finset.sum_image (fun x hx y hy hxy => hinj hx hy hxy)]
  refine Finset.sum_lt_sum (fun x hx => ?_) ?_
  · have := hpos x hx; have := hdiv x hx; omega
  · obtain ⟨x0, hx0⟩ := hne
    refine ⟨x0, hx0, ?_⟩
    have := hpos x0 hx0; have := hdiv x0 hx0; omega

private lemma sum_subset_three (a b c : ℤ) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (X : Finset ℤ) (hX : X ⊆ ({a, b, c} : Finset ℤ)) :
    X.sum id = (if a ∈ X then a else 0) + (if b ∈ X then b else 0) + (if c ∈ X then c else 0) := by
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
    split_ifs <;> simp [Finset.disjoint_singleton_left, hbc]
  have hd1 : Disjoint (if a ∈ X then ({a} : Finset ℤ) else ∅)
      ((if b ∈ X then {b} else ∅) ∪ (if c ∈ X then {c} else ∅)) := by
    rw [Finset.disjoint_left]; intro x hx1 hx2
    split_ifs at hx1 hx2 <;> simp at hx1 hx2 <;> omega
  rw [Finset.sum_union hd1, Finset.sum_union hd2]
  split_ifs <;> simp <;> ring

private lemma sum_subset_four (a b c d : ℤ)
    (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d)
    (X : Finset ℤ) (hX : X ⊆ ({a, b, c, d} : Finset ℤ)) :
    X.sum id = (if a ∈ X then a else 0) + (if b ∈ X then b else 0) +
               (if c ∈ X then c else 0) + (if d ∈ X then d else 0) := by
  have h1 : X.erase d ⊆ ({a, b, c} : Finset ℤ) := by
    intro x hx
    have hmem := hX (Finset.mem_erase.mp hx).2
    have hne := (Finset.mem_erase.mp hx).1
    simp only [Finset.mem_insert, Finset.mem_singleton] at hmem ⊢
    rcases hmem with rfl | rfl | rfl | rfl
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr rfl)
    · exact absurd rfl hne
  have hrec := sum_subset_three a b c hab hac hbc (X.erase d) h1
  have hma : a ∈ X.erase d ↔ a ∈ X := by simp [Finset.mem_erase, had]
  have hmb : b ∈ X.erase d ↔ b ∈ X := by simp [Finset.mem_erase, hbd]
  have hmc : c ∈ X.erase d ↔ c ∈ X := by simp [Finset.mem_erase, hcd]
  simp only [hma, hmb, hmc] at hrec
  by_cases hdX : d ∈ X
  · have hadd := Finset.add_sum_erase X id hdX
    change d + (X.erase d).sum id = X.sum id at hadd
    simp only [hdX, ↓reduceIte]
    linarith
  · have heq : X.erase d = X := Finset.erase_eq_of_notMem hdX
    rw [heq] at hrec
    simp only [hdX, ↓reduceIte, add_zero]
    exact hrec

private lemma triple_dissoc_of_ne (a b c : ℤ) (ha : 0 < a) (hab : a < b) (hbc : b < c)
    (hne : a + b ≠ c) :
    IsDissoc ({a, b, c} : Finset ℤ) ∧ ({a, b, c} : Finset ℤ).card = 3 := by
  have hcard : ({a, b, c} : Finset ℤ).card = 3 := by
    rw [Finset.card_insert_of_notMem (by simp; omega),
      Finset.card_insert_of_notMem (by simp; omega), Finset.card_singleton]
  refine ⟨?_, hcard⟩
  intro A hA B hB hsum
  rw [sum_subset_three a b c (by omega) (by omega) (by omega) A hA,
      sum_subset_three a b c (by omega) (by omega) (by omega) B hB] at hsum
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
  obtain ⟨a, b, c, d, haS, hbS, hcS, hdS, hab, hbc, hcd, _⟩ := extract_four S hcard
  have ha0 : 0 < a := hpos a haS
  by_cases hsum : a + b = c
  · obtain ⟨hdiss, hcard3⟩ := triple_dissoc_of_ne a b d ha0 hab (by omega) (by omega)
    refine ⟨{a, b, d}, ?_, hcard3, hdiss⟩
    intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl <;> assumption
  · obtain ⟨hdiss, hcard3⟩ := triple_dissoc_of_ne a b c ha0 hab hbc hsum
    refine ⟨{a, b, c}, ?_, hcard3, hdiss⟩
    intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl <;> assumption

private lemma odd4_dissoc_of_ne (a b c d : ℤ)
    (ha : 0 < a) (hab : a < b) (hbc : b < c) (hcd : c < d)
    (hao : a % 2 = 1) (hbo : b % 2 = 1) (hco : c % 2 = 1) (hdo : d % 2 = 1)
    (h1 : d ≠ a + b + c) (h2 : a + d ≠ b + c) :
    IsDissoc ({a, b, c, d} : Finset ℤ) ∧ ({a, b, c, d} : Finset ℤ).card = 4 := by
  have hcard : ({a, b, c, d} : Finset ℤ).card = 4 := by
    rw [Finset.card_insert_of_notMem (by simp; omega),
      Finset.card_insert_of_notMem (by simp; omega),
      Finset.card_insert_of_notMem (by simp; omega), Finset.card_singleton]
  refine ⟨?_, hcard⟩
  intro A hA B hB hsum
  rw [sum_subset_four a b c d (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) A hA,
      sum_subset_four a b c d (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) B hB] at hsum
  have hiff : (a ∈ A ↔ a ∈ B) ∧ (b ∈ A ↔ b ∈ B) ∧ (c ∈ A ↔ c ∈ B) ∧ (d ∈ A ↔ d ∈ B) := by
    by_cases haA : a ∈ A <;> by_cases hbA : b ∈ A <;> by_cases hcA : c ∈ A <;> by_cases hdA : d ∈ A <;>
      by_cases haB : a ∈ B <;> by_cases hbB : b ∈ B <;> by_cases hcB : c ∈ B <;> by_cases hdB : d ∈ B <;>
      simp only [haA, hbA, hcA, hdA, haB, hbB, hcB, hdB, ↓reduceIte, iff_true, iff_false, true_and, and_true] at hsum ⊢ <;>
      omega
  ext x
  constructor
  · intro hx
    have := hA hx; simp only [Finset.mem_insert, Finset.mem_singleton] at this
    rcases this with rfl | rfl | rfl | rfl
    · exact hiff.1.mp hx
    · exact hiff.2.1.mp hx
    · exact hiff.2.2.1.mp hx
    · exact hiff.2.2.2.mp hx
  · intro hx
    have := hB hx; simp only [Finset.mem_insert, Finset.mem_singleton] at this
    rcases this with rfl | rfl | rfl | rfl
    · exact hiff.1.mpr hx
    · exact hiff.2.1.mpr hx
    · exact hiff.2.2.1.mpr hx
    · exact hiff.2.2.2.mpr hx

private lemma odd5_dissoc4 (O : Finset ℤ) (hO : PosOdd O) (hcard : 5 ≤ O.card) :
    ∃ T ⊆ O, T.card = 4 ∧ IsDissoc T := by
  obtain ⟨a, b, c, d, e, haO, hbO, hcO, hdO, heO, hab, hbc, hcd, hde⟩ := extract_five O hcard
  have ha := hO a haO; have hb := hO b hbO; have hc := hO c hcO; have hd := hO d hdO; have he := hO e heO
  by_cases h1 : d ≠ a + b + c ∧ a + d ≠ b + c
  · obtain ⟨hdiss, hcard4⟩ := odd4_dissoc_of_ne a b c d ha.1 hab hbc hcd ha.2 hb.2 hc.2 hd.2 h1.1 h1.2
    refine ⟨{a, b, c, d}, ?_, hcard4, hdiss⟩
    intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl | rfl <;> assumption
  · by_cases h2 : e ≠ a + b + c ∧ a + e ≠ b + c
    · obtain ⟨hdiss, hcard4⟩ := odd4_dissoc_of_ne a b c e ha.1 hab hbc (by omega) ha.2 hb.2 hc.2 he.2 h2.1 h2.2
      refine ⟨{a, b, c, e}, ?_, hcard4, hdiss⟩
      intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl | rfl <;> assumption
    · by_cases h3 : e ≠ b + c + d ∧ b + e ≠ c + d
      · obtain ⟨hdiss, hcard4⟩ := odd4_dissoc_of_ne b c d e hb.1 hbc hcd hde hb.2 hc.2 hd.2 he.2 h3.1 h3.2
        refine ⟨{b, c, d, e}, ?_, hcard4, hdiss⟩
        intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl | rfl | rfl <;> assumption
      · by_cases h4 : e ≠ a + b + d ∧ a + e ≠ b + d
        · obtain ⟨hdiss, hcard4⟩ := odd4_dissoc_of_ne a b d e ha.1 hab (by omega) hde ha.2 hb.2 hd.2 he.2 h4.1 h4.2
          refine ⟨{a, b, d, e}, ?_, hcard4, hdiss⟩
          intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
          rcases hx with rfl | rfl | rfl | rfl <;> assumption
        · obtain ⟨hdiss, hcard4⟩ := odd4_dissoc_of_ne a c d e ha.1 (by omega) hcd hde ha.2 hc.2 hd.2 he.2
            (by omega) (by omega)
          refine ⟨{a, c, d, e}, ?_, hcard4, hdiss⟩
          intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
          rcases hx with rfl | rfl | rfl | rfl <;> assumption

private def InForb (e u v w : ℤ) : Prop :=
  e = v - u ∨ e = w - v ∨ e = w - u ∨ e = u + v ∨ e = u + w ∨ e = v + w

private lemma even_three_odd_dissoc (e u v w : ℤ)
    (hepos : 0 < e) (heeven : e % 2 = 0)
    (hu : 0 < u) (huv : u < v) (hvw : v < w)
    (huo : u % 2 = 1) (hvo : v % 2 = 1) (hwo : w % 2 = 1)
    (hnot : ¬ InForb e u v w) :
    IsDissoc ({e, u, v, w} : Finset ℤ) ∧ ({e, u, v, w} : Finset ℤ).card = 4 := by
  have heu : e ≠ u := by omega
  have hev : e ≠ v := by omega
  have hew : e ≠ w := by omega
  have hcard : ({e, u, v, w} : Finset ℤ).card = 4 := by
    rw [Finset.card_insert_of_notMem (by simp; omega),
      Finset.card_insert_of_notMem (by simp; omega),
      Finset.card_insert_of_notMem (by simp; omega), Finset.card_singleton]
  refine ⟨?_, hcard⟩
  intro A hA B hB hsum
  rw [sum_subset_four e u v w heu hev hew (by omega) (by omega) (by omega) A hA,
      sum_subset_four e u v w heu hev hew (by omega) (by omega) (by omega) B hB] at hsum
  simp only [InForb, not_or] at hnot
  have hiff : (e ∈ A ↔ e ∈ B) ∧ (u ∈ A ↔ u ∈ B) ∧ (v ∈ A ↔ v ∈ B) ∧ (w ∈ A ↔ w ∈ B) := by
    by_cases heA : e ∈ A <;> by_cases huA : u ∈ A <;> by_cases hvA : v ∈ A <;> by_cases hwA : w ∈ A <;>
      by_cases heB : e ∈ B <;> by_cases huB : u ∈ B <;> by_cases hvB : v ∈ B <;> by_cases hwB : w ∈ B <;>
      simp only [heA, huA, hvA, hwA, heB, huB, hvB, hwB, ↓reduceIte, iff_true, iff_false, true_and, and_true] at hsum ⊢ <;>
      omega
  ext x
  constructor
  · intro hx
    have := hA hx; simp only [Finset.mem_insert, Finset.mem_singleton] at this
    rcases this with rfl | rfl | rfl | rfl
    · exact hiff.1.mp hx
    · exact hiff.2.1.mp hx
    · exact hiff.2.2.1.mp hx
    · exact hiff.2.2.2.mp hx
  · intro hx
    have := hB hx; simp only [Finset.mem_insert, Finset.mem_singleton] at this
    rcases this with rfl | rfl | rfl | rfl
    · exact hiff.1.mpr hx
    · exact hiff.2.1.mpr hx
    · exact hiff.2.2.1.mpr hx
    · exact hiff.2.2.2.mpr hx

private lemma forb_inter_caseA (a b c d e : ℤ) (ha : 0 < a) (hab : a < b) (hbc : b < c)
    (hd : a + d = b + c)
    (h1 : InForb e a b c) (h2 : InForb e a b d) (h3 : InForb e a c d) (h4 : InForb e b c d) :
    e = b - a ∨ e = c - a ∨ e = b + c := by
  by_contra hne
  simp only [not_or] at hne
  simp only [InForb] at h1 h2 h3 h4
  rcases h1 with rfl | rfl | rfl | rfl | rfl | rfl
  · omega
  · rcases h3 with h | h | h | h | h | h <;> omega
  · omega
  · rcases h4 with h | h | h | h | h | h
    · rcases h3 with h' | h' | h' | h' | h' | h' <;> omega
    · omega
    · omega
    · omega
    · omega
    · omega
  · rcases h4 with h | h | h | h | h | h <;> omega
  · omega

private lemma forb_inter_caseB (a b c d e : ℤ) (ha : 0 < a) (hab : a < b) (hbc : b < c)
    (hd : d = a + b + c)
    (h1 : InForb e a b c) (h2 : InForb e a b d) (h3 : InForb e a c d) (h4 : InForb e b c d) :
    e = a + b ∨ e = a + c ∨ e = b + c := by
  by_contra hne
  simp only [not_or] at hne
  simp only [InForb] at h1 h2 h3 h4
  rcases h1 with rfl | rfl | rfl | rfl | rfl | rfl
  · rcases h3 with h | h | h | h | h | h <;> omega
  · rcases h3 with h | h | h | h | h | h <;> omega
  · rcases h2 with h | h | h | h | h | h <;> omega
  · omega
  · omega
  · omega

private lemma no_sum_triple_in_forb (a b c d e1 e2 : ℤ)
    (ha : 0 < a) (hab : a < b) (hbc : b < c)
    (hd : a + d = b + c ∨ d = a + b + c)
    (he1 : 0 < e1) (he12 : e1 < e2)
    (hE : ∀ e ∈ ({e1, e2, e1 + e2} : Finset ℤ),
      InForb e a b c ∧ InForb e a b d ∧ InForb e a c d ∧ InForb e b c d) : False := by
  have hf1 := hE e1 (by simp)
  have hf2 := hE e2 (by simp)
  have hf3 := hE (e1 + e2) (by simp)
  rcases hd with hdA | hdB
  · have m1 := forb_inter_caseA a b c d e1 ha hab hbc hdA hf1.1 hf1.2.1 hf1.2.2.1 hf1.2.2.2
    have m2 := forb_inter_caseA a b c d e2 ha hab hbc hdA hf2.1 hf2.2.1 hf2.2.2.1 hf2.2.2.2
    have m3 := forb_inter_caseA a b c d (e1 + e2) ha hab hbc hdA hf3.1 hf3.2.1 hf3.2.2.1 hf3.2.2.2
    rcases m1 with h1 | h1 | h1 <;> rcases m2 with h2 | h2 | h2 <;> rcases m3 with h3 | h3 | h3 <;> omega
  · have m1 := forb_inter_caseB a b c d e1 ha hab hbc hdB hf1.1 hf1.2.1 hf1.2.2.1 hf1.2.2.2
    have m2 := forb_inter_caseB a b c d e2 ha hab hbc hdB hf2.1 hf2.2.1 hf2.2.2.1 hf2.2.2.2
    have m3 := forb_inter_caseB a b c d (e1 + e2) ha hab hbc hdB hf3.1 hf3.2.1 hf3.2.2.1 hf3.2.2.2
    rcases m1 with h1 | h1 | h1 <;> rcases m2 with h2 | h2 | h2 <;> rcases m3 with h3 | h3 | h3 <;> omega

private lemma pos7_dissoc4 (S : Finset ℤ) (hpos : ∀ x ∈ S, 0 < x) (hcard : 7 ≤ S.card) :
    ∃ T ⊆ S, T.card = 4 ∧ IsDissoc T := by
  induction hN : S.sum (fun x => x.natAbs) using Nat.strong_induction_on generalizing S with
  | ind N ih =>
    let E := S.filter (fun x => x % 2 = 0)
    let O := S.filter (fun x => x % 2 = 1)
    have hunion : E ∪ O = S := by
      ext x
      simp only [E, O, Finset.mem_union, Finset.mem_filter]
      constructor
      · rintro (⟨hx, _⟩ | ⟨hx, _⟩) <;> exact hx
      · intro hx; by_cases h2 : x % 2 = 0
        · exact Or.inl ⟨hx, h2⟩
        · exact Or.inr ⟨hx, by omega⟩
    have hdisj : Disjoint E O := by
      rw [Finset.disjoint_left]; intro x hx1 hx2
      have h1 := (Finset.mem_filter.mp hx1).2
      have h2 := (Finset.mem_filter.mp hx2).2
      omega
    have hsum_card : E.card + O.card = S.card := by
      rw [← Finset.card_union_of_disjoint hdisj, hunion]
    have hE_sub : E ⊆ S := Finset.filter_subset _ _
    have hO_sub : O ⊆ S := Finset.filter_subset _ _
    by_cases hO0 : O.card = 0
    · have hES : E = S := by
        have hOe : O = ∅ := Finset.card_eq_zero.mp hO0
        rw [hOe, Finset.union_empty] at hunion; exact hunion
      have hne : S.Nonempty := Finset.card_pos.mp (by omega)
      have hS2 : ∀ x ∈ S, x % 2 = 0 := fun x hx => by
        rw [← hES] at hx; exact (Finset.mem_filter.mp hx).2
      have hlt : (S.image (· / 2)).sum (fun x => x.natAbs) < N := by
        rw [← hN]; exact sum_natAbs_div2_lt hne hpos hS2
      have hS_div_pos : ∀ y ∈ S.image (· / 2), 0 < y := by
        intro y hy
        obtain ⟨x, hxS, rfl⟩ := Finset.mem_image.mp hy
        have := hpos x hxS; have := hS2 x hxS; omega
      have hS_div_card : 7 ≤ (S.image (· / 2)).card := by
        have hinj : Set.InjOn (fun x : ℤ => x / 2) S := by
          intro x hx y hy hxy
          have hx2 := hS2 x hx; have hy2 := hS2 y hy; dsimp only at hxy; omega
        rw [Finset.card_image_of_injOn hinj]; exact hcard
      obtain ⟨T, hT_sub, hT_card, hT_diss⟩ := ih _ hlt (S.image (· / 2)) hS_div_pos hS_div_card rfl
      refine ⟨T.image (2 * ·), ?_, ?_, dissoc_scale 2 (by omega) hT_diss⟩
      · intro y hy
        obtain ⟨z, hzT, rfl⟩ := Finset.mem_image.mp hy
        obtain ⟨x, hxS, rfl⟩ := Finset.mem_image.mp (hT_sub hzT)
        have := hS2 x hxS; have : 2 * (x / 2) = x := by omega
        rw [this]; exact hxS
      · rw [Finset.card_image_of_injective _ (fun x y hxy => by omega), hT_card]
    · by_cases hO5 : 5 ≤ O.card
      · have hO_po : PosOdd O := fun x hx => ⟨hpos x (hO_sub hx), (Finset.mem_filter.mp hx).2⟩
        obtain ⟨T, hT_sub, hT_card, hT_diss⟩ := odd5_dissoc4 O hO_po hO5
        exact ⟨T, Finset.Subset.trans hT_sub hO_sub, hT_card, hT_diss⟩
      · by_cases hE4 : 4 ≤ E.card
        · obtain ⟨T, hT_sub, hT_card, hT_diss⟩ := pos4_dissoc3 E (fun x hx => hpos x (hE_sub hx)) hE4
          obtain ⟨u, huO⟩ := Finset.card_pos.mp (by omega : 0 < O.card)
          have hu_odd : u % 2 = 1 := (Finset.mem_filter.mp huO).2
          have hTeven : ∀ x ∈ T, x % 2 = 0 := fun x hx => (Finset.mem_filter.mp (hT_sub hx)).2
          obtain ⟨hdiss, hcard4⟩ := dissoc_add_odd hT_diss hTeven u hu_odd
          refine ⟨insert u T, ?_, by omega, hdiss⟩
          intro x hx
          rcases Finset.mem_insert.mp hx with rfl | hxT
          · exact hO_sub huO
          · exact hE_sub (hT_sub hxT)
        · -- Here E.card = 3 and O.card = 4
          have hE3 : 3 ≤ E.card := by omega
          have hO4 : 4 ≤ O.card := by omega
          obtain ⟨e1, e2, e3, he1E, he2E, he3E, he12, he23, _⟩ := extract_three E hE3
          obtain ⟨a, b, c, d, haO, hbO, hcO, hdO, hab, hbc, hcd, _⟩ := extract_four O hO4
          have he1p := hpos e1 (hE_sub he1E); have he1_2 := (Finset.mem_filter.mp he1E).2
          have he2p := hpos e2 (hE_sub he2E); have he2_2 := (Finset.mem_filter.mp he2E).2
          have he3p := hpos e3 (hE_sub he3E); have he3_2 := (Finset.mem_filter.mp he3E).2
          have hap := hpos a (hO_sub haO); have hao := (Finset.mem_filter.mp haO).2
          have hbp := hpos b (hO_sub hbO); have hbo := (Finset.mem_filter.mp hbO).2
          have hcp := hpos c (hO_sub hcO); have hco := (Finset.mem_filter.mp hcO).2
          have hdp := hpos d (hO_sub hdO); have hdo := (Finset.mem_filter.mp hdO).2
          by_cases hE_sum : e1 + e2 ≠ e3
          · obtain ⟨hTdiss, hTcard⟩ := triple_dissoc_of_ne e1 e2 e3 he1p he12 he23 hE_sum
            have hTeven : ∀ x ∈ ({e1, e2, e3} : Finset ℤ), x % 2 = 0 := by
              intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
              rcases hx with rfl | rfl | rfl <;> assumption
            obtain ⟨hdiss, hcard4⟩ := dissoc_add_odd hTdiss hTeven a hao
            refine ⟨insert a {e1, e2, e3}, ?_, by omega, hdiss⟩
            intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
            rcases hx with rfl | rfl | rfl | rfl
            · exact hO_sub haO
            · exact hE_sub he1E
            · exact hE_sub he2E
            · exact hE_sub he3E
          · have he3_eq : e3 = e1 + e2 := by omega
            by_cases hO_diss : d ≠ a + b + c ∧ a + d ≠ b + c
            · obtain ⟨hdiss, hcard4⟩ := odd4_dissoc_of_ne a b c d hap hab hbc hcd hao hbo hco hdo hO_diss.1 hO_diss.2
              refine ⟨{a, b, c, d}, ?_, hcard4, hdiss⟩
              intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
              rcases hx with rfl | rfl | rfl | rfl <;> exact hO_sub ‹_›
            · have hO_rel : a + d = b + c ∨ d = a + b + c := by omega
              by_contra hno
              have hforb_all : ∀ e ∈ ({e1, e2, e1 + e2} : Finset ℤ),
                  InForb e a b c ∧ InForb e a b d ∧ InForb e a c d ∧ InForb e b c d := by
                intro e he
                have he_in_E : e ∈ E := by
                  simp only [Finset.mem_insert, Finset.mem_singleton] at he
                  rcases he with rfl | rfl | rfl
                  · exact he1E
                  · exact he2E
                  · rw [← he3_eq]; exact he3E
                have hep := hpos e (hE_sub he_in_E)
                have he2 := (Finset.mem_filter.mp he_in_E).2
                refine ⟨?_, ?_, ?_, ?_⟩
                · by_contra hnf
                  obtain ⟨hdiss, hcard4⟩ := even_three_odd_dissoc e a b c hep he2 hap hab hbc hao hbo hco hnf
                  refine hno ⟨{e, a, b, c}, ?_, hcard4, hdiss⟩
                  intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
                  rcases hx with rfl | rfl | rfl | rfl
                  · exact hE_sub he_in_E
                  · exact hO_sub haO
                  · exact hO_sub hbO
                  · exact hO_sub hcO
                · by_contra hnf
                  obtain ⟨hdiss, hcard4⟩ := even_three_odd_dissoc e a b d hep he2 hap hab (by omega) hao hbo hdo hnf
                  refine hno ⟨{e, a, b, d}, ?_, hcard4, hdiss⟩
                  intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
                  rcases hx with rfl | rfl | rfl | rfl
                  · exact hE_sub he_in_E
                  · exact hO_sub haO
                  · exact hO_sub hbO
                  · exact hO_sub hdO
                · by_contra hnf
                  obtain ⟨hdiss, hcard4⟩ := even_three_odd_dissoc e a c d hep he2 hap (by omega) hcd hao hco hdo hnf
                  refine hno ⟨{e, a, c, d}, ?_, hcard4, hdiss⟩
                  intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
                  rcases hx with rfl | rfl | rfl | rfl
                  · exact hE_sub he_in_E
                  · exact hO_sub haO
                  · exact hO_sub hcO
                  · exact hO_sub hdO
                · by_contra hnf
                  obtain ⟨hdiss, hcard4⟩ := even_three_odd_dissoc e b c d hep he2 hbp hbc hcd hbo hco hdo hnf
                  refine hno ⟨{e, b, c, d}, ?_, hcard4, hdiss⟩
                  intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
                  rcases hx with rfl | rfl | rfl | rfl
                  · exact hE_sub he_in_E
                  · exact hO_sub hbO
                  · exact hO_sub hcO
                  · exact hO_sub hdO
              exact no_sum_triple_in_forb a b c d e1 e2 hap hab hbc hO_rel he1p he12 hforb_all

private lemma int_of_pos (k M_pos : ℕ)
    (hPos : ∀ S : Finset ℤ, (∀ x ∈ S, 0 < x) → M_pos ≤ S.card →
      ∃ T ⊆ S, T.card = k ∧ IsDissoc T) :
    ∀ S : Finset ℤ, 2 * M_pos ≤ S.card →
      ∃ T ⊆ S, T.card = k ∧ IsDissoc T := by
  intro S hcard
  let P := S.filter (fun x => 0 < x)
  let N := S.filter (fun x => x < 0)
  let Z := S.filter (fun x => x = 0)
  have hsub : S ⊆ P ∪ (N ∪ Z) := by
    intro x hx
    simp only [P, N, Z, Finset.mem_union, Finset.mem_filter]
    by_cases h1 : 0 < x
    · exact Or.inl ⟨hx, h1⟩
    · by_cases h2 : x < 0
      · exact Or.inr (Or.inl ⟨hx, h2⟩)
      · exact Or.inr (Or.inr ⟨hx, by omega⟩)
  have hZ_card : Z.card ≤ 1 := by
    have hZ_sub : Z ⊆ ({0} : Finset ℤ) := fun x hx => by
      simp only [Finset.mem_singleton]; exact (Finset.mem_filter.mp hx).2
    exact le_trans (Finset.card_le_card hZ_sub) (by simp)
  have hcard_le : S.card ≤ P.card + N.card + Z.card := by
    have h1 := Finset.card_le_card hsub
    have h2 := Finset.card_union_le P (N ∪ Z)
    have h3 := Finset.card_union_le N Z
    omega
  by_cases hP : M_pos ≤ P.card
  · obtain ⟨T, hT_sub, hT_card, hT_diss⟩ := hPos P (fun x hx => (Finset.mem_filter.mp hx).2) hP
    exact ⟨T, Finset.Subset.trans hT_sub (Finset.filter_subset _ _), hT_card, hT_diss⟩
  · have hN_card : M_pos ≤ N.card := by omega
    let N' := N.image (fun x => -x)
    have hN'_pos : ∀ x ∈ N', 0 < x := by
      intro x hx
      obtain ⟨y, hyN, rfl⟩ := Finset.mem_image.mp hx
      have := (Finset.mem_filter.mp hyN).2; omega
    have hN'_card : N'.card = N.card :=
      Finset.card_image_of_injective _ (fun x y hxy => by omega)
    obtain ⟨T, hT_sub, hT_card, hT_diss⟩ := hPos N' hN'_pos (by omega)
    refine ⟨T.image (fun x => -x), ?_, ?_, dissoc_neg hT_diss⟩
    · intro x hx
      obtain ⟨y, hyT, rfl⟩ := Finset.mem_image.mp hx
      obtain ⟨z, hzN, rfl⟩ := Finset.mem_image.mp (hT_sub hyT)
      simpa using Finset.filter_subset _ _ hzN
    · rw [Finset.card_image_of_injective _ (fun x y hxy => by omega), hT_card]

private lemma pos3_witness_free :
    ∀ T ⊆ ({1, 2, 3} : Finset ℤ), T.card = 3 → ¬ IsDissoc T := by
  intro T hT hcard hdiss
  have hTeq : T = {1, 2, 3} := Finset.eq_of_subset_of_card_le hT (by rw [hcard]; decide)
  rw [hTeq] at hdiss
  have h12 : ({1, 2} : Finset ℤ) ⊆ {1, 2, 3} := by decide
  have h3 : ({3} : Finset ℤ) ⊆ {1, 2, 3} := by decide
  have heq : ({1, 2} : Finset ℤ) = {3} := hdiss {1, 2} h12 {3} h3 (by decide)
  have : (1 : ℤ) ∈ ({3} : Finset ℤ) := heq ▸ by decide
  simp at this

private lemma odd4_witness_free :
    ∀ T ⊆ ({1, 3, 5, 7} : Finset ℤ), T.card = 4 → ¬ IsDissoc T := by
  intro T hT hcard hdiss
  have hTeq : T = {1, 3, 5, 7} := Finset.eq_of_subset_of_card_le hT (by rw [hcard]; decide)
  rw [hTeq] at hdiss
  have h17 : ({1, 7} : Finset ℤ) ⊆ {1, 3, 5, 7} := by decide
  have h35 : ({3, 5} : Finset ℤ) ⊆ {1, 3, 5, 7} := by decide
  have heq : ({1, 7} : Finset ℤ) = {3, 5} := hdiss {1, 7} h17 {3, 5} h35 (by decide)
  have : (1 : ℤ) ∈ ({3, 5} : Finset ℤ) := heq ▸ by decide
  simp at this

private lemma pos6_witness_free :
    ∀ T ⊆ ({1, 2, 3, 4, 5, 6} : Finset ℤ), T.card = 4 → ¬ IsDissoc T := by
  intro T hT hcard hdiss
  obtain ⟨a, b, c, d, haT, hbT, hcT, hdT, hab, hbc, hcd, hTeq⟩ := extract_four T (by omega)
  have hT_eq : T = {a, b, c, d} := hTeq hcard
  have haM := hT haT; have hbM := hT hbT; have hcM := hT hcT; have hdM := hT hdT
  simp only [Finset.mem_insert, Finset.mem_singleton] at haM hbM hcM hdM
  have hcontra : ∀ (A B : Finset ℤ), A ⊆ T → B ⊆ T → A.sum id = B.sum id → A ≠ B → False :=
    fun A B hA hB hs hne => hne (hdiss A hA B hB hs)
  have ha1 : 1 ≤ a := by rcases haM with rfl | rfl | rfl | rfl | rfl | rfl <;> omega
  have hd6 : d ≤ 6 := by rcases hdM with rfl | rfl | rfl | rfl | rfl | rfl <;> omega
  have hcoll : (a + b = c) ∨ (a + b = d) ∨ (a + c = d) ∨ (b + c = d) ∨ (a + d = b + c) := by
    by_contra hne
    simp only [not_or] at hne
    omega
  rcases hcoll with h | h | h | h | h
  · refine hcontra {a, b} {c} ?_ ?_ ?_ ?_
    · intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx; rcases hx with rfl | rfl <;> assumption
    · exact Finset.singleton_subset_iff.mpr hcT
    · rw [Finset.sum_pair (by omega), Finset.sum_singleton]; simp [h]
    · intro heq; have : a ∈ ({c} : Finset ℤ) := heq ▸ Finset.mem_insert_self a {b}; simp at this; omega
  · refine hcontra {a, b} {d} ?_ ?_ ?_ ?_
    · intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx; rcases hx with rfl | rfl <;> assumption
    · exact Finset.singleton_subset_iff.mpr hdT
    · rw [Finset.sum_pair (by omega), Finset.sum_singleton]; simp [h]
    · intro heq; have : a ∈ ({d} : Finset ℤ) := heq ▸ Finset.mem_insert_self a {b}; simp at this; omega
  · refine hcontra {a, c} {d} ?_ ?_ ?_ ?_
    · intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx; rcases hx with rfl | rfl <;> assumption
    · exact Finset.singleton_subset_iff.mpr hdT
    · rw [Finset.sum_pair (by omega), Finset.sum_singleton]; simp [h]
    · intro heq; have : a ∈ ({d} : Finset ℤ) := heq ▸ Finset.mem_insert_self a {c}; simp at this; omega
  · refine hcontra {b, c} {d} ?_ ?_ ?_ ?_
    · intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx; rcases hx with rfl | rfl <;> assumption
    · exact Finset.singleton_subset_iff.mpr hdT
    · rw [Finset.sum_pair (by omega), Finset.sum_singleton]; simp [h]
    · intro heq; have : b ∈ ({d} : Finset ℤ) := heq ▸ Finset.mem_insert_self b {c}; simp at this; omega
  · refine hcontra {a, d} {b, c} ?_ ?_ ?_ ?_
    · intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx; rcases hx with rfl | rfl <;> assumption
    · intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx; rcases hx with rfl | rfl <;> assumption
    · rw [Finset.sum_pair (by omega), Finset.sum_pair (by omega)]; simp [h]
    · intro heq; have : a ∈ ({b, c} : Finset ℤ) := heq ▸ Finset.mem_insert_self a {d}; simp at this; omega

private lemma symm_free_of_pos_free_pos (k : ℕ) (P S : Finset ℤ)
    (hP_pos : ∀ x ∈ P, 0 < x)
    (hP_free : ∀ T ⊆ P, T.card = k → ¬ IsDissoc T)
    (hS_abs : ∀ x ∈ S, x = 0 ∨ x ∈ P ∨ -x ∈ P) :
    ∀ T ⊆ S, T.card = k → ¬ IsDissoc T := by
  intro T hT hcard hdiss
  by_cases h0 : (0 : ℤ) ∈ T
  · have hsub0 : ({0} : Finset ℤ) ⊆ T := Finset.singleton_subset_iff.mpr h0
    have heq : ({0} : Finset ℤ) = ∅ := hdiss {0} hsub0 ∅ (Finset.empty_subset T) (by simp)
    exact Finset.singleton_ne_empty 0 heq
  · let toAbs : ℤ → ℤ := fun x => if 0 < x then x else -x
    by_cases hinj : Set.InjOn toAbs T
    · have hsign : ∀ x ∈ T, toAbs x = x ∨ toAbs x = -x := by
        intro x _; simp only [toAbs]; split_ifs <;> simp
      have hsubP : T.image toAbs ⊆ P := by
        intro y hy
        obtain ⟨x, hxT, rfl⟩ := Finset.mem_image.mp hy
        have hx0 : x ≠ 0 := fun h => h0 (h ▸ hxT)
        rcases hS_abs x (hT hxT) with rfl | hxP | hnxP
        · exact absurd rfl hx0
        · have hxpos := hP_pos x hxP
          simp only [toAbs, hxpos, ↓reduceIte]; exact hxP
        · have hnxpos := hP_pos (-x) hnxP
          have hnotpos : ¬ (0 < x) := by omega
          simp only [toAbs, hnotpos, ↓reduceIte]; exact hnxP
      exact hP_free (T.image toAbs) hsubP (by rw [Finset.card_image_of_injOn hinj, hcard])
        (dissoc_sign_flip hdiss toAbs hsign hinj)
    · simp only [Set.InjOn, not_forall] at hinj
      obtain ⟨x, hxT, y, hyT, hxy_abs, hxy_ne⟩ := hinj
      have hneg : y = -x := by
        simp only [toAbs] at hxy_abs
        split_ifs at hxy_abs <;> omega
      have hsub2 : ({x, y} : Finset ℤ) ⊆ T := by
        intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
        rcases hz with rfl | rfl <;> assumption
      have hsum0 : ({x, y} : Finset ℤ).sum id = (∅ : Finset ℤ).sum id := by
        rw [Finset.sum_pair hxy_ne]; simp [hneg]
      have heq : ({x, y} : Finset ℤ) = ∅ := hdiss {x, y} hsub2 ∅ (Finset.empty_subset T) hsum0
      have : x ∈ (∅ : Finset ℤ) := heq ▸ Finset.mem_insert_self x {y}
      exact Finset.notMem_empty x this

theorem main :
    (∀ S : Finset ℤ, (∀ x ∈ S, 0 < x) → 4 ≤ S.card →
      ∃ T ⊆ S, T.card = 3 ∧ (∀ A ⊆ T, ∀ B ⊆ T, A.sum id = B.sum id → A = B)) ∧
    (∃ S : Finset ℤ, (∀ x ∈ S, 0 < x) ∧ S.card = 3 ∧
      ∀ T ⊆ S, T.card = 3 → ¬ (∀ A ⊆ T, ∀ B ⊆ T, A.sum id = B.sum id → A = B)) ∧
    (∀ S : Finset ℤ, 8 ≤ S.card →
      ∃ T ⊆ S, T.card = 3 ∧ (∀ A ⊆ T, ∀ B ⊆ T, A.sum id = B.sum id → A = B)) ∧
    (∃ S : Finset ℤ, S.card = 7 ∧
      ∀ T ⊆ S, T.card = 3 → ¬ (∀ A ⊆ T, ∀ B ⊆ T, A.sum id = B.sum id → A = B)) ∧
    (∀ O : Finset ℤ, (∀ x ∈ O, 0 < x ∧ x % 2 = 1) → 5 ≤ O.card →
      ∃ T ⊆ O, T.card = 4 ∧ (∀ A ⊆ T, ∀ B ⊆ T, A.sum id = B.sum id → A = B)) ∧
    (∃ O : Finset ℤ, (∀ x ∈ O, 0 < x ∧ x % 2 = 1) ∧ O.card = 4 ∧
      ∀ T ⊆ O, T.card = 4 → ¬ (∀ A ⊆ T, ∀ B ⊆ T, A.sum id = B.sum id → A = B)) ∧
    (∀ S : Finset ℤ, (∀ x ∈ S, 0 < x) → 7 ≤ S.card →
      ∃ T ⊆ S, T.card = 4 ∧ (∀ A ⊆ T, ∀ B ⊆ T, A.sum id = B.sum id → A = B)) ∧
    (∃ S : Finset ℤ, (∀ x ∈ S, 0 < x) ∧ S.card = 6 ∧
      ∀ T ⊆ S, T.card = 4 → ¬ (∀ A ⊆ T, ∀ B ⊆ T, A.sum id = B.sum id → A = B)) ∧
    (∀ S : Finset ℤ, 14 ≤ S.card →
      ∃ T ⊆ S, T.card = 4 ∧ (∀ A ⊆ T, ∀ B ⊆ T, A.sum id = B.sum id → A = B)) ∧
    (∃ S : Finset ℤ, S.card = 13 ∧
      ∀ T ⊆ S, T.card = 4 → ¬ (∀ A ⊆ T, ∀ B ⊆ T, A.sum id = B.sum id → A = B)) := by
  refine ⟨pos4_dissoc3, ?_, int_of_pos 3 4 pos4_dissoc3, ?_, odd5_dissoc4, ?_,
    pos7_dissoc4, ?_, int_of_pos 4 7 pos7_dissoc4, ?_⟩
  · exact ⟨{1, 2, 3}, by decide, by decide, pos3_witness_free⟩
  · refine ⟨{-3, -2, -1, 0, 1, 2, 3}, by decide, ?_⟩
    exact symm_free_of_pos_free_pos 3 {1, 2, 3} {-3, -2, -1, 0, 1, 2, 3}
      (by decide) pos3_witness_free (by decide)
  · exact ⟨{1, 3, 5, 7}, by decide, by decide, odd4_witness_free⟩
  · exact ⟨{1, 2, 3, 4, 5, 6}, by decide, by decide, pos6_witness_free⟩
  · refine ⟨{-6, -5, -4, -3, -2, -1, 0, 1, 2, 3, 4, 5, 6}, by decide, ?_⟩
    exact symm_free_of_pos_free_pos 4 {1, 2, 3, 4, 5, 6} {-6, -5, -4, -3, -2, -1, 0, 1, 2, 3, 4, 5, 6}
      (by decide) pos6_witness_free (by decide)

end ExactK3K4Thresholds
