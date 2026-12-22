import Mathlib

open scoped BigOperators

namespace Erdos963UnconditionalBase

private def IsOrdDissNat (B : Finset ℕ) : Prop :=
  ∀ S T : Finset ℕ, S ⊆ B → T ⊆ B → (∑ x ∈ S, x) = (∑ x ∈ T, x) → S = T

private def IsAffDissInt (B : Finset ℤ) : Prop :=
  ∀ S T : Finset ℤ, S ⊆ B → T ⊆ B → S.card = T.card → (∑ x ∈ S, x) = (∑ x ∈ T, x) → S = T

private lemma disjoint_sdiff_pair {α : Type*} [DecidableEq α] (S T : Finset α) :
    Disjoint (S \ T) (T \ S) :=
  Finset.disjoint_left.mpr fun _ hx hy =>
    (Finset.mem_sdiff.mp hx).2 (Finset.mem_sdiff.mp hy).1

private lemma sdiff_sum_eq_nat (S T : Finset ℕ) (hsum : (∑ u ∈ S, u) = ∑ u ∈ T, u) :
    (∑ u ∈ S \ T, u) = ∑ u ∈ T \ S, u := by
  have h1 : (∑ u ∈ S \ T, u) + ∑ u ∈ S ∩ T, u = ∑ u ∈ S, u := by
    rw [← Finset.sum_union (Finset.disjoint_sdiff_inter S T), Finset.sdiff_union_inter]
  have h2 : (∑ u ∈ T \ S, u) + ∑ u ∈ T ∩ S, u = ∑ u ∈ T, u := by
    rw [← Finset.sum_union (Finset.disjoint_sdiff_inter T S), Finset.sdiff_union_inter]
  rw [Finset.inter_comm] at h2
  omega

private lemma sdiff_sum_eq_int (S T : Finset ℤ) (hsum : (∑ u ∈ S, u) = ∑ u ∈ T, u) :
    (∑ u ∈ S \ T, u) = ∑ u ∈ T \ S, u := by
  have h1 : (∑ u ∈ S \ T, u) + ∑ u ∈ S ∩ T, u = ∑ u ∈ S, u := by
    rw [← Finset.sum_union (Finset.disjoint_sdiff_inter S T), Finset.sdiff_union_inter]
  have h2 : (∑ u ∈ T \ S, u) + ∑ u ∈ T ∩ S, u = ∑ u ∈ T, u := by
    rw [← Finset.sum_union (Finset.disjoint_sdiff_inter T S), Finset.sdiff_union_inter]
  rw [Finset.inter_comm] at h2
  linarith

private lemma pairwise_lt_of_le_nodup {α : Type*} [LinearOrder α] :
    ∀ {l : List α}, List.Pairwise (· ≤ ·) l → l.Nodup → List.Pairwise (· < ·) l
  | [], _, _ => List.Pairwise.nil
  | _ :: _, hle, hnd => by
    rw [List.pairwise_cons] at hle ⊢
    rw [List.nodup_cons] at hnd
    exact ⟨fun b hb => lt_of_le_of_ne (hle.1 b hb) (fun heq => hnd.1 (heq ▸ hb)),
      pairwise_lt_of_le_nodup hle.2 hnd.2⟩

private lemma card_four_of_lt {α : Type*} [LinearOrder α] {w x y z : α}
    (hwx : w < x) (hxy : x < y) (hyz : y < z) :
    ({w, x, y, z} : Finset α).card = 4 := by
  have h1 : w ∉ ({x, y, z} : Finset α) := by
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
    exact ⟨ne_of_lt hwx, ne_of_lt (lt_trans hwx hxy), ne_of_lt (lt_trans (lt_trans hwx hxy) hyz)⟩
  have h2 : x ∉ ({y, z} : Finset α) := by
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
    exact ⟨ne_of_lt hxy, ne_of_lt (lt_trans hxy hyz)⟩
  have h3 : y ∉ ({z} : Finset α) := by
    simp only [Finset.mem_singleton]
    exact ne_of_lt hyz
  rw [Finset.card_insert_of_notMem h1, Finset.card_insert_of_notMem h2,
    Finset.card_insert_of_notMem h3, Finset.card_singleton]

private lemma sum_four_of_lt {α β : Type*} [LinearOrder α] [AddCommMonoid β]
    (f : α → β) {w x y z : α} (hwx : w < x) (hxy : x < y) (hyz : y < z) :
    (∑ u ∈ ({w, x, y, z} : Finset α), f u) = f w + f x + f y + f z := by
  have h1 : w ∉ ({x, y, z} : Finset α) := by
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
    exact ⟨ne_of_lt hwx, ne_of_lt (lt_trans hwx hxy), ne_of_lt (lt_trans (lt_trans hwx hxy) hyz)⟩
  have h2 : x ∉ ({y, z} : Finset α) := by
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
    exact ⟨ne_of_lt hxy, ne_of_lt (lt_trans hxy hyz)⟩
  have h3 : y ∉ ({z} : Finset α) := by
    simp only [Finset.mem_singleton]
    exact ne_of_lt hyz
  rw [Finset.sum_insert h1, Finset.sum_insert h2, Finset.sum_insert h3, Finset.sum_singleton]
  abel

private lemma sum_odd_mod2 (S : Finset ℕ) (h : ∀ u ∈ S, u % 2 = 1) :
    (∑ u ∈ S, u) % 2 = S.card % 2 := by
  induction S using Finset.cons_induction with
  | empty => simp
  | cons a s ha ih =>
    have ha1 : a % 2 = 1 := h a (Finset.mem_cons_self a s)
    have hs1 : ∀ u ∈ s, u % 2 = 1 := fun u hu => h u (Finset.mem_cons_of_mem hu)
    rw [Finset.sum_cons, Finset.card_cons]
    have hih := ih hs1
    omega

private lemma odd4_not_diss_rel {w x y z : ℕ}
    (hw : 0 < w) (hw_odd : w % 2 = 1) (hx_odd : x % 2 = 1) (hy_odd : y % 2 = 1) (hz_odd : z % 2 = 1)
    (hwx : w < x) (hxy : x < y) (hyz : y < z)
    (hnd : ¬ IsOrdDissNat ({w, x, y, z} : Finset ℕ)) :
    w + z = x + y ∨ w + x + y = z := by
  unfold IsOrdDissNat at hnd
  push Not at hnd
  rcases hnd with ⟨S, T, hS, hT, hsum, hne⟩
  let B : Finset ℕ := {w, x, y, z}
  have hBcard : B.card = 4 := card_four_of_lt hwx hxy hyz
  have hBsum : (∑ u ∈ B, u) = w + x + y + z := sum_four_of_lt (fun u => u) hwx hxy hyz
  have hB_pos : ∀ u ∈ B, 0 < u := by
    intro u hu; simp only [B, Finset.mem_insert, Finset.mem_singleton] at hu
    rcases hu with rfl | rfl | rfl | rfl <;> omega
  have hB_odd : ∀ u ∈ B, u % 2 = 1 := by
    intro u hu; simp only [B, Finset.mem_insert, Finset.mem_singleton] at hu
    rcases hu with rfl | rfl | rfl | rfl <;> assumption
  let S' := S \ T
  let T' := T \ S
  have hdisj : Disjoint S' T' := disjoint_sdiff_pair S T
  have hS'_sub : S' ⊆ B := Finset.sdiff_subset.trans hS
  have hT'_sub : T' ⊆ B := Finset.sdiff_subset.trans hT
  have hsum_diff : (∑ u ∈ S', u) = ∑ u ∈ T', u := sdiff_sum_eq_nat S T hsum
  have hcard_le : S'.card + T'.card ≤ 4 := by
    have hu : S' ∪ T' ⊆ B := Finset.union_subset hS'_sub hT'_sub
    have := Finset.card_le_card hu
    rw [Finset.card_union_of_disjoint hdisj, hBcard] at this
    exact this
  have hmod : S'.card % 2 = T'.card % 2 := by
    rw [← sum_odd_mod2 S' (fun u hu => hB_odd u (hS'_sub hu)),
        ← sum_odd_mod2 T' (fun u hu => hB_odd u (hT'_sub hu)), hsum_diff]
  have hS'_pos : 0 < S'.card := by
    by_contra h0
    have hS0 : S' = ∅ := Finset.card_eq_zero.mp (by omega)
    have hT0 : T' = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      intro u hu
      have hpos : 0 < u := hB_pos u (hT'_sub hu)
      have hle : u ≤ ∑ v ∈ T', v :=
        Finset.single_le_sum (f := fun v => v) (fun _ _ => Nat.zero_le _) hu
      rw [← hsum_diff, hS0, Finset.sum_empty] at hle
      omega
    exact hne (Finset.Subset.antisymm (Finset.sdiff_eq_empty_iff_subset.mp hS0)
      (Finset.sdiff_eq_empty_iff_subset.mp hT0))
  have hT'_pos : 0 < T'.card := by
    by_contra h0
    have hT0 : T' = ∅ := Finset.card_eq_zero.mp (by omega)
    have hS0 : S' = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      intro u hu
      have hpos : 0 < u := hB_pos u (hS'_sub hu)
      have hle : u ≤ ∑ v ∈ S', v :=
        Finset.single_le_sum (f := fun v => v) (fun _ _ => Nat.zero_le _) hu
      rw [hsum_diff, hT0, Finset.sum_empty] at hle
      omega
    exact hne (Finset.Subset.antisymm (Finset.sdiff_eq_empty_iff_subset.mp hS0)
      (Finset.sdiff_eq_empty_iff_subset.mp hT0))
  have hcases : (S'.card = 1 ∧ T'.card = 1) ∨ (S'.card = 2 ∧ T'.card = 2) ∨
      (S'.card = 1 ∧ T'.card = 3) ∨ (S'.card = 3 ∧ T'.card = 1) := by omega
  rcases hcases with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exfalso
    obtain ⟨a, ha⟩ := Finset.card_eq_one.mp h1
    obtain ⟨b, hb⟩ := Finset.card_eq_one.mp h2
    rw [ha, hb, Finset.sum_singleton, Finset.sum_singleton] at hsum_diff
    have haS : a ∈ S' := by rw [ha]; exact Finset.mem_singleton_self a
    have haT : a ∈ T' := by rw [hb, hsum_diff]; exact Finset.mem_singleton_self b
    exact Finset.disjoint_left.mp hdisj haS haT
  · left
    obtain ⟨a, b, hab, hS'eq⟩ := Finset.card_eq_two.mp h1
    have hu_eq : S' ∪ T' = B := by
      apply Finset.eq_of_subset_of_card_le (Finset.union_subset hS'_sub hT'_sub)
      rw [Finset.card_union_of_disjoint hdisj, hBcard]; omega
    have hsum_u : (∑ u ∈ S' ∪ T', u) = w + x + y + z := by rw [hu_eq, hBsum]
    rw [Finset.sum_union hdisj, ← hsum_diff, hS'eq, Finset.sum_pair hab] at hsum_u
    have haB : a ∈ B := hS'_sub (by rw [hS'eq]; simp)
    have hbB : b ∈ B := hS'_sub (by rw [hS'eq]; simp)
    have ha_c : a = w ∨ a = x ∨ a = y ∨ a = z := by simpa [B] using haB
    have hb_c : b = w ∨ b = x ∨ b = y ∨ b = z := by simpa [B] using hbB
    rcases ha_c with rfl | rfl | rfl | rfl <;> rcases hb_c with rfl | rfl | rfl | rfl <;> omega
  · right
    obtain ⟨a, ha⟩ := Finset.card_eq_one.mp h1
    have hu_eq : S' ∪ T' = B := by
      apply Finset.eq_of_subset_of_card_le (Finset.union_subset hS'_sub hT'_sub)
      rw [Finset.card_union_of_disjoint hdisj, hBcard]; omega
    have hsum_u : (∑ u ∈ S' ∪ T', u) = w + x + y + z := by rw [hu_eq, hBsum]
    rw [Finset.sum_union hdisj, ← hsum_diff, ha, Finset.sum_singleton] at hsum_u
    have haB : a ∈ B := hS'_sub (by rw [ha]; simp)
    have ha_c : a = w ∨ a = x ∨ a = y ∨ a = z := by simpa [B] using haB
    rcases ha_c with rfl | rfl | rfl | rfl <;> omega
  · right
    obtain ⟨a, ha⟩ := Finset.card_eq_one.mp h2
    have hu_eq : S' ∪ T' = B := by
      apply Finset.eq_of_subset_of_card_le (Finset.union_subset hS'_sub hT'_sub)
      rw [Finset.card_union_of_disjoint hdisj, hBcard]; omega
    have hsum_u : (∑ u ∈ S' ∪ T', u) = w + x + y + z := by rw [hu_eq, hBsum]
    rw [Finset.sum_union hdisj, hsum_diff, ha, Finset.sum_singleton] at hsum_u
    have haB : a ∈ B := hT'_sub (by rw [ha]; simp)
    have ha_c : a = w ∨ a = x ∨ a = y ∨ a = z := by simpa [B] using haB
    rcases ha_c with rfl | rfl | rfl | rfl <;> omega

private lemma int4_not_aff_rel {w x y z : ℤ}
    (hwx : w < x) (hxy : x < y) (hyz : y < z)
    (hnd : ¬ IsAffDissInt ({w, x, y, z} : Finset ℤ)) :
    w + z = x + y := by
  unfold IsAffDissInt at hnd
  push Not at hnd
  rcases hnd with ⟨S, T, hS, hT, hcard, hsum, hne⟩
  let B : Finset ℤ := {w, x, y, z}
  have hBcard : B.card = 4 := card_four_of_lt hwx hxy hyz
  have hBsum : (∑ u ∈ B, u) = w + x + y + z := sum_four_of_lt (fun u => u) hwx hxy hyz
  let S' := S \ T
  let T' := T \ S
  have hdisj : Disjoint S' T' := disjoint_sdiff_pair S T
  have hS'_sub : S' ⊆ B := Finset.sdiff_subset.trans hS
  have hT'_sub : T' ⊆ B := Finset.sdiff_subset.trans hT
  have hcard_diff : S'.card = T'.card := by
    have h1 := Finset.card_sdiff_add_card_inter S T
    have h2 := Finset.card_sdiff_add_card_inter T S
    rw [Finset.inter_comm] at h2
    dsimp only [S', T']
    omega
  have hsum_diff : (∑ u ∈ S', u) = ∑ u ∈ T', u := sdiff_sum_eq_int S T hsum
  have hcard_le : S'.card + T'.card ≤ 4 := by
    have hu : S' ∪ T' ⊆ B := Finset.union_subset hS'_sub hT'_sub
    have := Finset.card_le_card hu
    rw [Finset.card_union_of_disjoint hdisj, hBcard] at this
    exact this
  have hcases : S'.card = 0 ∨ S'.card = 1 ∨ S'.card = 2 := by omega
  rcases hcases with h0 | h1 | h2
  · exfalso
    have hS0 : S' = ∅ := Finset.card_eq_zero.mp h0
    have hT0 : T' = ∅ := Finset.card_eq_zero.mp (by omega)
    exact hne (Finset.Subset.antisymm (Finset.sdiff_eq_empty_iff_subset.mp hS0)
      (Finset.sdiff_eq_empty_iff_subset.mp hT0))
  · exfalso
    obtain ⟨a, ha⟩ := Finset.card_eq_one.mp h1
    obtain ⟨b, hb⟩ := Finset.card_eq_one.mp (show T'.card = 1 by omega)
    rw [ha, hb, Finset.sum_singleton, Finset.sum_singleton] at hsum_diff
    have haS : a ∈ S' := by rw [ha]; exact Finset.mem_singleton_self a
    have haT : a ∈ T' := by rw [hb, hsum_diff]; exact Finset.mem_singleton_self b
    exact Finset.disjoint_left.mp hdisj haS haT
  · obtain ⟨a, b, hab, hS'eq⟩ := Finset.card_eq_two.mp h2
    have hu_eq : S' ∪ T' = B := by
      apply Finset.eq_of_subset_of_card_le (Finset.union_subset hS'_sub hT'_sub)
      rw [Finset.card_union_of_disjoint hdisj, hBcard]; omega
    have hsum_u : (∑ u ∈ S' ∪ T', u) = w + x + y + z := by rw [hu_eq, hBsum]
    have h2ab : (a + b) + (a + b) = w + x + y + z := by
      rw [Finset.sum_union hdisj, ← hsum_diff, hS'eq, Finset.sum_pair hab] at hsum_u
      exact hsum_u
    have haB : a ∈ B := hS'_sub (by rw [hS'eq]; simp)
    have hbB : b ∈ B := hS'_sub (by rw [hS'eq]; simp)
    have ha_c : a = w ∨ a = x ∨ a = y ∨ a = z := by simpa [B] using haB
    have hb_c : b = w ∨ b = x ∨ b = y ∨ b = z := by simpa [B] using hbB
    rcases ha_c with rfl | rfl | rfl | rfl <;> rcases hb_c with rfl | rfl | rfl | rfl <;>
      first | exact absurd rfl hab | linarith

private lemma odd5_ds4 (O : Finset ℕ) (hO : ∀ x ∈ O, 0 < x ∧ x % 2 = 1) (hcard : 5 ≤ O.card) :
    ∃ B : Finset ℕ, B ⊆ O ∧ B.card = 4 ∧ IsOrdDissNat B := by
  obtain ⟨U, hUO, hUcard⟩ := Finset.exists_subset_card_eq hcard
  let L := U.sort (· ≤ ·)
  have hL_len : L.length = 5 := by rw [Finset.length_sort, hUcard]
  have hL_lt : List.Pairwise (· < ·) L :=
    pairwise_lt_of_le_nodup (U.pairwise_sort (· ≤ ·)) (U.sort_nodup (· ≤ ·))
  match hL : L with
  | [a, b, c, d, e] =>
    have hab : a < b := (List.pairwise_cons.mp hL_lt).1 b (by simp)
    have hbc : b < c := (List.pairwise_cons.mp (List.pairwise_cons.mp hL_lt).2).1 c (by simp)
    have hcd : c < d := (List.pairwise_cons.mp (List.pairwise_cons.mp (List.pairwise_cons.mp hL_lt).2).2).1 d (by simp)
    have hde : d < e := (List.pairwise_cons.mp (List.pairwise_cons.mp (List.pairwise_cons.mp (List.pairwise_cons.mp hL_lt).2).2).2).1 e (by simp)
    have hmem : ∀ u, u ∈ [a, b, c, d, e] → u ∈ O := by
      intro u hu
      have huL : u ∈ U.sort (· ≤ ·) := by
        change u ∈ L
        rw [hL]
        exact hu
      exact hUO ((Finset.mem_sort (· ≤ ·)).mp huL)
    have haO : a ∈ O := hmem a (by simp)
    have hbO : b ∈ O := hmem b (by simp)
    have hcO : c ∈ O := hmem c (by simp)
    have hdO : d ∈ O := hmem d (by simp)
    have heO : e ∈ O := hmem e (by simp)
    by_contra hall
    push Not at hall
    have hsub4 : ∀ w x y z, w ∈ O → x ∈ O → y ∈ O → z ∈ O →
        ({w, x, y, z} : Finset ℕ) ⊆ O := by
      intro w x y z hw hx hy hz u hu
      simp only [Finset.mem_insert, Finset.mem_singleton] at hu
      rcases hu with rfl | rfl | rfl | rfl <;> assumption
    have hnd1 : ¬ IsOrdDissNat {a, b, c, d} :=
      hall {a, b, c, d} (hsub4 a b c d haO hbO hcO hdO) (card_four_of_lt hab hbc hcd)
    have hnd2 : ¬ IsOrdDissNat {a, b, c, e} :=
      hall {a, b, c, e} (hsub4 a b c e haO hbO hcO heO) (card_four_of_lt hab hbc (lt_trans hcd hde))
    have hnd3 : ¬ IsOrdDissNat {a, b, d, e} :=
      hall {a, b, d, e} (hsub4 a b d e haO hbO hdO heO) (card_four_of_lt hab (lt_trans hbc hcd) hde)
    have hnd4 : ¬ IsOrdDissNat {a, c, d, e} :=
      hall {a, c, d, e} (hsub4 a c d e haO hcO hdO heO) (card_four_of_lt (lt_trans hab hbc) hcd hde)
    have hnd5 : ¬ IsOrdDissNat {b, c, d, e} :=
      hall {b, c, d, e} (hsub4 b c d e hbO hcO hdO heO) (card_four_of_lt hbc hcd hde)
    have h1 := odd4_not_diss_rel (hO a haO).1 (hO a haO).2 (hO b hbO).2 (hO c hcO).2 (hO d hdO).2
      hab hbc hcd hnd1
    have h2 := odd4_not_diss_rel (hO a haO).1 (hO a haO).2 (hO b hbO).2 (hO c hcO).2 (hO e heO).2
      hab hbc (lt_trans hcd hde) hnd2
    have h3 := odd4_not_diss_rel (hO a haO).1 (hO a haO).2 (hO b hbO).2 (hO d hdO).2 (hO e heO).2
      hab (lt_trans hbc hcd) hde hnd3
    have h4 := odd4_not_diss_rel (hO a haO).1 (hO a haO).2 (hO c hcO).2 (hO d hdO).2 (hO e heO).2
      (lt_trans hab hbc) hcd hde hnd4
    have h5 := odd4_not_diss_rel (hO b hbO).1 (hO b hbO).2 (hO c hcO).2 (hO d hdO).2 (hO e heO).2
      hbc hcd hde hnd5
    have ha_pos := (hO a haO).1
    omega
  | [] | [_] | [_, _] | [_, _, _] | [_, _, _, _] | _ :: _ :: _ :: _ :: _ :: _ :: _ =>
    simp at hL_len

private lemma int5_aff4 (U : Finset ℤ) (hcard : 5 ≤ U.card) :
    ∃ B : Finset ℤ, B ⊆ U ∧ B.card = 4 ∧ IsAffDissInt B := by
  obtain ⟨V, hVU, hVcard⟩ := Finset.exists_subset_card_eq hcard
  let L := V.sort (· ≤ ·)
  have hL_len : L.length = 5 := by rw [Finset.length_sort, hVcard]
  have hL_lt : List.Pairwise (· < ·) L :=
    pairwise_lt_of_le_nodup (V.pairwise_sort (· ≤ ·)) (V.sort_nodup (· ≤ ·))
  match hL : L with
  | [a, b, c, d, e] =>
    have hab : a < b := (List.pairwise_cons.mp hL_lt).1 b (by simp)
    have hbc : b < c := (List.pairwise_cons.mp (List.pairwise_cons.mp hL_lt).2).1 c (by simp)
    have hcd : c < d := (List.pairwise_cons.mp (List.pairwise_cons.mp (List.pairwise_cons.mp hL_lt).2).2).1 d (by simp)
    have hde : d < e := (List.pairwise_cons.mp (List.pairwise_cons.mp (List.pairwise_cons.mp (List.pairwise_cons.mp hL_lt).2).2).2).1 e (by simp)
    have hmem : ∀ u, u ∈ [a, b, c, d, e] → u ∈ U := by
      intro u hu
      have huL : u ∈ V.sort (· ≤ ·) := by
        change u ∈ L
        rw [hL]
        exact hu
      exact hVU ((Finset.mem_sort (· ≤ ·)).mp huL)
    have haU : a ∈ U := hmem a (by simp)
    have hbU : b ∈ U := hmem b (by simp)
    have hcU : c ∈ U := hmem c (by simp)
    have hdU : d ∈ U := hmem d (by simp)
    have heU : e ∈ U := hmem e (by simp)
    have hsub4 : ∀ w x y z, w ∈ U → x ∈ U → y ∈ U → z ∈ U →
        ({w, x, y, z} : Finset ℤ) ⊆ U := by
      intro w x y z hw hx hy hz u hu
      simp only [Finset.mem_insert, Finset.mem_singleton] at hu
      rcases hu with rfl | rfl | rfl | rfl <;> assumption
    by_cases h1 : IsAffDissInt {a, b, c, d}
    · exact ⟨{a, b, c, d}, hsub4 a b c d haU hbU hcU hdU, card_four_of_lt hab hbc hcd, h1⟩
    · by_cases h2 : IsAffDissInt {a, b, c, e}
      · exact ⟨{a, b, c, e}, hsub4 a b c e haU hbU hcU heU,
          card_four_of_lt hab hbc (lt_trans hcd hde), h2⟩
      · exfalso
        have heq1 := int4_not_aff_rel hab hbc hcd h1
        have heq2 := int4_not_aff_rel hab hbc (lt_trans hcd hde) h2
        omega
  | [] | [_] | [_, _] | [_, _, _] | [_, _, _, _] | _ :: _ :: _ :: _ :: _ :: _ :: _ =>
    simp at hL_len

end Erdos963UnconditionalBase

theorem erdos963_unconditional_odd5_ds4_and_int5_aff4_engine :
    (∀ (O : Finset ℕ), (∀ x ∈ O, 0 < x ∧ x % 2 = 1) → 5 ≤ O.card →
      ∃ B : Finset ℕ, B ⊆ O ∧ B.card = 4 ∧
        (∀ S T : Finset ℕ, S ⊆ B → T ⊆ B → (∑ x ∈ S, x) = (∑ x ∈ T, x) → S = T)) ∧
    (∀ (U : Finset ℤ), 5 ≤ U.card →
      ∃ B : Finset ℤ, B ⊆ U ∧ B.card = 4 ∧
        (∀ S T : Finset ℤ, S ⊆ B → T ⊆ B → S.card = T.card →
          (∑ x ∈ S, x) = (∑ x ∈ T, x) → S = T)) :=
  ⟨Erdos963UnconditionalBase.odd5_ds4, Erdos963UnconditionalBase.int5_aff4⟩
