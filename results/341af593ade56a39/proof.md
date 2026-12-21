import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Finset.Max
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

namespace EvenFree7Envelope

open Finset

/-- A finite set `S` of reals is even-free if it has no nonempty even-cardinality
    signed zero-sum relation `A.sum id = B.sum id` with disjoint `A, B ⊆ S`. -/
def EvenFree (S : Finset ℝ) : Prop :=
  ∀ A B : Finset ℝ, A ⊆ S → B ⊆ S → Disjoint A B → (A ∪ B).Nonempty →
    Even (A.card + B.card) → A.sum id ≠ B.sum id

/-- Positive values strictly below `min S` expressible as `(S \ P).sum id - P.sum id`
    for some `P ⊆ S`. -/
noncomputable def repVals (S : Finset ℝ) : Finset ℝ :=
  (S.powerset.image (fun P => (S \ P).sum id - P.sum id)).filter
    (fun x => 0 < x ∧ ∀ s ∈ S, x < s)

lemma mem_repVals_iff {S : Finset ℝ} {x : ℝ} :
    x ∈ repVals S ↔ (∃ P ⊆ S, (S \ P).sum id - P.sum id = x) ∧ 0 < x ∧ ∀ s ∈ S, x < s := by
  simp [repVals]

/-- Helper: `(S \ P).sum id - P.sum id = S.sum (fun y => if y ∈ P then -y else y)`. -/
lemma sdiff_sub_sum_eq {S P : Finset ℝ} (hP : P ⊆ S) :
    (S \ P).sum id - P.sum id = S.sum (fun y => if y ∈ P then -y else y) := by
  have hdisj : Disjoint (S \ P) P := sdiff_disjoint
  have hunion : (S \ P) ∪ P = S := sdiff_union_of_subset hP
  have hs1 : (S \ P).sum (fun y => if y ∈ P then -y else y) = (S \ P).sum id := by
    apply sum_congr rfl
    intro y hy
    have hnot : y ∉ P := (mem_sdiff.mp hy).2
    simp [hnot]
  have hs2 : P.sum (fun y => if y ∈ P then -y else y) = - P.sum id := by
    rw [← sum_neg_distrib]
    apply sum_congr rfl
    intro y hy
    simp [hy]
  have hrhs : S.sum (fun y => if y ∈ P then -y else y) = (S \ P).sum id + (- P.sum id) := by
    conv_lhs => rw [← hunion]
    rw [sum_union hdisj, hs1, hs2]
  linarith

/-- Auxiliary: for `0 < a < b < c`, any `x ∈ repVals {a, b, c}` equals `|c - a - b|`. -/
lemma repVals_three_eq {a b c x : ℝ} (_ha : 0 < a) (hab : a < b) (hbc : b < c)
    (hx : x ∈ repVals ({a, b, c} : Finset ℝ)) :
    x = |c - a - b| := by
  rw [mem_repVals_iff] at hx
  rcases hx with ⟨⟨P, hP, hsum⟩, hxpos, hxlt⟩
  have hxa : x < a := hxlt a (by simp)
  have h1 : a ≠ b := ne_of_lt hab
  have h2 : a ≠ c := ne_of_lt (lt_trans hab hbc)
  have h3 : b ≠ c := ne_of_lt hbc
  rw [sdiff_sub_sum_eq hP,
      sum_insert (by simp [h1, h2]),
      sum_insert (by simp [h3]),
      sum_singleton] at hsum
  by_cases haP : a ∈ P <;> by_cases hbP : b ∈ P <;> by_cases hcP : c ∈ P <;>
    simp [haP, hbP, hcP] at hsum
  all_goals first
    | linarith
    | (rw [abs_of_pos (by linarith)]; linarith)
    | (rw [abs_of_neg (by linarith)]; linarith)

/-- Every 3-element set of positive reals has `(repVals S).card ≤ 1`. -/
lemma repVals_card_le_one_of_card_three (S : Finset ℝ) (hpos : ∀ s ∈ S, 0 < s)
    (hcard : S.card = 3) : (repVals S).card ≤ 1 := by
  have hne1 : S.Nonempty := card_pos.mp (by omega)
  let a := S.min' hne1
  have haS : a ∈ S := min'_mem S hne1
  let S1 := S.erase a
  have hcard1 : S1.card = 2 := by rw [card_erase_of_mem haS, hcard]
  have hne2 : S1.Nonempty := card_pos.mp (by omega)
  let b := S1.min' hne2
  have hbS1 : b ∈ S1 := min'_mem S1 hne2
  have hbS : b ∈ S := mem_of_mem_erase hbS1
  have hab : a < b := lt_of_le_of_ne (min'_le S b hbS) (ne_of_mem_erase hbS1).symm
  let S2 := S1.erase b
  have hcard2 : S2.card = 1 := by rw [card_erase_of_mem hbS1, hcard1]
  rcases card_eq_one.mp hcard2 with ⟨c, hcS2⟩
  have hc_mem : c ∈ S2 := by rw [hcS2]; exact mem_singleton_self c
  have hcS1 : c ∈ S1 := mem_of_mem_erase hc_mem
  have hbc : b < c := lt_of_le_of_ne (min'_le S1 c hcS1) (ne_of_mem_erase hc_mem).symm
  have hSeq : S = {a, b, c} := by
    apply eq_of_subset_of_card_le
    · intro y hy
      by_cases hya : y = a
      · simp [hya]
      · have hy1 : y ∈ S1 := mem_erase.mpr ⟨hya, hy⟩
        by_cases hyb : y = b
        · simp [hyb]
        · have hy2 : y ∈ S2 := mem_erase.mpr ⟨hyb, hy1⟩
          rw [hcS2, mem_singleton] at hy2
          simp [hy2]
    · rw [hcard]
      have h1 : a ≠ b := ne_of_lt hab
      have h2 : a ≠ c := ne_of_lt (lt_trans hab hbc)
      have h3 : b ≠ c := ne_of_lt hbc
      simp [h1, h2, h3]
  rw [hSeq]
  calc (repVals ({a, b, c} : Finset ℝ)).card
      ≤ ({|c - a - b|} : Finset ℝ).card := by
        apply card_le_card
        intro x hx
        rw [mem_singleton]
        exact repVals_three_eq (hpos a haS) hab hbc hx
    _ = 1 := card_singleton _

/-- For `0 < a < b < c < d < e`, any `x ∈ repVals {a, b, c, d, e}` belongs to the
    6 canonical 5-forms, and at most 4 of those 6 can simultaneously be `< a`. -/
lemma five_forms_card_le_four {a b c d e : ℝ}
    (_ha : 0 < a) (hab : a < b) (hbc : b < c) (hcd : c < d) (hde : d < e) :
    (repVals ({a, b, c, d, e} : Finset ℝ)).card ≤ 4 := by
  let f0 := -a - b - c - d + e
  let f1 :=  a - b - c - d + e
  let f2 := -a + b - c - d + e
  let f3 :=  a + b - c - d + e
  let f4 := -a - b + c - d + e
  let f5 := -a - b - c + d + e
  have hsub : repVals ({a, b, c, d, e} : Finset ℝ) ⊆
      ({|f0|, |f1|, |f2|, |f3|, |f4|, |f5|} : Finset ℝ) := by
    intro x hx
    rw [mem_repVals_iff] at hx
    rcases hx with ⟨⟨P, hP, hsum⟩, hxpos, hxlt⟩
    have hxa : x < a := hxlt a (by simp)
    have h1 : a ≠ b := ne_of_lt hab
    have h2 : a ≠ c := ne_of_lt (lt_trans hab hbc)
    have h3 : a ≠ d := ne_of_lt (lt_trans (lt_trans hab hbc) hcd)
    have h4 : a ≠ e := ne_of_lt (lt_trans (lt_trans (lt_trans hab hbc) hcd) hde)
    have h5 : b ≠ c := ne_of_lt hbc
    have h6 : b ≠ d := ne_of_lt (lt_trans hbc hcd)
    have h7 : b ≠ e := ne_of_lt (lt_trans (lt_trans hbc hcd) hde)
    have h8 : c ≠ d := ne_of_lt hcd
    have h9 : c ≠ e := ne_of_lt (lt_trans hcd hde)
    have h10 : d ≠ e := ne_of_lt hde
    rw [sdiff_sub_sum_eq hP,
        sum_insert (by simp [h1, h2, h3, h4]),
        sum_insert (by simp [h5, h6, h7]),
        sum_insert (by simp [h8, h9]),
        sum_insert (by simp [h10]),
        sum_singleton] at hsum
    by_cases haP : a ∈ P <;> by_cases hbP : b ∈ P <;> by_cases hcP : c ∈ P <;>
      by_cases hdP : d ∈ P <;> by_cases heP : e ∈ P <;>
      simp [haP, hbP, hcP, hdP, heP] at hsum <;>
      simp only [mem_insert, mem_singleton, f0, f1, f2, f3, f4, f5]
    all_goals first
      | linarith
      | (left; rw [abs_of_pos (by linarith)]; linarith)
      | (left; rw [abs_of_neg (by linarith)]; linarith)
      | (right; left; rw [abs_of_pos (by linarith)]; linarith)
      | (right; left; rw [abs_of_neg (by linarith)]; linarith)
      | (right; right; left; rw [abs_of_pos (by linarith)]; linarith)
      | (right; right; left; rw [abs_of_neg (by linarith)]; linarith)
      | (right; right; right; left; rw [abs_of_pos (by linarith)]; linarith)
      | (right; right; right; left; rw [abs_of_neg (by linarith)]; linarith)
      | (right; right; right; right; left; rw [abs_of_pos (by linarith)]; linarith)
      | (right; right; right; right; left; rw [abs_of_neg (by linarith)]; linarith)
      | (right; right; right; right; right; rw [abs_of_pos (by linarith)]; linarith)
      | (right; right; right; right; right; rw [abs_of_neg (by linarith)]; linarith)
  by_cases hf0 : |f0| < a
  · have hsub1 : repVals ({a, b, c, d, e} : Finset ℝ) ⊆ {|f0|} := by
      intro x hx
      have hxlt : x < a := (mem_repVals_iff.mp hx).2.2 a (by simp)
      have hx6 := hsub hx
      simp only [mem_insert, mem_singleton] at hx6 ⊢
      rcases hx6 with rfl | rfl | rfl | rfl | rfl | rfl
      · rfl
      · exfalso; rw [abs_lt] at hf0 hxlt; dsimp [f0, f1] at hf0 hxlt; linarith
      · exfalso; rw [abs_lt] at hf0 hxlt; dsimp [f0, f2] at hf0 hxlt; linarith
      · exfalso; rw [abs_lt] at hf0 hxlt; dsimp [f0, f3] at hf0 hxlt; linarith
      · exfalso; rw [abs_lt] at hf0 hxlt; dsimp [f0, f4] at hf0 hxlt; linarith
      · exfalso; rw [abs_lt] at hf0 hxlt; dsimp [f0, f5] at hf0 hxlt; linarith
    have h1 := card_le_card hsub1
    have h2 : ({|f0|} : Finset ℝ).card = 1 := card_singleton _
    omega
  · by_cases hf3 : |f3| < a
    · have hsub3 : repVals ({a, b, c, d, e} : Finset ℝ) ⊆ {|f3|, |f4|, |f5|} := by
        intro x hx
        have hxlt : x < a := (mem_repVals_iff.mp hx).2.2 a (by simp)
        have hx6 := hsub hx
        simp only [mem_insert, mem_singleton] at hx6 ⊢
        rcases hx6 with rfl | rfl | rfl | rfl | rfl | rfl
        · exact absurd hxlt hf0
        · exfalso; rw [abs_lt] at hf3 hxlt; dsimp [f1, f3] at hf3 hxlt; linarith
        · exfalso; rw [abs_lt] at hf3 hxlt; dsimp [f2, f3] at hf3 hxlt; linarith
        · left; rfl
        · right; left; rfl
        · right; right; rfl
      have h1 := card_le_card hsub3
      have h2 := card_insert_le |f3| ({|f4|, |f5|} : Finset ℝ)
      have h3 := card_insert_le |f4| ({|f5|} : Finset ℝ)
      have h4 : ({|f5|} : Finset ℝ).card = 1 := card_singleton _
      omega
    · have hsub4 : repVals ({a, b, c, d, e} : Finset ℝ) ⊆ {|f1|, |f2|, |f4|, |f5|} := by
        intro x hx
        have hxlt : x < a := (mem_repVals_iff.mp hx).2.2 a (by simp)
        have hx6 := hsub hx
        simp only [mem_insert, mem_singleton] at hx6 ⊢
        rcases hx6 with rfl | rfl | rfl | rfl | rfl | rfl
        · exact absurd hxlt hf0
        · left; rfl
        · right; left; rfl
        · exact absurd hxlt hf3
        · right; right; left; rfl
        · right; right; right; rfl
      have h1 := card_le_card hsub4
      have h2 := card_insert_le |f1| ({|f2|, |f4|, |f5|} : Finset ℝ)
      have h3 := card_insert_le |f2| ({|f4|, |f5|} : Finset ℝ)
      have h4 := card_insert_le |f4| ({|f5|} : Finset ℝ)
      have h5 : ({|f5|} : Finset ℝ).card = 1 := card_singleton _
      omega

/-- Every 5-element set of positive reals has `(repVals S).card ≤ 4`. -/
lemma repVals_card_le_four_of_card_five (S : Finset ℝ) (hpos : ∀ s ∈ S, 0 < s)
    (hcard : S.card = 5) : (repVals S).card ≤ 4 := by
  have hne1 : S.Nonempty := card_pos.mp (by omega)
  let a := S.min' hne1
  have haS : a ∈ S := min'_mem S hne1
  let S1 := S.erase a
  have hcard1 : S1.card = 4 := by rw [card_erase_of_mem haS, hcard]
  have hne2 : S1.Nonempty := card_pos.mp (by omega)
  let b := S1.min' hne2
  have hbS1 : b ∈ S1 := min'_mem S1 hne2
  have hbS : b ∈ S := mem_of_mem_erase hbS1
  have hab : a < b := lt_of_le_of_ne (min'_le S b hbS) (ne_of_mem_erase hbS1).symm
  let S2 := S1.erase b
  have hcard2 : S2.card = 3 := by rw [card_erase_of_mem hbS1, hcard1]
  have hne3 : S2.Nonempty := card_pos.mp (by omega)
  let c := S2.min' hne3
  have hcS2 : c ∈ S2 := min'_mem S2 hne3
  have hcS1 : c ∈ S1 := mem_of_mem_erase hcS2
  have hbc : b < c := lt_of_le_of_ne (min'_le S1 c hcS1) (ne_of_mem_erase hcS2).symm
  let S3 := S2.erase c
  have hcard3 : S3.card = 2 := by rw [card_erase_of_mem hcS2, hcard2]
  have hne4 : S3.Nonempty := card_pos.mp (by omega)
  let d := S3.min' hne4
  have hdS3 : d ∈ S3 := min'_mem S3 hne4
  have hdS2 : d ∈ S2 := mem_of_mem_erase hdS3
  have hcd : c < d := lt_of_le_of_ne (min'_le S2 d hdS2) (ne_of_mem_erase hdS3).symm
  let S4 := S3.erase d
  have hcard4 : S4.card = 1 := by rw [card_erase_of_mem hdS3, hcard3]
  rcases card_eq_one.mp hcard4 with ⟨e, heS4⟩
  have he_mem : e ∈ S4 := by rw [heS4]; exact mem_singleton_self e
  have heS3 : e ∈ S3 := mem_of_mem_erase he_mem
  have hde : d < e := lt_of_le_of_ne (min'_le S3 e heS3) (ne_of_mem_erase he_mem).symm
  have hSeq : S = {a, b, c, d, e} := by
    apply eq_of_subset_of_card_le
    · intro y hy
      by_cases hya : y = a
      · simp [hya]
      · have hy1 : y ∈ S1 := mem_erase.mpr ⟨hya, hy⟩
        by_cases hyb : y = b
        · simp [hyb]
        · have hy2 : y ∈ S2 := mem_erase.mpr ⟨hyb, hy1⟩
          by_cases hyc : y = c
          · simp [hyc]
          · have hy3 : y ∈ S3 := mem_erase.mpr ⟨hyc, hy2⟩
            by_cases hyd : y = d
            · simp [hyd]
            · have hy4 : y ∈ S4 := mem_erase.mpr ⟨hyd, hy3⟩
              rw [heS4, mem_singleton] at hy4
              simp [hy4]
    · rw [hcard]
      have h1 : a ≠ b := ne_of_lt hab
      have h2 : a ≠ c := ne_of_lt (lt_trans hab hbc)
      have h3 : a ≠ d := ne_of_lt (lt_trans (lt_trans hab hbc) hcd)
      have h4 : a ≠ e := ne_of_lt (lt_trans (lt_trans (lt_trans hab hbc) hcd) hde)
      have h5 : b ≠ c := ne_of_lt hbc
      have h6 : b ≠ d := ne_of_lt (lt_trans hbc hcd)
      have h7 : b ≠ e := ne_of_lt (lt_trans (lt_trans hbc hcd) hde)
      have h8 : c ≠ d := ne_of_lt hcd
      have h9 : c ≠ e := ne_of_lt (lt_trans hcd hde)
      have h10 : d ≠ e := ne_of_lt hde
      simp [h1, h2, h3, h4, h5, h6, h7, h8, h9, h10]
  rw [hSeq]
  exact five_forms_card_le_four (hpos a haS) hab hbc hcd hde

/-- If `B` is even-free, `x > 0`, `∀ b ∈ B, x < b`, and `insert x B` is not even-free,
    then `x ∈ repVals S` for some odd-cardinality `S ⊆ B` with `S.card ≥ 3`. -/
lemma mem_repVals_of_not_evenFree_insert {B : Finset ℝ} {x : ℝ}
    (hB : EvenFree B) (hxpos : 0 < x) (hxlt : ∀ b ∈ B, x < b)
    (hnot : ¬ EvenFree (insert x B)) :
    ∃ S ⊆ B, Odd S.card ∧ 3 ≤ S.card ∧ x ∈ repVals S := by
  have hex : ∃ A C : Finset ℝ, A ⊆ insert x B ∧ C ⊆ insert x B ∧
      Disjoint A C ∧ (A ∪ C).Nonempty ∧ Even (A.card + C.card) ∧ A.sum id = C.sum id := by
    by_contra h
    apply hnot
    intro A C hA hC hdisj hne hev hsum
    exact h ⟨A, C, hA, hC, hdisj, hne, hev, hsum⟩
  rcases hex with ⟨A, C, hA, hC, hdisj, hne, heven, hsum⟩
  have hxAC : x ∈ A ∨ x ∈ C := by
    by_contra h
    have hxA : x ∉ A := fun hx => h (Or.inl hx)
    have hxC : x ∉ C := fun hx => h (Or.inr hx)
    have hAB : A ⊆ B := by
      intro y hy
      have := hA hy
      rw [mem_insert] at this
      exact this.resolve_left (fun hyx => hxA (hyx ▸ hy))
    have hCB : C ⊆ B := by
      intro y hy
      have := hC hy
      rw [mem_insert] at this
      exact this.resolve_left (fun hyx => hxC (hyx ▸ hy))
    exact hB A C hAB hCB hdisj hne heven hsum
  have hmain : ∀ P Q : Finset ℝ, P ⊆ insert x B → Q ⊆ insert x B → Disjoint P Q →
      Even (P.card + Q.card) → P.sum id = Q.sum id → x ∈ P →
      ∃ S ⊆ B, Odd S.card ∧ 3 ≤ S.card ∧ x ∈ repVals S := by
    intro P Q hP hQ hPQ hev hPQsum hxP
    have hxQ : x ∉ Q := disjoint_left.mp hPQ hxP
    let P' := P.erase x
    have hP'B : P' ⊆ B := by
      intro y hy
      have hyP : y ∈ P := mem_of_mem_erase hy
      have hyne : y ≠ x := ne_of_mem_erase hy
      have := hP hyP
      rw [mem_insert] at this
      exact this.resolve_left hyne
    have hQB : Q ⊆ B := by
      intro y hy
      have := hQ hy
      rw [mem_insert] at this
      exact this.resolve_left (fun hyx => hxQ (hyx ▸ hy))
    have hP'Q : Disjoint P' Q := Disjoint.mono_left (erase_subset x P) hPQ
    let S := P' ∪ Q
    have hSB : S ⊆ B := union_subset hP'B hQB
    have hSP' : S \ P' = Q := union_sdiff_cancel_left hP'Q
    have hP_sum : P.sum id = x + P'.sum id := by
      rw [← add_sum_erase P id hxP]; rfl
    have hx_eq : (S \ P').sum id - P'.sum id = x := by
      rw [hSP']; linarith
    have hScard : S.card = P'.card + Q.card := card_union_of_disjoint hP'Q
    have hPcard : P.card = P'.card + 1 := (card_erase_add_one hxP).symm
    have hSodd : Odd S.card := by
      rcases hev with ⟨m, hm⟩
      refine ⟨m - 1, ?_⟩
      omega
    have hSge3 : 3 ≤ S.card := by
      by_contra hlt
      have hcard1 : S.card = 1 := by
        rcases hSodd with ⟨k, hk⟩
        omega
      rcases card_eq_one.mp hcard1 with ⟨b, hb⟩
      have hbB : b ∈ B := hSB (by rw [hb]; exact mem_singleton_self b)
      have hxb : x < b := hxlt b hbB
      have hP'sub : P' ⊆ {b} := by rw [← hb]; exact subset_union_left
      have hQsub : Q ⊆ {b} := by rw [← hb]; exact subset_union_right
      by_cases hbP' : b ∈ P'
      · have hP'eq : P' = {b} :=
          eq_of_subset_of_card_le hP'sub (by rw [card_singleton]; exact card_pos.mpr ⟨b, hbP'⟩)
        have hQeq : Q = ∅ := by
          apply eq_empty_of_forall_notMem
          intro y hyQ
          have hyb : y = b := mem_singleton.mp (hQsub hyQ)
          exact disjoint_left.mp hP'Q hbP' (hyb ▸ hyQ)
        rw [hSP', hQeq, hP'eq, sum_empty, sum_singleton] at hx_eq
        simp only [id_eq] at hx_eq
        linarith
      · have hP'eq : P' = ∅ := by
          apply eq_empty_of_forall_notMem
          intro y hyP'
          have hyb : y = b := mem_singleton.mp (hP'sub hyP')
          exact hbP' (hyb ▸ hyP')
        have hQeq : Q = {b} := by
          rw [← hSP', hP'eq, sdiff_empty, hb]
        rw [hSP', hQeq, hP'eq, sum_singleton, sum_empty] at hx_eq
        simp only [id_eq] at hx_eq
        linarith
    refine ⟨S, hSB, hSodd, hSge3, ?_⟩
    rw [mem_repVals_iff]
    refine ⟨⟨P', subset_union_left, hx_eq⟩, hxpos, fun s hs => hxlt s (hSB hs)⟩
  rcases hxAC with hxA | hxC
  · exact hmain A C hA hC hdisj heven hsum hxA
  · exact hmain C A hC hA hdisj.symm (by rw [add_comm]; exact heven) hsum.symm hxC

/-- Existence of a descending greedy even-free subset `B ⊆ O` covering `O \ B`
    by odd-cardinality subsets `S ⊆ B` of size `≥ 3`. -/
lemma exists_greedy_evenFree_subset :
    ∀ n : ℕ, ∀ O : Finset ℝ, O.card = n → (∀ x ∈ O, 0 < x) →
      ∃ B ⊆ O, EvenFree B ∧
        ∀ x ∈ O \ B, ∃ S ⊆ B, Odd S.card ∧ 3 ≤ S.card ∧ x ∈ repVals S := by
  intro n
  induction n with
  | zero =>
    intro O hcard _
    have hO : O = ∅ := card_eq_zero.mp hcard
    subst hO
    refine ⟨∅, Subset.refl _, ?_, by simp⟩
    intro A B hA hB _ hne _
    rw [subset_empty.mp hA, subset_empty.mp hB, union_empty] at hne
    exact absurd hne (by simp)
  | succ m ih =>
    intro O hcard hpos
    have hne : O.Nonempty := card_pos.mp (by omega)
    let x := O.min' hne
    have hxO : x ∈ O := min'_mem O hne
    let O' := O.erase x
    have hcard' : O'.card = m := by rw [card_erase_of_mem hxO, hcard]; rfl
    have hpos' : ∀ y ∈ O', 0 < y := fun y hy => hpos y (mem_of_mem_erase hy)
    rcases ih O' hcard' hpos' with ⟨B', hB'O', hB'ef, hcov'⟩
    have hxlt : ∀ b ∈ B', x < b := fun b hb =>
      lt_of_le_of_ne (min'_le O b (mem_of_mem_erase (hB'O' hb))) (ne_of_mem_erase (hB'O' hb)).symm
    by_cases hef : EvenFree (insert x B')
    · refine ⟨insert x B', insert_subset hxO (Subset.trans hB'O' (erase_subset x O)), hef, ?_⟩
      intro y hy
      rw [mem_sdiff] at hy
      have hyne : y ≠ x := fun h => hy.2 (h ▸ mem_insert_self x B')
      have hyO' : y ∈ O' := mem_erase.mpr ⟨hyne, hy.1⟩
      have hyB' : y ∉ B' := fun h => hy.2 (mem_insert_of_mem h)
      rcases hcov' y (mem_sdiff.mpr ⟨hyO', hyB'⟩) with ⟨S, hSB', hodd, hge3, hyrep⟩
      exact ⟨S, Subset.trans hSB' (subset_insert x B'), hodd, hge3, hyrep⟩
    · refine ⟨B', Subset.trans hB'O' (erase_subset x O), hB'ef, ?_⟩
      intro y hy
      rw [mem_sdiff] at hy
      by_cases hyx : y = x
      · rw [hyx]
        exact mem_repVals_of_not_evenFree_insert hB'ef (hpos x hxO) hxlt hef
      · have hyO' : y ∈ O' := mem_erase.mpr ⟨hyx, hy.1⟩
        exact hcov' y (mem_sdiff.mpr ⟨hyO', hy.2⟩)

/-- Master cardinality bound: if `O` is a finite set of positive reals with no even-free
    subset of size `k + 1` (for `k ≤ 6`), then `O.card ≤ k + choose k 3 + 4 * choose k 5`. -/
lemma card_le_of_no_evenFree_succ (O : Finset ℝ) (hpos : ∀ x ∈ O, 0 < x)
    (k : ℕ) (hk : k ≤ 6)
    (hno : ∀ B ⊆ O, EvenFree B → B.card ≤ k) :
    O.card ≤ k + Nat.choose k 3 + 4 * Nat.choose k 5 := by
  rcases exists_greedy_evenFree_subset O.card O rfl hpos with ⟨B, hBO, hBef, hcov⟩
  have hBcard : B.card ≤ k := hno B hBO hBef
  have hBpos : ∀ b ∈ B, 0 < b := fun b hb => hpos b (hBO hb)
  have hdiff_sub : O \ B ⊆
      (B.powersetCard 3).biUnion repVals ∪ (B.powersetCard 5).biUnion repVals := by
    intro x hx
    rcases hcov x hx with ⟨S, hSB, hodd, hge3, hxrep⟩
    have hScard_le : S.card ≤ 6 := le_trans (card_le_card hSB) (le_trans hBcard hk)
    have hS35 : S.card = 3 ∨ S.card = 5 := by
      rcases hodd with ⟨t, ht⟩
      omega
    rw [mem_union, mem_biUnion, mem_biUnion]
    rcases hS35 with h3 | h5
    · left; exact ⟨S, mem_powersetCard.mpr ⟨hSB, h3⟩, hxrep⟩
    · right; exact ⟨S, mem_powersetCard.mpr ⟨hSB, h5⟩, hxrep⟩
  have h3_bound : ((B.powersetCard 3).biUnion repVals).card ≤ Nat.choose B.card 3 := by
    calc ((B.powersetCard 3).biUnion repVals).card
        ≤ (B.powersetCard 3).sum (fun S => (repVals S).card) := card_biUnion_le
      _ ≤ (B.powersetCard 3).sum (fun _ => 1) := by
          apply sum_le_sum
          intro S hS
          rw [mem_powersetCard] at hS
          exact repVals_card_le_one_of_card_three S (fun s hs => hBpos s (hS.1 hs)) hS.2
      _ = (B.powersetCard 3).card := by simp
      _ = Nat.choose B.card 3 := card_powersetCard 3 B
  have h5_bound : ((B.powersetCard 5).biUnion repVals).card ≤ 4 * Nat.choose B.card 5 := by
    calc ((B.powersetCard 5).biUnion repVals).card
        ≤ (B.powersetCard 5).sum (fun S => (repVals S).card) := card_biUnion_le
      _ ≤ (B.powersetCard 5).sum (fun _ => 4) := by
          apply sum_le_sum
          intro S hS
          rw [mem_powersetCard] at hS
          exact repVals_card_le_four_of_card_five S (fun s hs => hBpos s (hS.1 hs)) hS.2
      _ = (B.powersetCard 5).card * 4 := by simp
      _ = 4 * Nat.choose B.card 5 := by rw [card_powersetCard 5 B, mul_comm]
  have hOcard : O.card = B.card + (O \ B).card := by
    rw [add_comm, card_sdiff_add_card_eq_card hBO]
  have hmono3 : Nat.choose B.card 3 ≤ Nat.choose k 3 := Nat.choose_le_choose 3 hBcard
  have hmono5 : Nat.choose B.card 5 ≤ Nat.choose k 5 := Nat.choose_le_choose 5 hBcard
  have hdiff_card : (O \ B).card ≤ Nat.choose k 3 + 4 * Nat.choose k 5 := by
    calc (O \ B).card
        ≤ ((B.powersetCard 3).biUnion repVals ∪ (B.powersetCard 5).biUnion repVals).card :=
          card_le_card hdiff_sub
      _ ≤ ((B.powersetCard 3).biUnion repVals).card + ((B.powersetCard 5).biUnion repVals).card :=
          card_union_le _ _
      _ ≤ Nat.choose B.card 3 + 4 * Nat.choose B.card 5 := Nat.add_le_add h3_bound h5_bound
      _ ≤ Nat.choose k 3 + 4 * Nat.choose k 5 := by omega
  omega

/-- Unconditional 56-form greedy envelope bound for `k = 7`:
    Every finite set of at least 51 distinct positive real numbers contains an even-free 7-subset. -/
theorem exists_evenFree_seven_of_card_ge_51 (O : Finset ℝ)
    (hpos : ∀ x ∈ O, 0 < x) (hcard : 51 ≤ O.card) :
    ∃ B ⊆ O, B.card = 7 ∧
      ∀ A C : Finset ℝ, A ⊆ B → C ⊆ B → Disjoint A C → (A ∪ C).Nonempty →
        Even (A.card + C.card) → A.sum id ≠ C.sum id := by
  by_contra hno
  have hle6 : ∀ B ⊆ O, EvenFree B → B.card ≤ 6 := by
    intro B hBO hBef
    by_contra hgt
    have hge7 : 7 ≤ B.card := by omega
    rcases exists_subset_card_eq hge7 with ⟨B7, hB7B, hB7card⟩
    have hB7ef : EvenFree B7 := by
      intro A C hA hC hdisj hne hev
      exact hBef A C (Subset.trans hA hB7B) (Subset.trans hC hB7B) hdisj hne hev
    exact hno ⟨B7, Subset.trans hB7B hBO, hB7card, hB7ef⟩
  have hle50 := card_le_of_no_evenFree_succ O hpos 6 (le_refl 6) hle6
  have hnum : 6 + Nat.choose 6 3 + 4 * Nat.choose 6 5 = 50 := by decide
  omega

/-- Corollary for `k = 6`:
    Every finite set of at least 20 distinct positive real numbers contains an even-free 6-subset. -/
theorem exists_evenFree_six_of_card_ge_20 (O : Finset ℝ)
    (hpos : ∀ x ∈ O, 0 < x) (hcard : 20 ≤ O.card) :
    ∃ B ⊆ O, B.card = 6 ∧
      ∀ A C : Finset ℝ, A ⊆ B → C ⊆ B → Disjoint A C → (A ∪ C).Nonempty →
        Even (A.card + C.card) → A.sum id ≠ C.sum id := by
  by_contra hno
  have hle5 : ∀ B ⊆ O, EvenFree B → B.card ≤ 5 := by
    intro B hBO hBef
    by_contra hgt
    have hge6 : 6 ≤ B.card := by omega
    rcases exists_subset_card_eq hge6 with ⟨B6, hB6B, hB6card⟩
    have hB6ef : EvenFree B6 := by
      intro A C hA hC hdisj hne hev
      exact hBef A C (Subset.trans hA hB6B) (Subset.trans hC hB6B) hdisj hne hev
    exact hno ⟨B6, Subset.trans hB6B hBO, hB6card, hB6ef⟩
  have hle19 := card_le_of_no_evenFree_succ O hpos 5 (by norm_num) hle5
  have hnum : 5 + Nat.choose 5 3 + 4 * Nat.choose 5 5 = 19 := by decide
  omega

end EvenFree7Envelope
