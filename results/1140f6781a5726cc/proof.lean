import Mathlib.Data.Finset.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Image
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Real.Basic
import Mathlib.Tactic

namespace RealPosParityBridge

/-- A finite set of elements in an additive commutative monoid is dissociated if all its
subsets have distinct sums. -/
def Dissociated {α : Type*} [AddCommMonoid α] (S : Finset α) : Prop :=
  ∀ A ⊆ S, ∀ B ⊆ S, ∑ x ∈ A, x = ∑ y ∈ B, y → A = B

/-- Helper: splitting a sum over `A` into `A \ B` and `A ∩ B`. -/
private lemma sum_sdiff_add_inter {α : Type*} [DecidableEq α] [AddCommMonoid α]
    (A B : Finset α) :
    ∑ x ∈ A, x = (∑ x ∈ A \ B, x) + (∑ x ∈ A ∩ B, x) := by
  have hdisj : Disjoint (A \ B) (A ∩ B) := by
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    exact (Finset.mem_sdiff.mp hx1).2 (Finset.mem_inter.mp hx2).2
  have hunion : (A \ B) ∪ (A ∩ B) = A := by
    ext x
    simp only [Finset.mem_union, Finset.mem_sdiff, Finset.mem_inter]
    tauto
  rw [← Finset.sum_union hdisj, hunion]

/-- Helper: in an additive commutative group, equal subset sums reduce to equal sums on the
disjoint symmetric difference halves `A \ B` and `B \ A`. -/
private lemma sum_sdiff_eq_of_sum_eq {α : Type*} [DecidableEq α] [AddCommGroup α]
    (A B : Finset α) (h : ∑ x ∈ A, x = ∑ y ∈ B, y) :
    ∑ x ∈ A \ B, x = ∑ y ∈ B \ A, y := by
  have hA := sum_sdiff_add_inter A B
  have hB := sum_sdiff_add_inter B A
  have hinter : A ∩ B = B ∩ A := Finset.inter_comm A B
  rw [hinter] at hA
  have h1 : (∑ x ∈ A \ B, x) + (∑ x ∈ B ∩ A, x) = (∑ y ∈ B \ A, y) + (∑ y ∈ B ∩ A, y) := by
    rw [← hA, ← hB, h]
  exact add_right_cancel h1

/-- Helper: if `A \ B = ∅` and `B \ A = ∅`, then `A = B`. -/
private lemma eq_of_sdiff_empty {α : Type*} [DecidableEq α] (A B : Finset α)
    (h1 : A \ B = ∅) (h2 : B \ A = ∅) : A = B := by
  ext x
  constructor
  · intro hx
    by_contra hnb
    have hmem : x ∈ A \ B := Finset.mem_sdiff.mpr ⟨hx, hnb⟩
    rw [h1] at hmem
    simp at hmem
  · intro hx
    by_contra hna
    have hmem : x ∈ B \ A := Finset.mem_sdiff.mpr ⟨hx, hna⟩
    rw [h2] at hmem
    simp at hmem

/-- Helper: partition of a nonzero finite set of reals into positive and negative parts. -/
private lemma sum_pos_neg_split (D : Finset ℝ) (h0 : ∀ x ∈ D, x ≠ 0) :
    ∑ x ∈ D, x =
      (∑ x ∈ D.filter (fun x => 0 < x), |x|) -
      (∑ x ∈ D.filter (fun x => x < 0), |x|) := by
  classical
  have hdisj : Disjoint (D.filter (fun x => 0 < x)) (D.filter (fun x => x < 0)) := by
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    have h1 : 0 < x := (Finset.mem_filter.mp hx1).2
    have h2 : x < 0 := (Finset.mem_filter.mp hx2).2
    linarith
  have hunion : D.filter (fun x => 0 < x) ∪ D.filter (fun x => x < 0) = D := by
    ext x
    simp only [Finset.mem_union, Finset.mem_filter]
    constructor
    · rintro (⟨hx, _⟩ | ⟨hx, _⟩) <;> exact hx
    · intro hx
      rcases lt_or_gt_of_ne (h0 x hx) with hlt | hgt
      · exact Or.inr ⟨hx, hlt⟩
      · exact Or.inl ⟨hx, hgt⟩
  have hpos : ∑ x ∈ D.filter (fun x => 0 < x), x = ∑ x ∈ D.filter (fun x => 0 < x), |x| := by
    apply Finset.sum_congr rfl
    intro x hx
    exact (abs_of_pos (Finset.mem_filter.mp hx).2).symm
  have hneg : ∑ x ∈ D.filter (fun x => x < 0), x = - ∑ x ∈ D.filter (fun x => x < 0), |x| := by
    rw [← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro x hx
    have hlt : x < 0 := (Finset.mem_filter.mp hx).2
    rw [abs_of_neg hlt, neg_neg]
  calc
    ∑ x ∈ D, x = ∑ x ∈ D.filter (fun x => 0 < x) ∪ D.filter (fun x => x < 0), x := by
      rw [hunion]
    _ = (∑ x ∈ D.filter (fun x => 0 < x), x) + (∑ x ∈ D.filter (fun x => x < 0), x) :=
      Finset.sum_union hdisj
    _ = (∑ x ∈ D.filter (fun x => 0 < x), |x|) + (- ∑ x ∈ D.filter (fun x => x < 0), |x|) := by
      rw [hpos, hneg]
    _ = (∑ x ∈ D.filter (fun x => 0 < x), |x|) - (∑ x ∈ D.filter (fun x => x < 0), |x|) := by
      ring

/-- Sign-flip invariance of dissociation over `ℝ`: if `Q' ⊆ ℝ \ {0}` has injective `abs`
and `Q'.image abs` is dissociated, then `Q'` is dissociated. -/
theorem dissociated_of_abs_image {Q' : Finset ℝ}
    (h0 : ∀ x ∈ Q', x ≠ 0)
    (hinj : Set.InjOn (fun x : ℝ => |x|) (Q' : Set ℝ))
    (hdiss : Dissociated (Q'.image (fun x : ℝ => |x|))) :
    Dissociated Q' := by
  classical
  intro A hA B hB hsum
  have hsd := sum_sdiff_eq_of_sum_eq A B hsum
  set D1 := A \ B
  set D2 := B \ A
  have hD1sub : D1 ⊆ Q' := Finset.Subset.trans Finset.sdiff_subset hA
  have hD2sub : D2 ⊆ Q' := Finset.Subset.trans Finset.sdiff_subset hB
  have hD10 : ∀ x ∈ D1, x ≠ 0 := fun x hx => h0 x (hD1sub hx)
  have hD20 : ∀ x ∈ D2, x ≠ 0 := fun x hx => h0 x (hD2sub hx)
  have hs1 := sum_pos_neg_split D1 hD10
  have hs2 := sum_pos_neg_split D2 hD20
  set D1p := D1.filter (fun x => 0 < x)
  set D1n := D1.filter (fun x => x < 0)
  set D2p := D2.filter (fun x => 0 < x)
  set D2n := D2.filter (fun x => x < 0)
  have hbal :
      (∑ x ∈ D1p, |x|) + (∑ y ∈ D2n, |y|) = (∑ y ∈ D2p, |y|) + (∑ x ∈ D1n, |x|) := by
    linarith
  have hD12disj : Disjoint D1 D2 := by
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    exact (Finset.mem_sdiff.mp hx1).2 (Finset.mem_sdiff.mp hx2).1
  have hdisjU : Disjoint D1p D2n := by
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    exact Finset.disjoint_left.mp hD12disj (Finset.mem_filter.mp hx1).1 (Finset.mem_filter.mp hx2).1
  have hdisjV : Disjoint D2p D1n := by
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    exact Finset.disjoint_left.mp hD12disj (Finset.mem_filter.mp hx2).1 (Finset.mem_filter.mp hx1).1
  set U0 := D1p ∪ D2n
  set V0 := D2p ∪ D1n
  have hU0sub : U0 ⊆ Q' := Finset.union_subset
    (Finset.Subset.trans (Finset.filter_subset _ _) hD1sub)
    (Finset.Subset.trans (Finset.filter_subset _ _) hD2sub)
  have hV0sub : V0 ⊆ Q' := Finset.union_subset
    (Finset.Subset.trans (Finset.filter_subset _ _) hD2sub)
    (Finset.Subset.trans (Finset.filter_subset _ _) hD1sub)
  have hUVdisj0 : Disjoint U0 V0 := by
    rw [Finset.disjoint_left]
    intro x hxU hxV
    rcases Finset.mem_union.mp hxU with h1p | h2n <;>
    rcases Finset.mem_union.mp hxV with h2p | h1n
    · exact Finset.disjoint_left.mp hD12disj (Finset.mem_filter.mp h1p).1 (Finset.mem_filter.mp h2p).1
    · have hp : 0 < x := (Finset.mem_filter.mp h1p).2
      have hn : x < 0 := (Finset.mem_filter.mp h1n).2
      linarith
    · have hn : x < 0 := (Finset.mem_filter.mp h2n).2
      have hp : 0 < x := (Finset.mem_filter.mp h2p).2
      linarith
    · exact Finset.disjoint_left.mp hD12disj (Finset.mem_filter.mp h1n).1 (Finset.mem_filter.mp h2n).1
  have hUsum : ∑ r ∈ U0.image (fun x : ℝ => |x|), r = ∑ x ∈ U0, |x| :=
    Finset.sum_image (fun x hx y hy hxy => hinj (hU0sub hx) (hU0sub hy) hxy)
  have hVsum : ∑ r ∈ V0.image (fun x : ℝ => |x|), r = ∑ x ∈ V0, |x| :=
    Finset.sum_image (fun x hx y hy hxy => hinj (hV0sub hx) (hV0sub hy) hxy)
  have hUVsum : ∑ r ∈ U0.image (fun x : ℝ => |x|), r = ∑ r ∈ V0.image (fun x : ℝ => |x|), r := by
    rw [hUsum, hVsum, Finset.sum_union hdisjU, Finset.sum_union hdisjV, hbal]
  have hUVeq : U0.image (fun x : ℝ => |x|) = V0.image (fun x : ℝ => |x|) :=
    hdiss _ (Finset.image_subset_image hU0sub) _ (Finset.image_subset_image hV0sub) hUVsum
  have hU0empty : U0 = ∅ := by
    by_contra hne
    obtain ⟨x, hxU⟩ := Finset.nonempty_iff_ne_empty.mpr hne
    have habs : |x| ∈ V0.image (fun y : ℝ => |y|) := by
      rw [← hUVeq]
      exact Finset.mem_image_of_mem _ hxU
    obtain ⟨y, hyV, hyx⟩ := Finset.mem_image.mp habs
    have hxy : y = x := hinj (hV0sub hyV) (hU0sub hxU) hyx
    subst hxy
    exact Finset.disjoint_left.mp hUVdisj0 hxU hyV
  have hV0empty : V0 = ∅ := by
    by_contra hne
    obtain ⟨x, hxV⟩ := Finset.nonempty_iff_ne_empty.mpr hne
    have habs : |x| ∈ U0.image (fun y : ℝ => |y|) := by
      rw [hUVeq]
      exact Finset.mem_image_of_mem _ hxV
    obtain ⟨y, hyU, hyx⟩ := Finset.mem_image.mp habs
    have hxy : y = x := hinj (hU0sub hyU) (hV0sub hxV) hyx
    subst hxy
    exact Finset.disjoint_left.mp hUVdisj0 hyU hxV
  have hD1empty : D1 = ∅ := by
    ext x
    simp
    intro hx
    rcases lt_or_gt_of_ne (hD10 x hx) with hlt | hgt
    · have hm : x ∈ V0 := Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hx, hlt⟩)
      rw [hV0empty] at hm
      simp at hm
    · have hm : x ∈ U0 := Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hx, hgt⟩)
      rw [hU0empty] at hm
      simp at hm
  have hD2empty : D2 = ∅ := by
    ext x
    simp
    intro hx
    rcases lt_or_gt_of_ne (hD20 x hx) with hlt | hgt
    · have hm : x ∈ U0 := Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hx, hlt⟩)
      rw [hU0empty] at hm
      simp at hm
    · have hm : x ∈ V0 := Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hx, hgt⟩)
      rw [hV0empty] at hm
      simp at hm
  exact eq_of_sdiff_empty A B hD1empty hD2empty

/-- Exact real-to-positive reduction: if every `m`-element set of strictly positive reals
contains a dissociated `k`-subset, then every `2 * m`-element set of reals (possibly
including `0` and opposite signs) contains a dissociated `k`-subset. -/
theorem real_to_pos_dissociated (m k : ℕ)
    (hpos : ∀ P : Finset ℝ, P.card = m → (∀ x ∈ P, 0 < x) →
      ∃ Q ⊆ P, Q.card = k ∧ Dissociated Q) :
    ∀ A : Finset ℝ, A.card = 2 * m →
      ∃ Q' ⊆ A, Q'.card = k ∧ Dissociated Q' := by
  classical
  intro A hAcard
  set A0 := A.erase 0
  have hA0sub : A0 ⊆ A := Finset.erase_subset 0 A
  have hA0card : 2 * m - 1 ≤ A0.card := by
    by_cases h0 : (0 : ℝ) ∈ A
    · rw [Finset.card_erase_of_mem h0, hAcard]
    · have heq : A0 = A := by
        ext x
        simp only [A0, Finset.mem_erase, and_iff_right_iff_imp]
        rintro hx rfl
        exact h0 hx
      rw [heq, hAcard]
      omega
  set P := A0.image (fun x : ℝ => |x|)
  have hPpos : ∀ r ∈ P, 0 < r := by
    intro r hr
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hr
    exact abs_pos.mpr (Finset.ne_of_mem_erase hx)
  have hA0le : A0.card ≤ 2 * P.card := by
    have hsub : A0 ⊆ P.biUnion (fun r => ({r, -r} : Finset ℝ)) := by
      intro x hx
      rw [Finset.mem_biUnion]
      refine ⟨|x|, Finset.mem_image_of_mem _ hx, ?_⟩
      rcases abs_cases x with ⟨h, _⟩ | ⟨h, _⟩
      · simp [h]
      · simp [h]
    have h1 : A0.card ≤ (P.biUnion (fun r => ({r, -r} : Finset ℝ))).card :=
      Finset.card_le_card hsub
    have h2 : (P.biUnion (fun r => ({r, -r} : Finset ℝ))).card ≤
        ∑ r ∈ P, ({r, -r} : Finset ℝ).card := Finset.card_biUnion_le
    have h3 : ∑ r ∈ P, ({r, -r} : Finset ℝ).card ≤ ∑ _r ∈ P, 2 := by
      apply Finset.sum_le_sum
      intro r _
      exact le_trans (Finset.card_insert_le r {-r}) (by simp)
    have h4 : ∑ _r ∈ P, (2 : ℕ) = 2 * P.card := by
      rw [Finset.sum_const, smul_eq_mul, mul_comm]
    omega
  have hmle : m ≤ P.card := by omega
  obtain ⟨P', hP'sub, hP'card⟩ := Finset.exists_subset_card_eq hmle
  obtain ⟨Q, hQsub, hQcard, hQdiss⟩ := hpos P' hP'card (fun r hr => hPpos r (hP'sub hr))
  have hQsubP : Q ⊆ P := Finset.Subset.trans hQsub hP'sub
  let lift : ℝ → ℝ := fun r =>
    if h : ∃ x ∈ A0, |x| = r then Classical.choose h else r
  have hlift_mem : ∀ r ∈ Q, lift r ∈ A0 := by
    intro r hr
    have hex : ∃ x ∈ A0, |x| = r := Finset.mem_image.mp (hQsubP hr)
    simp only [lift, dif_pos hex]
    exact (Classical.choose_spec hex).1
  have hlift_abs : ∀ r ∈ Q, |lift r| = r := by
    intro r hr
    have hex : ∃ x ∈ A0, |x| = r := Finset.mem_image.mp (hQsubP hr)
    simp only [lift, dif_pos hex]
    exact (Classical.choose_spec hex).2
  set Q' := Q.image lift
  have hQ'sub : Q' ⊆ A := by
    intro x hx
    obtain ⟨r, hr, rfl⟩ := Finset.mem_image.mp hx
    exact hA0sub (hlift_mem r hr)
  have hlift_inj : Set.InjOn lift (Q : Set ℝ) := by
    intro r1 hr1 r2 hr2 heq
    have h1 := hlift_abs r1 hr1
    have h2 := hlift_abs r2 hr2
    rw [heq] at h1
    exact h1.symm.trans h2
  have hQ'card : Q'.card = k := by
    rw [Finset.card_image_of_injOn hlift_inj, hQcard]
  have hQ'0 : ∀ x ∈ Q', x ≠ 0 := by
    intro x hx
    obtain ⟨r, hr, rfl⟩ := Finset.mem_image.mp hx
    exact Finset.ne_of_mem_erase (hlift_mem r hr)
  have hQ'img : Q'.image (fun x : ℝ => |x|) = Q := by
    ext r
    simp only [Q', Finset.mem_image]
    constructor
    · rintro ⟨x, ⟨r0, hr0, rfl⟩, rfl⟩
      rw [hlift_abs r0 hr0]
      exact hr0
    · intro hr
      exact ⟨lift r, ⟨r, hr, rfl⟩, hlift_abs r hr⟩
  have habs_inj : Set.InjOn (fun x : ℝ => |x|) (Q' : Set ℝ) := by
    intro x hx y hy hxy
    obtain ⟨r1, hr1, rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨r2, hr2, rfl⟩ := Finset.mem_image.mp hy
    dsimp only at hxy
    rw [hlift_abs r1 hr1, hlift_abs r2 hr2] at hxy
    rw [hxy]
  have hQ'diss : Dissociated Q' := by
    apply dissociated_of_abs_image hQ'0 habs_inj
    rw [hQ'img]
    exact hQdiss
  exact ⟨Q', hQ'sub, hQ'card, hQ'diss⟩

/-- Helper: sum of even integers is even. -/
private lemma sum_even_mod_two (S : Finset ℤ) (heven : ∀ x ∈ S, x % 2 = 0) :
    (∑ x ∈ S, x) % 2 = 0 := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | @insert x s hxs ih =>
    rw [Finset.sum_insert hxs]
    have hx : x % 2 = 0 := heven x (Finset.mem_insert_self x s)
    have hs : (∑ y ∈ s, y) % 2 = 0 := ih (fun y hy => heven y (Finset.mem_insert_of_mem hy))
    omega

/-- Exact integer parity-lift lemma: adjoining any odd integer `a` to a dissociated set `S`
of even integers yields a dissociated set of size `S.card + 1`. -/
theorem int_parity_lift (S : Finset ℤ) (a : ℤ)
    (heven : ∀ x ∈ S, x % 2 = 0) (ha : a % 2 = 1) (hdiss : Dissociated S) :
    (insert a S).card = S.card + 1 ∧ Dissociated (insert a S) := by
  classical
  have haNot : a ∉ S := by
    intro hmem
    have := heven a hmem
    omega
  refine ⟨by simp [haNot], ?_⟩
  intro A hA B hB hsum
  have hsd := sum_sdiff_eq_of_sum_eq A B hsum
  set D1 := A \ B
  set D2 := B \ A
  have hD1sub : D1 ⊆ insert a S := Finset.Subset.trans Finset.sdiff_subset hA
  have hD2sub : D2 ⊆ insert a S := Finset.Subset.trans Finset.sdiff_subset hB
  have haNotD1 : a ∉ D1 := by
    intro haD1
    have haNotD2 : a ∉ D2 := fun haD2 =>
      (Finset.mem_sdiff.mp haD1).2 (Finset.mem_sdiff.mp haD2).1
    have hD2even : ∀ y ∈ D2, y % 2 = 0 := by
      intro y hy
      rcases Finset.mem_insert.mp (hD2sub hy) with rfl | hyS
      · exact False.elim (haNotD2 hy)
      · exact heven y hyS
    have hD1erase : ∀ x ∈ D1.erase a, x % 2 = 0 := by
      intro x hx
      rcases Finset.mem_insert.mp (hD1sub (Finset.mem_of_mem_erase hx)) with rfl | hxS
      · exact False.elim (Finset.ne_of_mem_erase hx rfl)
      · exact heven x hxS
    have h1 : (∑ x ∈ D1, x) % 2 = 1 := by
      rw [← Finset.add_sum_erase _ _ haD1]
      have he := sum_even_mod_two (D1.erase a) hD1erase
      omega
    have h2 : (∑ y ∈ D2, y) % 2 = 0 := sum_even_mod_two D2 hD2even
    omega
  have haNotD2 : a ∉ D2 := by
    intro haD2
    have hD1even : ∀ x ∈ D1, x % 2 = 0 := by
      intro x hx
      rcases Finset.mem_insert.mp (hD1sub hx) with rfl | hxS
      · exact False.elim (haNotD1 hx)
      · exact heven x hxS
    have hD2erase : ∀ y ∈ D2.erase a, y % 2 = 0 := by
      intro y hy
      rcases Finset.mem_insert.mp (hD2sub (Finset.mem_of_mem_erase hy)) with rfl | hyS
      · exact False.elim (Finset.ne_of_mem_erase hy rfl)
      · exact heven y hyS
    have h1 : (∑ x ∈ D1, x) % 2 = 0 := sum_even_mod_two D1 hD1even
    have h2 : (∑ y ∈ D2, y) % 2 = 1 := by
      rw [← Finset.add_sum_erase _ _ haD2]
      have he := sum_even_mod_two (D2.erase a) hD2erase
      omega
    omega
  have hD1S : D1 ⊆ S := by
    intro x hx
    rcases Finset.mem_insert.mp (hD1sub hx) with rfl | hxS
    · exact False.elim (haNotD1 hx)
    · exact hxS
  have hD2S : D2 ⊆ S := by
    intro y hy
    rcases Finset.mem_insert.mp (hD2sub hy) with rfl | hyS
    · exact False.elim (haNotD2 hy)
    · exact hyS
  have hD12eq : D1 = D2 := hdiss D1 hD1S D2 hD2S hsd
  have hD1empty : D1 = ∅ := by
    ext x
    simp
    intro hx
    have hx2 : x ∈ D2 := by rwa [← hD12eq]
    exact (Finset.mem_sdiff.mp hx).2 (Finset.mem_sdiff.mp hx2).1
  have hD2empty : D2 = ∅ := by rwa [← hD12eq]
  exact eq_of_sdiff_empty A B hD1empty hD2empty

/-- Doubling an integer set preserves cardinality and dissociation. -/
theorem int_mul_two_dissociated (Q : Finset ℤ) (hdiss : Dissociated Q) :
    (Q.image (fun x : ℤ => 2 * x)).card = Q.card ∧
    Dissociated (Q.image (fun x : ℤ => 2 * x)) := by
  classical
  have hinj : Function.Injective (fun x : ℤ => 2 * x) := by
    intro x y h
    dsimp only at h
    omega
  refine ⟨Finset.card_image_of_injective Q hinj, ?_⟩
  intro A hA B hB hsum
  set A0 := Q.filter (fun x => 2 * x ∈ A)
  set B0 := Q.filter (fun x => 2 * x ∈ B)
  have hAeq : A0.image (fun x : ℤ => 2 * x) = A := by
    ext y
    simp only [A0, Finset.mem_image, Finset.mem_filter]
    constructor
    · rintro ⟨x, ⟨_, hxy⟩, rfl⟩; exact hxy
    · intro hy
      obtain ⟨x, hxQ, rfl⟩ := Finset.mem_image.mp (hA hy)
      exact ⟨x, ⟨hxQ, hy⟩, rfl⟩
  have hBeq : B0.image (fun x : ℤ => 2 * x) = B := by
    ext y
    simp only [B0, Finset.mem_image, Finset.mem_filter]
    constructor
    · rintro ⟨x, ⟨_, hxy⟩, rfl⟩; exact hxy
    · intro hy
      obtain ⟨x, hxQ, rfl⟩ := Finset.mem_image.mp (hB hy)
      exact ⟨x, ⟨hxQ, hy⟩, rfl⟩
  have hsum0 : ∑ x ∈ A0, x = ∑ y ∈ B0, y := by
    have h1 : ∑ y ∈ A, y = 2 * ∑ x ∈ A0, x := by
      rw [← hAeq, Finset.sum_image (fun x _ y _ hxy => hinj hxy), ← Finset.mul_sum]
    have h2 : ∑ y ∈ B, y = 2 * ∑ x ∈ B0, x := by
      rw [← hBeq, Finset.sum_image (fun x _ y _ hxy => hinj hxy), ← Finset.mul_sum]
    rw [h1, h2] at hsum
    omega
  have hAB0 : A0 = B0 := hdiss A0 (Finset.filter_subset _ _) B0 (Finset.filter_subset _ _) hsum0
  rw [← hAeq, ← hBeq, hAB0]

/-- General positive-integer parity-split induction: if every `M`-element set of positive
integers contains a dissociated `k`-subset and every `L`-element set of positive odd integers
contains a dissociated `(k + 1)`-subset, then every `(M - 1 + L)`-element set of positive
integers contains a dissociated `(k + 1)`-subset. -/
theorem int_pos_parity_split_induction (k M L : ℕ) (hM : 1 ≤ M) (hL : 1 ≤ L)
    (hprev : ∀ P : Finset ℤ, P.card = M → (∀ x ∈ P, 0 < x) →
      ∃ Q ⊆ P, Q.card = k ∧ Dissociated Q)
    (hodd : ∀ O : Finset ℤ, O.card = L → (∀ x ∈ O, 0 < x ∧ x % 2 = 1) →
      ∃ Q ⊆ O, Q.card = k + 1 ∧ Dissociated Q) :
    ∀ P : Finset ℤ, P.card = M - 1 + L → (∀ x ∈ P, 0 < x) →
      ∃ Q ⊆ P, Q.card = k + 1 ∧ Dissociated Q := by
  classical
  suffices hmain : ∀ N : ℕ, ∀ P : Finset ℤ,
      (∑ x ∈ P, x.natAbs) = N → P.card = M - 1 + L → (∀ x ∈ P, 0 < x) →
      ∃ Q ⊆ P, Q.card = k + 1 ∧ Dissociated Q by
    intro P hPcard hPpos
    exact hmain (∑ x ∈ P, x.natAbs) P rfl hPcard hPpos
  intro N
  induction N using Nat.strong_induction_on with
  | ind N ih =>
    intro P hN hPcard hPpos
    set Podd := P.filter (fun x : ℤ => x % 2 = 1)
    set Peven := P.filter (fun x : ℤ => x % 2 = 0)
    have hdisj : Disjoint Podd Peven := by
      rw [Finset.disjoint_left]
      intro x h1 h2
      have ho : x % 2 = 1 := (Finset.mem_filter.mp h1).2
      have he : x % 2 = 0 := (Finset.mem_filter.mp h2).2
      omega
    have hunion : Podd ∪ Peven = P := by
      ext x
      simp only [Podd, Peven, Finset.mem_union, Finset.mem_filter]
      constructor
      · rintro (⟨hx, _⟩ | ⟨hx, _⟩) <;> exact hx
      · intro hx
        have hpos : 0 < x := hPpos x hx
        have hmod : x % 2 = 0 ∨ x % 2 = 1 := by omega
        rcases hmod with h0 | h1
        · exact Or.inr ⟨hx, h0⟩
        · exact Or.inl ⟨hx, h1⟩
    have hcard_sum : Podd.card + Peven.card = P.card := by
      rw [← Finset.card_union_of_disjoint hdisj, hunion]
    by_cases hodd_empty : Podd = ∅
    · have hPeven : ∀ x ∈ P, x % 2 = 0 := by
        intro x hx
        have hmem : x ∈ Podd ∪ Peven := by rw [hunion]; exact hx
        rw [hodd_empty, Finset.empty_union] at hmem
        exact (Finset.mem_filter.mp hmem).2
      have hdiv_inj : Set.InjOn (fun x : ℤ => x / 2) (P : Set ℤ) := by
        intro x hx y hy hxy
        dsimp only at hxy
        have hx0 := hPeven x hx
        have hy0 := hPeven y hy
        omega
      set P' := P.image (fun x : ℤ => x / 2)
      have hP'card : P'.card = M - 1 + L := by
        rw [Finset.card_image_of_injOn hdiv_inj, hPcard]
      have hP'pos : ∀ y ∈ P', 0 < y := by
        intro y hy
        obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hy
        have hxpos := hPpos x hx
        have hx0 := hPeven x hx
        omega
      have hPne : P.Nonempty := by
        rw [Finset.nonempty_iff_ne_empty]
        intro hemp
        rw [hemp, Finset.card_empty] at hPcard
        omega
      have hlt : ∑ y ∈ P', y.natAbs < N := by
        rw [← hN, Finset.sum_image (fun x hx y hy hxy => hdiv_inj hx hy hxy)]
        apply Finset.sum_lt_sum_of_nonempty hPne
        intro x hx
        have hxpos := hPpos x hx
        have hx0 := hPeven x hx
        omega
      obtain ⟨Q', hQ'sub, hQ'card, hQ'diss⟩ := ih (∑ y ∈ P', y.natAbs) hlt P' rfl hP'card hP'pos
      have h2 := int_mul_two_dissociated Q' hQ'diss
      refine ⟨Q'.image (fun y : ℤ => 2 * y), ?_, ?_, h2.2⟩
      · intro z hz
        obtain ⟨y, hyQ', rfl⟩ := Finset.mem_image.mp hz
        obtain ⟨x, hxP, rfl⟩ := Finset.mem_image.mp (hQ'sub hyQ')
        have hx0 := hPeven x hxP
        have hxeq : 2 * (x / 2) = x := by omega
        rwa [hxeq]
      · rw [h2.1, hQ'card]
    · obtain ⟨a, ha⟩ := Finset.nonempty_iff_ne_empty.mpr hodd_empty
      have haP : a ∈ P := (Finset.mem_filter.mp ha).1
      have haOdd : a % 2 = 1 := (Finset.mem_filter.mp ha).2
      by_cases hE : M ≤ Peven.card
      · obtain ⟨E, hEsub, hEcard⟩ := Finset.exists_subset_card_eq hE
        have hEpos : ∀ x ∈ E, 0 < x := fun x hx => hPpos x (Finset.mem_filter.mp (hEsub hx)).1
        obtain ⟨S, hSsub, hScard, hSdiss⟩ := hprev E hEcard hEpos
        have hSeven : ∀ x ∈ S, x % 2 = 0 :=
          fun x hx => (Finset.mem_filter.mp (hEsub (hSsub hx))).2
        have hlift := int_parity_lift S a hSeven haOdd hSdiss
        refine ⟨insert a S, ?_, ?_, hlift.2⟩
        · intro x hx
          rcases Finset.mem_insert.mp hx with rfl | hxS
          · exact haP
          · exact (Finset.mem_filter.mp (hEsub (hSsub hxS))).1
        · rw [hlift.1, hScard]
      · have hO : L ≤ Podd.card := by omega
        obtain ⟨O, hOsub, hOcard⟩ := Finset.exists_subset_card_eq hO
        have hOprop : ∀ x ∈ O, 0 < x ∧ x % 2 = 1 := fun x hx =>
          ⟨hPpos x (Finset.mem_filter.mp (hOsub hx)).1, (Finset.mem_filter.mp (hOsub hx)).2⟩
        obtain ⟨Q, hQsub, hQcard, hQdiss⟩ := hodd O hOcard hOprop
        refine ⟨Q, ?_, hQcard, hQdiss⟩
        intro x hx
        exact (Finset.mem_filter.mp (hOsub (hQsub hx))).1

/-- Exact integer-to-positive-integer reduction: if every `m`-element set of positive integers
contains a dissociated `k`-subset, then every `2 * m`-element set of integers contains a
dissociated `k`-subset. -/
theorem int_to_pos_int_dissociated (m k : ℕ)
    (hpos : ∀ P : Finset ℤ, P.card = m → (∀ x ∈ P, 0 < x) →
      ∃ Q ⊆ P, Q.card = k ∧ Dissociated Q) :
    ∀ A : Finset ℤ, A.card = 2 * m →
      ∃ Q' ⊆ A, Q'.card = k ∧ Dissociated Q' := by
  classical
  intro A hAcard
  set A0 := A.erase 0
  have hA0sub : A0 ⊆ A := Finset.erase_subset 0 A
  have hA0card : 2 * m - 1 ≤ A0.card := by
    by_cases h0 : (0 : ℤ) ∈ A
    · rw [Finset.card_erase_of_mem h0, hAcard]
    · have heq : A0 = A := by
        ext x
        simp only [A0, Finset.mem_erase, and_iff_right_iff_imp]
        rintro hx rfl
        exact h0 hx
      rw [heq, hAcard]
      omega
  set P := A0.image (fun x : ℤ => |x|)
  have hPpos : ∀ r ∈ P, 0 < r := by
    intro r hr
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hr
    exact abs_pos.mpr (Finset.ne_of_mem_erase hx)
  have hA0le : A0.card ≤ 2 * P.card := by
    have hsub : A0 ⊆ P.biUnion (fun r => ({r, -r} : Finset ℤ)) := by
      intro x hx
      rw [Finset.mem_biUnion]
      refine ⟨|x|, Finset.mem_image_of_mem _ hx, ?_⟩
      rcases abs_cases x with ⟨h, _⟩ | ⟨h, _⟩
      · simp [h]
      · simp [h]
    have h1 : A0.card ≤ (P.biUnion (fun r => ({r, -r} : Finset ℤ))).card :=
      Finset.card_le_card hsub
    have h2 : (P.biUnion (fun r => ({r, -r} : Finset ℤ))).card ≤
        ∑ r ∈ P, ({r, -r} : Finset ℤ).card := Finset.card_biUnion_le
    have h3 : ∑ r ∈ P, ({r, -r} : Finset ℤ).card ≤ ∑ _r ∈ P, 2 := by
      apply Finset.sum_le_sum
      intro r _
      exact le_trans (Finset.card_insert_le r {-r}) (by simp)
    have h4 : ∑ _r ∈ P, (2 : ℕ) = 2 * P.card := by
      rw [Finset.sum_const, smul_eq_mul, mul_comm]
    omega
  have hmle : m ≤ P.card := by omega
  obtain ⟨P', hP'sub, hP'card⟩ := Finset.exists_subset_card_eq hmle
  obtain ⟨Q, hQsub, hQcard, hQdiss⟩ := hpos P' hP'card (fun r hr => hPpos r (hP'sub hr))
  have hQsubP : Q ⊆ P := Finset.Subset.trans hQsub hP'sub
  let lift : ℤ → ℤ := fun r =>
    if h : ∃ x ∈ A0, |x| = r then Classical.choose h else r
  have hlift_mem : ∀ r ∈ Q, lift r ∈ A0 := by
    intro r hr
    have hex : ∃ x ∈ A0, |x| = r := Finset.mem_image.mp (hQsubP hr)
    simp only [lift, dif_pos hex]
    exact (Classical.choose_spec hex).1
  have hlift_abs : ∀ r ∈ Q, |lift r| = r := by
    intro r hr
    have hex : ∃ x ∈ A0, |x| = r := Finset.mem_image.mp (hQsubP hr)
    simp only [lift, dif_pos hex]
    exact (Classical.choose_spec hex).2
  set Q' := Q.image lift
  have hQ'sub : Q' ⊆ A := by
    intro x hx
    obtain ⟨r, hr, rfl⟩ := Finset.mem_image.mp hx
    exact hA0sub (hlift_mem r hr)
  have hlift_inj : Set.InjOn lift (Q : Set ℤ) := by
    intro r1 hr1 r2 hr2 heq
    have h1 := hlift_abs r1 hr1
    have h2 := hlift_abs r2 hr2
    rw [heq] at h1
    exact h1.symm.trans h2
  have hQ'card : Q'.card = k := by
    rw [Finset.card_image_of_injOn hlift_inj, hQcard]
  have hcast_inj : Function.Injective (fun x : ℤ => (x : ℝ)) := Int.cast_injective
  have hQ'R_diss : Dissociated (Q'.image (fun x : ℤ => (x : ℝ))) := by
    apply dissociated_of_abs_image
    · intro x hx
      obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hx
      obtain ⟨r, hr, rfl⟩ := Finset.mem_image.mp hz
      exact Int.cast_ne_zero.mpr (Finset.ne_of_mem_erase (hlift_mem r hr))
    · intro x hx y hy hxy
      obtain ⟨z1, hz1, rfl⟩ := Finset.mem_image.mp hx
      obtain ⟨z2, hz2, rfl⟩ := Finset.mem_image.mp hy
      obtain ⟨r1, hr1, rfl⟩ := Finset.mem_image.mp hz1
      obtain ⟨r2, hr2, rfl⟩ := Finset.mem_image.mp hz2
      have hzabs : |(lift r1 : ℤ)| = |(lift r2 : ℤ)| := by
        apply hcast_inj
        dsimp only at hxy ⊢
        rw [Int.cast_abs, Int.cast_abs]
        exact hxy
      rw [hlift_abs r1 hr1, hlift_abs r2 hr2] at hzabs
      rw [hzabs]
    · have himg : (Q'.image (fun x : ℤ => (x : ℝ))).image (fun x : ℝ => |x|) =
          Q.image (fun r : ℤ => (r : ℝ)) := by
        ext t
        simp only [Q', Finset.mem_image]
        constructor
        · rintro ⟨x, ⟨z, ⟨r, hr, rfl⟩, rfl⟩, rfl⟩
          refine ⟨r, hr, ?_⟩
          rw [← Int.cast_abs, hlift_abs r hr]
        · rintro ⟨r, hr, rfl⟩
          refine ⟨(lift r : ℝ), ⟨lift r, ⟨r, hr, rfl⟩, rfl⟩, ?_⟩
          rw [← Int.cast_abs, hlift_abs r hr]
      rw [himg]
      intro A1 hA1 B1 hB1 hsum1
      set A0' : Finset ℤ := Q.filter (fun r : ℤ => (r : ℝ) ∈ A1)
      set B0' : Finset ℤ := Q.filter (fun r : ℤ => (r : ℝ) ∈ B1)
      have hA1eq : A0'.image (fun r : ℤ => (r : ℝ)) = A1 := by
        ext t
        simp only [A0', Finset.mem_image, Finset.mem_filter]
        constructor
        · rintro ⟨r, ⟨_, hr⟩, rfl⟩; exact hr
        · intro ht
          obtain ⟨r, hrQ, rfl⟩ := Finset.mem_image.mp (hA1 ht)
          exact ⟨r, ⟨hrQ, ht⟩, rfl⟩
      have hB1eq : B0'.image (fun r : ℤ => (r : ℝ)) = B1 := by
        ext t
        simp only [B0', Finset.mem_image, Finset.mem_filter]
        constructor
        · rintro ⟨r, ⟨_, hr⟩, rfl⟩; exact hr
        · intro ht
          obtain ⟨r, hrQ, rfl⟩ := Finset.mem_image.mp (hB1 ht)
          exact ⟨r, ⟨hrQ, ht⟩, rfl⟩
      have hsumZ : ∑ r ∈ A0', r = ∑ r ∈ B0', r := by
        have h1 : ((∑ r ∈ A0', r : ℤ) : ℝ) = ∑ t ∈ A1, t := by
          rw [Int.cast_sum, ← hA1eq, Finset.sum_image (fun x _ y _ hxy => hcast_inj hxy)]
        have h2 : ((∑ r ∈ B0', r : ℤ) : ℝ) = ∑ t ∈ B1, t := by
          rw [Int.cast_sum, ← hB1eq, Finset.sum_image (fun x _ y _ hxy => hcast_inj hxy)]
        exact hcast_inj (h1.trans (hsum1.trans h2.symm))
      have hAB0' : A0' = B0' :=
        hQdiss A0' (Finset.filter_subset _ _) B0' (Finset.filter_subset _ _) hsumZ
      rw [← hA1eq, ← hB1eq, hAB0']
  have hQ'diss : Dissociated Q' := by
    intro A1 hA1 B1 hB1 hsum1
    have hsumR : ∑ t ∈ A1.image (fun x : ℤ => (x : ℝ)), t =
        ∑ t ∈ B1.image (fun x : ℤ => (x : ℝ)), t := by
      rw [Finset.sum_image (fun x _ y _ hxy => hcast_inj hxy),
          Finset.sum_image (fun x _ y _ hxy => hcast_inj hxy),
          ← Int.cast_sum, ← Int.cast_sum, hsum1]
    have himgEq := hQ'R_diss _ (Finset.image_subset_image hA1) _ (Finset.image_subset_image hB1) hsumR
    ext x
    constructor
    · intro hx
      have : (x : ℝ) ∈ B1.image (fun y : ℤ => (y : ℝ)) := by
        rw [← himgEq]
        exact Finset.mem_image_of_mem _ hx
      obtain ⟨y, hy, hyx⟩ := Finset.mem_image.mp this
      rwa [← hcast_inj hyx]
    · intro hx
      have : (x : ℝ) ∈ A1.image (fun y : ℤ => (y : ℝ)) := by
        rw [himgEq]
        exact Finset.mem_image_of_mem _ hx
      obtain ⟨y, hy, hyx⟩ := Finset.mem_image.mp this
      rwa [← hcast_inj hyx]
  exact ⟨Q', hQ'sub, hQ'card, hQ'diss⟩

/-- Definition-free main bundled reduction theorem for the Erdős #963 (`n=128, k=7`)
Odd15 -> Pos28 -> Odd37 -> Pos64 -> Int128 / Real128 route:
(1) General real-to-positive reduction `Real(2m, k) ← PosReal(m, k)` (including `Real128 ← Pos64`);
(2) General positive-integer parity-split induction `(Pos(M, k) ∧ Odd(L, k+1)) → Pos(M - 1 + L, k+1)`;
(3) End-to-end integer chain `(Pos(14, 5) ∧ Odd(15, 6) ∧ Odd(37, 7)) → (Pos(28, 6) ∧ Pos(64, 7) ∧ Int(128, 7))`. -/
theorem real_positive_and_parity_split_bridges :
    (∀ (m k : ℕ),
      (∀ P : Finset ℝ, P.card = m → (∀ x ∈ P, 0 < x) →
        ∃ Q ⊆ P, Q.card = k ∧ ∀ A ⊆ Q, ∀ B ⊆ Q, ∑ x ∈ A, x = ∑ y ∈ B, y → A = B) →
      ∀ A : Finset ℝ, A.card = 2 * m →
        ∃ Q' ⊆ A, Q'.card = k ∧ ∀ S₁ ⊆ Q', ∀ S₂ ⊆ Q', ∑ x ∈ S₁, x = ∑ y ∈ S₂, y → S₁ = S₂) ∧
    (∀ (k M L : ℕ), 1 ≤ M → 1 ≤ L →
      (∀ P : Finset ℤ, P.card = M → (∀ x ∈ P, 0 < x) →
        ∃ Q ⊆ P, Q.card = k ∧ ∀ A ⊆ Q, ∀ B ⊆ Q, ∑ x ∈ A, x = ∑ y ∈ B, y → A = B) →
      (∀ O : Finset ℤ, O.card = L → (∀ x ∈ O, 0 < x ∧ x % 2 = 1) →
        ∃ Q ⊆ O, Q.card = k + 1 ∧ ∀ A ⊆ Q, ∀ B ⊆ Q, ∑ x ∈ A, x = ∑ y ∈ B, y → A = B) →
      ∀ P : Finset ℤ, P.card = M - 1 + L → (∀ x ∈ P, 0 < x) →
        ∃ Q ⊆ P, Q.card = k + 1 ∧ ∀ A ⊆ Q, ∀ B ⊆ Q, ∑ x ∈ A, x = ∑ y ∈ B, y → A = B) ∧
    ((∀ P : Finset ℤ, P.card = 14 → (∀ x ∈ P, 0 < x) →
        ∃ Q ⊆ P, Q.card = 5 ∧ ∀ A ⊆ Q, ∀ B ⊆ Q, ∑ x ∈ A, x = ∑ y ∈ B, y → A = B) →
     (∀ O : Finset ℤ, O.card = 15 → (∀ x ∈ O, 0 < x ∧ x % 2 = 1) →
        ∃ Q ⊆ O, Q.card = 6 ∧ ∀ A ⊆ Q, ∀ B ⊆ Q, ∑ x ∈ A, x = ∑ y ∈ B, y → A = B) →
     (∀ O : Finset ℤ, O.card = 37 → (∀ x ∈ O, 0 < x ∧ x % 2 = 1) →
        ∃ Q ⊆ O, Q.card = 7 ∧ ∀ A ⊆ Q, ∀ B ⊆ Q, ∑ x ∈ A, x = ∑ y ∈ B, y → A = B) →
     (∀ P : Finset ℤ, P.card = 28 → (∀ x ∈ P, 0 < x) →
        ∃ Q ⊆ P, Q.card = 6 ∧ ∀ A ⊆ Q, ∀ B ⊆ Q, ∑ x ∈ A, x = ∑ y ∈ B, y → A = B) ∧
     (∀ P : Finset ℤ, P.card = 64 → (∀ x ∈ P, 0 < x) →
        ∃ Q ⊆ P, Q.card = 7 ∧ ∀ A ⊆ Q, ∀ B ⊆ Q, ∑ x ∈ A, x = ∑ y ∈ B, y → A = B) ∧
     (∀ A : Finset ℤ, A.card = 128 →
        ∃ Q' ⊆ A, Q'.card = 7 ∧ ∀ S₁ ⊆ Q', ∀ S₂ ⊆ Q', ∑ x ∈ S₁, x = ∑ y ∈ S₂, y → S₁ = S₂)) := by
  refine ⟨fun m k => real_to_pos_dissociated m k,
          fun k M L => int_pos_parity_split_induction k M L, ?_⟩
  intro hPos14 hOdd15 hOdd37
  have hPos28 : ∀ P : Finset ℤ, P.card = 28 → (∀ x ∈ P, 0 < x) →
      ∃ Q ⊆ P, Q.card = 6 ∧ Dissociated Q :=
    int_pos_parity_split_induction 5 14 15 (by omega) (by omega) hPos14 hOdd15
  have hPos64 : ∀ P : Finset ℤ, P.card = 64 → (∀ x ∈ P, 0 < x) →
      ∃ Q ⊆ P, Q.card = 7 ∧ Dissociated Q :=
    int_pos_parity_split_induction 6 28 37 (by omega) (by omega) hPos28 hOdd37
  have hInt128 : ∀ A : Finset ℤ, A.card = 128 →
      ∃ Q' ⊆ A, Q'.card = 7 ∧ Dissociated Q' :=
    int_to_pos_int_dissociated 64 7 hPos64
  exact ⟨hPos28, hPos64, hInt128⟩

end RealPosParityBridge
