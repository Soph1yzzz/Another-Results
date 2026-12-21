import Mathlib.Data.Finset.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic

namespace Odd35Pos56Real112Bridge

open Finset

private def IsDissoc (T : Finset ℤ) : Prop :=
  ∀ A ⊆ T, ∀ B ⊆ T, A.sum id = B.sum id → A = B

private def PosOdd (O : Finset ℤ) : Prop :=
  ∀ x ∈ O, 0 < x ∧ x % 2 = 1

private lemma exists_min_mem (S : Finset ℤ) (hne : S.Nonempty) :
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

private lemma exists_mem_not_mem_of_card_lt {α : Type*} [DecidableEq α]
    {A B : Finset α} (h : A.card < B.card) : ∃ x ∈ B, x ∉ A := by
  by_contra h'
  have hsub : B ⊆ A := fun x hx => by by_contra hnx; exact h' ⟨x, hx, hnx⟩
  exact absurd (Finset.card_le_card hsub) (by omega)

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

private lemma sum_mod_three_zero {S : Finset ℤ} (hS : ∀ x ∈ S, x % 3 = 0) :
    S.sum id % 3 = 0 := by
  induction S using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha]
    have ha3 : a % 3 = 0 := hS a (Finset.mem_insert_self a s)
    have hs3 : s.sum id % 3 = 0 := ih (fun x hx => hS x (Finset.mem_insert_of_mem hx))
    simp only [id_eq] at hs3 ⊢
    omega

private lemma dissoc_add_unit_mod3 {T : Finset ℤ} (hT : IsDissoc T)
    (u : ℤ) (hu : u % 3 ≠ 0) :
    IsDissoc (insert u (T.image (3 * ·))) ∧
    (insert u (T.image (3 * ·))).card = T.card + 1 := by
  have hT3 : IsDissoc (T.image (3 * ·)) := dissoc_scale 3 (by omega) hT
  have hu_not_mem : u ∉ T.image (3 * ·) := by
    intro hmem
    obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp hmem
    omega
  have hcard : (insert u (T.image (3 * ·))).card = T.card + 1 := by
    rw [Finset.card_insert_of_notMem hu_not_mem,
      Finset.card_image_of_injective _ (fun x y hxy => by omega)]
  refine ⟨?_, hcard⟩
  intro A hA B hB hsum
  have hAe_sub : A.erase u ⊆ T.image (3 * ·) := by
    intro x hx
    have h1 := Finset.mem_erase.mp hx
    rcases Finset.mem_insert.mp (hA h1.2) with rfl | h2
    · exact absurd rfl h1.1
    · exact h2
  have hBe_sub : B.erase u ⊆ T.image (3 * ·) := by
    intro x hx
    have h1 := Finset.mem_erase.mp hx
    rcases Finset.mem_insert.mp (hB h1.2) with rfl | h2
    · exact absurd rfl h1.1
    · exact h2
  have hAe_mod : (A.erase u).sum id % 3 = 0 := by
    refine sum_mod_three_zero (fun x hx => ?_)
    obtain ⟨y, _, rfl⟩ := Finset.mem_image.mp (hAe_sub hx)
    omega
  have hBe_mod : (B.erase u).sum id % 3 = 0 := by
    refine sum_mod_three_zero (fun x hx => ?_)
    obtain ⟨y, _, rfl⟩ := Finset.mem_image.mp (hBe_sub hx)
    omega
  by_cases huA : u ∈ A <;> by_cases huB : u ∈ B
  · have hA_eq : A.sum id = u + (A.erase u).sum id := by
      have := Finset.add_sum_erase A id huA
      simpa [id_eq] using this.symm
    have hB_eq : B.sum id = u + (B.erase u).sum id := by
      have := Finset.add_sum_erase B id huB
      simpa [id_eq] using this.symm
    have heq : A.erase u = B.erase u := hT3 _ hAe_sub _ hBe_sub (by linarith)
    rw [← Finset.insert_erase huA, ← Finset.insert_erase huB, heq]
  · have hA_eq : A.sum id = u + (A.erase u).sum id := by
      have := Finset.add_sum_erase A id huA
      simpa [id_eq] using this.symm
    have hB_eq : B.erase u = B := Finset.erase_eq_of_notMem huB
    rw [hB_eq] at hBe_mod
    omega
  · have hB_eq : B.sum id = u + (B.erase u).sum id := by
      have := Finset.add_sum_erase B id huB
      simpa [id_eq] using this.symm
    have hA_eq : A.erase u = A := Finset.erase_eq_of_notMem huA
    rw [hA_eq] at hAe_mod
    omega
  · have hA_eq : A.erase u = A := Finset.erase_eq_of_notMem huA
    have hB_eq : B.erase u = B := Finset.erase_eq_of_notMem huB
    rw [hA_eq] at hAe_sub
    rw [hB_eq] at hBe_sub
    exact hT3 A hAe_sub B hBe_sub hsum

private lemma sum_natAbs_div_lt {S : Finset ℤ} (d : ℤ) (hd : 2 ≤ d)
    (hne : S.Nonempty) (hpos : ∀ x ∈ S, 0 < x) (hdiv : ∀ x ∈ S, x % d = 0) :
    (S.image (· / d)).sum (fun x => x.natAbs) < S.sum (fun x => x.natAbs) := by
  have hinj : Set.InjOn (· / d) S := by
    intro x hx y hy hxy
    have hdx := hdiv x hx
    have hdy := hdiv y hy
    have hx_eq : d * (x / d) = x := by
      have h1 := Int.mul_ediv_add_emod x d
      rw [hdx, add_zero] at h1; exact h1
    have hy_eq : d * (y / d) = y := by
      have h1 := Int.mul_ediv_add_emod y d
      rw [hdy, add_zero] at h1; exact h1
    dsimp only at hxy
    rw [← hx_eq, ← hy_eq, hxy]
  rw [Finset.sum_image (fun x hx y hy hxy => hinj hx hy hxy)]
  refine Finset.sum_lt_sum (fun x hx => ?_) ?_
  · have hpx := hpos x hx
    have hdx := hdiv x hx
    have : 0 < x / d := by
      by_contra h
      have hle : x / d ≤ 0 := by omega
      have hmul : d * (x / d) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by omega) hle
      have hx_eq : x = d * (x / d) + x % d := (Int.mul_ediv_add_emod x d).symm
      omega
    have hlt : x / d < x := by
      have hx_eq : x = d * (x / d) + x % d := (Int.mul_ediv_add_emod x d).symm
      have h2 : 2 * (x / d) ≤ d * (x / d) := mul_le_mul_of_nonneg_right hd (by omega)
      omega
    omega
  · obtain ⟨x0, hx0⟩ := hne
    refine ⟨x0, hx0, ?_⟩
    have hpx := hpos x0 hx0
    have hdx := hdiv x0 hx0
    have : 0 < x0 / d := by
      by_contra h
      have hle : x0 / d ≤ 0 := by omega
      have hmul : d * (x0 / d) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by omega) hle
      have hx_eq : x0 = d * (x0 / d) + x0 % d := (Int.mul_ediv_add_emod x0 d).symm
      omega
    have hlt : x0 / d < x0 := by
      have hx_eq : x0 = d * (x0 / d) + x0 % d := (Int.mul_ediv_add_emod x0 d).symm
      have h2 : 2 * (x0 / d) ≤ d * (x0 / d) := mul_le_mul_of_nonneg_right hd (by omega)
      omega
    omega

private lemma dissoc_add_two_units_mod6 {T : Finset ℤ} (hT : IsDissoc T)
    (y1 y2 : ℤ) (hy1 : y1 % 6 = 1) (hy2 : y2 % 6 = 1) (hlt : y1 < y2)
    (havoid : ∀ A ⊆ T, ∀ B ⊆ T, 3 * (B.sum id - A.sum id) ≠ y2 - y1) :
    IsDissoc ((T.image (3 * ·)) ∪ ({y1, y2} : Finset ℤ)) ∧
    ((T.image (3 * ·)) ∪ ({y1, y2} : Finset ℤ)).card = T.card + 2 := by
  have hT3 : IsDissoc (T.image (3 * ·)) := dissoc_scale 3 (by omega) hT
  have hdisj : Disjoint (T.image (3 * ·)) ({y1, y2} : Finset ℤ) := by
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    obtain ⟨z, _, rfl⟩ := Finset.mem_image.mp hx1
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx2
    omega
  have hcard : ((T.image (3 * ·)) ∪ ({y1, y2} : Finset ℤ)).card = T.card + 2 := by
    rw [Finset.card_union_of_disjoint hdisj,
      Finset.card_image_of_injective _ (fun x y hxy => by omega),
      Finset.card_pair (by omega)]
  refine ⟨?_, hcard⟩
  intro A hA B hB hsum
  let AM := A ∩ T.image (3 * ·)
  let AU := A ∩ ({y1, y2} : Finset ℤ)
  let BM := B ∩ T.image (3 * ·)
  let BU := B ∩ ({y1, y2} : Finset ℤ)
  have hA_split : A = AM ∪ AU := by
    ext x
    simp only [AM, AU, Finset.mem_union, Finset.mem_inter]
    constructor
    · intro hx
      rcases Finset.mem_union.mp (hA hx) with h1 | h2
      · exact Or.inl ⟨hx, h1⟩
      · exact Or.inr ⟨hx, h2⟩
    · rintro (⟨hx, _⟩ | ⟨hx, _⟩) <;> exact hx
  have hB_split : B = BM ∪ BU := by
    ext x
    simp only [BM, BU, Finset.mem_union, Finset.mem_inter]
    constructor
    · intro hx
      rcases Finset.mem_union.mp (hB hx) with h1 | h2
      · exact Or.inl ⟨hx, h1⟩
      · exact Or.inr ⟨hx, h2⟩
    · rintro (⟨hx, _⟩ | ⟨hx, _⟩) <;> exact hx
  have hA_disj : Disjoint AM AU := by
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    exact Finset.disjoint_left.mp hdisj (Finset.mem_inter.mp hx1).2 (Finset.mem_inter.mp hx2).2
  have hB_disj : Disjoint BM BU := by
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    exact Finset.disjoint_left.mp hdisj (Finset.mem_inter.mp hx1).2 (Finset.mem_inter.mp hx2).2
  have hAM_mod : AM.sum id % 3 = 0 := by
    refine sum_mod_three_zero (fun x hx => ?_)
    obtain ⟨z, _, rfl⟩ := Finset.mem_image.mp (Finset.mem_inter.mp hx).2
    omega
  have hBM_mod : BM.sum id % 3 = 0 := by
    refine sum_mod_three_zero (fun x hx => ?_)
    obtain ⟨z, _, rfl⟩ := Finset.mem_image.mp (Finset.mem_inter.mp hx).2
    omega
  have hA_sum : A.sum id = AM.sum id + AU.sum id := by
    rw [hA_split, Finset.sum_union hA_disj]
  have hB_sum : B.sum id = BM.sum id + BU.sum id := by
    rw [hB_split, Finset.sum_union hB_disj]
  have hAU_eq : ∀ s : Finset ℤ, s ⊆ ({y1, y2} : Finset ℤ) →
      s = ∅ ∨ s = {y1} ∨ s = {y2} ∨ s = {y1, y2} := by
    intro s hs
    by_cases h1 : y1 ∈ s <;> by_cases h2 : y2 ∈ s
    · right; right; right
      ext x
      simp only [Finset.mem_insert, Finset.mem_singleton]
      constructor
      · intro hx; simpa using hs hx
      · rintro (rfl | rfl) <;> assumption
    · right; left
      ext x
      simp only [Finset.mem_singleton]
      constructor
      · intro hx
        have hxs := hs hx
        simp only [Finset.mem_insert, Finset.mem_singleton] at hxs
        rcases hxs with rfl | rfl
        · rfl
        · exact absurd hx h2
      · rintro rfl; exact h1
    · right; right; left
      ext x
      simp only [Finset.mem_singleton]
      constructor
      · intro hx
        have hxs := hs hx
        simp only [Finset.mem_insert, Finset.mem_singleton] at hxs
        rcases hxs with rfl | rfl
        · exact absurd hx h1
        · rfl
      · rintro rfl; exact h2
    · left
      ext x
      simp only [Finset.notMem_empty, iff_false]
      intro hx
      have hxs := hs hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hxs
      rcases hxs with rfl | rfl
      · exact h1 hx
      · exact h2 hx
  have hAU_sub : AU ⊆ ({y1, y2} : Finset ℤ) := Finset.inter_subset_right
  have hBU_sub : BU ⊆ ({y1, y2} : Finset ℤ) := Finset.inter_subset_right
  have hAM_sub : AM ⊆ T.image (3 * ·) := Finset.inter_subset_right
  have hBM_sub : BM ⊆ T.image (3 * ·) := Finset.inter_subset_right
  have hpull : ∀ X : Finset ℤ, X ⊆ T.image (3 * ·) →
      ∃ X0 ⊆ T, X.sum id = 3 * X0.sum id := by
    intro X hX
    let X0 := T.filter (fun z => 3 * z ∈ X)
    refine ⟨X0, Finset.filter_subset _ _, ?_⟩
    have hX0_img : X0.image (3 * ·) = X := by
      ext y
      simp only [X0, Finset.mem_image, Finset.mem_filter]
      constructor
      · rintro ⟨z, ⟨_, hz⟩, rfl⟩; exact hz
      · intro hy
        obtain ⟨z, hzT, rfl⟩ := Finset.mem_image.mp (hX hy)
        exact ⟨z, ⟨hzT, hy⟩, rfl⟩
    rw [← hX0_img, Finset.sum_image (fun x _ y _ hxy => by omega)]
    simp only [id_eq, Finset.mul_sum]
  have hmod_eq : AU.sum id % 3 = BU.sum id % 3 := by
    have : AM.sum id + AU.sum id = BM.sum id + BU.sum id := by linarith
    omega
  have hAU_eq_BU : AU = BU := by
    rcases hAU_eq AU hAU_sub with hAU | hAU | hAU | hAU <;>
      rcases hAU_eq BU hBU_sub with hBU | hBU | hBU | hBU
    · rw [hAU, hBU]
    · exfalso; rw [hAU, hBU] at hmod_eq; simp only [Finset.sum_empty, Finset.sum_singleton, id_eq] at hmod_eq; omega
    · exfalso; rw [hAU, hBU] at hmod_eq; simp only [Finset.sum_empty, Finset.sum_singleton, id_eq] at hmod_eq; omega
    · exfalso; rw [hAU, hBU] at hmod_eq; simp only [Finset.sum_empty, Finset.sum_pair (by omega : y1 ≠ y2), id_eq] at hmod_eq; omega
    · exfalso; rw [hAU, hBU] at hmod_eq; simp only [Finset.sum_empty, Finset.sum_singleton, id_eq] at hmod_eq; omega
    · rw [hAU, hBU]
    · rw [hAU] at hA_sum; rw [hBU] at hB_sum; simp only [Finset.sum_singleton, id_eq] at hA_sum hB_sum
      change A.sum id = AM.sum id + y1 at hA_sum
      change B.sum id = BM.sum id + y2 at hB_sum
      obtain ⟨A0, hA0, hA0s⟩ := hpull AM hAM_sub
      obtain ⟨B0, hB0, hB0s⟩ := hpull BM hBM_sub
      exact absurd (by linarith : 3 * (A0.sum id - B0.sum id) = y2 - y1) (havoid B0 hB0 A0 hA0)
    · exfalso; rw [hAU, hBU] at hmod_eq; simp only [Finset.sum_singleton, Finset.sum_pair (by omega : y1 ≠ y2), id_eq] at hmod_eq; omega
    · exfalso; rw [hAU, hBU] at hmod_eq; simp only [Finset.sum_empty, Finset.sum_singleton, id_eq] at hmod_eq; omega
    · rw [hAU] at hA_sum; rw [hBU] at hB_sum; simp only [Finset.sum_singleton, id_eq] at hA_sum hB_sum
      change A.sum id = AM.sum id + y2 at hA_sum
      change B.sum id = BM.sum id + y1 at hB_sum
      obtain ⟨A0, hA0, hA0s⟩ := hpull AM hAM_sub
      obtain ⟨B0, hB0, hB0s⟩ := hpull BM hBM_sub
      exact absurd (by linarith : 3 * (B0.sum id - A0.sum id) = y2 - y1) (havoid A0 hA0 B0 hB0)
    · rw [hAU, hBU]
    · exfalso; rw [hAU, hBU] at hmod_eq; simp only [Finset.sum_singleton, Finset.sum_pair (by omega : y1 ≠ y2), id_eq] at hmod_eq; omega
    · exfalso; rw [hAU, hBU] at hmod_eq; simp only [Finset.sum_empty, Finset.sum_pair (by omega : y1 ≠ y2), id_eq] at hmod_eq; omega
    · exfalso; rw [hAU, hBU] at hmod_eq; simp only [Finset.sum_singleton, Finset.sum_pair (by omega : y1 ≠ y2), id_eq] at hmod_eq; omega
    · exfalso; rw [hAU, hBU] at hmod_eq; simp only [Finset.sum_singleton, Finset.sum_pair (by omega : y1 ≠ y2), id_eq] at hmod_eq; omega
    · rw [hAU, hBU]
  have hAM_eq_BM : AM = BM := hT3 AM hAM_sub BM hBM_sub (by rw [hAU_eq_BU] at hA_sum; linarith)
  rw [hA_split, hB_split, hAM_eq_BM, hAU_eq_BU]

private lemma odd35_reduction
    (hOdd15 : ∀ O : Finset ℤ, PosOdd O → 15 ≤ O.card →
      ∃ T ⊆ O, T.card = 6 ∧ IsDissoc T)
    (hUnit25 : ∀ U : Finset ℤ, (∀ x ∈ U, 0 < x ∧ x % 2 = 1 ∧ x % 3 ≠ 0) → 25 ≤ U.card →
      ∃ T ⊆ U, T.card = 7 ∧ IsDissoc T)
    (hCommonSpan : ∀ M : Finset ℤ, PosOdd M → 11 ≤ M.card →
      (∃ T ⊆ M, T.card = 6 ∧ IsDissoc T) ∨
      (∃ T ⊆ M, T.card = 5 ∧ IsDissoc T ∧
        ∃ D : Finset ℤ, D.card ≤ 19 ∧
          ∀ A ⊆ T, ∀ B ⊆ T, 0 < A.sum id - B.sum id → (A.sum id - B.sum id) % 2 = 0 →
            A.sum id - B.sum id ∈ D)) :
    ∀ O : Finset ℤ, PosOdd O → 35 ≤ O.card →
      ∃ T ⊆ O, T.card = 7 ∧ IsDissoc T := by
  intro O
  induction hN : O.sum (fun x => x.natAbs) using Nat.strong_induction_on generalizing O with
  | ind N ih =>
    intro hO hcard
    let M := O.filter (fun x => x % 3 = 0)
    let U := O.filter (fun x => x % 3 ≠ 0)
    have hunion : M ∪ U = O := Finset.filter_union_filter_not_eq _ _
    have hdisj : Disjoint M U := Finset.disjoint_filter.mpr (fun _ _ h1 h2 => h2 h1)
    have hsum_card : M.card + U.card = O.card := by
      rw [← Finset.card_union_of_disjoint hdisj, hunion]
    have hM_sub : M ⊆ O := Finset.filter_subset _ _
    have hU_sub : U ⊆ O := Finset.filter_subset _ _
    have hM_div_posodd : PosOdd (M.image (· / 3)) := by
      intro y hy
      obtain ⟨x, hxM, rfl⟩ := Finset.mem_image.mp hy
      have hxO := hO x (hM_sub hxM)
      have hx3 := (Finset.mem_filter.mp hxM).2
      omega
    have hM_div_card : (M.image (· / 3)).card = M.card := by
      refine Finset.card_image_of_injOn (fun x hx y hy hxy => ?_)
      have hx3 := (Finset.mem_filter.mp hx).2
      have hy3 := (Finset.mem_filter.mp hy).2
      omega
    have hM_lift : ∀ T ⊆ M.image (· / 3), T.image (3 * ·) ⊆ M := by
      intro T hT y hy
      obtain ⟨z, hzT, rfl⟩ := Finset.mem_image.mp hy
      obtain ⟨x, hxM, rfl⟩ := Finset.mem_image.mp (hT hzT)
      have hx3 := (Finset.mem_filter.mp hxM).2
      have : 3 * (x / 3) = x := by omega
      rw [this]; exact hxM
    by_cases hU0 : U.card = 0
    · have hMU : M = O := by
        have hUe : U = ∅ := Finset.card_eq_zero.mp hU0
        rw [hUe, Finset.union_empty] at hunion
        exact hunion
      have hne : O.Nonempty := Finset.card_pos.mp (by omega)
      have hO3 : ∀ x ∈ O, x % 3 = 0 := fun x hx => by
        rw [← hMU] at hx; exact (Finset.mem_filter.mp hx).2
      have hlt : (O.image (· / 3)).sum (fun x => x.natAbs) < N := by
        rw [← hN]
        exact sum_natAbs_div_lt 3 (by omega) hne (fun x hx => (hO x hx).1) hO3
      have hO_div_posodd : PosOdd (O.image (· / 3)) := by
        rw [← hMU]; exact hM_div_posodd
      have hO_div_card : 35 ≤ (O.image (· / 3)).card := by
        rw [← hMU, hM_div_card]; omega
      obtain ⟨T, hT_sub, hT_card, hT_dissoc⟩ :=
        ih _ hlt (O.image (· / 3)) rfl hO_div_posodd hO_div_card
      refine ⟨T.image (3 * ·), ?_, ?_, dissoc_scale 3 (by omega) hT_dissoc⟩
      · rw [← hMU]; exact hM_lift T (by rw [hMU]; exact hT_sub)
      · rw [Finset.card_image_of_injective _ (fun x y hxy => by omega), hT_card]
    · by_cases hM15 : 15 ≤ M.card
      · obtain ⟨T, hT_sub, hT_card, hT_dissoc⟩ :=
          hOdd15 (M.image (· / 3)) hM_div_posodd (by omega)
        obtain ⟨u, huU⟩ := Finset.card_pos.mp (by omega : 0 < U.card)
        have hu3 : u % 3 ≠ 0 := (Finset.mem_filter.mp huU).2
        obtain ⟨hdiss, hcard7⟩ := dissoc_add_unit_mod3 hT_dissoc u hu3
        refine ⟨insert u (T.image (3 * ·)), ?_, by omega, hdiss⟩
        intro x hx
        rcases Finset.mem_insert.mp hx with rfl | hxT
        · exact hU_sub huU
        · exact hM_sub (hM_lift T hT_sub hxT)
      · by_cases hM10 : M.card ≤ 10
        · have hU_cond : ∀ x ∈ U, 0 < x ∧ x % 2 = 1 ∧ x % 3 ≠ 0 := fun x hx =>
            ⟨(hO x (hU_sub hx)).1, (hO x (hU_sub hx)).2, (Finset.mem_filter.mp hx).2⟩
          obtain ⟨T, hT_sub, hT_card, hT_dissoc⟩ := hUnit25 U hU_cond (by omega)
          exact ⟨T, Finset.Subset.trans hT_sub hU_sub, hT_card, hT_dissoc⟩
        · have hM11 : 11 ≤ (M.image (· / 3)).card := by omega
          rcases hCommonSpan (M.image (· / 3)) hM_div_posodd hM11 with
            ⟨T, hT_sub, hT_card, hT_dissoc⟩ |
            ⟨T, hT_sub, hT_card, hT_dissoc, D, hD_card, hD_spec⟩
          · obtain ⟨u, huU⟩ := Finset.card_pos.mp (by omega : 0 < U.card)
            have hu3 : u % 3 ≠ 0 := (Finset.mem_filter.mp huU).2
            obtain ⟨hdiss, hcard7⟩ := dissoc_add_unit_mod3 hT_dissoc u hu3
            refine ⟨insert u (T.image (3 * ·)), ?_, by omega, hdiss⟩
            intro x hx
            rcases Finset.mem_insert.mp hx with rfl | hxT
            · exact hU_sub huU
            · exact hM_sub (hM_lift T hT_sub hxT)
          · let orient : ℤ → ℤ := fun x => if x % 3 = 1 then x else -x
            have horient_inj : Set.InjOn orient U := by
              intro x hx y hy hxy
              have hxpos := (hO x (hU_sub hx)).1
              have hypos := (hO y (hU_sub hy)).1
              simp only [orient] at hxy
              split_ifs at hxy <;> omega
            let U' := U.image orient
            have hU'_card : U'.card = U.card := Finset.card_image_of_injOn horient_inj
            have hU'_mod6 : ∀ y ∈ U', y % 6 = 1 := by
              intro y hy
              obtain ⟨x, hxU, rfl⟩ := Finset.mem_image.mp hy
              have hxO := hO x (hU_sub hxU)
              have hx3 := (Finset.mem_filter.mp hxU).2
              simp only [orient]
              split_ifs <;> omega
            have hU'_ne : U'.Nonempty := Finset.card_pos.mp (by omega)
            obtain ⟨y1, hy1_mem, hy1_min⟩ := exists_min_mem U' hU'_ne
            let U_rest := U'.erase y1
            have hU_rest_card : U_rest.card = U'.card - 1 := Finset.card_erase_of_mem hy1_mem
            let diff3 : ℤ → ℤ := fun y => (y - y1) / 3
            have hdiff3_inj : Set.InjOn diff3 U_rest := by
              intro a ha b hb hab
              have ha' : a ∈ U' := (Finset.mem_erase.mp ha).2
              have hb' : b ∈ U' := (Finset.mem_erase.mp hb).2
              have ha6 := hU'_mod6 a ha'
              have hb6 := hU'_mod6 b hb'
              have hy1_6 := hU'_mod6 y1 hy1_mem
              simp only [diff3] at hab
              omega
            have hdiff3_card : (U_rest.image diff3).card = U_rest.card :=
              Finset.card_image_of_injOn hdiff3_inj
            obtain ⟨d, hd_mem, hd_notD⟩ :=
              exists_mem_not_mem_of_card_lt (by omega : D.card < (U_rest.image diff3).card)
            obtain ⟨y2, hy2_rest, rfl⟩ := Finset.mem_image.mp hd_mem
            have hy2_ne : y2 ≠ y1 := (Finset.mem_erase.mp hy2_rest).1
            have hy2_mem : y2 ∈ U' := (Finset.mem_erase.mp hy2_rest).2
            have hy1_lt_y2 : y1 < y2 := lt_of_le_of_ne (hy1_min y2 hy2_mem) hy2_ne.symm
            have hy1_6 : y1 % 6 = 1 := hU'_mod6 y1 hy1_mem
            have hy2_6 : y2 % 6 = 1 := hU'_mod6 y2 hy2_mem
            have havoid : ∀ A ⊆ T, ∀ B ⊆ T, 3 * (B.sum id - A.sum id) ≠ y2 - y1 := by
              intro A hA B hB heq
              have hval : B.sum id - A.sum id = diff3 y2 := by
                simp only [diff3]; omega
              have hpos_d : 0 < B.sum id - A.sum id := by omega
              have heven_d : (B.sum id - A.sum id) % 2 = 0 := by omega
              have hinD : B.sum id - A.sum id ∈ D := hD_spec B hB A hA hpos_d heven_d
              rw [hval] at hinD
              exact hd_notD hinD
            obtain ⟨hS'_diss, hS'_card⟩ :=
              dissoc_add_two_units_mod6 hT_dissoc y1 y2 hy1_6 hy2_6 hy1_lt_y2 havoid
            let S' := (T.image (3 * ·)) ∪ ({y1, y2} : Finset ℤ)
            let toPos : ℤ → ℤ := fun z => if 0 < z then z else -z
            have htoPos_sign : ∀ z ∈ S', toPos z = z ∨ toPos z = -z := by
              intro z _; simp only [toPos]; split_ifs <;> simp
            have htoPos_orient : ∀ x ∈ U, toPos (orient x) = x := by
              intro x hx
              have hxpos := (hO x (hU_sub hx)).1
              simp only [toPos, orient]
              split_ifs <;> omega
            have htoPos_sub : S'.image toPos ⊆ O := by
              intro w hw
              obtain ⟨z, hzS', rfl⟩ := Finset.mem_image.mp hw
              rcases Finset.mem_union.mp hzS' with hzM | hzU
              · have hz_in_M : z ∈ M := hM_lift T hT_sub hzM
                have hz_pos : 0 < z := (hO z (hM_sub hz_in_M)).1
                simp only [toPos, hz_pos, ↓reduceIte]
                exact hM_sub hz_in_M
              · simp only [Finset.mem_insert, Finset.mem_singleton] at hzU
                rcases hzU with rfl | rfl
                · obtain ⟨x, hxU, rfl⟩ := Finset.mem_image.mp hy1_mem
                  rw [htoPos_orient x hxU]; exact hU_sub hxU
                · obtain ⟨x, hxU, rfl⟩ := Finset.mem_image.mp hy2_mem
                  rw [htoPos_orient x hxU]; exact hU_sub hxU
            have htoPos_inj : Set.InjOn toPos S' := by
              intro z1 hz1 z2 hz2 heq
              rcases Finset.mem_union.mp hz1 with h1M | h1U <;>
                rcases Finset.mem_union.mp hz2 with h2M | h2U
              · have hp1 : 0 < z1 := (hO z1 (hM_sub (hM_lift T hT_sub h1M))).1
                have hp2 : 0 < z2 := (hO z2 (hM_sub (hM_lift T hT_sub h2M))).1
                simp only [toPos, hp1, hp2, ↓reduceIte] at heq; exact heq
              · have h1_mod3 : (toPos z1) % 3 = 0 := by
                  obtain ⟨w, _, rfl⟩ := Finset.mem_image.mp h1M
                  simp only [toPos]; split_ifs <;> omega
                have h2_mod3 : (toPos z2) % 3 ≠ 0 := by
                  simp only [Finset.mem_insert, Finset.mem_singleton] at h2U
                  rcases h2U with rfl | rfl <;> (simp only [toPos]; split_ifs <;> omega)
                omega
              · have h2_mod3 : (toPos z2) % 3 = 0 := by
                  obtain ⟨w, _, rfl⟩ := Finset.mem_image.mp h2M
                  simp only [toPos]; split_ifs <;> omega
                have h1_mod3 : (toPos z1) % 3 ≠ 0 := by
                  simp only [Finset.mem_insert, Finset.mem_singleton] at h1U
                  rcases h1U with rfl | rfl <;> (simp only [toPos]; split_ifs <;> omega)
                omega
              · have hz1U' : z1 ∈ U' := by
                  simp only [Finset.mem_insert, Finset.mem_singleton] at h1U
                  rcases h1U with rfl | rfl <;> assumption
                have hz2U' : z2 ∈ U' := by
                  simp only [Finset.mem_insert, Finset.mem_singleton] at h2U
                  rcases h2U with rfl | rfl <;> assumption
                obtain ⟨x1, hx1U, rfl⟩ := Finset.mem_image.mp hz1U'
                obtain ⟨x2, hx2U, rfl⟩ := Finset.mem_image.mp hz2U'
                rw [htoPos_orient x1 hx1U, htoPos_orient x2 hx2U] at heq
                rw [heq]
            refine ⟨S'.image toPos, htoPos_sub, ?_, dissoc_sign_flip hS'_diss toPos htoPos_sign htoPos_inj⟩
            rw [Finset.card_image_of_injOn htoPos_inj]
            change S'.card = T.card + 2 at hS'_card
            omega

private lemma pos_of_odd_and_parity (M_odd M_pos : ℕ) (hM_pos : 46 ≤ M_pos)
    (hgap : M_odd + 21 ≤ M_pos)
    (hOdd : ∀ O : Finset ℤ, PosOdd O → M_odd ≤ O.card →
      ∃ T ⊆ O, T.card = 7 ∧ IsDissoc T)
    (hParity46 : ∀ S : Finset ℤ, (∀ x ∈ S, 0 < x) → 46 ≤ S.card →
      22 ≤ (S.filter (fun x => x % 2 = 0)).card →
      1 ≤ (S.filter (fun x => x % 2 = 1)).card →
      ∃ T ⊆ S, T.card = 7 ∧ IsDissoc T) :
    ∀ S : Finset ℤ, (∀ x ∈ S, 0 < x) → M_pos ≤ S.card →
      ∃ T ⊆ S, T.card = 7 ∧ IsDissoc T := by
  intro S
  induction hN : S.sum (fun x => x.natAbs) using Nat.strong_induction_on generalizing S with
  | ind N ih =>
    intro hS hcard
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
      rw [Finset.disjoint_left]
      intro x hx1 hx2
      have h1 := (Finset.mem_filter.mp hx1).2
      have h2 := (Finset.mem_filter.mp hx2).2
      omega
    have hsum_card : E.card + O.card = S.card := by
      rw [← Finset.card_union_of_disjoint hdisj, hunion]
    by_cases hO0 : O.card = 0
    · have hES : E = S := by
        have hOe : O = ∅ := Finset.card_eq_zero.mp hO0
        rw [hOe, Finset.union_empty] at hunion
        exact hunion
      have hne : S.Nonempty := Finset.card_pos.mp (by omega)
      have hS2 : ∀ x ∈ S, x % 2 = 0 := fun x hx => by
        rw [← hES] at hx; exact (Finset.mem_filter.mp hx).2
      have hlt : (S.image (· / 2)).sum (fun x => x.natAbs) < N := by
        rw [← hN]
        exact sum_natAbs_div_lt 2 (by omega) hne hS hS2
      have hS_div_pos : ∀ y ∈ S.image (· / 2), 0 < y := by
        intro y hy
        obtain ⟨x, hxS, rfl⟩ := Finset.mem_image.mp hy
        have := hS x hxS; have := hS2 x hxS; omega
      have hS_div_card : M_pos ≤ (S.image (· / 2)).card := by
        have hinj : Set.InjOn (fun x : ℤ => x / 2) S := by
          intro x hx y hy hxy
          have hx2 := hS2 x hx
          have hy2 := hS2 y hy
          dsimp only at hxy
          omega
        rw [Finset.card_image_of_injOn hinj]; exact hcard
      obtain ⟨T, hT_sub, hT_card, hT_dissoc⟩ :=
        ih _ hlt (S.image (· / 2)) rfl hS_div_pos hS_div_card
      refine ⟨T.image (2 * ·), ?_, ?_, dissoc_scale 2 (by omega) hT_dissoc⟩
      · intro y hy
        obtain ⟨z, hzT, rfl⟩ := Finset.mem_image.mp hy
        obtain ⟨x, hxS, rfl⟩ := Finset.mem_image.mp (hT_sub hzT)
        have := hS2 x hxS
        have : 2 * (x / 2) = x := by omega
        rw [this]; exact hxS
      · rw [Finset.card_image_of_injective _ (fun x y hxy => by omega), hT_card]
    · by_cases hO_hi : M_odd ≤ O.card
      · have hO_posodd : PosOdd O := fun x hx =>
          ⟨hS x (Finset.filter_subset _ _ hx), (Finset.mem_filter.mp hx).2⟩
        obtain ⟨T, hT_sub, hT_card, hT_dissoc⟩ := hOdd O hO_posodd hO_hi
        exact ⟨T, Finset.Subset.trans hT_sub (Finset.filter_subset _ _), hT_card, hT_dissoc⟩
      · exact hParity46 S hS (by omega) (by change 22 ≤ E.card; omega) (by change 1 ≤ O.card; omega)

private lemma int_of_pos (M_pos : ℕ)
    (hPos : ∀ S : Finset ℤ, (∀ x ∈ S, 0 < x) → M_pos ≤ S.card →
      ∃ T ⊆ S, T.card = 7 ∧ IsDissoc T) :
    ∀ S : Finset ℤ, 2 * M_pos ≤ S.card →
      ∃ T ⊆ S, T.card = 7 ∧ IsDissoc T := by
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
      simp only [Finset.mem_singleton]
      exact (Finset.mem_filter.mp hx).2
    exact le_trans (Finset.card_le_card hZ_sub) (by simp)
  have hcard_le : S.card ≤ P.card + N.card + Z.card := by
    have h1 := Finset.card_le_card hsub
    have h2 := Finset.card_union_le P (N ∪ Z)
    have h3 := Finset.card_union_le N Z
    omega
  by_cases hP : M_pos ≤ P.card
  · obtain ⟨T, hT_sub, hT_card, hT_dissoc⟩ :=
      hPos P (fun x hx => (Finset.mem_filter.mp hx).2) hP
    exact ⟨T, Finset.Subset.trans hT_sub (Finset.filter_subset _ _), hT_card, hT_dissoc⟩
  · have hN_card : M_pos ≤ N.card := by omega
    let N' := N.image (fun x => -x)
    have hN'_pos : ∀ x ∈ N', 0 < x := by
      intro x hx
      obtain ⟨y, hyN, rfl⟩ := Finset.mem_image.mp hx
      have := (Finset.mem_filter.mp hyN).2; omega
    have hN'_card : N'.card = N.card :=
      Finset.card_image_of_injective _ (fun x y hxy => by omega)
    obtain ⟨T, hT_sub, hT_card, hT_dissoc⟩ := hPos N' hN'_pos (by omega)
    refine ⟨T.image (fun x => -x), ?_, ?_, dissoc_neg hT_dissoc⟩
    · intro x hx
      obtain ⟨y, hyT, rfl⟩ := Finset.mem_image.mp hx
      obtain ⟨z, hzN, rfl⟩ := Finset.mem_image.mp (hT_sub hyT)
      simpa using Finset.filter_subset _ _ hzN
    · rw [Finset.card_image_of_injective _ (fun x y hxy => by omega), hT_card]

theorem main :
    ((∀ O : Finset ℤ, (∀ x ∈ O, 0 < x ∧ x % 2 = 1) → 15 ≤ O.card →
        ∃ T ⊆ O, T.card = 6 ∧ (∀ A ⊆ T, ∀ B ⊆ T, A.sum id = B.sum id → A = B)) →
     (∀ U : Finset ℤ, (∀ x ∈ U, 0 < x ∧ x % 2 = 1 ∧ x % 3 ≠ 0) → 25 ≤ U.card →
        ∃ T ⊆ U, T.card = 7 ∧ (∀ A ⊆ T, ∀ B ⊆ T, A.sum id = B.sum id → A = B)) →
     (∀ M : Finset ℤ, (∀ x ∈ M, 0 < x ∧ x % 2 = 1) → 11 ≤ M.card →
        (∃ T ⊆ M, T.card = 6 ∧ (∀ A ⊆ T, ∀ B ⊆ T, A.sum id = B.sum id → A = B)) ∨
        (∃ T ⊆ M, T.card = 5 ∧ (∀ A ⊆ T, ∀ B ⊆ T, A.sum id = B.sum id → A = B) ∧
          ∃ D : Finset ℤ, D.card ≤ 19 ∧
            ∀ A ⊆ T, ∀ B ⊆ T, 0 < A.sum id - B.sum id → (A.sum id - B.sum id) % 2 = 0 →
              A.sum id - B.sum id ∈ D)) →
     ∀ O : Finset ℤ, (∀ x ∈ O, 0 < x ∧ x % 2 = 1) → 35 ≤ O.card →
        ∃ T ⊆ O, T.card = 7 ∧ (∀ A ⊆ T, ∀ B ⊆ T, A.sum id = B.sum id → A = B)) ∧
    ((∀ O : Finset ℤ, (∀ x ∈ O, 0 < x ∧ x % 2 = 1) → 35 ≤ O.card →
        ∃ T ⊆ O, T.card = 7 ∧ (∀ A ⊆ T, ∀ B ⊆ T, A.sum id = B.sum id → A = B)) →
     (∀ S : Finset ℤ, (∀ x ∈ S, 0 < x) → 46 ≤ S.card →
        22 ≤ (S.filter (fun x => x % 2 = 0)).card →
        1 ≤ (S.filter (fun x => x % 2 = 1)).card →
        ∃ T ⊆ S, T.card = 7 ∧ (∀ A ⊆ T, ∀ B ⊆ T, A.sum id = B.sum id → A = B)) →
     (∀ S : Finset ℤ, (∀ x ∈ S, 0 < x) → 56 ≤ S.card →
        ∃ T ⊆ S, T.card = 7 ∧ (∀ A ⊆ T, ∀ B ⊆ T, A.sum id = B.sum id → A = B)) ∧
     (∀ S : Finset ℤ, 112 ≤ S.card →
        ∃ T ⊆ S, T.card = 7 ∧ (∀ A ⊆ T, ∀ B ⊆ T, A.sum id = B.sum id → A = B))) ∧
    ((∀ O : Finset ℤ, (∀ x ∈ O, 0 < x ∧ x % 2 = 1) → 31 ≤ O.card →
        ∃ T ⊆ O, T.card = 7 ∧ (∀ A ⊆ T, ∀ B ⊆ T, A.sum id = B.sum id → A = B)) →
     (∀ S : Finset ℤ, (∀ x ∈ S, 0 < x) → 46 ≤ S.card →
        22 ≤ (S.filter (fun x => x % 2 = 0)).card →
        1 ≤ (S.filter (fun x => x % 2 = 1)).card →
        ∃ T ⊆ S, T.card = 7 ∧ (∀ A ⊆ T, ∀ B ⊆ T, A.sum id = B.sum id → A = B)) →
     (∀ S : Finset ℤ, (∀ x ∈ S, 0 < x) → 52 ≤ S.card →
        ∃ T ⊆ S, T.card = 7 ∧ (∀ A ⊆ T, ∀ B ⊆ T, A.sum id = B.sum id → A = B)) ∧
     (∀ S : Finset ℤ, 104 ≤ S.card →
        ∃ T ⊆ S, T.card = 7 ∧ (∀ A ⊆ T, ∀ B ⊆ T, A.sum id = B.sum id → A = B))) := by
  refine ⟨?_, ?_, ?_⟩
  · intro hOdd15 hUnit25 hCommonSpan
    exact odd35_reduction hOdd15 hUnit25 hCommonSpan
  · intro hOdd35 hParity46
    have hPos56 := pos_of_odd_and_parity 35 56 (by omega) (by omega) hOdd35 hParity46
    exact ⟨hPos56, int_of_pos 56 hPos56⟩
  · intro hOdd31 hParity46
    have hPos52 := pos_of_odd_and_parity 31 52 (by omega) (by omega) hOdd31 hParity46
    exact ⟨hPos52, int_of_pos 52 hPos52⟩

end Odd35Pos56Real112Bridge
