import Mathlib.Data.Finset.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic

namespace Unit25AffineBridge

/-!
# Pure-Kernel Affine-Dissociated Thresholds & Coprime-to-3 Orientation Bridge (`Unit25`)

This standalone pure-kernel Lean 4 module formalizes the exact affine-dissociated
(`AF`) algebraic engine and the coprime-to-3 orientation reduction used in the
`Odd35` / `Odd37` / `f(116) >= 7` proof on Erdős Problem #963:

1. **Affine Parity-Extension Lemma (`af_parity_extension`)**:
   If `E : Finset ℤ` is affine-dissociated (all equal-cardinality subsets have distinct
   sums) and all elements of `E` have the same parity `r ∈ {0, 1}`, then inserting any
   `y : ℤ` of the opposite parity (`y % 2 ≠ r`) preserves affine-dissociation.
2. **General Affine-Dissociated Threshold (`af_general_threshold`)**:
   For every `k ≥ 3` and every `S : Finset ℤ` with `2 ^ (k - 2) + 1 ≤ S.card`,
   there exists `T ⊆ S` with `T.card = k` that is affine-dissociated
   (yielding `AF3` at 3, `AF4` at 5, `AF5` at 9, `AF6` at 17, `AF7` at 33).
3. **Exact `6z + 1` Dissociation Criterion (`af7_avoid_neg1_gives_dissoc`)**:
   If `T : Finset ℤ` has `T.card = 7`, is affine-dissociated, and avoids 6-sum `-1`
   (`∀ x ∈ T, (T.erase x).sum id ≠ -1`), then `T.image (fun z => 6 * z + 1)` is
   a dissociated 7-element set.
4. **Parametric Coprime-to-3 (`Unit_N`) Orientation Bridge (`unit_coprime3_af7_bridge`)**:
   For every `N : ℕ`, if every `Z : Finset ℤ` with `N ≤ Z.card` contains an
   affine-dissociated 7-subset avoiding 6-sum `-1`, then every `U : Finset ℤ` of
   positive odd integers coprime to 3 with `N ≤ U.card` contains a dissociated 7-subset
   (in particular `AF7_avoid_neg1(25) → Unit25`).
-/

private def IsDissoc (T : Finset ℤ) : Prop :=
  ∀ A ⊆ T, ∀ B ⊆ T, A.sum id = B.sum id → A = B

private def IsAF (S : Finset ℤ) : Prop :=
  ∀ A ⊆ S, ∀ B ⊆ S, A.card = B.card → A.sum id = B.sum id → A = B

private lemma card_sdiff_add_card {S A : Finset ℤ} (hA : A ⊆ S) :
    (S \ A).card + A.card = S.card := by
  rw [← Finset.card_union_of_disjoint Finset.sdiff_disjoint, Finset.sdiff_union_of_subset hA]

private lemma sum_sdiff_add_sum {S A : Finset ℤ} (hA : A ⊆ S) :
    (S \ A).sum id + A.sum id = S.sum id := by
  rw [← Finset.sum_union Finset.sdiff_disjoint, Finset.sdiff_union_of_subset hA]

private lemma af_card_le_three {S : Finset ℤ} (hS : S.card ≤ 3) : IsAF S := by
  intro A hA B hB hcard hsum
  have hle : A.card ≤ 3 := le_trans (Finset.card_le_card hA) hS
  have hcases : A.card = 0 ∨ A.card = 1 ∨ A.card = 2 ∨ A.card = 3 := by omega
  rcases hcases with h0 | h1 | h2 | h3
  · have hA0 : A = ∅ := Finset.card_eq_zero.mp h0
    have hB0 : B = ∅ := Finset.card_eq_zero.mp (by omega)
    rw [hA0, hB0]
  · obtain ⟨a, rfl⟩ := Finset.card_eq_one.mp h1
    obtain ⟨b, rfl⟩ := Finset.card_eq_one.mp (by omega : B.card = 1)
    simp only [Finset.sum_singleton, id_eq] at hsum
    rw [hsum]
  · by_cases hS2 : S.card ≤ 2
    · have hAS : A = S := Finset.eq_of_subset_of_card_le hA (by omega)
      have hBS : B = S := Finset.eq_of_subset_of_card_le hB (by omega)
      rw [hAS, hBS]
    · have hS3 : S.card = 3 := by omega
      have hca := card_sdiff_add_card hA
      have hcb := card_sdiff_add_card hB
      have hcA : (S \ A).card = 1 := by omega
      have hcB : (S \ B).card = 1 := by omega
      have hsumA := sum_sdiff_add_sum hA
      have hsumB := sum_sdiff_add_sum hB
      have hcomp_sum : (S \ A).sum id = (S \ B).sum id := by omega
      obtain ⟨a, ha⟩ := Finset.card_eq_one.mp hcA
      obtain ⟨b, hb⟩ := Finset.card_eq_one.mp hcB
      rw [ha, hb, Finset.sum_singleton, Finset.sum_singleton, id_eq, id_eq] at hcomp_sum
      have hcomp_eq : S \ A = S \ B := by rw [ha, hb, hcomp_sum]
      rw [← Finset.sdiff_sdiff_eq_self hA, ← Finset.sdiff_sdiff_eq_self hB, hcomp_eq]
  · have hAS : A = S := Finset.eq_of_subset_of_card_le hA (by omega)
    have hBS : B = S := Finset.eq_of_subset_of_card_le hB (by omega)
    rw [hAS, hBS]

private lemma sum_image_affine {A : Finset ℤ} {a b : ℤ} (ha : a ≠ 0) :
    (A.image (fun x => a * x + b)).sum id = a * A.sum id + (A.card : ℤ) * b := by
  have hinj : Set.InjOn (fun x : ℤ => a * x + b) (A : Set ℤ) := by
    intro x _ y _ hxy
    dsimp only at hxy
    have h1 : a * x = a * y := by omega
    exact mul_left_cancel₀ ha h1
  rw [Finset.sum_image hinj]
  simp only [id_eq]
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul]

private lemma af_affine_map {S : Finset ℤ} {a b : ℤ} (ha : a ≠ 0) (hS : IsAF S) :
    IsAF (S.image (fun x => a * x + b)) := by
  set f : ℤ → ℤ := fun x => a * x + b
  have hfinj : Function.Injective f := by
    intro x y hxy
    have h1 : a * x = a * y := by dsimp [f] at hxy; omega
    exact mul_left_cancel₀ ha h1
  intro A' hA' B' hB' hcard hsum
  let A := S.filter (fun x => f x ∈ A')
  let B := S.filter (fun x => f x ∈ B')
  have hAS : A ⊆ S := Finset.filter_subset _ _
  have hBS : B ⊆ S := Finset.filter_subset _ _
  have hAimg : A.image f = A' := by
    ext y
    simp only [Finset.mem_image, A, Finset.mem_filter]
    constructor
    · rintro ⟨x, ⟨_, hfx⟩, rfl⟩; exact hfx
    · intro hy
      obtain ⟨x, hxS, rfl⟩ := Finset.mem_image.mp (hA' hy)
      exact ⟨x, ⟨hxS, hy⟩, rfl⟩
  have hBimg : B.image f = B' := by
    ext y
    simp only [Finset.mem_image, B, Finset.mem_filter]
    constructor
    · rintro ⟨x, ⟨_, hfx⟩, rfl⟩; exact hfx
    · intro hy
      obtain ⟨x, hxS, rfl⟩ := Finset.mem_image.mp (hB' hy)
      exact ⟨x, ⟨hxS, hy⟩, rfl⟩
  have hcardA : A'.card = A.card := by
    rw [← hAimg, Finset.card_image_of_injective _ hfinj]
  have hcardB : B'.card = B.card := by
    rw [← hBimg, Finset.card_image_of_injective _ hfinj]
  have hcardAB : A.card = B.card := by omega
  have hsumA : A'.sum id = a * A.sum id + (A.card : ℤ) * b := by
    rw [← hAimg]; exact sum_image_affine ha
  have hsumB : B'.sum id = a * B.sum id + (B.card : ℤ) * b := by
    rw [← hBimg]; exact sum_image_affine ha
  have hmul : a * A.sum id = a * B.sum id := by
    rw [hsumA, hsumB, hcardAB] at hsum; omega
  have hsumAB : A.sum id = B.sum id := mul_left_cancel₀ ha hmul
  have hAB : A = B := hS A hAS B hBS hcardAB hsumAB
  rw [← hAimg, ← hBimg, hAB]

private lemma sum_mod2_const {A : Finset ℤ} {r : ℤ} (hr : r = 0 ∨ r = 1)
    (hA : ∀ x ∈ A, x % 2 = r) :
    A.sum id % 2 = ((A.card : ℤ) * r) % 2 := by
  induction A using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have hsum_ins : (insert a s).sum id = a + s.sum id := Finset.sum_insert ha
    rw [hsum_ins, Finset.card_insert_of_notMem ha]
    have ha_mod : a % 2 = r := hA a (Finset.mem_insert_self a s)
    have hs_mod : s.sum id % 2 = ((s.card : ℤ) * r) % 2 :=
      ih (fun x hx => hA x (Finset.mem_insert_of_mem hx))
    simp only [Nat.cast_add, Nat.cast_one]
    rcases hr with rfl | rfl <;> omega

private lemma af_parity_extension {E : Finset ℤ} {r y : ℤ} (hE : IsAF E)
    (hr : r = 0 ∨ r = 1) (hEm : ∀ x ∈ E, x % 2 = r) (hy : y % 2 ≠ r) :
    IsAF (insert y E) := by
  intro A hA B hB hcard hsum
  by_cases hyA : y ∈ A <;> by_cases hyB : y ∈ B
  · have hAe : A.erase y ⊆ E := by
      intro x hx
      have hxA := Finset.mem_of_mem_erase hx
      have hxy := Finset.ne_of_mem_erase hx
      rcases Finset.mem_insert.mp (hA hxA) with rfl | hxE
      · exact (hxy rfl).elim
      · exact hxE
    have hBe : B.erase y ⊆ E := by
      intro x hx
      have hxB := Finset.mem_of_mem_erase hx
      have hxy := Finset.ne_of_mem_erase hx
      rcases Finset.mem_insert.mp (hB hxB) with rfl | hxE
      · exact (hxy rfl).elim
      · exact hxE
    have hc : (A.erase y).card = (B.erase y).card := by
      rw [Finset.card_erase_of_mem hyA, Finset.card_erase_of_mem hyB, hcard]
    have hs : (A.erase y).sum id = (B.erase y).sum id := by
      have h1 : y + (A.erase y).sum id = A.sum id := Finset.add_sum_erase A id hyA
      have h2 : y + (B.erase y).sum id = B.sum id := Finset.add_sum_erase B id hyB
      omega
    have heq := hE (A.erase y) hAe (B.erase y) hBe hc hs
    rw [← Finset.insert_erase hyA, ← Finset.insert_erase hyB, heq]
  · exfalso
    have hAe : A.erase y ⊆ E := by
      intro x hx
      have hxA := Finset.mem_of_mem_erase hx
      have hxy := Finset.ne_of_mem_erase hx
      rcases Finset.mem_insert.mp (hA hxA) with rfl | hxE
      · exact (hxy rfl).elim
      · exact hxE
    have hBe : B ⊆ E := by
      intro x hx
      rcases Finset.mem_insert.mp (hB hx) with rfl | hxE
      · exact (hyB hx).elim
      · exact hxE
    have h1 : y + (A.erase y).sum id = A.sum id := Finset.add_sum_erase A id hyA
    have hmodA : (A.erase y).sum id % 2 = (((A.erase y).card : ℤ) * r) % 2 :=
      sum_mod2_const hr (fun x hx => hEm x (hAe hx))
    have hmodB : B.sum id % 2 = ((B.card : ℤ) * r) % 2 :=
      sum_mod2_const hr (fun x hx => hEm x (hBe hx))
    have hcA : (A.erase y).card + 1 = A.card := by
      have hpos : 0 < A.card := Finset.card_pos.mpr ⟨y, hyA⟩
      rw [Finset.card_erase_of_mem hyA]; omega
    rcases hr with rfl | rfl <;> omega
  · exfalso
    have hBe : B.erase y ⊆ E := by
      intro x hx
      have hxB := Finset.mem_of_mem_erase hx
      have hxy := Finset.ne_of_mem_erase hx
      rcases Finset.mem_insert.mp (hB hxB) with rfl | hxE
      · exact (hxy rfl).elim
      · exact hxE
    have hAe : A ⊆ E := by
      intro x hx
      rcases Finset.mem_insert.mp (hA hx) with rfl | hxE
      · exact (hyA hx).elim
      · exact hxE
    have h2 : y + (B.erase y).sum id = B.sum id := Finset.add_sum_erase B id hyB
    have hmodA : A.sum id % 2 = ((A.card : ℤ) * r) % 2 :=
      sum_mod2_const hr (fun x hx => hEm x (hAe hx))
    have hmodB : (B.erase y).sum id % 2 = (((B.erase y).card : ℤ) * r) % 2 :=
      sum_mod2_const hr (fun x hx => hEm x (hBe hx))
    have hcB : (B.erase y).card + 1 = B.card := by
      have hpos : 0 < B.card := Finset.card_pos.mpr ⟨y, hyB⟩
      rw [Finset.card_erase_of_mem hyB]; omega
    rcases hr with rfl | rfl <;> omega
  · have hAe : A ⊆ E := by
      intro x hx
      rcases Finset.mem_insert.mp (hA hx) with rfl | hxE
      · exact (hyA hx).elim
      · exact hxE
    have hBe : B ⊆ E := by
      intro x hx
      rcases Finset.mem_insert.mp (hB hx) with rfl | hxE
      · exact (hyB hx).elim
      · exact hxE
    exact hE A hAe B hBe hcard hsum

private lemma exists_natAbs_bound (S : Finset ℤ) :
    ∃ M : ℕ, ∀ x ∈ S, x.natAbs ≤ M := by
  induction S using Finset.induction_on with
  | empty => exact ⟨0, fun _ h => (Finset.notMem_empty _ h).elim⟩
  | @insert a s _ ih =>
    obtain ⟨M, hM⟩ := ih
    refine ⟨max M a.natAbs, fun x hx => ?_⟩
    rcases Finset.mem_insert.mp hx with rfl | hxs
    · exact le_max_right M _
    · exact le_trans (hM x hxs) (le_max_left M a.natAbs)

private lemma af_step_diam {k : ℕ}
    (ih : ∀ S : Finset ℤ, 2 ^ (k - 2) + 1 ≤ S.card → ∃ T ⊆ S, T.card = k ∧ IsAF T)
    (hk : 3 ≤ k) :
    ∀ d : ℕ, ∀ S : Finset ℤ, 2 ^ (k - 1) + 1 ≤ S.card →
      (∀ x ∈ S, ∀ y ∈ S, (x - y).natAbs ≤ d) →
      ∃ T ⊆ S, T.card = k + 1 ∧ IsAF T := by
  intro d
  induction d using Nat.strong_induction_on with
  | ind d ihd =>
    intro S hcard hdiam
    have hpow : 2 ^ (k - 1) = 2 * 2 ^ (k - 2) := by
      have h1 : k - 1 = (k - 2) + 1 := by omega
      rw [h1, pow_succ, mul_comm]
    let S0 := S.filter (fun x => x % 2 = 0)
    let S1 := S.filter (fun x => x % 2 = 1)
    have hdisj : Disjoint S0 S1 := by
      rw [Finset.disjoint_left]
      intro x hx0 hx1
      have h0 := (Finset.mem_filter.mp hx0).2
      have h1 := (Finset.mem_filter.mp hx1).2
      omega
    have hunion : S0 ∪ S1 = S := by
      ext x
      simp only [Finset.mem_union, S0, S1, Finset.mem_filter]
      constructor
      · rintro (⟨hx, _⟩ | ⟨hx, _⟩) <;> exact hx
      · intro hx
        have hmod : x % 2 = 0 ∨ x % 2 = 1 := by omega
        rcases hmod with h0 | h1
        · exact Or.inl ⟨hx, h0⟩
        · exact Or.inr ⟨hx, h1⟩
    have hsumcard : S0.card + S1.card = S.card := by
      rw [← Finset.card_union_of_disjoint hdisj, hunion]
    by_cases h0ne : S0.Nonempty
    · by_cases h1ne : S1.Nonempty
      · by_cases h0big : 2 ^ (k - 2) + 1 ≤ S0.card
        · obtain ⟨E, hES0, hEc, hEaf⟩ := ih S0 h0big
          obtain ⟨y, hy1⟩ := h1ne
          have hyS : y ∈ S := (Finset.mem_filter.mp hy1).1
          have hy_mod : y % 2 = 1 := (Finset.mem_filter.mp hy1).2
          have hEm : ∀ x ∈ E, x % 2 = 0 := fun x hx => (Finset.mem_filter.mp (hES0 hx)).2
          have hyE : y ∉ E := fun h => by have := hEm y h; omega
          refine ⟨insert y E, ?_, ?_, ?_⟩
          · intro x hx
            rcases Finset.mem_insert.mp hx with rfl | hxE
            · exact hyS
            · exact (Finset.mem_filter.mp (hES0 hxE)).1
          · rw [Finset.card_insert_of_notMem hyE, hEc]
          · exact af_parity_extension hEaf (Or.inl rfl) hEm (by omega)
        · have h1big : 2 ^ (k - 2) + 1 ≤ S1.card := by omega
          obtain ⟨E, hES1, hEc, hEaf⟩ := ih S1 h1big
          obtain ⟨y, hy0⟩ := h0ne
          have hyS : y ∈ S := (Finset.mem_filter.mp hy0).1
          have hy_mod : y % 2 = 0 := (Finset.mem_filter.mp hy0).2
          have hEm : ∀ x ∈ E, x % 2 = 1 := fun x hx => (Finset.mem_filter.mp (hES1 hx)).2
          have hyE : y ∉ E := fun h => by have := hEm y h; omega
          refine ⟨insert y E, ?_, ?_, ?_⟩
          · intro x hx
            rcases Finset.mem_insert.mp hx with rfl | hxE
            · exact hyS
            · exact (Finset.mem_filter.mp (hES1 hxE)).1
          · rw [Finset.card_insert_of_notMem hyE, hEc]
          · exact af_parity_extension hEaf (Or.inr rfl) hEm (by omega)
      · have hS1e : S1 = ∅ := Finset.not_nonempty_iff_eq_empty.mp h1ne
        have hS0eq : S0 = S := by rw [← hunion, hS1e, Finset.union_empty]
        have heven : ∀ x ∈ S, x % 2 = 0 := by
          intro x hx
          rw [← hS0eq] at hx
          exact (Finset.mem_filter.mp hx).2
        have hScard2 : 2 ≤ S.card := by
          have h1 : 1 ≤ 2 ^ (k - 1) := Nat.one_le_pow _ _ (by omega)
          omega
        obtain ⟨x0, hx0, y0, hy0, hne⟩ := Finset.one_lt_card.mp (by omega : 1 < S.card)
        have hd_pos : 0 < d := by
          have h1 := hdiam x0 hx0 y0 hy0
          have h2 : 0 < (x0 - y0).natAbs := Int.natAbs_pos.mpr (sub_ne_zero.mpr hne)
          omega
        let S' := S.image (fun x => x / 2)
        have hinj : Set.InjOn (fun x : ℤ => x / 2) (S : Set ℤ) := by
          intro x hx y hy hxy
          dsimp only at hxy
          have hx0 := heven x hx
          have hy0 := heven y hy
          omega
        have hS'card : S'.card = S.card := Finset.card_image_of_injOn hinj
        have hS'diam : ∀ x' ∈ S', ∀ y' ∈ S', (x' - y').natAbs ≤ d / 2 := by
          intro x' hx' y' hy'
          obtain ⟨x, hxS, rfl⟩ := Finset.mem_image.mp hx'
          obtain ⟨y, hyS, rfl⟩ := Finset.mem_image.mp hy'
          have hxm := heven x hxS
          have hym := heven y hyS
          have hxy := hdiam x hxS y hyS
          have h2 : 2 * (x / 2 - y / 2) = x - y := by omega
          have h3 : 2 * (x / 2 - y / 2).natAbs = (x - y).natAbs := by
            have := congrArg Int.natAbs h2
            simpa [Int.natAbs_mul] using this
          omega
        obtain ⟨T', hT'S', hT'c, hT'af⟩ := ihd (d / 2) (by omega) S' (by omega) hS'diam
        refine ⟨T'.image (fun z => 2 * z + 0), ?_, ?_, af_affine_map (by omega) hT'af⟩
        · intro x hx
          obtain ⟨z, hzT', rfl⟩ := Finset.mem_image.mp hx
          obtain ⟨w, hwS, rfl⟩ := Finset.mem_image.mp (hT'S' hzT')
          have hwm := heven w hwS
          have heq : 2 * (w / 2) + 0 = w := by omega
          rw [heq]; exact hwS
        · rw [Finset.card_image_of_injective _ (fun a b h => by omega), hT'c]
    · have hS0e : S0 = ∅ := Finset.not_nonempty_iff_eq_empty.mp h0ne
      have hS1eq : S1 = S := by rw [← hunion, hS0e, Finset.empty_union]
      have hodd : ∀ x ∈ S, x % 2 = 1 := by
        intro x hx
        rw [← hS1eq] at hx
        exact (Finset.mem_filter.mp hx).2
      have hScard2 : 2 ≤ S.card := by
        have h1 : 1 ≤ 2 ^ (k - 1) := Nat.one_le_pow _ _ (by omega)
        omega
      obtain ⟨x0, hx0, y0, hy0, hne⟩ := Finset.one_lt_card.mp (by omega : 1 < S.card)
      have hd_pos : 0 < d := by
        have h1 := hdiam x0 hx0 y0 hy0
        have h2 : 0 < (x0 - y0).natAbs := Int.natAbs_pos.mpr (sub_ne_zero.mpr hne)
        omega
      let S' := S.image (fun x => (x - 1) / 2)
      have hinj : Set.InjOn (fun x : ℤ => (x - 1) / 2) (S : Set ℤ) := by
        intro x hx y hy hxy
        dsimp only at hxy
        have hx1 := hodd x hx
        have hy1 := hodd y hy
        omega
      have hS'card : S'.card = S.card := Finset.card_image_of_injOn hinj
      have hS'diam : ∀ x' ∈ S', ∀ y' ∈ S', (x' - y').natAbs ≤ d / 2 := by
        intro x' hx' y' hy'
        obtain ⟨x, hxS, rfl⟩ := Finset.mem_image.mp hx'
        obtain ⟨y, hyS, rfl⟩ := Finset.mem_image.mp hy'
        have hxm := hodd x hxS
        have hym := hodd y hyS
        have hxy := hdiam x hxS y hyS
        have h2 : 2 * ((x - 1) / 2 - (y - 1) / 2) = x - y := by omega
        have h3 : 2 * ((x - 1) / 2 - (y - 1) / 2).natAbs = (x - y).natAbs := by
          have := congrArg Int.natAbs h2
          simpa [Int.natAbs_mul] using this
        omega
      obtain ⟨T', hT'S', hT'c, hT'af⟩ := ihd (d / 2) (by omega) S' (by omega) hS'diam
      refine ⟨T'.image (fun z => 2 * z + 1), ?_, ?_, af_affine_map (by omega) hT'af⟩
      · intro x hx
        obtain ⟨z, hzT', rfl⟩ := Finset.mem_image.mp hx
        obtain ⟨w, hwS, rfl⟩ := Finset.mem_image.mp (hT'S' hzT')
        have hwm := hodd w hwS
        have heq : 2 * ((w - 1) / 2) + 1 = w := by omega
        rw [heq]; exact hwS
      · rw [Finset.card_image_of_injective _ (fun a b h => by omega), hT'c]

private lemma af_general_threshold :
    ∀ k : ℕ, 3 ≤ k → ∀ S : Finset ℤ, 2 ^ (k - 2) + 1 ≤ S.card →
      ∃ T ⊆ S, T.card = k ∧ IsAF T := by
  intro k hk
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 3 := ⟨k - 3, by omega⟩
  induction m with
  | zero =>
    intro S hS
    have h3 : 3 ≤ S.card := by simp at hS; omega
    obtain ⟨T, hTS, hTc⟩ := Finset.exists_subset_card_eq h3
    exact ⟨T, hTS, hTc, af_card_le_three (by omega)⟩
  | succ m ih =>
    intro S hS
    obtain ⟨M, hM⟩ := exists_natAbs_bound S
    have hdiam : ∀ x ∈ S, ∀ y ∈ S, (x - y).natAbs ≤ 2 * M := by
      intro x hx y hy
      have hxle := hM x hx
      have hyle := hM y hy
      omega
    have hih : ∀ S' : Finset ℤ, 2 ^ ((m + 3) - 2) + 1 ≤ S'.card →
        ∃ T ⊆ S', T.card = m + 3 ∧ IsAF T := by
      intro S' hS'
      exact ih (by omega) S' hS'
    have hS' : 2 ^ ((m + 3) - 1) + 1 ≤ S.card := by
      have : (m + 1 + 3) - 2 = (m + 3) - 1 := by omega
      rw [← this]; exact hS
    exact af_step_diam hih (by omega) (2 * M) S hS' hdiam

private lemma af7_avoid_neg1_gives_dissoc {T : Finset ℤ}
    (hcard : T.card = 7) (haf : IsAF T)
    (havoid : ∀ x ∈ T, (T.erase x).sum id ≠ -1) :
    (T.image (fun z => 6 * z + 1)).card = 7 ∧ IsDissoc (T.image (fun z => 6 * z + 1)) := by
  set f : ℤ → ℤ := fun z => 6 * z + 1
  have hfinj : Function.Injective f := fun a b h => by dsimp [f] at h; omega
  refine ⟨by rw [Finset.card_image_of_injective _ hfinj, hcard], ?_⟩
  intro A' hA' B' hB' hsum
  let A := T.filter (fun z => f z ∈ A')
  let B := T.filter (fun z => f z ∈ B')
  have hAT : A ⊆ T := Finset.filter_subset _ _
  have hBT : B ⊆ T := Finset.filter_subset _ _
  have hAimg : A.image f = A' := by
    ext y
    simp only [Finset.mem_image, A, Finset.mem_filter]
    constructor
    · rintro ⟨z, ⟨_, hfz⟩, rfl⟩; exact hfz
    · intro hy
      obtain ⟨z, hzT, rfl⟩ := Finset.mem_image.mp (hA' hy)
      exact ⟨z, ⟨hzT, hy⟩, rfl⟩
  have hBimg : B.image f = B' := by
    ext y
    simp only [Finset.mem_image, B, Finset.mem_filter]
    constructor
    · rintro ⟨z, ⟨_, hfz⟩, rfl⟩; exact hfz
    · intro hy
      obtain ⟨z, hzT, rfl⟩ := Finset.mem_image.mp (hB' hy)
      exact ⟨z, ⟨hzT, hy⟩, rfl⟩
  have hsumA : A'.sum id = 6 * A.sum id + (A.card : ℤ) * 1 := by
    rw [← hAimg]; exact sum_image_affine (by omega)
  have hsumB : B'.sum id = 6 * B.sum id + (B.card : ℤ) * 1 := by
    rw [← hBimg]; exact sum_image_affine (by omega)
  have heq : 6 * A.sum id + (A.card : ℤ) = 6 * B.sum id + (B.card : ℤ) := by
    rw [hsumA, hsumB] at hsum; omega
  have hAc : A.card ≤ 7 := by have := Finset.card_le_card hAT; omega
  have hBc : B.card ≤ 7 := by have := Finset.card_le_card hBT; omega
  have hcases : A.card = B.card ∨ (A.card = 6 ∧ B.card = 0) ∨ (A.card = 0 ∧ B.card = 6) ∨
      (A.card = 7 ∧ B.card = 1) ∨ (A.card = 1 ∧ B.card = 7) := by omega
  rcases hcases with hcb | ⟨h6, h0⟩ | ⟨h0, h6⟩ | ⟨h7, h1⟩ | ⟨h1, h7⟩
  · have hs : A.sum id = B.sum id := by omega
    have hAB : A = B := haf A hAT B hBT hcb hs
    rw [← hAimg, ← hBimg, hAB]
  · exfalso
    have hBe : B = ∅ := Finset.card_eq_zero.mp h0
    have hBs : B.sum id = 0 := by rw [hBe]; simp
    have hAsum : A.sum id = -1 := by omega
    have hca := card_sdiff_add_card hAT
    have hcomp : (T \ A).card = 1 := by omega
    obtain ⟨x, hx⟩ := Finset.card_eq_one.mp hcomp
    have hxT : x ∈ T := by
      have : x ∈ T \ A := by rw [hx]; exact Finset.mem_singleton_self x
      exact (Finset.mem_sdiff.mp this).1
    have hAeq : A = T.erase x := by
      rw [← Finset.sdiff_sdiff_eq_self hAT, hx]
      ext z
      simp only [Finset.mem_sdiff, Finset.mem_singleton, Finset.mem_erase]
      tauto
    rw [hAeq] at hAsum
    exact havoid x hxT hAsum
  · exfalso
    have hAe : A = ∅ := Finset.card_eq_zero.mp h0
    have hAs : A.sum id = 0 := by rw [hAe]; simp
    have hBsum : B.sum id = -1 := by omega
    have hcb := card_sdiff_add_card hBT
    have hcomp : (T \ B).card = 1 := by omega
    obtain ⟨x, hx⟩ := Finset.card_eq_one.mp hcomp
    have hxT : x ∈ T := by
      have : x ∈ T \ B := by rw [hx]; exact Finset.mem_singleton_self x
      exact (Finset.mem_sdiff.mp this).1
    have hBeq : B = T.erase x := by
      rw [← Finset.sdiff_sdiff_eq_self hBT, hx]
      ext z
      simp only [Finset.mem_sdiff, Finset.mem_singleton, Finset.mem_erase]
      tauto
    rw [hBeq] at hBsum
    exact havoid x hxT hBsum
  · exfalso
    have hATeq : A = T := Finset.eq_of_subset_of_card_le hAT (by omega)
    obtain ⟨x, hx⟩ := Finset.card_eq_one.mp h1
    have hxT : x ∈ T := hBT (by rw [hx]; exact Finset.mem_singleton_self x)
    rw [hATeq, hx, Finset.sum_singleton, id_eq, hcard, Finset.card_singleton] at heq
    have hTer : x + (T.erase x).sum id = T.sum id := Finset.add_sum_erase T id hxT
    exact havoid x hxT (by omega)
  · exfalso
    have hBTeq : B = T := Finset.eq_of_subset_of_card_le hBT (by omega)
    obtain ⟨x, hx⟩ := Finset.card_eq_one.mp h1
    have hxT : x ∈ T := hAT (by rw [hx]; exact Finset.mem_singleton_self x)
    rw [hBTeq, hx, Finset.sum_singleton, id_eq, hcard, Finset.card_singleton] at heq
    have hTer : x + (T.erase x).sum id = T.sum id := Finset.add_sum_erase T id hxT
    exact havoid x hxT (by omega)

private lemma dissoc_abs_of_inj {T : Finset ℤ} (hT : IsDissoc T)
    (hinj : Set.InjOn (fun y : ℤ => |y|) (T : Set ℤ)) :
    IsDissoc (T.image (fun y => |y|)) := by
  let Neg := T.filter (fun y => y < 0)
  let Pos := T.filter (fun y => 0 ≤ y)
  have hNegT : Neg ⊆ T := Finset.filter_subset _ _
  have hphi : ∀ A ⊆ T,
      (A.image (fun y => |y|)).sum id + Neg.sum id =
        ((A ∩ Pos) ∪ (Neg \ A)).sum id := by
    intro A hA
    have hinjA : Set.InjOn (fun y : ℤ => |y|) (A : Set ℤ) := hinj.mono (by exact_mod_cast hA)
    rw [Finset.sum_image hinjA]
    have hAsplit : A = (A ∩ Pos) ∪ (A ∩ Neg) := by
      ext y
      simp only [Finset.mem_union, Finset.mem_inter, Pos, Neg, Finset.mem_filter]
      constructor
      · intro hy
        by_cases hlt : y < 0
        · exact Or.inr ⟨hy, hA hy, hlt⟩
        · exact Or.inl ⟨hy, hA hy, by omega⟩
      · rintro (⟨hy, _⟩ | ⟨hy, _⟩) <;> exact hy
    have hdA : Disjoint (A ∩ Pos) (A ∩ Neg) := by
      rw [Finset.disjoint_left]
      intro y h1 h2
      have := (Finset.mem_filter.mp (Finset.mem_inter.mp h1).2).2
      have := (Finset.mem_filter.mp (Finset.mem_inter.mp h2).2).2
      omega
    have hNegSplit : Neg = (A ∩ Neg) ∪ (Neg \ A) := by
      ext y
      simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff]
      tauto
    have hdN : Disjoint (A ∩ Neg) (Neg \ A) := by
      rw [Finset.disjoint_left]
      intro y h1 h2
      exact (Finset.mem_sdiff.mp h2).2 (Finset.mem_inter.mp h1).1
    have hdR : Disjoint (A ∩ Pos) (Neg \ A) := by
      rw [Finset.disjoint_left]
      intro y h1 h2
      exact (Finset.mem_sdiff.mp h2).2 (Finset.mem_inter.mp h1).1
    have h1 : (A ∩ Pos).sum (fun y => id |y|) = (A ∩ Pos).sum id := by
      apply Finset.sum_congr rfl
      intro y hy
      have hge : 0 ≤ y := (Finset.mem_filter.mp (Finset.mem_inter.mp hy).2).2
      simp only [id_eq, abs_of_nonneg hge]
    have h2 : (A ∩ Neg).sum (fun y => id |y|) + (A ∩ Neg).sum id = 0 := by
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_eq_zero
      intro y hy
      have hlt : y < 0 := (Finset.mem_filter.mp (Finset.mem_inter.mp hy).2).2
      simp only [id_eq, abs_of_neg hlt]; ring
    have hL : A.sum (fun y => id |y|) = (A ∩ Pos).sum (fun y => id |y|) + (A ∩ Neg).sum (fun y => id |y|) := by
      conv_lhs => rw [hAsplit]
      exact Finset.sum_union hdA
    have hN : Neg.sum id = (A ∩ Neg).sum id + (Neg \ A).sum id := by
      conv_lhs => rw [hNegSplit]
      exact Finset.sum_union hdN
    have hR : ((A ∩ Pos) ∪ (Neg \ A)).sum id = (A ∩ Pos).sum id + (Neg \ A).sum id :=
      Finset.sum_union hdR
    omega
  intro A' hA' B' hB' hsum
  let A := T.filter (fun y => |y| ∈ A')
  let B := T.filter (fun y => |y| ∈ B')
  have hAT : A ⊆ T := Finset.filter_subset _ _
  have hBT : B ⊆ T := Finset.filter_subset _ _
  have hAimg : A.image (fun y => |y|) = A' := by
    ext x
    simp only [Finset.mem_image, A, Finset.mem_filter]
    constructor
    · rintro ⟨y, ⟨_, hy⟩, rfl⟩; exact hy
    · intro hx
      obtain ⟨y, hyT, rfl⟩ := Finset.mem_image.mp (hA' hx)
      exact ⟨y, ⟨hyT, hx⟩, rfl⟩
  have hBimg : B.image (fun y => |y|) = B' := by
    ext x
    simp only [Finset.mem_image, B, Finset.mem_filter]
    constructor
    · rintro ⟨y, ⟨_, hy⟩, rfl⟩; exact hy
    · intro hx
      obtain ⟨y, hyT, rfl⟩ := Finset.mem_image.mp (hB' hx)
      exact ⟨y, ⟨hyT, hx⟩, rfl⟩
  have hA1 := hphi A hAT
  have hB1 := hphi B hBT
  rw [hAimg] at hA1
  rw [hBimg] at hB1
  have hsum2 : ((A ∩ Pos) ∪ (Neg \ A)).sum id = ((B ∩ Pos) ∪ (Neg \ B)).sum id := by omega
  have hsubA : (A ∩ Pos) ∪ (Neg \ A) ⊆ T := by
    intro y hy
    rcases Finset.mem_union.mp hy with h | h
    · exact hAT (Finset.mem_inter.mp h).1
    · exact hNegT (Finset.mem_sdiff.mp h).1
  have hsubB : (B ∩ Pos) ∪ (Neg \ B) ⊆ T := by
    intro y hy
    rcases Finset.mem_union.mp hy with h | h
    · exact hBT (Finset.mem_inter.mp h).1
    · exact hNegT (Finset.mem_sdiff.mp h).1
  have heq2 := hT _ hsubA _ hsubB hsum2
  have hAB : A = B := by
    ext y
    constructor
    · intro hyA
      have hyT := hAT hyA
      by_cases hlt : y < 0
      · have hyN : y ∈ Neg := Finset.mem_filter.mpr ⟨hyT, hlt⟩
        by_contra hyB
        have hmemR : y ∈ (B ∩ Pos) ∪ (Neg \ B) :=
          Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨hyN, hyB⟩)
        rw [← heq2] at hmemR
        rcases Finset.mem_union.mp hmemR with h1 | h2
        · have := (Finset.mem_filter.mp (Finset.mem_inter.mp h1).2).2; omega
        · exact (Finset.mem_sdiff.mp h2).2 hyA
      · have hyP : y ∈ Pos := Finset.mem_filter.mpr ⟨hyT, by omega⟩
        have hmemL : y ∈ (A ∩ Pos) ∪ (Neg \ A) :=
          Finset.mem_union_left _ (Finset.mem_inter.mpr ⟨hyA, hyP⟩)
        rw [heq2] at hmemL
        rcases Finset.mem_union.mp hmemL with h1 | h2
        · exact (Finset.mem_inter.mp h1).1
        · have := (Finset.mem_filter.mp (Finset.mem_sdiff.mp h2).1).2; omega
    · intro hyB
      have hyT := hBT hyB
      by_cases hlt : y < 0
      · have hyN : y ∈ Neg := Finset.mem_filter.mpr ⟨hyT, hlt⟩
        by_contra hyA
        have hmemL : y ∈ (A ∩ Pos) ∪ (Neg \ A) :=
          Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨hyN, hyA⟩)
        rw [heq2] at hmemL
        rcases Finset.mem_union.mp hmemL with h1 | h2
        · have := (Finset.mem_filter.mp (Finset.mem_inter.mp h1).2).2; omega
        · exact (Finset.mem_sdiff.mp h2).2 hyB
      · have hyP : y ∈ Pos := Finset.mem_filter.mpr ⟨hyT, by omega⟩
        have hmemR : y ∈ (B ∩ Pos) ∪ (Neg \ B) :=
          Finset.mem_union_left _ (Finset.mem_inter.mpr ⟨hyB, hyP⟩)
        rw [← heq2] at hmemR
        rcases Finset.mem_union.mp hmemR with h1 | h2
        · exact (Finset.mem_inter.mp h1).1
        · have := (Finset.mem_filter.mp (Finset.mem_sdiff.mp h2).1).2; omega
  rw [← hAimg, ← hBimg, hAB]

private lemma unit_coprime3_af7_bridge (N : ℕ)
    (hAF : ∀ Z : Finset ℤ, N ≤ Z.card →
      ∃ T ⊆ Z, T.card = 7 ∧ IsAF T ∧ ∀ x ∈ T, (T.erase x).sum id ≠ -1) :
    ∀ U : Finset ℤ, (∀ x ∈ U, 0 < x ∧ x % 2 = 1 ∧ x % 3 ≠ 0) → N ≤ U.card →
      ∃ T ⊆ U, T.card = 7 ∧ IsDissoc T := by
  intro U hU hcard
  let orient : ℤ → ℤ := fun x => if x % 6 = 1 then x else -x
  let zmap : ℤ → ℤ := fun x => (orient x - 1) / 6
  have horient_mod : ∀ x ∈ U, orient x % 6 = 1 := by
    intro x hx
    obtain ⟨hpos, h2, h3⟩ := hU x hx
    dsimp [orient]
    split_ifs with h1
    · exact h1
    · have h6 : x % 6 = 5 := by omega
      have hdiv := Int.emod_add_mul_ediv x 6
      have hneg : -x = 1 + 6 * (-(x / 6) - 1) := by omega
      rw [hneg, Int.add_mul_emod_self_left]; decide
  have horient_abs : ∀ x ∈ U, |orient x| = x := by
    intro x hx
    obtain ⟨hpos, _, _⟩ := hU x hx
    dsimp [orient]
    split_ifs
    · exact abs_of_pos hpos
    · rw [abs_neg, abs_of_pos hpos]
  have horient_rec : ∀ x ∈ U, 6 * zmap x + 1 = orient x := by
    intro x hx
    have hm := horient_mod x hx
    dsimp [zmap]
    omega
  have hz_inj : Set.InjOn zmap (U : Set ℤ) := by
    intro x hx y hy hxy
    have hx1 := horient_rec x hx
    have hy1 := horient_rec y hy
    have hor : orient x = orient y := by omega
    have hxabs := horient_abs x hx
    have hyabs := horient_abs y hy
    rw [← hxabs, ← hyabs, hor]
  let Z := U.image zmap
  have hZcard : Z.card = U.card := Finset.card_image_of_injOn hz_inj
  obtain ⟨TZ, hTZZ, hTZc, hTZaf, hTZav⟩ := hAF Z (by omega)
  obtain ⟨hTYc, hTYd⟩ := af7_avoid_neg1_gives_dissoc hTZc hTZaf hTZav
  let TY := TZ.image (fun z => 6 * z + 1)
  have hTY_orient : TY ⊆ U.image orient := by
    intro y hy
    obtain ⟨z, hzTZ, rfl⟩ := Finset.mem_image.mp hy
    obtain ⟨x, hxU, rfl⟩ := Finset.mem_image.mp (hTZZ hzTZ)
    rw [horient_rec x hxU]
    exact Finset.mem_image_of_mem orient hxU
  have habs_inj : Set.InjOn (fun y : ℤ => |y|) (TY : Set ℤ) := by
    intro y1 hy1 y2 hy2 habs
    obtain ⟨x1, hx1U, rfl⟩ := Finset.mem_image.mp (hTY_orient hy1)
    obtain ⟨x2, hx2U, rfl⟩ := Finset.mem_image.mp (hTY_orient hy2)
    dsimp only at habs
    rw [horient_abs x1 hx1U, horient_abs x2 hx2U] at habs
    rw [habs]
  refine ⟨TY.image (fun y => |y|), ?_, ?_, dissoc_abs_of_inj hTYd habs_inj⟩
  · intro x hx
    obtain ⟨y, hyTY, rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨u, huU, rfl⟩ := Finset.mem_image.mp (hTY_orient hyTY)
    rw [horient_abs u huU]
    exact huU
  · rw [Finset.card_image_of_injOn habs_inj, hTYc]

/--
Main theorem packaging:
1. Affine parity-extension lemma (`IsAF E` in one parity class + any outsider stays `IsAF`).
2. General affine-dissociated threshold: for every `k ≥ 3`, every `S : Finset ℤ` with
   `2 ^ (k - 2) + 1 ≤ S.card` contains an affine-dissociated `k`-subset.
3. Exact `6z + 1` dissociation criterion: an affine-dissociated 7-subset avoiding 6-sum `-1`
   maps under `z ↦ 6z + 1` to a dissociated 7-subset.
4. Parametric coprime-to-3 orientation bridge: for every `N : ℕ`, `AF7_avoid_neg1(N) → Unit(N)`
   (in particular `AF7_avoid_neg1(25) → Unit25`).
-/
theorem main :
    (∀ E : Finset ℤ, ∀ r y : ℤ,
      (∀ A ⊆ E, ∀ B ⊆ E, A.card = B.card → A.sum id = B.sum id → A = B) →
      (r = 0 ∨ r = 1) → (∀ x ∈ E, x % 2 = r) → y % 2 ≠ r →
      ∀ A ⊆ insert y E, ∀ B ⊆ insert y E, A.card = B.card → A.sum id = B.sum id → A = B) ∧
    (∀ k : ℕ, 3 ≤ k → ∀ S : Finset ℤ, 2 ^ (k - 2) + 1 ≤ S.card →
      ∃ T ⊆ S, T.card = k ∧
        ∀ A ⊆ T, ∀ B ⊆ T, A.card = B.card → A.sum id = B.sum id → A = B) ∧
    (∀ T : Finset ℤ, T.card = 7 →
      (∀ A ⊆ T, ∀ B ⊆ T, A.card = B.card → A.sum id = B.sum id → A = B) →
      (∀ x ∈ T, (T.erase x).sum id ≠ -1) →
      (T.image (fun z => 6 * z + 1)).card = 7 ∧
      ∀ A ⊆ T.image (fun z => 6 * z + 1), ∀ B ⊆ T.image (fun z => 6 * z + 1),
        A.sum id = B.sum id → A = B) ∧
    (∀ N : ℕ,
      (∀ Z : Finset ℤ, N ≤ Z.card →
        ∃ T ⊆ Z, T.card = 7 ∧
          (∀ A ⊆ T, ∀ B ⊆ T, A.card = B.card → A.sum id = B.sum id → A = B) ∧
          (∀ x ∈ T, (T.erase x).sum id ≠ -1)) →
      ∀ U : Finset ℤ, (∀ x ∈ U, 0 < x ∧ x % 2 = 1 ∧ x % 3 ≠ 0) → N ≤ U.card →
        ∃ T ⊆ U, T.card = 7 ∧
          ∀ A ⊆ T, ∀ B ⊆ T, A.sum id = B.sum id → A = B) :=
  ⟨fun _ _ _ hE hr hEm hy => af_parity_extension hE hr hEm hy,
   af_general_threshold,
   fun _ hc haf hav => af7_avoid_neg1_gives_dissoc hc haf hav,
   unit_coprime3_af7_bridge⟩

end Unit25AffineBridge
