import Mathlib.Data.Finset.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Int.Interval
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic

namespace Even24Odd34Bridge

/-- Dissociated finite set of integers: all subset sums are distinct. -/
def IsDissoc (S : Finset ℤ) : Prop :=
  ∀ A ⊆ S, ∀ B ⊆ S, A.sum id = B.sum id → A = B

/-- The 5 scaled even powers of two `{2g, 4g, 8g, 16g, 32g}`. -/
def P5 (g : ℤ) : Finset ℤ :=
  {2 * g, 4 * g, 8 * g, 16 * g, 32 * g}

lemma isDissoc_mono {S T : Finset ℤ} (hT : IsDissoc T) (hST : S ⊆ T) : IsDissoc S :=
  fun A hA B hB hsum => hT A (hA.trans hST) B (hB.trans hST) hsum

lemma isDissoc_scale {S : Finset ℤ} {c : ℤ} (hc : c ≠ 0) (hS : IsDissoc S) :
    IsDissoc (S.image (fun x => c * x)) := by
  intro A hA B hB hsum
  have hinj : Function.Injective (fun x : ℤ => c * x) := fun x y h => mul_left_cancel₀ hc h
  let A0 := S.filter (fun x => c * x ∈ A)
  let B0 := S.filter (fun x => c * x ∈ B)
  have hAeq : A = A0.image (fun x => c * x) := by
    ext y
    simp only [A0, Finset.mem_image, Finset.mem_filter]
    constructor
    · intro hy
      rcases Finset.mem_image.mp (hA hy) with ⟨x, hxS, rfl⟩
      exact ⟨x, ⟨hxS, hy⟩, rfl⟩
    · rintro ⟨x, ⟨_, hy⟩, rfl⟩
      exact hy
  have hBeq : B = B0.image (fun x => c * x) := by
    ext y
    simp only [B0, Finset.mem_image, Finset.mem_filter]
    constructor
    · intro hy
      rcases Finset.mem_image.mp (hB hy) with ⟨x, hxS, rfl⟩
      exact ⟨x, ⟨hxS, hy⟩, rfl⟩
    · rintro ⟨x, ⟨_, hy⟩, rfl⟩
      exact hy
  have hsumA : A.sum id = c * A0.sum id := by
    rw [hAeq, Finset.sum_image (fun x _ y _ h => hinj h), Finset.mul_sum]
    rfl
  have hsumB : B.sum id = c * B0.sum id := by
    rw [hBeq, Finset.sum_image (fun x _ y _ h => hinj h), Finset.mul_sum]
    rfl
  rw [hsumA, hsumB] at hsum
  have h0 : A0 = B0 :=
    hS A0 (Finset.filter_subset _ _) B0 (Finset.filter_subset _ _) (mul_left_cancel₀ hc hsum)
  rw [hAeq, hBeq, h0]

lemma isDissoc_neg_image {S : Finset ℤ} (hS : IsDissoc S) :
    IsDissoc (S.image (fun x => -x)) := by
  have h := isDissoc_scale (c := -1) (by omega) hS
  have heq : S.image (fun x => (-1 : ℤ) * x) = S.image (fun x => -x) := by
    ext y; simp
  rwa [heq] at h

lemma isDissoc_of_scale {S : Finset ℤ} {c : ℤ} (hc : c ≠ 0)
    (hS : IsDissoc (S.image (fun x => c * x))) : IsDissoc S := by
  intro A hA B hB hsum
  have hinj : Function.Injective (fun x : ℤ => c * x) := fun x y h => mul_left_cancel₀ hc h
  have hA' : A.image (fun x => c * x) ⊆ S.image (fun x => c * x) := Finset.image_subset_image hA
  have hB' : B.image (fun x => c * x) ⊆ S.image (fun x => c * x) := Finset.image_subset_image hB
  have hsum' : (A.image (fun x => c * x)).sum id = (B.image (fun x => c * x)).sum id := by
    rw [Finset.sum_image (fun x _ y _ h => hinj h), Finset.sum_image (fun x _ y _ h => hinj h)]
    change A.sum (fun x => c * x) = B.sum (fun x => c * x)
    rw [← Finset.mul_sum, ← Finset.mul_sum]
    exact congrArg (c * ·) hsum
  have himg := hS _ hA' _ hB' hsum'
  ext x
  constructor
  · intro hx
    have : c * x ∈ B.image (fun y => c * y) := himg ▸ Finset.mem_image_of_mem _ hx
    rcases Finset.mem_image.mp this with ⟨y, hy, hxy⟩
    exact hinj hxy ▸ hy
  · intro hx
    have : c * x ∈ A.image (fun y => c * y) := himg.symm ▸ Finset.mem_image_of_mem _ hx
    rcases Finset.mem_image.mp this with ⟨y, hy, hxy⟩
    exact hinj hxy ▸ hy

/-- Adding an odd integer to a dissociated set of even integers preserves dissociation. -/
lemma isDissoc_insert_odd_to_even {E : Finset ℤ} {o : ℤ}
    (hE_even : ∀ x ∈ E, x % 2 = 0) (ho : o % 2 = 1) (hE : IsDissoc E) :
    IsDissoc (insert o E) := by
  intro A hA B hB hsum
  have hsum_even : ∀ T ⊆ E, T.sum id % 2 = 0 := by
    intro T hT
    induction T using Finset.induction_on with
    | empty => simp
    | @insert a s ha ih =>
      have hsum_ins : (insert a s).sum id = a + s.sum id := Finset.sum_insert ha
      rw [hsum_ins]
      have haE : a ∈ E := hT (Finset.mem_insert_self a s)
      have hsE : s ⊆ E := fun x hx => hT (Finset.mem_insert_of_mem hx)
      have h1 := hE_even a haE
      have h2 := ih hsE
      omega
  by_cases hoA : o ∈ A <;> by_cases hoB : o ∈ B
  · have hA' : A.erase o ⊆ E := by
      intro x hx
      have h1 := hA (Finset.mem_of_mem_erase hx)
      rcases Finset.mem_insert.mp h1 with rfl | hxE
      · exact (Finset.ne_of_mem_erase hx rfl).elim
      · exact hxE
    have hB' : B.erase o ⊆ E := by
      intro x hx
      have h1 := hB (Finset.mem_of_mem_erase hx)
      rcases Finset.mem_insert.mp h1 with rfl | hxE
      · exact (Finset.ne_of_mem_erase hx rfl).elim
      · exact hxE
    have hsum' : (A.erase o).sum id = (B.erase o).sum id := by
      have h1 : o + (A.erase o).sum id = A.sum id := Finset.add_sum_erase A id hoA
      have h2 : o + (B.erase o).sum id = B.sum id := Finset.add_sum_erase B id hoB
      omega
    have heq := hE _ hA' _ hB' hsum'
    rw [← Finset.insert_erase hoA, ← Finset.insert_erase hoB, heq]
  · exfalso
    have hA' : A.erase o ⊆ E := by
      intro x hx
      rcases Finset.mem_insert.mp (hA (Finset.mem_of_mem_erase hx)) with rfl | hxE
      · exact (Finset.ne_of_mem_erase hx rfl).elim
      · exact hxE
    have hB' : B ⊆ E := by
      intro x hx
      rcases Finset.mem_insert.mp (hB hx) with rfl | hxE
      · exact absurd hx hoB
      · exact hxE
    have h1 : o + (A.erase o).sum id = A.sum id := Finset.add_sum_erase A id hoA
    have h2 := hsum_even _ hA'
    have h3 := hsum_even _ hB'
    omega
  · exfalso
    have hA' : A ⊆ E := by
      intro x hx
      rcases Finset.mem_insert.mp (hA hx) with rfl | hxE
      · exact absurd hx hoA
      · exact hxE
    have hB' : B.erase o ⊆ E := by
      intro x hx
      rcases Finset.mem_insert.mp (hB (Finset.mem_of_mem_erase hx)) with rfl | hxE
      · exact (Finset.ne_of_mem_erase hx rfl).elim
      · exact hxE
    have h1 : o + (B.erase o).sum id = B.sum id := Finset.add_sum_erase B id hoB
    have h2 := hsum_even _ hA'
    have h3 := hsum_even _ hB'
    omega
  · have hA' : A ⊆ E := by
      intro x hx
      rcases Finset.mem_insert.mp (hA hx) with rfl | hxE
      · exact absurd hx hoA
      · exact hxE
    have hB' : B ⊆ E := by
      intro x hx
      rcases Finset.mem_insert.mp (hB hx) with rfl | hxE
      · exact absurd hx hoB
      · exact hxE
    exact hE A hA' B hB' hsum

/-- `{1, 2, 4, 8, 16}` is dissociated. -/
lemma powers5_base_dissoc : IsDissoc ({1, 2, 4, 8, 16} : Finset ℤ) := by
  have h : ∀ A ∈ ({1, 2, 4, 8, 16} : Finset ℤ).powerset,
      ∀ B ∈ ({1, 2, 4, 8, 16} : Finset ℤ).powerset,
      A.sum id = B.sum id → A = B := by decide
  intro A hA B hB hsum
  exact h A (Finset.mem_powerset.mpr hA) B (Finset.mem_powerset.mpr hB) hsum

lemma P5_eq_image (g : ℤ) : P5 g = ({1, 2, 4, 8, 16} : Finset ℤ).image (fun x => (2 * g) * x) := by
  ext y
  simp only [P5, Finset.mem_insert, Finset.mem_singleton, Finset.mem_image]
  constructor
  · rintro (rfl | rfl | rfl | rfl | rfl)
    · exact ⟨1, by simp, by ring⟩
    · exact ⟨2, by simp, by ring⟩
    · exact ⟨4, by simp, by ring⟩
    · exact ⟨8, by simp, by ring⟩
    · exact ⟨16, by simp, by ring⟩
  · rintro ⟨x, hx, rfl⟩
    rcases hx with rfl | rfl | rfl | rfl | rfl <;> [left; (right; left); (right; right; left); (right; right; right; left); (right; right; right; right)] <;> ring

lemma P5_card {g : ℤ} (hg : 0 < g) : (P5 g).card = 5 := by
  rw [P5_eq_image]
  have hinj : Function.Injective (fun x : ℤ => (2 * g) * x) := fun x y h => mul_left_cancel₀ (by omega) h
  rw [Finset.card_image_of_injective _ hinj]
  decide

lemma P5_dissoc {g : ℤ} (hg : 0 < g) : IsDissoc (P5 g) := by
  rw [P5_eq_image]
  exact isDissoc_scale (by omega) powers5_base_dissoc

lemma P5_sum_bound {g : ℤ} (hg : 0 < g) {X : Finset ℤ} (hX : X ⊆ P5 g) :
    (2 * g) ∣ X.sum id ∧ 0 ≤ X.sum id ∧ X.sum id ≤ 62 * g := by
  have h1 : ∀ x ∈ P5 g, (2 * g) ∣ x ∧ 0 ≤ x := by
    intro x hx
    simp only [P5, Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl
    · exact ⟨⟨1, by ring⟩, by omega⟩
    · exact ⟨⟨2, by ring⟩, by omega⟩
    · exact ⟨⟨4, by ring⟩, by omega⟩
    · exact ⟨⟨8, by ring⟩, by omega⟩
    · exact ⟨⟨16, by ring⟩, by omega⟩
  have hdvd : (2 * g) ∣ X.sum id :=
    Finset.dvd_sum (fun x hx => (h1 x (hX hx)).1)
  have hnn : 0 ≤ X.sum id :=
    Finset.sum_nonneg (fun x hx => (h1 x (hX hx)).2)
  have hle : X.sum id ≤ (P5 g).sum id :=
    Finset.sum_le_sum_of_subset_of_nonneg hX (fun x hx _ => (h1 x hx).2)
  have hP5sum : (P5 g).sum id = 62 * g := by
    rw [P5_eq_image]
    have hinj : Function.Injective (fun x : ℤ => (2 * g) * x) := fun x y h => mul_left_cancel₀ (by omega) h
    rw [Finset.sum_image (fun x _ y _ h => hinj h)]
    change ({1, 2, 4, 8, 16} : Finset ℤ).sum (fun x => (2 * g) * x) = 62 * g
    rw [← Finset.mul_sum]
    have hbase : ({1, 2, 4, 8, 16} : Finset ℤ).sum id = 31 := by decide
    change 2 * g * ({1, 2, 4, 8, 16} : Finset ℤ).sum id = 62 * g
    rw [hbase]
    ring
  exact ⟨hdvd, hnn, hP5sum ▸ hle⟩

/-- If `P5 g ∪ {o1, o2}` fails to be dissociated for distinct positive odd `o1, o2`,
then either `2g ∣ (o2 - o1)` with `|o2 - o1| ≤ 62g` or `2g ∣ (o2 + o1)` with `o2 + o1 ≤ 62g`. -/
private lemma sum_sdiff_add_sum_inter' (A B : Finset ℤ) :
    (A \ B).sum id + (A ∩ B).sum id = A.sum id := by
  rw [← Finset.sum_union (Finset.disjoint_left.mpr fun x h1 h2 =>
      (Finset.mem_sdiff.mp h1).2 (Finset.mem_inter.mp h2).2), Finset.sdiff_union_inter]

lemma P5_pair_blocked {g o1 o2 : ℤ} (hg : 0 < g)
    (ho1 : 0 < o1 ∧ o1 % 2 = 1) (ho2 : 0 < o2 ∧ o2 % 2 = 1) (hne : o1 ≠ o2)
    (hbad : ¬ IsDissoc (insert o1 (insert o2 (P5 g)))) :
    ((2 * g ∣ (o2 - o1)) ∧ |o2 - o1| ≤ 62 * g) ∨
    ((2 * g ∣ (o2 + o1)) ∧ o2 + o1 ≤ 62 * g) := by
  have ho1_not : o1 ∉ P5 g := by
    simp only [P5, Finset.mem_insert, Finset.mem_singleton]
    omega
  have ho2_not : o2 ∉ P5 g := by
    simp only [P5, Finset.mem_insert, Finset.mem_singleton]
    omega
  unfold IsDissoc at hbad
  push_neg at hbad
  rcases hbad with ⟨A, hA, B, hB, hsum, hAB⟩
  -- Cancel intersection A ∩ B
  let A' := A \ B
  let B' := B \ A
  have hdisj : Disjoint A' B' := Finset.disjoint_left.mpr (fun x h1 h2 => (Finset.mem_sdiff.mp h1).2 (Finset.mem_sdiff.mp h2).1)
  have hA'sub : A' ⊆ insert o1 (insert o2 (P5 g)) := Finset.sdiff_subset.trans hA
  have hB'sub : B' ⊆ insert o1 (insert o2 (P5 g)) := Finset.sdiff_subset.trans hB
  have hsum' : A'.sum id = B'.sum id := by
    have h1 := sum_sdiff_add_sum_inter' A B
    have h2 := sum_sdiff_add_sum_inter' B A
    rw [Finset.inter_comm] at h2
    dsimp only [A', B']
    omega
  have hne' : A' ≠ B' := by
    intro heq
    have hAempty : A' = ∅ := by
      ext x
      simp only [Finset.notMem_empty, iff_false]
      intro hx
      exact Finset.disjoint_left.mp hdisj hx (heq ▸ hx)
    have hBempty : B' = ∅ := heq ▸ hAempty
    exact hAB (Finset.Subset.antisymm (Finset.sdiff_eq_empty_iff_subset.mp hAempty)
      (Finset.sdiff_eq_empty_iff_subset.mp hBempty))
  -- Split A' and B' into P5 part and {o1, o2} part
  let Ae := A' ∩ P5 g
  let Be := B' ∩ P5 g
  let Ao := A' \ P5 g
  let Bo := B' \ P5 g
  have hAe_sub : Ae ⊆ P5 g := Finset.inter_subset_right
  have hBe_sub : Be ⊆ P5 g := Finset.inter_subset_right
  have hsum_A' : Ao.sum id + Ae.sum id = A'.sum id := sum_sdiff_add_sum_inter' A' (P5 g)
  have hsum_B' : Bo.sum id + Be.sum id = B'.sum id := sum_sdiff_add_sum_inter' B' (P5 g)
  have hdiff_eq : Bo.sum id - Ao.sum id = Ae.sum id - Be.sum id := by omega
  have ⟨hdA, hnnA, hleA⟩ := P5_sum_bound hg hAe_sub
  have ⟨hdB, hnnB, hleB⟩ := P5_sum_bound hg hBe_sub
  have hdvd_diff : (2 * g) ∣ (Bo.sum id - Ao.sum id) := by
    rw [hdiff_eq]
    exact dvd_sub hdA hdB
  have habs_diff : |Bo.sum id - Ao.sum id| ≤ 62 * g := by
    rw [hdiff_eq, abs_le]
    omega
  have hAo_sub : Ao ⊆ {o1, o2} := by
    intro x hx
    have h1 := hA'sub (Finset.mem_sdiff.mp hx).1
    have h2 := (Finset.mem_sdiff.mp hx).2
    simp only [Finset.mem_insert, Finset.mem_singleton] at h1 ⊢
    rcases h1 with rfl | rfl | hxP
    · left; rfl
    · right; rfl
    · exact absurd hxP h2
  have hBo_sub : Bo ⊆ {o1, o2} := by
    intro x hx
    have h1 := hB'sub (Finset.mem_sdiff.mp hx).1
    have h2 := (Finset.mem_sdiff.mp hx).2
    simp only [Finset.mem_insert, Finset.mem_singleton] at h1 ⊢
    rcases h1 with rfl | rfl | hxP
    · left; rfl
    · right; rfl
    · exact absurd hxP h2
  have hdisj_o : Disjoint Ao Bo :=
    Finset.disjoint_left.mpr (fun x h1 h2 => Finset.disjoint_left.mp hdisj (Finset.sdiff_subset h1) (Finset.sdiff_subset h2))
  have h1_disj : ¬ (o1 ∈ Ao ∧ o1 ∈ Bo) := fun ⟨h1, h2⟩ => Finset.disjoint_left.mp hdisj_o h1 h2
  have h2_disj : ¬ (o2 ∈ Ao ∧ o2 ∈ Bo) := fun ⟨h1, h2⟩ => Finset.disjoint_left.mp hdisj_o h1 h2
  have hAo_sum : Ao.sum id = (if o1 ∈ Ao then o1 else 0) + (if o2 ∈ Ao then o2 else 0) := by
    have hsub : Ao ⊆ {o1, o2} := hAo_sub
    by_cases h1 : o1 ∈ Ao <;> by_cases h2 : o2 ∈ Ao
    · have : Ao = {o1, o2} := by
        ext x; simp only [Finset.mem_insert, Finset.mem_singleton]
        constructor
        · intro hx; exact Finset.mem_insert.mp (hsub hx) |>.imp id (fun h => Finset.mem_singleton.mp h)
        · rintro (rfl | rfl); exact h1; exact h2
      simp only [h1, h2, ↓reduceIte]; rw [this, Finset.sum_pair hne]; simp
    · have : Ao = {o1} := by
        ext x; simp only [Finset.mem_singleton]
        constructor
        · intro hx
          rcases Finset.mem_insert.mp (hsub hx) with rfl | h'
          · rfl
          · exact absurd (Finset.mem_singleton.mp h' ▸ hx) h2
        · rintro rfl; exact h1
      simp only [h1, h2, ↓reduceIte]; rw [this]; simp
    · have : Ao = {o2} := by
        ext x; simp only [Finset.mem_singleton]
        constructor
        · intro hx
          rcases Finset.mem_insert.mp (hsub hx) with rfl | h'
          · exact absurd hx h1
          · exact Finset.mem_singleton.mp h'
        · rintro rfl; exact h2
      simp only [h1, h2, ↓reduceIte]; rw [this]; simp
    · have : Ao = ∅ := by
        ext x; simp only [Finset.notMem_empty, iff_false]
        intro hx
        rcases Finset.mem_insert.mp (hsub hx) with rfl | h'
        · exact h1 hx
        · exact h2 (Finset.mem_singleton.mp h' ▸ hx)
      simp only [h1, h2, ↓reduceIte]; rw [this]; simp
  have hBo_sum : Bo.sum id = (if o1 ∈ Bo then o1 else 0) + (if o2 ∈ Bo then o2 else 0) := by
    have hsub : Bo ⊆ {o1, o2} := hBo_sub
    by_cases h1 : o1 ∈ Bo <;> by_cases h2 : o2 ∈ Bo
    · have : Bo = {o1, o2} := by
        ext x; simp only [Finset.mem_insert, Finset.mem_singleton]
        constructor
        · intro hx; exact Finset.mem_insert.mp (hsub hx) |>.imp id (fun h => Finset.mem_singleton.mp h)
        · rintro (rfl | rfl); exact h1; exact h2
      simp only [h1, h2, ↓reduceIte]; rw [this, Finset.sum_pair hne]; simp
    · have : Bo = {o1} := by
        ext x; simp only [Finset.mem_singleton]
        constructor
        · intro hx
          rcases Finset.mem_insert.mp (hsub hx) with rfl | h'
          · rfl
          · exact absurd (Finset.mem_singleton.mp h' ▸ hx) h2
        · rintro rfl; exact h1
      simp only [h1, h2, ↓reduceIte]; rw [this]; simp
    · have : Bo = {o2} := by
        ext x; simp only [Finset.mem_singleton]
        constructor
        · intro hx
          rcases Finset.mem_insert.mp (hsub hx) with rfl | h'
          · exact absurd hx h1
          · exact Finset.mem_singleton.mp h'
        · rintro rfl; exact h2
      simp only [h1, h2, ↓reduceIte]; rw [this]; simp
    · have : Bo = ∅ := by
        ext x; simp only [Finset.notMem_empty, iff_false]
        intro hx
        rcases Finset.mem_insert.mp (hsub hx) with rfl | h'
        · exact h1 hx
        · exact h2 (Finset.mem_singleton.mp h' ▸ hx)
      simp only [h1, h2, ↓reduceIte]; rw [this]; simp
  have heven_diff : (Bo.sum id - Ao.sum id) % 2 = 0 := by
    rcases hdvd_diff with ⟨k, hk⟩
    have h2k : Bo.sum id - Ao.sum id = 2 * (g * k) := by rw [hk]; ring
    omega
  rw [hAo_sum, hBo_sum] at hdvd_diff habs_diff heven_diff
  by_cases ha1 : o1 ∈ Ao <;> by_cases ha2 : o2 ∈ Ao <;>
    by_cases hb1 : o1 ∈ Bo <;> by_cases hb2 : o2 ∈ Bo
  all_goals
    simp only [ha1, ha2, hb1, hb2, ↓reduceIte] at hdvd_diff habs_diff heven_diff
  · exact absurd ⟨ha1, hb1⟩ h1_disj
  · exact absurd ⟨ha1, hb1⟩ h1_disj
  · exact absurd ⟨ha2, hb2⟩ h2_disj
  · -- Ao = {o1, o2}, Bo = ∅
    right
    have hd : 2 * g ∣ -(o1 + o2) := by simpa using hdvd_diff
    have hd' : 2 * g ∣ (o2 + o1) := by
      rcases hd with ⟨k, hk⟩
      exact ⟨-k, by linarith⟩
    exact ⟨hd', by rw [abs_le] at habs_diff; omega⟩
  · exact absurd ⟨ha1, hb1⟩ h1_disj
  · exact absurd ⟨ha1, hb1⟩ h1_disj
  · -- Ao = {o1}, Bo = {o2}
    left
    have hd' : 2 * g ∣ (o2 - o1) := by simpa using hdvd_diff
    exact ⟨hd', by simpa using habs_diff⟩
  · omega
  · exact absurd ⟨ha2, hb2⟩ h2_disj
  · -- Ao = {o2}, Bo = {o1}
    left
    have hd' : 2 * g ∣ (o2 - o1) := by
      rcases hdvd_diff with ⟨k, hk⟩
      exact ⟨-k, by linarith⟩
    have habs' : |o2 - o1| ≤ 62 * g := by
      rw [abs_le] at habs_diff ⊢; omega
    exact ⟨hd', habs'⟩
  · exact absurd ⟨ha2, hb2⟩ h2_disj
  · omega
  · -- Ao = ∅, Bo = {o1, o2}
    right
    have hd' : 2 * g ∣ (o2 + o1) := by
      rcases hdvd_diff with ⟨k, hk⟩
      exact ⟨k, by linarith⟩
    exact ⟨hd', by rw [abs_le] at habs_diff; omega⟩
  · omega
  · omega
  · -- Ao = ∅, Bo = ∅ -> Ae.sum id = Be.sum id with Ae ≠ Be
    exfalso
    have hAeBe_sum : Ae.sum id = Be.sum id := by
      rw [hAo_sum, hBo_sum] at hdiff_eq
      simp only [ha1, ha2, hb1, hb2, ↓reduceIte] at hdiff_eq
      omega
    have hAeBe_eq : Ae = Be := P5_dissoc hg Ae hAe_sub Be hBe_sub hAeBe_sum
    have hAo_e : Ao = ∅ := by
      ext x; simp only [Finset.notMem_empty, iff_false]
      intro hx
      rcases Finset.mem_insert.mp (hAo_sub hx) with rfl | h'
      · exact ha1 hx
      · exact ha2 (Finset.mem_singleton.mp h' ▸ hx)
    have hBo_e : Bo = ∅ := by
      ext x; simp only [Finset.notMem_empty, iff_false]
      intro hx
      rcases Finset.mem_insert.mp (hBo_sub hx) with rfl | h'
      · exact hb1 hx
      · exact hb2 (Finset.mem_singleton.mp h' ▸ hx)
    have hA'eq : A' = Ae := by
      rw [← Finset.sdiff_union_inter A' (P5 g)]
      change Ao ∪ Ae = Ae
      rw [hAo_e, Finset.empty_union]
    have hB'eq : B' = Be := by
      rw [← Finset.sdiff_union_inter B' (P5 g)]
      change Bo ∪ Be = Be
      rw [hBo_e, Finset.empty_union]
    exact hne' (by rw [hA'eq, hB'eq, hAeBe_eq])

/-- Core §8 elimination lemma: for any `g > 0` and any set `O` of at least `33` positive odd
integers, some pair `{o1, o2} ⊆ O` extends `{2g, 4g, 8g, 16g, 32g}` to a dissociated 7-set. -/
theorem powers5_even_odd_cap (g : ℤ) (hg : 0 < g) (O : Finset ℤ)
    (hO : ∀ x ∈ O, 0 < x ∧ x % 2 = 1) (hcard : 33 ≤ O.card) :
    ∃ T ⊆ P5 g ∪ O, T.card = 7 ∧ IsDissoc T := by
  by_contra hno
  have hblocked : ∀ o1 ∈ O, ∀ o2 ∈ O, o1 ≠ o2 →
      ((2 * g ∣ (o2 - o1)) ∧ |o2 - o1| ≤ 62 * g) ∨
      ((2 * g ∣ (o2 + o1)) ∧ o2 + o1 ≤ 62 * g) := by
    intro o1 ho1 o2 ho2 hne
    apply P5_pair_blocked hg (hO o1 ho1) (hO o2 ho2) hne
    intro hdiss
    apply hno
    refine ⟨insert o1 (insert o2 (P5 g)), ?_, ?_, hdiss⟩
    · intro x hx
      simp only [Finset.mem_insert, Finset.mem_union] at hx ⊢
      rcases hx with rfl | rfl | hxP
      · right; exact ho1
      · right; exact ho2
      · left; exact hxP
    · have ho1P : o1 ∉ P5 g := by
        have := (hO o1 ho1).2
        simp only [P5, Finset.mem_insert, Finset.mem_singleton]; omega
      have ho2P : o2 ∉ P5 g := by
        have := (hO o2 ho2).2
        simp only [P5, Finset.mem_insert, Finset.mem_singleton]; omega
      have ho1_not : o1 ∉ insert o2 (P5 g) := by
        simp only [Finset.mem_insert, not_or]; exact ⟨hne, ho1P⟩
      rw [Finset.card_insert_of_notMem ho1_not, Finset.card_insert_of_notMem ho2P, P5_card hg]
  have hOne : O.Nonempty := Finset.card_pos.mp (by omega)
  rcases hOne with ⟨o0, ho0⟩
  let r : ℤ := o0 % (2 * g)
  have hr_bounds : 0 ≤ r ∧ r < 2 * g := ⟨Int.emod_nonneg o0 (by omega), Int.emod_lt_of_pos o0 (by omega)⟩
  have hr_odd : r % 2 = 1 := by
    have h0 := (hO o0 ho0).2
    have hdiv := Int.emod_add_mul_ediv o0 (2 * g)
    have hmul : (2 * g * (o0 / (2 * g))) % 2 = 0 := by
      rw [mul_assoc]; exact Int.mul_emod_right 2 (g * (o0 / (2 * g)))
    dsimp only [r]
    omega
  have hr_pos : 0 < r := by omega
  let O_pos := O.filter (fun o => o % (2 * g) = r)
  let O_neg := O.filter (fun o => o % (2 * g) ≠ r)
  have hcard_split : O_pos.card + O_neg.card = O.card := by
    rw [← Finset.card_union_of_disjoint (Finset.disjoint_filter.mpr (fun _ _ h1 h2 => h2 h1))]
    congr 1; ext x; simp only [Finset.mem_union, O_pos, O_neg, Finset.mem_filter]
    constructor
    · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
    · intro h; by_cases hr' : x % (2 * g) = r; exact Or.inl ⟨h, hr'⟩; exact Or.inr ⟨h, hr'⟩
  have hmod_neg : ∀ o ∈ O_neg, o % (2 * g) = 2 * g - r := by
    intro o ho
    have hoO : o ∈ O := (Finset.mem_filter.mp ho).1
    have hner : o % (2 * g) ≠ r := (Finset.mem_filter.mp ho).2
    have hneo0 : o ≠ o0 := by
      intro h; subst h; exact hner rfl
    rcases hblocked o0 ho0 o hoO hneo0.symm with ⟨⟨k, hk⟩, _⟩ | ⟨⟨k, hk⟩, _⟩
    · exfalso
      apply hner
      have h1 : o = o0 + 2 * g * k := by omega
      rw [h1, Int.add_mul_emod_self_left]
    · have h1 : o = 2 * g * k - o0 := by omega
      have hdiv0 := Int.emod_add_mul_ediv o0 (2 * g)
      have h2 : o = (2 * g - r) + (2 * g) * (k - o0 / (2 * g) - 1) := by
        dsimp only [r]; linarith
      rw [h2, Int.add_mul_emod_self_left, Int.emod_eq_of_lt (by omega) (by omega)]
  -- Helper: elements with the same residue mod 2g map injectively under (· / (2*g))
  have hinj_mod : ∀ (S : Finset ℤ) (c : ℤ), (∀ x ∈ S, x % (2 * g) = c) →
      Set.InjOn (fun x : ℤ => x / (2 * g)) S := by
    intro S c hS x hx y hy hxy
    have h1 := Int.emod_add_mul_ediv x (2 * g)
    have h2 := Int.emod_add_mul_ediv y (2 * g)
    have hx' := hS x hx
    have hy' := hS y hy
    dsimp only at hxy
    rw [hx', hxy] at h1; rw [hy'] at h2
    exact h1.symm.trans h2
  by_cases hneg_empty : O_neg = ∅
  · -- Case 1: O = O_pos
    have hO_eq : O_pos = O := by
      have : O_neg.card = 0 := by rw [hneg_empty]; rfl
      have hle : O_pos.card = O.card := by omega
      exact Finset.eq_of_subset_of_card_le (Finset.filter_subset _ _) (by omega)
    have hO_mod : ∀ x ∈ O, x % (2 * g) = r := by
      intro x hx
      have : x ∈ O_pos := hO_eq.symm ▸ hx
      exact (Finset.mem_filter.mp this).2
    let omin := O.min' ⟨o0, ho0⟩
    let omax := O.max' ⟨o0, ho0⟩
    have homin : omin ∈ O := Finset.min'_mem O ⟨o0, ho0⟩
    have homax : omax ∈ O := Finset.max'_mem O ⟨o0, ho0⟩
    let kmin := omin / (2 * g)
    let kmax := omax / (2 * g)
    have himg_sub : O.image (fun x => x / (2 * g)) ⊆ Finset.Icc kmin kmax := by
      intro k hk
      rcases Finset.mem_image.mp hk with ⟨x, hx, rfl⟩
      rw [Finset.mem_Icc]
      have hle1 : omin ≤ x := Finset.min'_le O x hx
      have hle2 : x ≤ omax := Finset.le_max' O x hx
      exact ⟨Int.ediv_le_ediv (by omega) hle1, Int.ediv_le_ediv (by omega) hle2⟩
    have hcard_img : O.card ≤ (Finset.Icc kmin kmax).card := by
      rw [← Finset.card_image_of_injOn (hinj_mod O r hO_mod)]
      exact Finset.card_le_card himg_sub
    have hIcc_card : (Finset.Icc kmin kmax).card = (kmax + 1 - kmin).toNat := Int.card_Icc kmin kmax
    have hk_gap : 32 ≤ kmax - kmin := by omega
    have hmin_eq : omin = r + 2 * g * kmin := by
      have := Int.emod_add_mul_ediv omin (2 * g)
      rw [hO_mod omin homin] at this
      linarith
    have hmax_eq : omax = r + 2 * g * kmax := by
      have := Int.emod_add_mul_ediv omax (2 * g)
      rw [hO_mod omax homax] at this
      linarith
    have hgap : 64 * g ≤ omax - omin := by
      have : omax - omin = 2 * g * (kmax - kmin) := by linarith
      nlinarith
    have hne_mm : omin ≠ omax := by omega
    have hmin_pos : 0 < omin := (hO omin homin).1
    rcases hblocked omin homin omax homax hne_mm with ⟨_, habs⟩ | ⟨_, hsum⟩
    · rw [abs_le] at habs; omega
    · omega
  · -- Case 2: Both O_pos and O_neg are nonempty
    have hneg_ne : O_neg.Nonempty := Finset.nonempty_iff_ne_empty.mpr hneg_empty
    have hpos_ne : O_pos.Nonempty := ⟨o0, Finset.mem_filter.mpr ⟨ho0, rfl⟩⟩
    let a := O_pos.max' hpos_ne
    let b := O_neg.max' hneg_ne
    have ha_mem : a ∈ O_pos := Finset.max'_mem O_pos hpos_ne
    have hb_mem : b ∈ O_neg := Finset.max'_mem O_neg hneg_ne
    have haO : a ∈ O := (Finset.mem_filter.mp ha_mem).1
    have hbO : b ∈ O := (Finset.mem_filter.mp hb_mem).1
    have ha_mod : a % (2 * g) = r := (Finset.mem_filter.mp ha_mem).2
    have hb_mod : b % (2 * g) = 2 * g - r := hmod_neg b hb_mem
    have hb_ner : b % (2 * g) ≠ r := (Finset.mem_filter.mp hb_mem).2
    have hne_ab : a ≠ b := by
      intro h; rw [h] at ha_mod; exact hb_ner ha_mod
    have hnot_dvd_diff : ¬ (2 * g ∣ (b - a)) := by
      rintro ⟨k, hk⟩
      have h1 : b = a + 2 * g * k := by omega
      have h2 : b % (2 * g) = r := by
        rw [h1, Int.add_mul_emod_self_left, ha_mod]
      exact hb_ner h2
    have hsum_le : b + a ≤ 62 * g := by
      rcases hblocked a haO b hbO hne_ab with ⟨hd, _⟩ | ⟨_, hle⟩
      · exact absurd hd hnot_dvd_diff
      · exact hle
    let ka := a / (2 * g)
    let kb := b / (2 * g)
    have ha_eq : a = r + 2 * g * ka := by
      have := Int.emod_add_mul_ediv a (2 * g)
      rw [ha_mod] at this; linarith
    have hb_eq : b = (2 * g - r) + 2 * g * kb := by
      have := Int.emod_add_mul_ediv b (2 * g)
      rw [hb_mod] at this; linarith
    have hsum_k : ka + kb ≤ 30 := by
      have : b + a = 2 * g * (ka + kb + 1) := by linarith
      nlinarith
    have hpos_sub : O_pos.image (fun x => x / (2 * g)) ⊆ Finset.Icc 0 ka := by
      intro k hk
      rcases Finset.mem_image.mp hk with ⟨x, hx, rfl⟩
      rw [Finset.mem_Icc]
      have hx_pos : 0 < x := (hO x (Finset.mem_filter.mp hx).1).1
      have hx_le : x ≤ a := Finset.le_max' O_pos x hx
      exact ⟨Int.ediv_nonneg (by omega) (by omega), Int.ediv_le_ediv (by omega) hx_le⟩
    have hneg_sub : O_neg.image (fun x => x / (2 * g)) ⊆ Finset.Icc 0 kb := by
      intro k hk
      rcases Finset.mem_image.mp hk with ⟨x, hx, rfl⟩
      rw [Finset.mem_Icc]
      have hx_pos : 0 < x := (hO x (Finset.mem_filter.mp hx).1).1
      have hx_le : x ≤ b := Finset.le_max' O_neg x hx
      exact ⟨Int.ediv_nonneg (by omega) (by omega), Int.ediv_le_ediv (by omega) hx_le⟩
    have hpos_card : O_pos.card ≤ (Finset.Icc 0 ka).card := by
      rw [← Finset.card_image_of_injOn (hinj_mod O_pos r (fun x hx => (Finset.mem_filter.mp hx).2))]
      exact Finset.card_le_card hpos_sub
    have hneg_card : O_neg.card ≤ (Finset.Icc 0 kb).card := by
      rw [← Finset.card_image_of_injOn (hinj_mod O_neg (2 * g - r) hmod_neg)]
      exact Finset.card_le_card hneg_sub
    have hka_nn : 0 ≤ ka := Int.ediv_nonneg (by have := (hO a haO).1; omega) (by omega)
    have hkb_nn : 0 ≤ kb := Int.ediv_nonneg (by have := (hO b hbO).1; omega) (by omega)
    have hIcc_a : (Finset.Icc 0 ka).card = (ka + 1 - 0).toNat := Int.card_Icc 0 ka
    have hIcc_b : (Finset.Icc 0 kb).card = (kb + 1 - 0).toNat := Int.card_Icc 0 kb
    omega

/-- Exact positive-integer bridge for `m_odd ≥ 34` (covering `Odd35 -> Pos58` and `Odd37 -> Pos60`). -/
theorem pos_bridge (m_odd : ℕ) (hm : 34 ≤ m_odd)
    (hOdd : ∀ O : Finset ℤ, (∀ x ∈ O, 0 < x ∧ x % 2 = 1) → m_odd ≤ O.card →
      ∃ T ⊆ O, T.card = 7 ∧ IsDissoc T)
    (hPos24 : ∀ E : Finset ℤ, (∀ x ∈ E, 0 < x) → 24 ≤ E.card →
      (∃ T ⊆ E, T.card = 6 ∧ IsDissoc T) ∨
      (E.card = 24 ∧ ∃ g : ℤ, 0 < g ∧ ({g, 2 * g, 4 * g, 8 * g, 16 * g} : Finset ℤ) ⊆ E))
    (S : Finset ℤ) (hpos : ∀ x ∈ S, 0 < x) (hcard : 23 + m_odd ≤ S.card) :
    ∃ T ⊆ S, T.card = 7 ∧ IsDissoc T := by
  suffices ∀ (N : ℕ) (S : Finset ℤ), S.sum id = (N : ℤ) →
      (∀ x ∈ S, 0 < x) → 23 + m_odd ≤ S.card → ∃ T ⊆ S, T.card = 7 ∧ IsDissoc T by
    have hsum_nn : 0 ≤ S.sum id := Finset.sum_nonneg (fun x hx => le_of_lt (hpos x hx))
    exact this (S.sum id).toNat S (by omega) hpos hcard
  intro N
  induction N using Nat.strong_induction_on with
  | ind N ih =>
    intro S hsum hpos hcard
    let O := S.filter (fun x => x % 2 = 1)
    let E := S.filter (fun x => x % 2 = 0)
    have hOE_card : O.card + E.card = S.card := by
      have hdisj : Disjoint O E := by
        rw [Finset.disjoint_left]
        intro x hxO hxE
        have h1 := (Finset.mem_filter.mp hxO).2
        have h2 := (Finset.mem_filter.mp hxE).2
        omega
      rw [← Finset.card_union_of_disjoint hdisj]
      congr 1; ext x; simp only [Finset.mem_union, O, E, Finset.mem_filter]
      constructor
      · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
      · intro h
        have hm : x % 2 = 1 ∨ x % 2 = 0 := by omega
        rcases hm with h1 | h0; exact Or.inl ⟨h, h1⟩; exact Or.inr ⟨h, h0⟩
    by_cases hO_empty : O = ∅
    · have hall_even : ∀ x ∈ S, x % 2 = 0 := by
        intro x hx
        have hnot : x ∉ O := hO_empty ▸ Finset.notMem_empty x
        simp only [O, Finset.mem_filter, not_and] at hnot
        have := hnot hx
        omega
      let S' := S.image (fun x => x / 2)
      have hS_eq : S = S'.image (fun y => 2 * y) := by
        ext x
        simp only [S', Finset.mem_image]
        constructor
        · intro hx
          refine ⟨x / 2, ⟨x, hx, rfl⟩, ?_⟩
          have := hall_even x hx; omega
        · rintro ⟨y, ⟨z, hz, rfl⟩, rfl⟩
          have hze := hall_even z hz
          have : 2 * (z / 2) = z := by omega
          rwa [this]
      have hinj2 : Function.Injective (fun y : ℤ => 2 * y) := fun a b h => by dsimp only at h; omega
      have hcard' : 23 + m_odd ≤ S'.card := by
        have : S.card = S'.card := by
          rw [hS_eq, Finset.card_image_of_injective _ hinj2]
        omega
      have hpos' : ∀ y ∈ S', 0 < y := by
        intro y hy
        rcases Finset.mem_image.mp hy with ⟨x, hx, rfl⟩
        have hx1 := hpos x hx
        have hx2 := hall_even x hx
        omega
      have hsum_eq : S.sum id = 2 * S'.sum id := by
        rw [hS_eq, Finset.sum_image (fun a _ b _ h => hinj2 h)]
        change S'.sum (fun y => 2 * y) = 2 * S'.sum id
        rw [← Finset.mul_sum]; rfl
      have hS'_nn : 0 < S'.sum id := by
        have hne' : S'.Nonempty := Finset.card_pos.mp (by omega)
        exact Finset.sum_pos hpos' hne'
      have hlt : (S'.sum id).toNat < N := by omega
      rcases ih (S'.sum id).toNat hlt S' (by omega) hpos' hcard' with ⟨T', hT'sub, hT'card, hT'diss⟩
      refine ⟨T'.image (fun y => 2 * y), ?_, ?_, isDissoc_scale (by omega) hT'diss⟩
      · rw [hS_eq]; exact Finset.image_subset_image hT'sub
      · rw [Finset.card_image_of_injective _ hinj2, hT'card]
    · have hO_ne : O.Nonempty := Finset.nonempty_iff_ne_empty.mpr hO_empty
      by_cases hO_big : m_odd ≤ O.card
      · rcases hOdd O (fun x hx => ⟨hpos x (Finset.mem_filter.mp hx).1, (Finset.mem_filter.mp hx).2⟩) hO_big with
          ⟨T, hTsub, hTcard, hTdiss⟩
        exact ⟨T, hTsub.trans (Finset.filter_subset _ _), hTcard, hTdiss⟩
      · have hE_ge24 : 24 ≤ E.card := by omega
        let E' := E.image (fun x => x / 2)
        have hE_eq : E = E'.image (fun y => 2 * y) := by
          ext x
          simp only [E', Finset.mem_image]
          constructor
          · intro hx
            have hxe := (Finset.mem_filter.mp hx).2
            exact ⟨x / 2, ⟨x, hx, rfl⟩, by omega⟩
          · rintro ⟨y, ⟨z, hz, rfl⟩, rfl⟩
            have hze := (Finset.mem_filter.mp hz).2
            have : 2 * (z / 2) = z := by omega
            rwa [this]
        have hinj2 : Function.Injective (fun y : ℤ => 2 * y) := fun a b h => by dsimp only at h; omega
        have hE'_card : E'.card = E.card := by
          rw [hE_eq, Finset.card_image_of_injective _ hinj2]
        have hE'_pos : ∀ y ∈ E', 0 < y := by
          intro y hy
          rcases Finset.mem_image.mp hy with ⟨x, hx, rfl⟩
          have hx1 := hpos x (Finset.mem_filter.mp hx).1
          have hx2 := (Finset.mem_filter.mp hx).2
          omega
        rcases hPos24 E' hE'_pos (by omega) with ⟨T', hT'sub, hT'card, hT'diss⟩ | ⟨hE'_24, g, hg, hPsub⟩
        · rcases hO_ne with ⟨o, ho⟩
          let T6 := T'.image (fun y => 2 * y)
          have hT6_sub : T6 ⊆ E := by
            rw [hE_eq]; exact Finset.image_subset_image hT'sub
          have hT6_even : ∀ x ∈ T6, x % 2 = 0 := fun x hx => (Finset.mem_filter.mp (hT6_sub hx)).2
          have ho_odd : o % 2 = 1 := (Finset.mem_filter.mp ho).2
          have ho_not : o ∉ T6 := fun h => by have := hT6_even o h; omega
          refine ⟨insert o T6, ?_, ?_, isDissoc_insert_odd_to_even hT6_even ho_odd (isDissoc_scale (by omega) hT'diss)⟩
          · intro x hx
            rcases Finset.mem_insert.mp hx with rfl | hx6
            · exact (Finset.mem_filter.mp ho).1
            · exact (Finset.mem_filter.mp (hT6_sub hx6)).1
          · rw [Finset.card_insert_of_notMem ho_not, Finset.card_image_of_injective _ hinj2, hT'card]
        · have hO_ge33 : 33 ≤ O.card := by omega
          have hP5_sub : P5 g ⊆ E := by
            intro x hx
            rw [hE_eq]
            simp only [P5, Finset.mem_insert, Finset.mem_singleton] at hx
            rcases hx with rfl | rfl | rfl | rfl | rfl
            · exact Finset.mem_image.mpr ⟨g, hPsub (by simp), by ring⟩
            · exact Finset.mem_image.mpr ⟨2 * g, hPsub (by simp), by ring⟩
            · exact Finset.mem_image.mpr ⟨4 * g, hPsub (by simp), by ring⟩
            · exact Finset.mem_image.mpr ⟨8 * g, hPsub (by simp), by ring⟩
            · exact Finset.mem_image.mpr ⟨16 * g, hPsub (by simp), by ring⟩
          rcases powers5_even_odd_cap g hg O
            (fun x hx => ⟨hpos x (Finset.mem_filter.mp hx).1, (Finset.mem_filter.mp hx).2⟩) hO_ge33 with
            ⟨T, hTsub, hTcard, hTdiss⟩
          refine ⟨T, ?_, hTcard, hTdiss⟩
          intro x hx
          rcases Finset.mem_union.mp (hTsub hx) with hxP | hxO
          · exact (Finset.mem_filter.mp (hP5_sub hxP)).1
          · exact (Finset.mem_filter.mp hxO).1

/-- Sign-doubling transfer: if every `m` positive integers contain a dissociated `k`-subset,
then every `2*m` arbitrary integers contain a dissociated `k`-subset. -/
theorem pos_implies_int_double (m k : ℕ)
    (hPos : ∀ S : Finset ℤ, (∀ x ∈ S, 0 < x) → m ≤ S.card → ∃ T ⊆ S, T.card = k ∧ IsDissoc T)
    (S : Finset ℤ) (hcard : 2 * m ≤ S.card) :
    ∃ T ⊆ S, T.card = k ∧ IsDissoc T := by
  let S0 := S.erase 0
  let Spos := S0.filter (fun x => 0 < x)
  let Sneg := S0.filter (fun x => ¬ (0 < x))
  have hS0_card : S.card - 1 ≤ S0.card := by
    dsimp only [S0]
    by_cases h0 : (0 : ℤ) ∈ S
    · rw [Finset.card_erase_of_mem h0]
    · rw [Finset.erase_eq_of_notMem h0]; omega
  have hsplit : Spos.card + Sneg.card = S0.card := by
    rw [← Finset.card_union_of_disjoint (Finset.disjoint_filter.mpr (fun _ _ h1 h2 => h2 h1))]
    congr 1; ext x; simp only [Finset.mem_union, Spos, Sneg, Finset.mem_filter]
    constructor
    · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
    · intro h; by_cases hp : 0 < x; exact Or.inl ⟨h, hp⟩; exact Or.inr ⟨h, hp⟩
  have hmax : m ≤ Spos.card ∨ m ≤ Sneg.card := by omega
  rcases hmax with hp | hn
  · rcases hPos Spos (fun x hx => (Finset.mem_filter.mp hx).2) hp with ⟨T, hTsub, hTcard, hTdiss⟩
    exact ⟨T, hTsub.trans ((Finset.filter_subset _ _).trans (Finset.erase_subset 0 S)), hTcard, hTdiss⟩
  · let Sneg' := Sneg.image (fun x => -x)
    have hinj : Function.Injective (fun x : ℤ => -x) := neg_injective
    have hcard' : m ≤ Sneg'.card := by
      rw [Finset.card_image_of_injective _ hinj]; exact hn
    have hpos' : ∀ y ∈ Sneg', 0 < y := by
      intro y hy
      rcases Finset.mem_image.mp hy with ⟨x, hx, rfl⟩
      have hx0 : x ∈ S0 := (Finset.mem_filter.mp hx).1
      have hne0 : x ≠ 0 := (Finset.mem_erase.mp hx0).1
      have hnotp : ¬ (0 < x) := (Finset.mem_filter.mp hx).2
      omega
    rcases hPos Sneg' hpos' hcard' with ⟨T', hT'sub, hT'card, hT'diss⟩
    let T := T'.image (fun y => -y)
    refine ⟨T, ?_, ?_, isDissoc_neg_image hT'diss⟩
    · intro x hx
      rcases Finset.mem_image.mp hx with ⟨y, hy, rfl⟩
      rcases Finset.mem_image.mp (hT'sub hy) with ⟨z, hz, hzy⟩
      have hzx : -y = z := by omega
      rw [hzx]
      exact Finset.erase_subset 0 S (Finset.filter_subset _ _ hz)
    · rw [Finset.card_image_of_injective _ hinj, hT'card]

/-- Main bundled pure-kernel theorem:
(1) `powers5_even_odd_cap`: `{2g, 4g, 8g, 16g, 32g}` plus any `≥ 33` positive odd integers
    contains a dissociated 7-subset;
(2) `Odd35 ∧ UniquePos24_P5 → Pos58 ∧ Int116 ∧ Int128`;
(3) `Odd37 ∧ UniquePos24_P5 → Pos60 ∧ Int120 ∧ Int128`. -/
theorem main :
    (∀ g : ℤ, 0 < g → ∀ O : Finset ℤ, (∀ x ∈ O, 0 < x ∧ x % 2 = 1) → 33 ≤ O.card →
      ∃ T ⊆ ({2 * g, 4 * g, 8 * g, 16 * g, 32 * g} : Finset ℤ) ∪ O, T.card = 7 ∧
        (∀ A ⊆ T, ∀ B ⊆ T, A.sum id = B.sum id → A = B)) ∧
    ((∀ O : Finset ℤ, (∀ x ∈ O, 0 < x ∧ x % 2 = 1) → 35 ≤ O.card →
        ∃ T ⊆ O, T.card = 7 ∧ (∀ A ⊆ T, ∀ B ⊆ T, A.sum id = B.sum id → A = B)) →
      (∀ E : Finset ℤ, (∀ x ∈ E, 0 < x) → 24 ≤ E.card →
        (∃ T ⊆ E, T.card = 6 ∧ (∀ A ⊆ T, ∀ B ⊆ T, A.sum id = B.sum id → A = B)) ∨
        (E.card = 24 ∧ ∃ g : ℤ, 0 < g ∧ ({g, 2 * g, 4 * g, 8 * g, 16 * g} : Finset ℤ) ⊆ E)) →
      (∀ S : Finset ℤ, (∀ x ∈ S, 0 < x) → 58 ≤ S.card →
        ∃ T ⊆ S, T.card = 7 ∧ (∀ A ⊆ T, ∀ B ⊆ T, A.sum id = B.sum id → A = B)) ∧
      (∀ S : Finset ℤ, 116 ≤ S.card →
        ∃ T ⊆ S, T.card = 7 ∧ (∀ A ⊆ T, ∀ B ⊆ T, A.sum id = B.sum id → A = B))) ∧
    ((∀ O : Finset ℤ, (∀ x ∈ O, 0 < x ∧ x % 2 = 1) → 37 ≤ O.card →
        ∃ T ⊆ O, T.card = 7 ∧ (∀ A ⊆ T, ∀ B ⊆ T, A.sum id = B.sum id → A = B)) →
      (∀ E : Finset ℤ, (∀ x ∈ E, 0 < x) → 24 ≤ E.card →
        (∃ T ⊆ E, T.card = 6 ∧ (∀ A ⊆ T, ∀ B ⊆ T, A.sum id = B.sum id → A = B)) ∨
        (E.card = 24 ∧ ∃ g : ℤ, 0 < g ∧ ({g, 2 * g, 4 * g, 8 * g, 16 * g} : Finset ℤ) ⊆ E)) →
      (∀ S : Finset ℤ, (∀ x ∈ S, 0 < x) → 60 ≤ S.card →
        ∃ T ⊆ S, T.card = 7 ∧ (∀ A ⊆ T, ∀ B ⊆ T, A.sum id = B.sum id → A = B)) ∧
      (∀ S : Finset ℤ, 120 ≤ S.card →
        ∃ T ⊆ S, T.card = 7 ∧ (∀ A ⊆ T, ∀ B ⊆ T, A.sum id = B.sum id → A = B))) := by
  refine ⟨?_, ?_, ?_⟩
  · intro g hg O hO hcard
    exact powers5_even_odd_cap g hg O hO hcard
  · intro hOdd35 hPos24
    have hPos58 : ∀ S : Finset ℤ, (∀ x ∈ S, 0 < x) → 58 ≤ S.card →
        ∃ T ⊆ S, T.card = 7 ∧ IsDissoc T :=
      fun S hpos hcard => pos_bridge 35 (by omega) hOdd35 hPos24 S hpos hcard
    refine ⟨hPos58, ?_⟩
    intro S hcard
    exact pos_implies_int_double 58 7 hPos58 S hcard
  · intro hOdd37 hPos24
    have hPos60 : ∀ S : Finset ℤ, (∀ x ∈ S, 0 < x) → 60 ≤ S.card →
        ∃ T ⊆ S, T.card = 7 ∧ IsDissoc T :=
      fun S hpos hcard => pos_bridge 37 (by omega) hOdd37 hPos24 S hpos hcard
    refine ⟨hPos60, ?_⟩
    intro S hcard
    exact pos_implies_int_double 60 7 hPos60 S hcard

end Even24Odd34Bridge
