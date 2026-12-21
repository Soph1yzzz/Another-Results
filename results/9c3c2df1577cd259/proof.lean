import Mathlib.Basic.Real.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Max
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-!
# Real-to-Rational AP-Window Collision Reduction for Dissociated & Even-Free 7-Subsets

For any real `a > 0`, `d > 0`, and any 7-element index subset `S ⊆ {0, ..., 45}`,
an imbalanced subset-sum collision in `{a + i * d : i ∈ S}` forces `a / d = p / h`
with `(h, p)` in one of the five exact ranges:
- `h = 1, 1 ≤ p ≤ 126`
- `h = 2, 1 ≤ p ≤ 83`
- `h = 3, 1 ≤ p ≤ 79`
- `h = 4, 1 ≤ p ≤ 35`
- `h = 5, 1 ≤ p ≤ 30`

For even relations (`Even (|A| + |B|)`), only `h ∈ {0, 2, 4}` occur, so any imbalanced
even collision forces `a / d = p / 2` (`1 ≤ p ≤ 83`) or `a / d = p / 4` (`1 ≤ p ≤ 35`).
Moreover, all five upper bounds `(126, 83, 79, 35, 30)` are sharp.
-/

namespace APWindowReduction

open Finset

/-- Maximum numerator `M_h` for imbalance `h ∈ {1, 2, 3, 4, 5}` on window `{0, ..., 45}` and `k = 7`. -/
def maxNumerator (h : ℕ) : ℕ :=
  match h with
  | 1 => 126
  | 2 => 83
  | 3 => 79
  | 4 => 35
  | 5 => 30
  | _ => 0

/-- Twice the sum of any `m`-element set of natural numbers is at least `m * (m - 1)`. -/
lemma two_mul_sum_ge (X : Finset ℕ) : X.card * (X.card - 1) ≤ 2 * ∑ i ∈ X, i := by
  induction hn : X.card generalizing X with
  | zero => simp
  | succ k ih =>
    have hne : X.Nonempty := Finset.card_pos.mp (by omega)
    let M := X.max' hne
    have hM_mem : M ∈ X := Finset.max'_mem X hne
    have hsub : X ⊆ Finset.range (M + 1) := by
      intro x hx
      rw [Finset.mem_range]
      have hle : x ≤ M := Finset.le_max' X x hx
      omega
    have hcard_le : X.card ≤ M + 1 := by
      simpa using Finset.card_le_card hsub
    have hM_ge : k ≤ M := by omega
    have hcard_erase : (X.erase M).card = k := by
      rw [Finset.card_erase_of_mem hM_mem, hn]
      omega
    have hih := ih (X.erase M) hcard_erase
    have hsum : ∑ i ∈ X, i = (∑ i ∈ X.erase M, i) + M := by
      rw [← Finset.add_sum_erase X (fun i => i) hM_mem]
      ring
    rw [hsum]
    have hmul : (k + 1) * k = k * (k - 1) + 2 * k := by
      cases k with
      | zero => simp
      | succ j =>
        simp only [Nat.add_sub_cancel]
        ring
    have hsimp : (k + 1) * (k + 1 - 1) = (k + 1) * k := by rfl
    rw [hsimp, hmul]
    omega

/-- Twice the sum of any `m`-element subset of `{0, ..., N}` is at most `2 * m * N - m * (m - 1)`. -/
lemma two_mul_sum_le (X : Finset ℕ) (N : ℕ) (hX : ∀ i ∈ X, i ≤ N) :
    2 * ∑ i ∈ X, i + X.card * (X.card - 1) ≤ 2 * X.card * N := by
  let Y := X.image (fun i => N - i)
  have hinj : Set.InjOn (fun i => N - i) (X : Set ℕ) := by
    intro x hx y hy hxy
    have hx' : x ≤ N := hX x hx
    have hy' : y ≤ N := hX y hy
    dsimp only at hxy
    omega
  have hY_card : Y.card = X.card := Finset.card_image_of_injOn hinj
  have hY_sum : ∑ j ∈ Y, j = ∑ i ∈ X, (N - i) := Finset.sum_image (by
    intro x hx y hy hxy
    exact hinj hx hy hxy)
  have hlow := two_mul_sum_ge Y
  rw [hY_card, hY_sum] at hlow
  have hcomp : (∑ i ∈ X, (N - i)) + (∑ i ∈ X, i) = X.card * N := by
    rw [← Finset.sum_add_distrib]
    have hpt : ∑ i ∈ X, (N - i + i) = ∑ _i ∈ X, N := by
      apply Finset.sum_congr rfl
      intro i hi
      have hi' : i ≤ N := hX i hi
      omega
    rw [hpt, Finset.sum_const, smul_eq_mul]
  have hmul_assoc : 2 * (X.card * N) = 2 * X.card * N := by ring
  omega

/-- Arithmetic upper bound on `∑ B - ∑ A` when `A, B ⊆ {0, ..., 45}` are disjoint, nonempty,
    `|A| + |B| ≤ 7`, and `h = |A| - |B| ≥ 1`. -/
lemma imbalance_sum_diff_le (A B : Finset ℕ)
    (hA45 : ∀ i ∈ A, i ≤ 45) (hB45 : ∀ j ∈ B, j ≤ 45)
    (hBne : B.Nonempty) (hsum_card : A.card + B.card ≤ 7)
    (hgt : B.card < A.card) :
    let h := A.card - B.card
    1 ≤ h ∧ h ≤ 5 ∧ ∑ j ∈ B, j ≤ ∑ i ∈ A, i + maxNumerator h := by
  have hBpos : 1 ≤ B.card := Finset.card_pos.mpr hBne
  have hAlow := two_mul_sum_ge A
  have hBup := two_mul_sum_le B 45 hB45
  set m := B.card
  set h := A.card - B.card
  have hAcard : A.card = m + h := by omega
  have h1 : 1 ≤ h := by omega
  have h5 : h ≤ 5 := by omega
  refine ⟨h1, h5, ?_⟩
  rw [hAcard] at hAlow
  have hcases : h = 1 ∨ h = 2 ∨ h = 3 ∨ h = 4 ∨ h = 5 := by omega
  rcases hcases with hh | hh | hh | hh | hh
  · have hm : m = 1 ∨ m = 2 ∨ m = 3 := by omega
    rcases hm with hm | hm | hm <;> simp only [hh, maxNumerator, hm] at hAlow hBup ⊢ <;> omega
  · have hm : m = 1 ∨ m = 2 := by omega
    rcases hm with hm | hm <;> simp only [hh, maxNumerator, hm] at hAlow hBup ⊢ <;> omega
  · have hm : m = 1 ∨ m = 2 := by omega
    rcases hm with hm | hm <;> simp only [hh, maxNumerator, hm] at hAlow hBup ⊢ <;> omega
  · have hm : m = 1 := by omega
    simp only [hh, maxNumerator, hm] at hAlow hBup ⊢
    omega
  · have hm : m = 1 := by omega
    simp only [hh, maxNumerator, hm] at hAlow hBup ⊢
    omega

/-- Factor `d` out of `∑_{i ∈ X} (i : ℝ) * d`. -/
lemma sum_mul_nat_real (X : Finset ℕ) (d : ℝ) :
    ∑ i ∈ X, (i : ℝ) * d = ((∑ i ∈ X, i : ℕ) : ℝ) * d := by
  classical
  induction X using Finset.induction_on with
  | empty => simp
  | @insert x s hx ih =>
    rw [Finset.sum_insert hx, Finset.sum_insert hx, ih]
    push_cast
    ring

/-- Linear AP sum expansion: `∑_{i ∈ X} (a + i * d) = |X| * a + (∑_{i ∈ X} i) * d`. -/
lemma sum_ap_eq (X : Finset ℕ) (a d : ℝ) :
    ∑ i ∈ X, (a + (i : ℝ) * d) = (X.card : ℝ) * a + ((∑ i ∈ X, i : ℕ) : ℝ) * d := by
  rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, sum_mul_nat_real]

/-- Dissociated 7-subset collision reduction over all real `a > 0, d > 0`. -/
lemma ap46_collision_reduction
    (a d : ℝ) (ha : 0 < a) (hd : 0 < d)
    (S A B : Finset ℕ)
    (hS45 : ∀ i ∈ S, i ≤ 45) (hScard : S.card = 7)
    (hAS : A ⊆ S) (hBS : B ⊆ S) (hdisj : Disjoint A B)
    (hAne : A.Nonempty) (hBne : B.Nonempty)
    (hcoll : ∑ i ∈ A, (a + (i : ℝ) * d) = ∑ j ∈ B, (a + (j : ℝ) * d)) :
    (A.card = B.card ∧ ∑ i ∈ A, i = ∑ j ∈ B, j) ∨
    (∃ h p : ℕ,
      ((h = 1 ∧ 1 ≤ p ∧ p ≤ 126) ∨
       (h = 2 ∧ 1 ≤ p ∧ p ≤ 83) ∨
       (h = 3 ∧ 1 ≤ p ∧ p ≤ 79) ∨
       (h = 4 ∧ 1 ≤ p ∧ p ≤ 35) ∨
       (h = 5 ∧ 1 ≤ p ∧ p ≤ 30)) ∧
      a / d = (p : ℝ) / (h : ℝ)) := by
  have hsum_card : A.card + B.card ≤ 7 := by
    have hu : (A ∪ B).card ≤ S.card := Finset.card_le_card (Finset.union_subset hAS hBS)
    rw [Finset.card_union_of_disjoint hdisj, hScard] at hu
    exact hu
  have hA45 : ∀ i ∈ A, i ≤ 45 := fun i hi => hS45 i (hAS hi)
  have hB45 : ∀ j ∈ B, j ≤ 45 := fun j hj => hS45 j (hBS hj)
  rw [sum_ap_eq, sum_ap_eq] at hcoll
  rcases lt_trichotomy A.card B.card with hlt | heq | hgt
  · right
    have hbound := imbalance_sum_diff_le B A hB45 hA45 hAne (by omega) hlt
    rcases hbound with ⟨h1, h5, hdiff_le⟩
    set h := B.card - A.card
    have hcast_h : (B.card : ℝ) - (A.card : ℝ) = (h : ℝ) := by
      rw [← Nat.cast_sub (le_of_lt hlt)]
    have h_pos_real : (0 : ℝ) < (h : ℝ) := by exact_mod_cast (by omega : 0 < h)
    have hsum_gt : ∑ j ∈ B, j < ∑ i ∈ A, i := by
      by_contra hle
      push Not at hle
      have hle_r : ((∑ i ∈ A, i : ℕ) : ℝ) ≤ ((∑ j ∈ B, j : ℕ) : ℝ) := by exact_mod_cast hle
      have hcard_lt_r : (A.card : ℝ) < (B.card : ℝ) := by exact_mod_cast hlt
      nlinarith
    set p := (∑ i ∈ A, i) - (∑ j ∈ B, j)
    have hp1 : 1 ≤ p := by omega
    have hple : p ≤ maxNumerator h := by omega
    have hcast_p : ((∑ i ∈ A, i : ℕ) : ℝ) - ((∑ j ∈ B, j : ℕ) : ℝ) = (p : ℝ) := by
      rw [← Nat.cast_sub (le_of_lt hsum_gt)]
    have heq_ha : (h : ℝ) * a = (p : ℝ) * d := by
      calc (h : ℝ) * a = ((B.card : ℝ) - (A.card : ℝ)) * a := by rw [hcast_h]
      _ = (((∑ i ∈ A, i : ℕ) : ℝ) - ((∑ j ∈ B, j : ℕ) : ℝ)) * d := by linarith
      _ = (p : ℝ) * d := by rw [hcast_p]
    have hd_ne : d ≠ 0 := ne_of_gt hd
    have hh_ne : (h : ℝ) ≠ 0 := ne_of_gt h_pos_real
    have hratio : a / d = (p : ℝ) / (h : ℝ) := by
      rw [div_eq_div_iff hd_ne hh_ne]; linarith
    refine ⟨h, p, ?_, hratio⟩
    have hcases : h = 1 ∨ h = 2 ∨ h = 3 ∨ h = 4 ∨ h = 5 := by omega
    rcases hcases with hh | hh | hh | hh | hh <;>
      simp only [hh, maxNumerator] at hple
    · exact Or.inl ⟨hh, hp1, hple⟩
    · exact Or.inr (Or.inl ⟨hh, hp1, hple⟩)
    · exact Or.inr (Or.inr (Or.inl ⟨hh, hp1, hple⟩))
    · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨hh, hp1, hple⟩)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨hh, hp1, hple⟩)))
  · left
    refine ⟨heq, ?_⟩
    rw [heq] at hcoll
    have hsum_eq_r : ((∑ i ∈ A, i : ℕ) : ℝ) * d = ((∑ j ∈ B, j : ℕ) : ℝ) * d := by linarith
    have hsum_eq_r' : ((∑ i ∈ A, i : ℕ) : ℝ) = ((∑ j ∈ B, j : ℕ) : ℝ) :=
      mul_right_cancel₀ (ne_of_gt hd) hsum_eq_r
    exact_mod_cast hsum_eq_r'
  · right
    have hbound := imbalance_sum_diff_le A B hA45 hB45 hBne hsum_card hgt
    rcases hbound with ⟨h1, h5, hdiff_le⟩
    set h := A.card - B.card
    have hcast_h : (A.card : ℝ) - (B.card : ℝ) = (h : ℝ) := by
      rw [← Nat.cast_sub (le_of_lt hgt)]
    have h_pos_real : (0 : ℝ) < (h : ℝ) := by exact_mod_cast (by omega : 0 < h)
    have hsum_gt : ∑ i ∈ A, i < ∑ j ∈ B, j := by
      by_contra hle
      push Not at hle
      have hle_r : ((∑ j ∈ B, j : ℕ) : ℝ) ≤ ((∑ i ∈ A, i : ℕ) : ℝ) := by exact_mod_cast hle
      have hcard_lt_r : (B.card : ℝ) < (A.card : ℝ) := by exact_mod_cast hgt
      nlinarith
    set p := (∑ j ∈ B, j) - (∑ i ∈ A, i)
    have hp1 : 1 ≤ p := by omega
    have hple : p ≤ maxNumerator h := by omega
    have hcast_p : ((∑ j ∈ B, j : ℕ) : ℝ) - ((∑ i ∈ A, i : ℕ) : ℝ) = (p : ℝ) := by
      rw [← Nat.cast_sub (le_of_lt hsum_gt)]
    have heq_ha : (h : ℝ) * a = (p : ℝ) * d := by
      calc (h : ℝ) * a = ((A.card : ℝ) - (B.card : ℝ)) * a := by rw [hcast_h]
      _ = (((∑ j ∈ B, j : ℕ) : ℝ) - ((∑ i ∈ A, i : ℕ) : ℝ)) * d := by linarith
      _ = (p : ℝ) * d := by rw [hcast_p]
    have hd_ne : d ≠ 0 := ne_of_gt hd
    have hh_ne : (h : ℝ) ≠ 0 := ne_of_gt h_pos_real
    have hratio : a / d = (p : ℝ) / (h : ℝ) := by
      rw [div_eq_div_iff hd_ne hh_ne]; linarith
    refine ⟨h, p, ?_, hratio⟩
    have hcases : h = 1 ∨ h = 2 ∨ h = 3 ∨ h = 4 ∨ h = 5 := by omega
    rcases hcases with hh | hh | hh | hh | hh <;>
      simp only [hh, maxNumerator] at hple
    · exact Or.inl ⟨hh, hp1, hple⟩
    · exact Or.inr (Or.inl ⟨hh, hp1, hple⟩)
    · exact Or.inr (Or.inr (Or.inl ⟨hh, hp1, hple⟩))
    · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨hh, hp1, hple⟩)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨hh, hp1, hple⟩)))

/-- Even-relation specialization: only `h ∈ {0, 2, 4}` occur. -/
lemma ap46_even_collision_reduction
    (a d : ℝ) (ha : 0 < a) (hd : 0 < d)
    (S A B : Finset ℕ)
    (hS45 : ∀ i ∈ S, i ≤ 45) (hScard : S.card = 7)
    (hAS : A ⊆ S) (hBS : B ⊆ S) (hdisj : Disjoint A B)
    (hAne : A.Nonempty) (hBne : B.Nonempty)
    (heven : Even (A.card + B.card))
    (hcoll : ∑ i ∈ A, (a + (i : ℝ) * d) = ∑ j ∈ B, (a + (j : ℝ) * d)) :
    (A.card = B.card ∧ ∑ i ∈ A, i = ∑ j ∈ B, j) ∨
    ((∃ p : ℕ, 1 ≤ p ∧ p ≤ 83 ∧ a / d = (p : ℝ) / 2) ∨
     (∃ p : ℕ, 1 ≤ p ∧ p ≤ 35 ∧ a / d = (p : ℝ) / 4)) := by
  have hsum_card : A.card + B.card ≤ 7 := by
    have hu : (A ∪ B).card ≤ S.card := Finset.card_le_card (Finset.union_subset hAS hBS)
    rw [Finset.card_union_of_disjoint hdisj, hScard] at hu
    exact hu
  have hA45 : ∀ i ∈ A, i ≤ 45 := fun i hi => hS45 i (hAS hi)
  have hB45 : ∀ j ∈ B, j ≤ 45 := fun j hj => hS45 j (hBS hj)
  rw [sum_ap_eq, sum_ap_eq] at hcoll
  rcases heven with ⟨r, hr⟩
  rcases lt_trichotomy A.card B.card with hlt | heq | hgt
  · right
    have hbound := imbalance_sum_diff_le B A hB45 hA45 hAne (by omega) hlt
    rcases hbound with ⟨h1, h5, hdiff_le⟩
    set h := B.card - A.card
    have hcast_h : (B.card : ℝ) - (A.card : ℝ) = (h : ℝ) := by
      rw [← Nat.cast_sub (le_of_lt hlt)]
    have h_pos_real : (0 : ℝ) < (h : ℝ) := by exact_mod_cast (by omega : 0 < h)
    have hsum_gt : ∑ j ∈ B, j < ∑ i ∈ A, i := by
      by_contra hle
      push Not at hle
      have hle_r : ((∑ i ∈ A, i : ℕ) : ℝ) ≤ ((∑ j ∈ B, j : ℕ) : ℝ) := by exact_mod_cast hle
      have hcard_lt_r : (A.card : ℝ) < (B.card : ℝ) := by exact_mod_cast hlt
      nlinarith
    set p := (∑ i ∈ A, i) - (∑ j ∈ B, j)
    have hp1 : 1 ≤ p := by omega
    have hple : p ≤ maxNumerator h := by omega
    have hcast_p : ((∑ i ∈ A, i : ℕ) : ℝ) - ((∑ j ∈ B, j : ℕ) : ℝ) = (p : ℝ) := by
      rw [← Nat.cast_sub (le_of_lt hsum_gt)]
    have heq_ha : (h : ℝ) * a = (p : ℝ) * d := by
      calc (h : ℝ) * a = ((B.card : ℝ) - (A.card : ℝ)) * a := by rw [hcast_h]
      _ = (((∑ i ∈ A, i : ℕ) : ℝ) - ((∑ j ∈ B, j : ℕ) : ℝ)) * d := by linarith
      _ = (p : ℝ) * d := by rw [hcast_p]
    have hd_ne : d ≠ 0 := ne_of_gt hd
    have hh_ne : (h : ℝ) ≠ 0 := ne_of_gt h_pos_real
    have hratio : a / d = (p : ℝ) / (h : ℝ) := by
      rw [div_eq_div_iff hd_ne hh_ne]; linarith
    have h24 : h = 2 ∨ h = 4 := by omega
    rcases h24 with hh | hh
    · left; refine ⟨p, hp1, ?_, ?_⟩
      · simpa [hh, maxNumerator] using hple
      · simpa [hh] using hratio
    · right; refine ⟨p, hp1, ?_, ?_⟩
      · simpa [hh, maxNumerator] using hple
      · simpa [hh] using hratio
  · left
    refine ⟨heq, ?_⟩
    rw [heq] at hcoll
    have hsum_eq_r : ((∑ i ∈ A, i : ℕ) : ℝ) * d = ((∑ j ∈ B, j : ℕ) : ℝ) * d := by linarith
    have hsum_eq_r' : ((∑ i ∈ A, i : ℕ) : ℝ) = ((∑ j ∈ B, j : ℕ) : ℝ) :=
      mul_right_cancel₀ (ne_of_gt hd) hsum_eq_r
    exact_mod_cast hsum_eq_r'
  · right
    have hbound := imbalance_sum_diff_le A B hA45 hB45 hBne hsum_card hgt
    rcases hbound with ⟨h1, h5, hdiff_le⟩
    set h := A.card - B.card
    have hcast_h : (A.card : ℝ) - (B.card : ℝ) = (h : ℝ) := by
      rw [← Nat.cast_sub (le_of_lt hgt)]
    have h_pos_real : (0 : ℝ) < (h : ℝ) := by exact_mod_cast (by omega : 0 < h)
    have hsum_gt : ∑ i ∈ A, i < ∑ j ∈ B, j := by
      by_contra hle
      push Not at hle
      have hle_r : ((∑ j ∈ B, j : ℕ) : ℝ) ≤ ((∑ i ∈ A, i : ℕ) : ℝ) := by exact_mod_cast hle
      have hcard_lt_r : (B.card : ℝ) < (A.card : ℝ) := by exact_mod_cast hgt
      nlinarith
    set p := (∑ j ∈ B, j) - (∑ i ∈ A, i)
    have hp1 : 1 ≤ p := by omega
    have hple : p ≤ maxNumerator h := by omega
    have hcast_p : ((∑ j ∈ B, j : ℕ) : ℝ) - ((∑ i ∈ A, i : ℕ) : ℝ) = (p : ℝ) := by
      rw [← Nat.cast_sub (le_of_lt hsum_gt)]
    have heq_ha : (h : ℝ) * a = (p : ℝ) * d := by
      calc (h : ℝ) * a = ((A.card : ℝ) - (B.card : ℝ)) * a := by rw [hcast_h]
      _ = (((∑ j ∈ B, j : ℕ) : ℝ) - ((∑ i ∈ A, i : ℕ) : ℝ)) * d := by linarith
      _ = (p : ℝ) * d := by rw [hcast_p]
    have hd_ne : d ≠ 0 := ne_of_gt hd
    have hh_ne : (h : ℝ) ≠ 0 := ne_of_gt h_pos_real
    have hratio : a / d = (p : ℝ) / (h : ℝ) := by
      rw [div_eq_div_iff hd_ne hh_ne]; linarith
    have h24 : h = 2 ∨ h = 4 := by omega
    rcases h24 with hh | hh
    · left; refine ⟨p, hp1, ?_, ?_⟩
      · simpa [hh, maxNumerator] using hple
      · simpa [hh] using hratio
    · right; refine ⟨p, hp1, ?_, ?_⟩
      · simpa [hh, maxNumerator] using hple
      · simpa [hh] using hratio

/-- Helper predicate for sharpness witnesses achieving exact numerator `M` at imbalance `h`. -/
lemma sharpness_witnesses :
    (∃ S A B : Finset ℕ, (∀ i ∈ S, i ≤ 45) ∧ S.card = 7 ∧ A ⊆ S ∧ B ⊆ S ∧ Disjoint A B ∧
      A.Nonempty ∧ B.Nonempty ∧ A.card = B.card + 1 ∧ ∑ j ∈ B, j = ∑ i ∈ A, i + 126) ∧
    (∃ S A B : Finset ℕ, (∀ i ∈ S, i ≤ 45) ∧ S.card = 7 ∧ A ⊆ S ∧ B ⊆ S ∧ Disjoint A B ∧
      A.Nonempty ∧ B.Nonempty ∧ A.card = B.card + 2 ∧ ∑ j ∈ B, j = ∑ i ∈ A, i + 83) ∧
    (∃ S A B : Finset ℕ, (∀ i ∈ S, i ≤ 45) ∧ S.card = 7 ∧ A ⊆ S ∧ B ⊆ S ∧ Disjoint A B ∧
      A.Nonempty ∧ B.Nonempty ∧ A.card = B.card + 3 ∧ ∑ j ∈ B, j = ∑ i ∈ A, i + 79) ∧
    (∃ S A B : Finset ℕ, (∀ i ∈ S, i ≤ 45) ∧ S.card = 7 ∧ A ⊆ S ∧ B ⊆ S ∧ Disjoint A B ∧
      A.Nonempty ∧ B.Nonempty ∧ A.card = B.card + 4 ∧ ∑ j ∈ B, j = ∑ i ∈ A, i + 35) ∧
    (∃ S A B : Finset ℕ, (∀ i ∈ S, i ≤ 45) ∧ S.card = 7 ∧ A ⊆ S ∧ B ⊆ S ∧ Disjoint A B ∧
      A.Nonempty ∧ B.Nonempty ∧ A.card = B.card + 5 ∧ ∑ j ∈ B, j = ∑ i ∈ A, i + 30) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · exact ⟨{0, 1, 2, 3, 43, 44, 45}, {0, 1, 2, 3}, {43, 44, 45}, by decide⟩
  · exact ⟨{0, 1, 2, 3, 4, 44, 45}, {0, 1, 2, 3}, {44, 45}, by decide⟩
  · exact ⟨{0, 1, 2, 3, 4, 44, 45}, {0, 1, 2, 3, 4}, {44, 45}, by decide⟩
  · exact ⟨{0, 1, 2, 3, 4, 5, 45}, {0, 1, 2, 3, 4}, {45}, by decide⟩
  · exact ⟨{0, 1, 2, 3, 4, 5, 45}, {0, 1, 2, 3, 4, 5}, {45}, by decide⟩

/-- Combined Main Theorem: Real-to-Rational AP-Window Collision Reduction, Even-Relation
    Specialization, and Exact Sharpness of `(126, 83, 79, 35, 30)` over all real `a > 0, d > 0`. -/
theorem ap46_collision_reduction_and_sharpness :
    (∀ (a d : ℝ), 0 < a → 0 < d →
      ∀ (S A B : Finset ℕ),
        (∀ i ∈ S, i ≤ 45) → S.card = 7 →
        A ⊆ S → B ⊆ S → Disjoint A B → A.Nonempty → B.Nonempty →
        (∑ i ∈ A, (a + (i : ℝ) * d) = ∑ j ∈ B, (a + (j : ℝ) * d)) →
        (A.card = B.card ∧ ∑ i ∈ A, i = ∑ j ∈ B, j) ∨
        (∃ h p : ℕ,
          ((h = 1 ∧ 1 ≤ p ∧ p ≤ 126) ∨
           (h = 2 ∧ 1 ≤ p ∧ p ≤ 83) ∨
           (h = 3 ∧ 1 ≤ p ∧ p ≤ 79) ∨
           (h = 4 ∧ 1 ≤ p ∧ p ≤ 35) ∨
           (h = 5 ∧ 1 ≤ p ∧ p ≤ 30)) ∧
          a / d = (p : ℝ) / (h : ℝ))) ∧
    (∀ (a d : ℝ), 0 < a → 0 < d →
      ∀ (S A B : Finset ℕ),
        (∀ i ∈ S, i ≤ 45) → S.card = 7 →
        A ⊆ S → B ⊆ S → Disjoint A B → A.Nonempty → B.Nonempty →
        Even (A.card + B.card) →
        (∑ i ∈ A, (a + (i : ℝ) * d) = ∑ j ∈ B, (a + (j : ℝ) * d)) →
        (A.card = B.card ∧ ∑ i ∈ A, i = ∑ j ∈ B, j) ∨
        ((∃ p : ℕ, 1 ≤ p ∧ p ≤ 83 ∧ a / d = (p : ℝ) / 2) ∨
         (∃ p : ℕ, 1 ≤ p ∧ p ≤ 35 ∧ a / d = (p : ℝ) / 4))) ∧
    ((∃ S A B : Finset ℕ, (∀ i ∈ S, i ≤ 45) ∧ S.card = 7 ∧ A ⊆ S ∧ B ⊆ S ∧ Disjoint A B ∧
        A.Nonempty ∧ B.Nonempty ∧ A.card = B.card + 1 ∧ ∑ j ∈ B, j = ∑ i ∈ A, i + 126) ∧
     (∃ S A B : Finset ℕ, (∀ i ∈ S, i ≤ 45) ∧ S.card = 7 ∧ A ⊆ S ∧ B ⊆ S ∧ Disjoint A B ∧
        A.Nonempty ∧ B.Nonempty ∧ A.card = B.card + 2 ∧ ∑ j ∈ B, j = ∑ i ∈ A, i + 83) ∧
     (∃ S A B : Finset ℕ, (∀ i ∈ S, i ≤ 45) ∧ S.card = 7 ∧ A ⊆ S ∧ B ⊆ S ∧ Disjoint A B ∧
        A.Nonempty ∧ B.Nonempty ∧ A.card = B.card + 3 ∧ ∑ j ∈ B, j = ∑ i ∈ A, i + 79) ∧
     (∃ S A B : Finset ℕ, (∀ i ∈ S, i ≤ 45) ∧ S.card = 7 ∧ A ⊆ S ∧ B ⊆ S ∧ Disjoint A B ∧
        A.Nonempty ∧ B.Nonempty ∧ A.card = B.card + 4 ∧ ∑ j ∈ B, j = ∑ i ∈ A, i + 35) ∧
     (∃ S A B : Finset ℕ, (∀ i ∈ S, i ≤ 45) ∧ S.card = 7 ∧ A ⊆ S ∧ B ⊆ S ∧ Disjoint A B ∧
        A.Nonempty ∧ B.Nonempty ∧ A.card = B.card + 5 ∧ ∑ j ∈ B, j = ∑ i ∈ A, i + 30)) :=
  ⟨ap46_collision_reduction, ap46_even_collision_reduction, sharpness_witnesses⟩

end APWindowReduction
