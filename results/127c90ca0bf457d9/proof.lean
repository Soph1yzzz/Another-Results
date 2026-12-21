import Mathlib.Data.Finset.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Fin
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic

namespace FanoAndContractionCore

/-!
# Pure-Kernel Algebraic Backbone for Sharp Rank >= 4 Dissociated Subsets

This file proves five completely unconditional pure-kernel theorems over `ℚ`, `ℤ`, and `ℕ`:
1. **Fano Plane Non-Realizability over `ℚ`**: Seven vectors in `Fin d → ℚ` whose base triple
   `(v₁, v₂, v₄)` is `ℚ`-linearly independent cannot simultaneously satisfy the seven
   Fano collinearity relations (including the seventh line `{v₃, v₅, v₆}`).
2. **Unique-Relation Quotient Contraction Lemma**: If four vectors `v : Fin 4 → (Fin d → ℚ)`
   are dissociated (no nonzero `{-1, 0, 1}`-relation) and admit a unique-up-to-scale nonzero
   `ℚ`-linear relation with at least 3 nonzero coefficients, then at most one index `i : Fin 4`
   can fail to leave the remaining three vectors dissociated modulo `ℚ · v i`.
3. **Exact Through-`v` and Avoiding-`v` Incidence Identities in `F₂⁴`**.
4. **Sharp `|S| ≥ 29` Full-Support Theorem in `F₂⁴`**: If `|S| ≥ 29` and every hyperplane
   avoiding `v ≠ 0` has size `≤ 14`, then `a_v ≥ z + 1` (so every nonzero class is occupied).
5. **Exact `F₂³` Constant-Hyperplane Uniformity (Fourier Inversion)**: Any multiplicity
   function `b : ℕ → ℕ` on nonzero classes of `F₂³` whose 7 hyperplanes all have equal weight `c`
   satisfies `3 * c = ∑ b + 2 * b x` for every `x ≠ 0`.
-/

/-! ## Part 1: Fano Plane Non-Realizability over `ℚ` -/

private theorem fano_nonrealizable_rat (d : ℕ)
    (v1 v2 v3 v4 v5 v6 v7 : Fin d → ℚ)
    (hind : ∀ a b c : ℚ, (∀ i : Fin d, a * v1 i + b * v2 i + c * v4 i = 0) →
      a = 0 ∧ b = 0 ∧ c = 0)
    (α1 α2 β1 β4 γ2 γ4 : ℚ)
    (hα1 : α1 ≠ 0) (hα2 : α2 ≠ 0) (hβ1 : β1 ≠ 0) (hβ4 : β4 ≠ 0)
    (hγ2 : γ2 ≠ 0) (hγ4 : γ4 ≠ 0)
    (hv3 : ∀ i, v3 i = α1 * v1 i + α2 * v2 i)
    (hv5 : ∀ i, v5 i = β1 * v1 i + β4 * v4 i)
    (hv6 : ∀ i, v6 i = γ2 * v2 i + γ4 * v4 i)
    (p1 p6 q2 q5 r3 r4 : ℚ)
    (hp6 : p6 ≠ 0) (hq5 : q5 ≠ 0) (hr3 : r3 ≠ 0)
    (hv7_16 : ∀ i, v7 i = p1 * v1 i + p6 * v6 i)
    (hv7_25 : ∀ i, v7 i = q2 * v2 i + q5 * v5 i)
    (hv7_34 : ∀ i, v7 i = r3 * v3 i + r4 * v4 i)
    (s3 s5 s6 : ℚ)
    (hs3 : s3 ≠ 0) (hs5 : s5 ≠ 0) (hs6 : s6 ≠ 0)
    (hline7 : ∀ i, s3 * v3 i + s5 * v5 i + s6 * v6 i = 0) :
    False := by
  have h12 : ∀ i, (p1 - q5 * β1) * v1 i + (p6 * γ2 - q2) * v2 i + (p6 * γ4 - q5 * β4) * v4 i = 0 := by
    intro i
    have e1 := hv7_16 i
    have e2 := hv7_25 i
    rw [hv6 i] at e1
    rw [hv5 i] at e2
    linarith
  have h13 : ∀ i, (p1 - r3 * α1) * v1 i + (p6 * γ2 - r3 * α2) * v2 i + (p6 * γ4 - r4) * v4 i = 0 := by
    intro i
    have e1 := hv7_16 i
    have e3 := hv7_34 i
    rw [hv6 i] at e1
    rw [hv3 i] at e3
    linarith
  have h7 : ∀ i, (s3 * α1 + s5 * β1) * v1 i + (s3 * α2 + s6 * γ2) * v2 i + (s5 * β4 + s6 * γ4) * v4 i = 0 := by
    intro i
    have e := hline7 i
    rw [hv3 i, hv5 i, hv6 i] at e
    linarith
  obtain ⟨hp1_q5, _, hp6γ4_q5β4⟩ := hind _ _ _ h12
  obtain ⟨hp1_r3, hp6γ2_r3α2, _⟩ := hind _ _ _ h13
  obtain ⟨hs_1, hs_2, hs_4⟩ := hind _ _ _ h7
  have eA : q5 * β1 = r3 * α1 := by linarith
  have eB : p6 * γ2 = r3 * α2 := by linarith
  have eC : p6 * γ4 = q5 * β4 := by linarith
  have eD : s3 * α1 = -(s5 * β1) := by linarith
  have eE : s3 * α2 = -(s6 * γ2) := by linarith
  have eF : s5 * β4 = -(s6 * γ4) := by linarith
  have hprod1 : (r3 * α1) * (p6 * γ2) * (q5 * β4) = (q5 * β1) * (r3 * α2) * (p6 * γ4) := by
    rw [← eA, ← eB, ← eC]
  have hprod2 :
      (s3 * α1) * (s6 * γ2) * (s5 * β4) = -((s5 * β1) * (s3 * α2) * (s6 * γ4)) := by
    rw [eD, eE, eF]
    ring
  have hA1 : (r3 * p6 * q5) * (α1 * γ2 * β4 - β1 * α2 * γ4) = 0 := by
    linear_combination hprod1
  have hA2 : (s3 * s5 * s6) * (α1 * γ2 * β4 + β1 * α2 * γ4) = 0 := by
    linear_combination hprod2
  have hnz1 : r3 * p6 * q5 ≠ 0 := mul_ne_zero (mul_ne_zero hr3 hp6) hq5
  have hnz2 : s3 * s5 * s6 ≠ 0 := mul_ne_zero (mul_ne_zero hs3 hs5) hs6
  have hdiff : α1 * γ2 * β4 - β1 * α2 * γ4 = 0 := (mul_eq_zero.mp hA1).resolve_left hnz1
  have hsum : α1 * γ2 * β4 + β1 * α2 * γ4 = 0 := (mul_eq_zero.mp hA2).resolve_left hnz2
  have hzero : α1 * γ2 * β4 = 0 := by linarith
  have hnz3 : α1 * γ2 * β4 ≠ 0 := mul_ne_zero (mul_ne_zero hα1 hγ2) hβ4
  exact hnz3 hzero

/-! ## Part 2: Unique-Relation Quotient Contraction Lemma -/

private lemma rat_pm_one_of_mem {x : ℚ} (hx : x = -1 ∨ x = 0 ∨ x = 1) (hne : x ≠ 0) :
    x = -1 ∨ x = 1 := by
  rcases hx with h | h | h
  · exact Or.inl h
  · exact (hne h).elim
  · exact Or.inr h

private theorem unique_relation_contraction (d : ℕ)
    (v : Fin 4 → (Fin d → ℚ))
    (hdiss : ∀ ε : Fin 4 → ℚ,
      (∀ k : Fin 4, ε k = -1 ∨ ε k = 0 ∨ ε k = 1) →
      (∀ coord : Fin d, (Finset.univ : Finset (Fin 4)).sum (fun k => ε k * v k coord) = 0) →
      ∀ k : Fin 4, ε k = 0)
    (c : Fin 4 → ℚ)
    (huniq : ∀ a : Fin 4 → ℚ,
      (∀ coord : Fin d, (Finset.univ : Finset (Fin 4)).sum (fun k => a k * v k coord) = 0) →
      ∃ t : ℚ, ∀ k : Fin 4, a k = t * c k)
    (hsupp : 3 ≤ ((Finset.univ : Finset (Fin 4)).filter (fun k => c k ≠ 0)).card)
    (i j : Fin 4) (hij : i ≠ j)
    (hi : ∃ a : Fin 4 → ℚ,
      (∃ k : Fin 4, k ≠ i ∧ a k ≠ 0) ∧
      (∀ k : Fin 4, k ≠ i → a k = -1 ∨ a k = 0 ∨ a k = 1) ∧
      (∀ coord : Fin d, (Finset.univ : Finset (Fin 4)).sum (fun k => a k * v k coord) = 0))
    (hj : ∃ b : Fin 4 → ℚ,
      (∃ k : Fin 4, k ≠ j ∧ b k ≠ 0) ∧
      (∀ k : Fin 4, k ≠ j → b k = -1 ∨ b k = 0 ∨ b k = 1) ∧
      (∀ coord : Fin d, (Finset.univ : Finset (Fin 4)).sum (fun k => b k * v k coord) = 0)) :
    False := by
  obtain ⟨a, ⟨ka, hka_ne, hka_nz⟩, ha_pm, ha_rel⟩ := hi
  obtain ⟨b, ⟨kb, hkb_ne, hkb_nz⟩, hb_pm, hb_rel⟩ := hj
  obtain ⟨lam, hlam⟩ := huniq a ha_rel
  obtain ⟨mu, hmu⟩ := huniq b hb_rel
  have hlam_nz : lam ≠ 0 := by
    intro h0
    have := hlam ka
    rw [h0, zero_mul] at this
    exact hka_nz this
  have hmu_nz : mu ≠ 0 := by
    intro h0
    have := hmu kb
    rw [h0, zero_mul] at this
    exact hkb_nz this
  have hai_not : ¬ (a i = -1 ∨ a i = 0 ∨ a i = 1) := by
    intro hai_pm
    have hall : ∀ k : Fin 4, a k = -1 ∨ a k = 0 ∨ a k = 1 := by
      intro k
      by_cases hki : k = i
      · subst hki; exact hai_pm
      · exact ha_pm k hki
    exact hka_nz (hdiss a hall ha_rel ka)
  have hbj_not : ¬ (b j = -1 ∨ b j = 0 ∨ b j = 1) := by
    intro hbj_pm
    have hall : ∀ k : Fin 4, b k = -1 ∨ b k = 0 ∨ b k = 1 := by
      intro k
      by_cases hkj : k = j
      · subst hkj; exact hbj_pm
      · exact hb_pm k hkj
    exact hkb_nz (hdiss b hall hb_rel kb)
  have hci_nz : c i ≠ 0 := by
    intro h0
    have : a i = 0 := by rw [hlam i, h0, mul_zero]
    exact hai_not (Or.inr (Or.inl this))
  have hcj_nz : c j ≠ 0 := by
    intro h0
    have : b j = 0 := by rw [hmu j, h0, mul_zero]
    exact hbj_not (Or.inr (Or.inl this))
  have hthird : ∃ k : Fin 4, k ≠ i ∧ k ≠ j ∧ c k ≠ 0 := by
    let S := (Finset.univ : Finset (Fin 4)).filter (fun k => c k ≠ 0)
    have hScard : 3 ≤ S.card := hsupp
    have hcard_ij : ({i, j} : Finset (Fin 4)).card ≤ 2 := by
      simpa using Finset.card_insert_le i ({j} : Finset (Fin 4))
    have hnot_sub : ¬ (S ⊆ ({i, j} : Finset (Fin 4))) := by
      intro hsub
      have := Finset.card_le_card hsub
      omega
    rw [Finset.not_subset] at hnot_sub
    obtain ⟨k, hkS, hk_not⟩ := hnot_sub
    have hck : c k ≠ 0 := (Finset.mem_filter.mp hkS).2
    have hki : k ≠ i := fun h => hk_not (by simp [h])
    have hkj : k ≠ j := fun h => hk_not (by simp [h])
    exact ⟨k, hki, hkj, hck⟩
  obtain ⟨k, hki, hkj, hck_nz⟩ := hthird
  have hak_nz : a k ≠ 0 := by rw [hlam k]; exact mul_ne_zero hlam_nz hck_nz
  have hbi_nz : b i ≠ 0 := by rw [hmu i]; exact mul_ne_zero hmu_nz hci_nz
  have hbk_nz : b k ≠ 0 := by rw [hmu k]; exact mul_ne_zero hmu_nz hck_nz
  have hak_pm := rat_pm_one_of_mem (ha_pm k hki) hak_nz
  have hbi_pm := rat_pm_one_of_mem (hb_pm i hij) hbi_nz
  have hbk_pm := rat_pm_one_of_mem (hb_pm k hkj) hbk_nz
  have hkey : a i * b k = a k * b i := by
    rw [hlam i, hlam k, hmu i, hmu k]
    ring
  rcases hak_pm with hak | hak <;> rcases hbi_pm with hbi | hbi <;> rcases hbk_pm with hbk | hbk
  all_goals
    rw [hak, hbi, hbk] at hkey
    have hai_val : a i = -1 ∨ a i = 1 := by
      first | (left; linarith) | (right; linarith)
    rcases hai_val with h | h
    · exact hai_not (Or.inl h)
    · exact hai_not (Or.inr (Or.inr h))

/-! ## Part 3: Exact Through-`v` and Avoiding-`v` Incidence Identities in `F₂⁴` -/

private def dot4 (m v : ℕ) : ℕ :=
  ((m % 2) * (v % 2) + ((m / 2) % 2) * ((v / 2) % 2) +
   ((m / 4) % 2) * ((v / 4) % 2) + ((m / 8) % 2) * ((v / 8) % 2)) % 2

private def code4 {α : Type} (f0 f1 f2 f3 : α → ℤ) (x : α) : ℕ :=
  (if f0 x % 2 = 0 then 0 else 1) +
  (if f1 x % 2 = 0 then 0 else 2) +
  (if f2 x % 2 = 0 then 0 else 4) +
  (if f3 x % 2 = 0 then 0 else 8)

private def masks4 : Finset ℕ := (Finset.range 16).erase 0

private lemma code4_lt {α : Type} (f0 f1 f2 f3 : α → ℤ) (x : α) :
    code4 f0 f1 f2 f3 x < 16 := by
  unfold code4
  split_ifs <;> omega

private lemma through_point_count_all :
    ∀ v ∈ masks4, ∀ c ∈ Finset.range 16,
      ((masks4.filter (fun m => dot4 m v = 0)).filter (fun m => dot4 m c = 0)).card =
      3 + (if c = 0 then 4 else 0) + (if c = v then 4 else 0) := by
  decide

private lemma avoiding_point_count_all :
    ∀ v ∈ masks4, ∀ c ∈ Finset.range 16,
      ((masks4.filter (fun m => dot4 m v = 1)).filter (fun m => dot4 m c = 0)).card +
        (if c = v then 4 else 0) =
      4 + (if c = 0 then 4 else 0) := by
  decide

private lemma avoiding_count_eight_all :
    ∀ v ∈ masks4, (masks4.filter (fun m => dot4 m v = 1)).card = 8 := by
  decide

private lemma through_v_identity {α : Type} [DecidableEq α]
    (S : Finset α) (f0 f1 f2 f3 : α → ℤ) (v : ℕ) (hv : v ∈ masks4) :
    (masks4.filter (fun m => dot4 m v = 0)).sum
      (fun m => (S.filter (fun x => dot4 m (code4 f0 f1 f2 f3 x) = 0)).card) =
    3 * S.card + 4 * (S.filter (fun x => code4 f0 f1 f2 f3 x = 0)).card +
      4 * (S.filter (fun x => code4 f0 f1 f2 f3 x = v)).card := by
  have h1 :
      (masks4.filter (fun m => dot4 m v = 0)).sum
        (fun m => (S.filter (fun x => dot4 m (code4 f0 f1 f2 f3 x) = 0)).card) =
      (masks4.filter (fun m => dot4 m v = 0)).sum
        (fun m => S.sum (fun x => if dot4 m (code4 f0 f1 f2 f3 x) = 0 then (1 : ℕ) else 0)) := by
    apply Finset.sum_congr rfl
    intro m _
    rw [Finset.card_filter]
  rw [h1, Finset.sum_comm]
  have h2 :
      S.sum (fun x => (masks4.filter (fun m => dot4 m v = 0)).sum
        (fun m => if dot4 m (code4 f0 f1 f2 f3 x) = 0 then (1 : ℕ) else 0)) =
      S.sum (fun x => 3 + (if code4 f0 f1 f2 f3 x = 0 then (4 : ℕ) else 0) +
        (if code4 f0 f1 f2 f3 x = v then (4 : ℕ) else 0)) := by
    apply Finset.sum_congr rfl
    intro x _
    rw [← Finset.card_filter]
    exact through_point_count_all v hv (code4 f0 f1 f2 f3 x)
      (Finset.mem_range.mpr (code4_lt f0 f1 f2 f3 x))
  rw [h2, Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, mul_comm]
  congr 1
  · congr 1
    rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, smul_eq_mul, mul_comm]
  · rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, smul_eq_mul, mul_comm]

private lemma avoiding_v_identity {α : Type} [DecidableEq α]
    (S : Finset α) (f0 f1 f2 f3 : α → ℤ) (v : ℕ) (hv : v ∈ masks4) :
    (masks4.filter (fun m => dot4 m v = 1)).sum
      (fun m => (S.filter (fun x => dot4 m (code4 f0 f1 f2 f3 x) = 0)).card) +
      4 * (S.filter (fun x => code4 f0 f1 f2 f3 x = v)).card =
    4 * S.card + 4 * (S.filter (fun x => code4 f0 f1 f2 f3 x = 0)).card := by
  have h1 :
      (masks4.filter (fun m => dot4 m v = 1)).sum
        (fun m => (S.filter (fun x => dot4 m (code4 f0 f1 f2 f3 x) = 0)).card) =
      (masks4.filter (fun m => dot4 m v = 1)).sum
        (fun m => S.sum (fun x => if dot4 m (code4 f0 f1 f2 f3 x) = 0 then (1 : ℕ) else 0)) := by
    apply Finset.sum_congr rfl
    intro m _
    rw [Finset.card_filter]
  rw [h1, Finset.sum_comm]
  have hv_sum :
      4 * (S.filter (fun x => code4 f0 f1 f2 f3 x = v)).card =
      S.sum (fun x => if code4 f0 f1 f2 f3 x = v then (4 : ℕ) else 0) := by
    rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, smul_eq_mul, mul_comm]
  rw [hv_sum, ← Finset.sum_add_distrib]
  have h2 :
      S.sum (fun x =>
        (masks4.filter (fun m => dot4 m v = 1)).sum
          (fun m => if dot4 m (code4 f0 f1 f2 f3 x) = 0 then (1 : ℕ) else 0) +
        (if code4 f0 f1 f2 f3 x = v then (4 : ℕ) else 0)) =
      S.sum (fun x => 4 + (if code4 f0 f1 f2 f3 x = 0 then (4 : ℕ) else 0)) := by
    apply Finset.sum_congr rfl
    intro x _
    rw [← Finset.card_filter]
    exact avoiding_point_count_all v hv (code4 f0 f1 f2 f3 x)
      (Finset.mem_range.mpr (code4_lt f0 f1 f2 f3 x))
  rw [h2, Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, mul_comm]
  congr 1
  rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, smul_eq_mul, mul_comm]

private lemma sharp_29_full_support {α : Type} [DecidableEq α]
    (S : Finset α) (f0 f1 f2 f3 : α → ℤ)
    (h29 : 29 ≤ S.card)
    (v : ℕ) (hv : v ∈ masks4)
    (h14 : ∀ m ∈ masks4, dot4 m v = 1 →
      (S.filter (fun x => dot4 m (code4 f0 f1 f2 f3 x) = 0)).card ≤ 14) :
    (S.filter (fun x => code4 f0 f1 f2 f3 x = 0)).card + 1 ≤
      (S.filter (fun x => code4 f0 f1 f2 f3 x = v)).card := by
  have hid := avoiding_v_identity S f0 f1 f2 f3 v hv
  have hbound :
      (masks4.filter (fun m => dot4 m v = 1)).sum
        (fun m => (S.filter (fun x => dot4 m (code4 f0 f1 f2 f3 x) = 0)).card) ≤ 112 := by
    calc
      (masks4.filter (fun m => dot4 m v = 1)).sum
          (fun m => (S.filter (fun x => dot4 m (code4 f0 f1 f2 f3 x) = 0)).card)
        ≤ (masks4.filter (fun m => dot4 m v = 1)).sum (fun _ => 14) := by
            apply Finset.sum_le_sum
            intro m hm
            exact h14 m (Finset.mem_filter.mp hm).1 (Finset.mem_filter.mp hm).2
      _ = (masks4.filter (fun m => dot4 m v = 1)).card * 14 := by
            rw [Finset.sum_const, smul_eq_mul]
      _ = 112 := by rw [avoiding_count_eight_all v hv]
  omega

/-! ## Part 4: Exact `F₂³` Constant-Hyperplane Uniformity (Fourier Inversion) -/

private def dot3 (m x : ℕ) : ℕ :=
  ((m % 2) * (x % 2) + ((m / 2) % 2) * ((x / 2) % 2) + ((m / 4) % 2) * ((x / 4) % 2)) % 2

private def masks3 : Finset ℕ := (Finset.range 8).erase 0

private lemma f2_3_through_x_count_all :
    ∀ x ∈ masks3, ∀ y ∈ masks3,
      ((masks3.filter (fun m => dot3 m x = 0)).filter (fun m => dot3 m y = 0)).card =
      1 + (if y = x then 2 else 0) := by
  decide

private lemma f2_3_through_x_card_all :
    ∀ x ∈ masks3, (masks3.filter (fun m => dot3 m x = 0)).card = 3 := by
  decide

private lemma f2_3_constant_hyperplane_uniformity
    (b : ℕ → ℕ) (c : ℕ)
    (hconst : ∀ m ∈ masks3, (masks3.filter (fun y => dot3 m y = 0)).sum b = c)
    (x : ℕ) (hx : x ∈ masks3) :
    3 * c = masks3.sum b + 2 * b x := by
  have h1 :
      (masks3.filter (fun m => dot3 m x = 0)).sum
        (fun m => (masks3.filter (fun y => dot3 m y = 0)).sum b) = 3 * c := by
    calc
      (masks3.filter (fun m => dot3 m x = 0)).sum
          (fun m => (masks3.filter (fun y => dot3 m y = 0)).sum b)
        = (masks3.filter (fun m => dot3 m x = 0)).sum (fun _ => c) := by
            apply Finset.sum_congr rfl
            intro m hm
            exact hconst m (Finset.mem_filter.mp hm).1
      _ = (masks3.filter (fun m => dot3 m x = 0)).card * c := by
            rw [Finset.sum_const, smul_eq_mul]
      _ = 3 * c := by rw [f2_3_through_x_card_all x hx]
  have h2 :
      (masks3.filter (fun m => dot3 m x = 0)).sum
        (fun m => (masks3.filter (fun y => dot3 m y = 0)).sum b) =
      (masks3.filter (fun m => dot3 m x = 0)).sum
        (fun m => masks3.sum (fun y => if dot3 m y = 0 then b y else 0)) := by
    apply Finset.sum_congr rfl
    intro m _
    rw [Finset.sum_filter]
  rw [h2, Finset.sum_comm] at h1
  have h3 :
      masks3.sum (fun y =>
        (masks3.filter (fun m => dot3 m x = 0)).sum (fun m => if dot3 m y = 0 then b y else 0)) =
      masks3.sum (fun y => b y + (if y = x then 2 * b y else 0)) := by
    apply Finset.sum_congr rfl
    intro y hy
    rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, smul_eq_mul]
    rw [f2_3_through_x_count_all x hx y hy]
    split_ifs <;> omega
  rw [h3, Finset.sum_add_distrib] at h1
  have h4 : masks3.sum (fun y => if y = x then 2 * b y else 0) = 2 * b x := by
    rw [Finset.sum_ite_eq']
    simp [hx]
  rw [h4] at h1
  exact h1.symm

theorem main :
    (∀ (d : ℕ) (v1 v2 v3 v4 v5 v6 v7 : Fin d → ℚ),
      (∀ a b c : ℚ, (∀ i : Fin d, a * v1 i + b * v2 i + c * v4 i = 0) →
        a = 0 ∧ b = 0 ∧ c = 0) →
      ∀ (α1 α2 β1 β4 γ2 γ4 : ℚ),
        α1 ≠ 0 → α2 ≠ 0 → β1 ≠ 0 → β4 ≠ 0 → γ2 ≠ 0 → γ4 ≠ 0 →
        (∀ i, v3 i = α1 * v1 i + α2 * v2 i) →
        (∀ i, v5 i = β1 * v1 i + β4 * v4 i) →
        (∀ i, v6 i = γ2 * v2 i + γ4 * v4 i) →
      ∀ (p1 p6 q2 q5 r3 r4 : ℚ),
        p6 ≠ 0 → q5 ≠ 0 → r3 ≠ 0 →
        (∀ i, v7 i = p1 * v1 i + p6 * v6 i) →
        (∀ i, v7 i = q2 * v2 i + q5 * v5 i) →
        (∀ i, v7 i = r3 * v3 i + r4 * v4 i) →
      ∀ (s3 s5 s6 : ℚ),
        s3 ≠ 0 → s5 ≠ 0 → s6 ≠ 0 →
        (∀ i, s3 * v3 i + s5 * v5 i + s6 * v6 i = 0) →
      False) ∧
    (∀ (d : ℕ) (v : Fin 4 → (Fin d → ℚ)),
      (∀ ε : Fin 4 → ℚ,
        (∀ k : Fin 4, ε k = -1 ∨ ε k = 0 ∨ ε k = 1) →
        (∀ coord : Fin d, (Finset.univ : Finset (Fin 4)).sum (fun k => ε k * v k coord) = 0) →
        ∀ k : Fin 4, ε k = 0) →
      ∀ (c : Fin 4 → ℚ),
        (∀ a : Fin 4 → ℚ,
          (∀ coord : Fin d, (Finset.univ : Finset (Fin 4)).sum (fun k => a k * v k coord) = 0) →
          ∃ t : ℚ, ∀ k : Fin 4, a k = t * c k) →
        3 ≤ ((Finset.univ : Finset (Fin 4)).filter (fun k => c k ≠ 0)).card →
      ∀ (i j : Fin 4), i ≠ j →
        (∃ a : Fin 4 → ℚ,
          (∃ k : Fin 4, k ≠ i ∧ a k ≠ 0) ∧
          (∀ k : Fin 4, k ≠ i → a k = -1 ∨ a k = 0 ∨ a k = 1) ∧
          (∀ coord : Fin d, (Finset.univ : Finset (Fin 4)).sum (fun k => a k * v k coord) = 0)) →
        (∃ b : Fin 4 → ℚ,
          (∃ k : Fin 4, k ≠ j ∧ b k ≠ 0) ∧
          (∀ k : Fin 4, k ≠ j → b k = -1 ∨ b k = 0 ∨ b k = 1) ∧
          (∀ coord : Fin d, (Finset.univ : Finset (Fin 4)).sum (fun k => b k * v k coord) = 0)) →
      False) ∧
    (∀ {α : Type} [DecidableEq α] (S : Finset α) (f0 f1 f2 f3 : α → ℤ)
      (v : ℕ), v ∈ (Finset.range 16).erase 0 →
      (((Finset.range 16).erase 0).filter (fun m =>
          ((m % 2) * (v % 2) + ((m / 2) % 2) * ((v / 2) % 2) +
           ((m / 4) % 2) * ((v / 4) % 2) + ((m / 8) % 2) * ((v / 8) % 2)) % 2 = 0)).sum
        (fun m => (S.filter (fun x =>
          ((m % 2) * (((if f0 x % 2 = 0 then 0 else 1) + (if f1 x % 2 = 0 then 0 else 2) +
                       (if f2 x % 2 = 0 then 0 else 4) + (if f3 x % 2 = 0 then 0 else 8)) % 2) +
           ((m / 2) % 2) * ((((if f0 x % 2 = 0 then 0 else 1) + (if f1 x % 2 = 0 then 0 else 2) +
                              (if f2 x % 2 = 0 then 0 else 4) + (if f3 x % 2 = 0 then 0 else 8)) / 2) % 2) +
           ((m / 4) % 2) * ((((if f0 x % 2 = 0 then 0 else 1) + (if f1 x % 2 = 0 then 0 else 2) +
                              (if f2 x % 2 = 0 then 0 else 4) + (if f3 x % 2 = 0 then 0 else 8)) / 4) % 2) +
           ((m / 8) % 2) * ((((if f0 x % 2 = 0 then 0 else 1) + (if f1 x % 2 = 0 then 0 else 2) +
                              (if f2 x % 2 = 0 then 0 else 4) + (if f3 x % 2 = 0 then 0 else 8)) / 8) % 2)) % 2 = 0)).card) =
        3 * S.card +
        4 * (S.filter (fun x => (if f0 x % 2 = 0 then 0 else 1) + (if f1 x % 2 = 0 then 0 else 2) +
                                (if f2 x % 2 = 0 then 0 else 4) + (if f3 x % 2 = 0 then 0 else 8) = 0)).card +
        4 * (S.filter (fun x => (if f0 x % 2 = 0 then 0 else 1) + (if f1 x % 2 = 0 then 0 else 2) +
                                (if f2 x % 2 = 0 then 0 else 4) + (if f3 x % 2 = 0 then 0 else 8) = v)).card ∧
      (((Finset.range 16).erase 0).filter (fun m =>
          ((m % 2) * (v % 2) + ((m / 2) % 2) * ((v / 2) % 2) +
           ((m / 4) % 2) * ((v / 4) % 2) + ((m / 8) % 2) * ((v / 8) % 2)) % 2 = 1)).sum
        (fun m => (S.filter (fun x =>
          ((m % 2) * (((if f0 x % 2 = 0 then 0 else 1) + (if f1 x % 2 = 0 then 0 else 2) +
                       (if f2 x % 2 = 0 then 0 else 4) + (if f3 x % 2 = 0 then 0 else 8)) % 2) +
           ((m / 2) % 2) * ((((if f0 x % 2 = 0 then 0 else 1) + (if f1 x % 2 = 0 then 0 else 2) +
                              (if f2 x % 2 = 0 then 0 else 4) + (if f3 x % 2 = 0 then 0 else 8)) / 2) % 2) +
           ((m / 4) % 2) * ((((if f0 x % 2 = 0 then 0 else 1) + (if f1 x % 2 = 0 then 0 else 2) +
                              (if f2 x % 2 = 0 then 0 else 4) + (if f3 x % 2 = 0 then 0 else 8)) / 4) % 2) +
           ((m / 8) % 2) * ((((if f0 x % 2 = 0 then 0 else 1) + (if f1 x % 2 = 0 then 0 else 2) +
                              (if f2 x % 2 = 0 then 0 else 4) + (if f3 x % 2 = 0 then 0 else 8)) / 8) % 2)) % 2 = 0)).card) +
        4 * (S.filter (fun x => (if f0 x % 2 = 0 then 0 else 1) + (if f1 x % 2 = 0 then 0 else 2) +
                                (if f2 x % 2 = 0 then 0 else 4) + (if f3 x % 2 = 0 then 0 else 8) = v)).card =
        4 * S.card +
        4 * (S.filter (fun x => (if f0 x % 2 = 0 then 0 else 1) + (if f1 x % 2 = 0 then 0 else 2) +
                                (if f2 x % 2 = 0 then 0 else 4) + (if f3 x % 2 = 0 then 0 else 8) = 0)).card) ∧
    (∀ {α : Type} [DecidableEq α] (S : Finset α) (f0 f1 f2 f3 : α → ℤ),
      29 ≤ S.card →
      ∀ v ∈ (Finset.range 16).erase 0,
        (∀ m ∈ (Finset.range 16).erase 0,
          ((m % 2) * (v % 2) + ((m / 2) % 2) * ((v / 2) % 2) +
           ((m / 4) % 2) * ((v / 4) % 2) + ((m / 8) % 2) * ((v / 8) % 2)) % 2 = 1 →
          (S.filter (fun x =>
            ((m % 2) * (((if f0 x % 2 = 0 then 0 else 1) + (if f1 x % 2 = 0 then 0 else 2) +
                         (if f2 x % 2 = 0 then 0 else 4) + (if f3 x % 2 = 0 then 0 else 8)) % 2) +
             ((m / 2) % 2) * ((((if f0 x % 2 = 0 then 0 else 1) + (if f1 x % 2 = 0 then 0 else 2) +
                                (if f2 x % 2 = 0 then 0 else 4) + (if f3 x % 2 = 0 then 0 else 8)) / 2) % 2) +
             ((m / 4) % 2) * ((((if f0 x % 2 = 0 then 0 else 1) + (if f1 x % 2 = 0 then 0 else 2) +
                                (if f2 x % 2 = 0 then 0 else 4) + (if f3 x % 2 = 0 then 0 else 8)) / 4) % 2) +
             ((m / 8) % 2) * ((((if f0 x % 2 = 0 then 0 else 1) + (if f1 x % 2 = 0 then 0 else 2) +
                                (if f2 x % 2 = 0 then 0 else 4) + (if f3 x % 2 = 0 then 0 else 8)) / 8) % 2)) % 2 = 0)).card ≤ 14) →
        (S.filter (fun x => (if f0 x % 2 = 0 then 0 else 1) + (if f1 x % 2 = 0 then 0 else 2) +
                            (if f2 x % 2 = 0 then 0 else 4) + (if f3 x % 2 = 0 then 0 else 8) = 0)).card + 1 ≤
        (S.filter (fun x => (if f0 x % 2 = 0 then 0 else 1) + (if f1 x % 2 = 0 then 0 else 2) +
                            (if f2 x % 2 = 0 then 0 else 4) + (if f3 x % 2 = 0 then 0 else 8) = v)).card) ∧
    (∀ (b : ℕ → ℕ) (c : ℕ),
      (∀ m ∈ (Finset.range 8).erase 0,
        (((Finset.range 8).erase 0).filter (fun y =>
          ((m % 2) * (y % 2) + ((m / 2) % 2) * ((y / 2) % 2) + ((m / 4) % 2) * ((y / 4) % 2)) % 2 = 0)).sum b = c) →
      ∀ x ∈ (Finset.range 8).erase 0,
        3 * c = ((Finset.range 8).erase 0).sum b + 2 * b x) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · exact fano_nonrealizable_rat
  · exact unique_relation_contraction
  · intro α _ S f0 f1 f2 f3 v hv
    exact ⟨through_v_identity S f0 f1 f2 f3 v hv, avoiding_v_identity S f0 f1 f2 f3 v hv⟩
  · intro α _ S f0 f1 f2 f3 h29 v hv h14
    exact sharp_29_full_support S f0 f1 f2 f3 h29 v hv h14
  · intro b c hconst x hx
    exact f2_3_constant_hyperplane_uniformity b c hconst x hx

end FanoAndContractionCore
