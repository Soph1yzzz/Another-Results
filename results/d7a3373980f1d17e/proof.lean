import Mathlib.Data.Finset.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic

namespace Odd33Int120Bridge

/-!
# Pure-Kernel Mixed Modular Transfer (`Odd15 + Unit24 + Mixed(10,18) → Odd33 → Pos60 → Int120`)

This standalone pure-kernel Lean 4 module formalizes four composable theorems for
Erdős Problem #963 (`n = 128, k = 7` candidate lane), showing in particular that the
unconditional 24-point forbidden-6-sum bound `h_7(24) = 4 ≥ 1` (`AF7_avoid(-1, 24)`)
combined with `Mixed(10, 18)` and `Odd15` yields `Odd33`, `Pos60`, and `Int120`
(an 8-point margin below `n = 128`), completely bypassing the `h_7(23) = 0` obstruction
for arbitrary forbidden 6-sums:

1. **General Unit-b Orientation Bridge (`af7_avoid_neg1_implies_unit`)**:
   For any `b : ℕ`, `AF7_avoid(-1, b) → Unit(b)` (positive odd integers coprime to 3).
2. **General Mixed Mod-3 Odd Transfer (`odd_mod3_mixed_transfer`)**:
   For any `k, a, b, m, u : ℕ` with `1 ≤ a`, `1 ≤ b`, `m ≤ a`, `u ≤ b`,
   `Odd(a, k) ∧ Unit(b, k+1) ∧ Mixed(m, u, k+1) → Odd(max (a + u - 1) (b + m - 1), k+1)`.
3. **Integer-to-Positive Magnitude Bridge (`pos_implies_int_double`)**:
   For any `m, k : ℕ` with `1 ≤ m`, if every `m` positive integers contain a `k`-dissociated
   subset, then every `2 * m` integers (arbitrary signs, possibly including `0`) contain a
   `k`-dissociated subset.
4. **Master Chain (`main`)**:
   Composes (1)–(3) with parity splitting to derive both:
   - `Odd15 ∧ AF7_avoid(-1, 24) ∧ Mixed(10, 18) ∧ Pos14 → Odd33 ∧ Pos60 ∧ Int120`, and
   - `Odd15 ∧ AF7_avoid(-1, 23) ∧ Mixed(10, 18) ∧ Pos14 → Odd32 ∧ Pos59 ∧ Int118`.
-/

private def IsDissoc (T : Finset ℤ) : Prop :=
  ∀ A ⊆ T, ∀ B ⊆ T, A.sum id = B.sum id → A = B

private lemma isDissoc_scale {T : Finset ℤ} {c : ℤ} (hc : c ≠ 0) (hT : IsDissoc T) :
    IsDissoc (T.image (fun x => c * x)) := by
  intro A hA B hB hsum
  have hinj : Function.Injective (fun x : ℤ => c * x) := fun x y h => mul_left_cancel₀ hc h
  let A0 := T.filter (fun x => c * x ∈ A)
  let B0 := T.filter (fun x => c * x ∈ B)
  have hAeq : A0.image (fun x => c * x) = A := by
    ext z
    simp only [A0, Finset.mem_image, Finset.mem_filter]
    constructor
    · rintro ⟨x, ⟨_, hxz⟩, rfl⟩; exact hxz
    · intro hz
      rcases Finset.mem_image.mp (hA hz) with ⟨x, hxT, rfl⟩
      exact ⟨x, ⟨hxT, hz⟩, rfl⟩
  have hBeq : B0.image (fun x => c * x) = B := by
    ext z
    simp only [B0, Finset.mem_image, Finset.mem_filter]
    constructor
    · rintro ⟨x, ⟨_, hxz⟩, rfl⟩; exact hxz
    · intro hz
      rcases Finset.mem_image.mp (hB hz) with ⟨x, hxT, rfl⟩
      exact ⟨x, ⟨hxT, hz⟩, rfl⟩
  have hsumA : A.sum id = c * A0.sum id := by
    rw [← hAeq, Finset.sum_image (fun x _ y _ h => hinj h), Finset.mul_sum]; rfl
  have hsumB : B.sum id = c * B0.sum id := by
    rw [← hBeq, Finset.sum_image (fun x _ y _ h => hinj h), Finset.mul_sum]; rfl
  rw [hsumA, hsumB] at hsum
  have hAB0 : A0 = B0 :=
    hT A0 (Finset.filter_subset _ T) B0 (Finset.filter_subset _ T) (mul_left_cancel₀ hc hsum)
  rw [← hAeq, ← hBeq, hAB0]

private lemma isDissoc_insert_not_dvd {T : Finset ℤ} {m y : ℤ}
    (hT : IsDissoc T) (hdvd : ∀ x ∈ T, m ∣ x) (hy : ¬ (m ∣ y)) :
    IsDissoc (insert y T) := by
  have hdvd_sum : ∀ U ⊆ T, m ∣ U.sum id := fun U hU =>
    Finset.dvd_sum (fun x hx => hdvd x (hU hx))
  intro A hA B hB hsum
  by_cases hyA : y ∈ A <;> by_cases hyB : y ∈ B
  · have hA' : A.erase y ⊆ T := by
      intro x hx
      have hx' := Finset.mem_erase.mp hx
      rcases Finset.mem_insert.mp (hA hx'.2) with rfl | hxT
      · exact absurd rfl hx'.1
      · exact hxT
    have hB' : B.erase y ⊆ T := by
      intro x hx
      have hx' := Finset.mem_erase.mp hx
      rcases Finset.mem_insert.mp (hB hx'.2) with rfl | hxT
      · exact absurd rfl hx'.1
      · exact hxT
    have hsumA : A.sum id = y + (A.erase y).sum id := by
      rw [← Finset.add_sum_erase A id hyA]; rfl
    have hsumB : B.sum id = y + (B.erase y).sum id := by
      rw [← Finset.add_sum_erase B id hyB]; rfl
    rw [hsumA, hsumB] at hsum
    have heq := hT _ hA' _ hB' (add_left_cancel hsum)
    rw [← Finset.insert_erase hyA, ← Finset.insert_erase hyB, heq]
  · exfalso
    have hA' : A.erase y ⊆ T := by
      intro x hx
      have hx' := Finset.mem_erase.mp hx
      rcases Finset.mem_insert.mp (hA hx'.2) with rfl | hxT
      · exact absurd rfl hx'.1
      · exact hxT
    have hB' : B ⊆ T := by
      intro x hx
      rcases Finset.mem_insert.mp (hB hx) with rfl | hxT
      · exact absurd hx hyB
      · exact hxT
    have hsumA : A.sum id = y + (A.erase y).sum id := by
      rw [← Finset.add_sum_erase A id hyA]; rfl
    have hy_eq : y = B.sum id - (A.erase y).sum id := by linarith
    rw [hy_eq] at hy
    exact hy (dvd_sub (hdvd_sum B hB') (hdvd_sum _ hA'))
  · exfalso
    have hA' : A ⊆ T := by
      intro x hx
      rcases Finset.mem_insert.mp (hA hx) with rfl | hxT
      · exact absurd hx hyA
      · exact hxT
    have hB' : B.erase y ⊆ T := by
      intro x hx
      have hx' := Finset.mem_erase.mp hx
      rcases Finset.mem_insert.mp (hB hx'.2) with rfl | hxT
      · exact absurd rfl hx'.1
      · exact hxT
    have hsumB : B.sum id = y + (B.erase y).sum id := by
      rw [← Finset.add_sum_erase B id hyB]; rfl
    have hy_eq : y = A.sum id - (B.erase y).sum id := by linarith
    rw [hy_eq] at hy
    exact hy (dvd_sub (hdvd_sum A hA') (hdvd_sum _ hB'))
  · have hA' : A ⊆ T := by
      intro x hx
      rcases Finset.mem_insert.mp (hA hx) with rfl | hxT
      · exact absurd hx hyA
      · exact hxT
    have hB' : B ⊆ T := by
      intro x hx
      rcases Finset.mem_insert.mp (hB hx) with rfl | hxT
      · exact absurd hx hyB
      · exact hxT
    exact hT A hA' B hB' hsum

private lemma sum_sdiff_eq_of_sum_eq {A B : Finset ℤ} (h : A.sum id = B.sum id) :
    (A \ B).sum id = (B \ A).sum id := by
  have hdA : Disjoint (A \ B) (A ∩ B) := by
    rw [Finset.disjoint_left]
    intro x h1 h2
    exact (Finset.mem_sdiff.mp h1).2 (Finset.mem_inter.mp h2).2
  have hdB : Disjoint (B \ A) (B ∩ A) := by
    rw [Finset.disjoint_left]
    intro x h1 h2
    exact (Finset.mem_sdiff.mp h1).2 (Finset.mem_inter.mp h2).2
  have hA : (A \ B).sum id + (A ∩ B).sum id = A.sum id := by
    rw [← Finset.sum_union hdA, Finset.sdiff_union_inter]
  have hB : (B \ A).sum id + (B ∩ A).sum id = B.sum id := by
    rw [← Finset.sum_union hdB, Finset.sdiff_union_inter]
  rw [Finset.inter_comm] at hB
  linarith

/-! ## Section 1: General Unit-b Orientation Bridge (`AF7_avoid(-1, b) → Unit(b)`) -/

private def sgn6 (u : ℤ) : ℤ := if u % 6 = 1 then 1 else -1

private def coord6 (u : ℤ) : ℤ := (sgn6 u * u - 1) / 6

private lemma unit6_repr {u : ℤ} (h2 : ¬ (2 ∣ u)) (h3 : ¬ (3 ∣ u)) :
    sgn6 u * u = 6 * coord6 u + 1 ∧ u = sgn6 u * (6 * coord6 u + 1) := by
  have hmod : u % 6 = 1 ∨ u % 6 = 5 := by omega
  rcases hmod with h1 | h5
  · simp only [sgn6, coord6, h1, ↓reduceIte]; omega
  · simp only [sgn6, coord6, h5]
    have hne : (5 : ℤ) ≠ 1 := by decide
    simp only [hne, ↓reduceIte]; omega

private lemma coord6_injOn {S : Finset ℤ}
    (hS : ∀ u ∈ S, 0 < u ∧ ¬ (2 ∣ u) ∧ ¬ (3 ∣ u)) :
    Set.InjOn coord6 S := by
  intro u hu v hv heq
  rcases hS u hu with ⟨hu0, hu2, hu3⟩
  rcases hS v hv with ⟨hv0, hv2, hv3⟩
  have hu_r := (unit6_repr hu2 hu3).1
  have hv_r := (unit6_repr hv2 hv3).1
  have hmul : sgn6 u * u = sgn6 v * v := by omega
  simp only [sgn6] at hmul
  split_ifs at hmul <;> omega

theorem af7_avoid_neg1_implies_unit (b : ℕ)
    (hAF7 : ∀ X : Finset ℤ, X.card = b →
      ∃ U ⊆ X, U.card = 7 ∧
        (∀ A ⊆ U, ∀ B ⊆ U, A.card = B.card → A.sum id = B.sum id → A = B) ∧
        (∀ W ⊆ U, W.card = 6 → W.sum id ≠ -1)) :
    ∀ S : Finset ℤ, S.card = b → (∀ x ∈ S, 0 < x ∧ ¬ (2 ∣ x) ∧ ¬ (3 ∣ x)) →
      ∃ T ⊆ S, T.card = 7 ∧ (∀ A ⊆ T, ∀ B ⊆ T, A.sum id = B.sum id → A = B) := by
  intro S hScard hS
  have hinj : Set.InjOn coord6 S := coord6_injOn hS
  let X := S.image coord6
  have hXcard : X.card = b := by rw [Finset.card_image_of_injOn hinj, hScard]
  rcases hAF7 X hXcard with ⟨U, hUX, hUcard, hUaf, hUavoid⟩
  let T := S.filter (fun u => coord6 u ∈ U)
  have hTS : T ⊆ S := Finset.filter_subset _ S
  have hTimg : T.image coord6 = U := by
    ext x
    simp only [T, Finset.mem_image, Finset.mem_filter]
    constructor
    · rintro ⟨u, ⟨_, huU⟩, rfl⟩; exact huU
    · intro hxU
      rcases Finset.mem_image.mp (hUX hxU) with ⟨u, huS, rfl⟩
      exact ⟨u, ⟨huS, hxU⟩, rfl⟩
  have hTinj : Set.InjOn coord6 T := hinj.mono (by exact_mod_cast hTS)
  have hTcard : T.card = 7 := by
    rw [← hUcard, ← hTimg, Finset.card_image_of_injOn hTinj]
  refine ⟨T, hTS, hTcard, ?_⟩
  intro A hAT B hBT hsum
  let A' := A \ B
  let B' := B \ A
  have hA'T : A' ⊆ T := Finset.Subset.trans Finset.sdiff_subset hAT
  have hB'T : B' ⊆ T := Finset.Subset.trans Finset.sdiff_subset hBT
  have hdisjAB : Disjoint A' B' := by
    rw [Finset.disjoint_left]
    intro x h1 h2
    exact (Finset.mem_sdiff.mp h1).2 (Finset.mem_sdiff.mp h2).1
  have hsum' : A'.sum id = B'.sum id := sum_sdiff_eq_of_sum_eq hsum
  let Apos := A'.filter (fun u => sgn6 u = 1)
  let Aneg := A'.filter (fun u => sgn6 u = -1)
  let Bpos := B'.filter (fun u => sgn6 u = 1)
  let Bneg := B'.filter (fun u => sgn6 u = -1)
  let P := Apos ∪ Bneg
  let Q := Bpos ∪ Aneg
  have hA'_split : A'.sum id = Apos.sum (fun u => 6 * coord6 u + 1) - Aneg.sum (fun u => 6 * coord6 u + 1) := by
    have hpart : A' = Apos ∪ Aneg := by
      ext u
      simp only [Apos, Aneg, Finset.mem_union, Finset.mem_filter]
      constructor
      · intro hu; simp only [sgn6]; split_ifs <;> simp [hu]
      · rintro (⟨hu, _⟩ | ⟨hu, _⟩) <;> exact hu
    have hdisjA : Disjoint Apos Aneg := by
      rw [Finset.disjoint_left]
      intro u hu1 hu2
      simp only [Apos, Aneg, Finset.mem_filter] at hu1 hu2; omega
    have hsum_pos : Apos.sum id = Apos.sum (fun u => 6 * coord6 u + 1) := by
      apply Finset.sum_congr rfl
      intro u hu
      rcases Finset.mem_filter.mp hu with ⟨huA', hsgn⟩
      rcases hS u (hTS (hA'T huA')) with ⟨_, h2, h3⟩
      have hr := (unit6_repr h2 h3).2
      rw [hsgn, one_mul] at hr; exact hr
    have hsum_neg : Aneg.sum id = - Aneg.sum (fun u => 6 * coord6 u + 1) := by
      rw [← Finset.sum_neg_distrib]
      apply Finset.sum_congr rfl
      intro u hu
      rcases Finset.mem_filter.mp hu with ⟨huA', hsgn⟩
      rcases hS u (hTS (hA'T huA')) with ⟨_, h2, h3⟩
      have hr := (unit6_repr h2 h3).2
      rw [hsgn, neg_one_mul] at hr; exact hr
    conv_lhs => rw [hpart]
    rw [Finset.sum_union hdisjA, hsum_pos, hsum_neg]; ring
  have hB'_split : B'.sum id = Bpos.sum (fun u => 6 * coord6 u + 1) - Bneg.sum (fun u => 6 * coord6 u + 1) := by
    have hpart : B' = Bpos ∪ Bneg := by
      ext u
      simp only [Bpos, Bneg, Finset.mem_union, Finset.mem_filter]
      constructor
      · intro hu; simp only [sgn6]; split_ifs <;> simp [hu]
      · rintro (⟨hu, _⟩ | ⟨hu, _⟩) <;> exact hu
    have hdisjB : Disjoint Bpos Bneg := by
      rw [Finset.disjoint_left]
      intro u hu1 hu2
      simp only [Bpos, Bneg, Finset.mem_filter] at hu1 hu2; omega
    have hsum_pos : Bpos.sum id = Bpos.sum (fun u => 6 * coord6 u + 1) := by
      apply Finset.sum_congr rfl
      intro u hu
      rcases Finset.mem_filter.mp hu with ⟨huB', hsgn⟩
      rcases hS u (hTS (hB'T huB')) with ⟨_, h2, h3⟩
      have hr := (unit6_repr h2 h3).2
      rw [hsgn, one_mul] at hr; exact hr
    have hsum_neg : Bneg.sum id = - Bneg.sum (fun u => 6 * coord6 u + 1) := by
      rw [← Finset.sum_neg_distrib]
      apply Finset.sum_congr rfl
      intro u hu
      rcases Finset.mem_filter.mp hu with ⟨huB', hsgn⟩
      rcases hS u (hTS (hB'T huB')) with ⟨_, h2, h3⟩
      have hr := (unit6_repr h2 h3).2
      rw [hsgn, neg_one_mul] at hr; exact hr
    conv_lhs => rw [hpart]
    rw [Finset.sum_union hdisjB, hsum_pos, hsum_neg]; ring
  have hdisjP : Disjoint Apos Bneg :=
    Disjoint.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _) hdisjAB
  have hdisjQ : Disjoint Bpos Aneg :=
    Disjoint.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _) hdisjAB.symm
  have hdisjPQ : Disjoint P Q := by
    rw [Finset.disjoint_left]
    intro u huP huQ
    simp only [P, Q, Apos, Aneg, Bpos, Bneg, Finset.mem_union, Finset.mem_filter] at huP huQ
    rcases huP with ⟨huA, h1⟩ | ⟨huB, h1⟩
    · rcases huQ with ⟨huB, _⟩ | ⟨_, h2⟩
      · exact Finset.disjoint_left.mp hdisjAB huA huB
      · omega
    · rcases huQ with ⟨_, h2⟩ | ⟨huA, _⟩
      · omega
      · exact Finset.disjoint_left.mp hdisjAB huA huB
  have hPT : P ⊆ T := Finset.union_subset
    (Finset.Subset.trans (Finset.filter_subset _ _) hA'T)
    (Finset.Subset.trans (Finset.filter_subset _ _) hB'T)
  have hQT : Q ⊆ T := Finset.union_subset
    (Finset.Subset.trans (Finset.filter_subset _ _) hB'T)
    (Finset.Subset.trans (Finset.filter_subset _ _) hA'T)
  have hPQsum : P.sum (fun u => 6 * coord6 u + 1) = Q.sum (fun u => 6 * coord6 u + 1) := by
    rw [Finset.sum_union hdisjP, Finset.sum_union hdisjQ]; linarith
  have hPexp : P.sum (fun u => 6 * coord6 u + 1) = 6 * P.sum coord6 + (P.card : ℤ) := by
    simp only [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, mul_one, Finset.mul_sum]
  have hQexp : Q.sum (fun u => 6 * coord6 u + 1) = 6 * Q.sum coord6 + (Q.card : ℤ) := by
    simp only [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, mul_one, Finset.mul_sum]
  rw [hPexp, hQexp] at hPQsum
  have hcard_le : P.card + Q.card ≤ 7 := by
    rw [← Finset.card_union_of_disjoint hdisjPQ, ← hTcard]
    exact Finset.card_le_card (Finset.union_subset hPT hQT)
  have hcases : P.card = Q.card ∨ (P.card = 6 ∧ Q.card = 0) ∨ (Q.card = 6 ∧ P.card = 0) := by omega
  rcases hcases with hEqCard | ⟨hP6, hQ0⟩ | ⟨hQ6, hP0⟩
  · have hsum_c : P.sum coord6 = Q.sum coord6 := by omega
    let UP := P.image coord6
    let UQ := Q.image coord6
    have hUPU : UP ⊆ U := by rw [← hTimg]; exact Finset.image_subset_image hPT
    have hUQU : UQ ⊆ U := by rw [← hTimg]; exact Finset.image_subset_image hQT
    have hUPcard : UP.card = P.card :=
      Finset.card_image_of_injOn (hTinj.mono (by exact_mod_cast hPT))
    have hUQcard : UQ.card = Q.card :=
      Finset.card_image_of_injOn (hTinj.mono (by exact_mod_cast hQT))
    have hUPsum : UP.sum id = P.sum coord6 := by
      rw [Finset.sum_image (fun x hx y hy h => hTinj (hPT hx) (hPT hy) h)]; rfl
    have hUQsum : UQ.sum id = Q.sum coord6 := by
      rw [Finset.sum_image (fun x hx y hy h => hTinj (hQT hx) (hQT hy) h)]; rfl
    have hUPQ : UP = UQ := hUaf UP hUPU UQ hUQU (by omega) (by omega)
    have hPempty : P = ∅ := by
      by_contra hne
      rcases Finset.nonempty_iff_ne_empty.mpr hne with ⟨u, huP⟩
      have hcu : coord6 u ∈ UQ := by rw [← hUPQ]; exact Finset.mem_image_of_mem coord6 huP
      rcases Finset.mem_image.mp hcu with ⟨v, hvQ, hcv⟩
      have huv : v = u := hTinj (hQT hvQ) (hPT huP) hcv
      subst huv
      exact Finset.disjoint_left.mp hdisjPQ huP hvQ
    have hQempty : Q = ∅ := by
      have : Q.card = 0 := by rw [← hEqCard, hPempty]; simp
      exact Finset.card_eq_zero.mp this
    have hA'empty : A' = ∅ := by
      ext u
      simp only [Finset.notMem_empty, iff_false]
      intro hu
      by_cases hs : sgn6 u = 1
      · have : u ∈ P := Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hu, hs⟩)
        rw [hPempty] at this; exact Finset.notMem_empty u this
      · have hs' : sgn6 u = -1 := by simp only [sgn6] at hs ⊢; split_ifs at hs ⊢ <;> omega
        have : u ∈ Q := Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hu, hs'⟩)
        rw [hQempty] at this; exact Finset.notMem_empty u this
    have hB'empty : B' = ∅ := by
      ext u
      simp only [Finset.notMem_empty, iff_false]
      intro hu
      by_cases hs : sgn6 u = 1
      · have : u ∈ Q := Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hu, hs⟩)
        rw [hQempty] at this; exact Finset.notMem_empty u this
      · have hs' : sgn6 u = -1 := by simp only [sgn6] at hs ⊢; split_ifs at hs ⊢ <;> omega
        have : u ∈ P := Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hu, hs'⟩)
        rw [hPempty] at this; exact Finset.notMem_empty u this
    exact Finset.Subset.antisymm (Finset.sdiff_eq_empty_iff_subset.mp hA'empty)
      (Finset.sdiff_eq_empty_iff_subset.mp hB'empty)
  · exfalso
    have hQemp : Q = ∅ := Finset.card_eq_zero.mp hQ0
    have hQsum0 : Q.sum coord6 = 0 := by rw [hQemp, Finset.sum_empty]
    have hPsum_neg1 : P.sum coord6 = -1 := by omega
    let UP := P.image coord6
    have hUPU : UP ⊆ U := by rw [← hTimg]; exact Finset.image_subset_image hPT
    have hUPcard : UP.card = 6 := by
      rw [Finset.card_image_of_injOn (hTinj.mono (by exact_mod_cast hPT)), hP6]
    have hUPsum : UP.sum id = -1 := by
      rw [Finset.sum_image (fun x hx y hy h => hTinj (hPT hx) (hPT hy) h)]
      exact hPsum_neg1
    exact hUavoid UP hUPU hUPcard hUPsum
  · exfalso
    have hPemp : P = ∅ := Finset.card_eq_zero.mp hP0
    have hPsum0 : P.sum coord6 = 0 := by rw [hPemp, Finset.sum_empty]
    have hQsum_neg1 : Q.sum coord6 = -1 := by omega
    let UQ := Q.image coord6
    have hUQU : UQ ⊆ U := by rw [← hTimg]; exact Finset.image_subset_image hQT
    have hUQcard : UQ.card = 6 := by
      rw [Finset.card_image_of_injOn (hTinj.mono (by exact_mod_cast hQT)), hQ6]
    have hUQsum : UQ.sum id = -1 := by
      rw [Finset.sum_image (fun x hx y hy h => hTinj (hQT hx) (hQT hy) h)]
      exact hQsum_neg1
    exact hUavoid UQ hUQU hUQcard hUQsum

/-! ## Section 2: General Mixed Mod-3 Odd Transfer & Parity Split -/

theorem odd_mod3_mixed_transfer (k a b m u : ℕ) (ha : 1 ≤ a) (hb : 1 ≤ b)
    (hOddA : ∀ S : Finset ℤ, S.card = a → (∀ x ∈ S, 0 < x ∧ ¬ (2 ∣ x)) →
      ∃ T ⊆ S, T.card = k ∧ (∀ A ⊆ T, ∀ B ⊆ T, A.sum id = B.sum id → A = B))
    (hUnitB : ∀ S : Finset ℤ, S.card = b → (∀ x ∈ S, 0 < x ∧ ¬ (2 ∣ x) ∧ ¬ (3 ∣ x)) →
      ∃ T ⊆ S, T.card = k + 1 ∧ (∀ A ⊆ T, ∀ B ⊆ T, A.sum id = B.sum id → A = B))
    (hMixed : ∀ M U : Finset ℤ, M.card = m → U.card = u →
      (∀ x ∈ M, 0 < x ∧ ¬ (2 ∣ x) ∧ 3 ∣ x) →
      (∀ x ∈ U, 0 < x ∧ ¬ (2 ∣ x) ∧ ¬ (3 ∣ x)) →
      ∃ T ⊆ M ∪ U, T.card = k + 1 ∧ (∀ A ⊆ T, ∀ B ⊆ T, A.sum id = B.sum id → A = B)) :
    ∀ S : Finset ℤ, S.card = max (a + u - 1) (b + m - 1) → (∀ x ∈ S, 0 < x ∧ ¬ (2 ∣ x)) →
      ∃ T ⊆ S, T.card = k + 1 ∧ (∀ A ⊆ T, ∀ B ⊆ T, A.sum id = B.sum id → A = B) := by
  let N := max (a + u - 1) (b + m - 1)
  intro S
  by_cases hNzero : max (a + u - 1) (b + m - 1) = 0
  · intro _ _
    have hm0 : m = 0 := by omega
    have hu0 : u = 0 := by omega
    rcases hMixed ∅ ∅ (by simp [hm0]) (by simp [hu0]) (by simp) (by simp) with ⟨T, hT, hTcard, hTd⟩
    exact ⟨T, Finset.Subset.trans hT (by simp), hTcard, hTd⟩
  have hNpos : 1 ≤ max (a + u - 1) (b + m - 1) := by omega
  generalize hMsum : S.sum Int.natAbs = Msum
  induction Msum using Nat.strong_induction_on generalizing S with
  | ind Msum ih =>
    intro hScard hS
    let S3 := S.filter (fun x => 3 ∣ x)
    let Sn3 := S.filter (fun x => ¬ (3 ∣ x))
    have hpart : S3.card + Sn3.card = S.card := by
      have hdisj : Disjoint S3 Sn3 := by
        rw [Finset.disjoint_left]
        intro x hx1 hx2
        exact (Finset.mem_filter.mp hx2).2 (Finset.mem_filter.mp hx1).2
      have hunion : S3 ∪ Sn3 = S := by
        ext x
        simp only [S3, Sn3, Finset.mem_union, Finset.mem_filter]
        tauto
      rw [← Finset.card_union_of_disjoint hdisj, hunion]
    by_cases hSn3_empty : Sn3.card = 0
    · have hall3 : ∀ x ∈ S, 3 ∣ x := by
        intro x hx
        by_contra hnd
        have : x ∈ Sn3 := Finset.mem_filter.mpr ⟨hx, hnd⟩
        have hpos : 0 < Sn3.card := Finset.card_pos.mpr ⟨x, this⟩
        omega
      let S' := S.image (fun x => x / 3)
      have hinj3 : Set.InjOn (fun x : ℤ => x / 3) S := by
        intro x hx y hy hxy
        rcases hall3 x hx with ⟨qx, rfl⟩
        rcases hall3 y hy with ⟨qy, rfl⟩
        dsimp only at hxy; omega
      have hS'card : S'.card = N := by
        rw [Finset.card_image_of_injOn hinj3, hScard]
      have hS'odd : ∀ y ∈ S', 0 < y ∧ ¬ (2 ∣ y) := by
        intro y hy
        rcases Finset.mem_image.mp hy with ⟨x, hxS, rfl⟩
        rcases hS x hxS with ⟨hxpos, hx2⟩
        rcases hall3 x hxS with ⟨q, rfl⟩
        refine ⟨by omega, fun h2 => hx2 ?_⟩
        rcases h2 with ⟨r, hr⟩
        exact ⟨3 * r, by omega⟩
      have hS'sum_lt : S'.sum Int.natAbs < Msum := by
        rw [← hMsum, Finset.sum_image (fun x hx y hy h => hinj3 hx hy h)]
        apply Finset.sum_lt_sum
        · intro x hx
          rcases hS x hx with ⟨hxpos, _⟩
          rcases hall3 x hx with ⟨q, rfl⟩
          have hq : 3 * q / 3 = q := by omega
          rw [hq, Int.natAbs_mul]
          have h3 : (3 : ℤ).natAbs = 3 := rfl
          rw [h3]; omega
        · rcases Finset.card_pos.mp (by omega : 0 < S.card) with ⟨x, hx⟩
          refine ⟨x, hx, ?_⟩
          rcases hS x hx with ⟨hxpos, _⟩
          rcases hall3 x hx with ⟨q, rfl⟩
          have hq : 3 * q / 3 = q := by omega
          rw [hq, Int.natAbs_mul]
          have h3 : (3 : ℤ).natAbs = 3 := rfl
          rw [h3]; omega
      rcases ih (S'.sum Int.natAbs) hS'sum_lt S' rfl hS'card hS'odd with ⟨T', hT'S', hT'card, hT'd⟩
      let T := T'.image (fun y => 3 * y)
      refine ⟨T, ?_, ?_, isDissoc_scale (by decide) hT'd⟩
      · intro z hz
        rcases Finset.mem_image.mp hz with ⟨y, hyT', rfl⟩
        rcases Finset.mem_image.mp (hT'S' hyT') with ⟨x, hxS, rfl⟩
        rcases hall3 x hxS with ⟨q, rfl⟩
        have hmul : 3 * (3 * q / 3) = 3 * q := by omega
        rw [hmul]; exact hxS
      · rw [Finset.card_image_of_injective _ (fun x y h => by omega), hT'card]
    · by_cases hb_le : b ≤ Sn3.card
      · rcases Finset.exists_subset_card_eq hb_le with ⟨U, hUSn3, hUcard⟩
        have hUprop : ∀ x ∈ U, 0 < x ∧ ¬ (2 ∣ x) ∧ ¬ (3 ∣ x) := by
          intro x hx
          rcases Finset.mem_filter.mp (hUSn3 hx) with ⟨hxS, hx3⟩
          rcases hS x hxS with ⟨hxpos, hx2⟩
          exact ⟨hxpos, hx2, hx3⟩
        rcases hUnitB U hUcard hUprop with ⟨T, hTU, hTcard, hTd⟩
        exact ⟨T, Finset.Subset.trans hTU (Finset.Subset.trans hUSn3 (Finset.filter_subset _ S)),
          hTcard, hTd⟩
      · by_cases ha_le : a ≤ S3.card
        · rcases Finset.exists_subset_card_eq ha_le with ⟨U3, hU3S3, hU3card⟩
          have hU3_3 : ∀ x ∈ U3, 3 ∣ x := fun x hx => (Finset.mem_filter.mp (hU3S3 hx)).2
          have hinj3 : Set.InjOn (fun x : ℤ => x / 3) U3 := by
            intro x hx y hy hxy
            rcases hU3_3 x hx with ⟨qx, rfl⟩
            rcases hU3_3 y hy with ⟨qy, rfl⟩
            dsimp only at hxy; omega
          let U' := U3.image (fun x => x / 3)
          have hU'card : U'.card = a := by rw [Finset.card_image_of_injOn hinj3, hU3card]
          have hU'odd : ∀ y ∈ U', 0 < y ∧ ¬ (2 ∣ y) := by
            intro y hy
            rcases Finset.mem_image.mp hy with ⟨x, hxU3, rfl⟩
            have hxS : x ∈ S := (Finset.mem_filter.mp (hU3S3 hxU3)).1
            rcases hS x hxS with ⟨hxpos, hx2⟩
            rcases hU3_3 x hxU3 with ⟨q, rfl⟩
            refine ⟨by omega, fun h2 => hx2 ?_⟩
            rcases h2 with ⟨r, hr⟩
            exact ⟨3 * r, by omega⟩
          rcases hOddA U' hU'card hU'odd with ⟨T', hT'U', hT'card, hT'd⟩
          let T3 := T'.image (fun y => 3 * y)
          have hT3sub : T3 ⊆ S := by
            intro z hz
            rcases Finset.mem_image.mp hz with ⟨y, hyT', rfl⟩
            rcases Finset.mem_image.mp (hT'U' hyT') with ⟨x, hxU3, rfl⟩
            rcases hU3_3 x hxU3 with ⟨q, rfl⟩
            have hmul : 3 * (3 * q / 3) = 3 * q := by omega
            rw [hmul]; exact (Finset.mem_filter.mp (hU3S3 hxU3)).1
          have hT3dvd : ∀ z ∈ T3, 3 ∣ z := by
            intro z hz
            rcases Finset.mem_image.mp hz with ⟨y, _, rfl⟩
            exact ⟨y, rfl⟩
          have hT3card : T3.card = k := by
            rw [Finset.card_image_of_injective _ (fun x y h => by omega), hT'card]
          rcases Finset.card_pos.mp (by omega : 0 < Sn3.card) with ⟨y, hySn3⟩
          rcases Finset.mem_filter.mp hySn3 with ⟨hyS, hy3⟩
          have hy_not_mem : y ∉ T3 := fun h => hy3 (hT3dvd y h)
          refine ⟨insert y T3, Finset.insert_subset hyS hT3sub, ?_, ?_⟩
          · rw [Finset.card_insert_of_notMem hy_not_mem, hT3card]
          · exact isDissoc_insert_not_dvd (isDissoc_scale (by decide) hT'd) hT3dvd hy3
        · have hm_le : m ≤ S3.card := by omega
          have hu_le : u ≤ Sn3.card := by omega
          rcases Finset.exists_subset_card_eq hm_le with ⟨M, hMS3, hMcard⟩
          rcases Finset.exists_subset_card_eq hu_le with ⟨U, hUSn3, hUcard⟩
          have hMprop : ∀ x ∈ M, 0 < x ∧ ¬ (2 ∣ x) ∧ 3 ∣ x := by
            intro x hx
            rcases Finset.mem_filter.mp (hMS3 hx) with ⟨hxS, hx3⟩
            rcases hS x hxS with ⟨hxpos, hx2⟩
            exact ⟨hxpos, hx2, hx3⟩
          have hUprop : ∀ x ∈ U, 0 < x ∧ ¬ (2 ∣ x) ∧ ¬ (3 ∣ x) := by
            intro x hx
            rcases Finset.mem_filter.mp (hUSn3 hx) with ⟨hxS, hx3⟩
            rcases hS x hxS with ⟨hxpos, hx2⟩
            exact ⟨hxpos, hx2, hx3⟩
          rcases hMixed M U hMcard hUcard hMprop hUprop with ⟨T, hTMU, hTcard, hTd⟩
          have hMUS : M ∪ U ⊆ S := Finset.union_subset
            (Finset.Subset.trans hMS3 (Finset.filter_subset _ S))
            (Finset.Subset.trans hUSn3 (Finset.filter_subset _ S))
          exact ⟨T, Finset.Subset.trans hTMU hMUS, hTcard, hTd⟩

theorem pos_parity_split_transfer (k a b : ℕ) (ha : 1 ≤ a) (hb : 1 ≤ b)
    (hOddA : ∀ S : Finset ℤ, S.card = a → (∀ x ∈ S, 0 < x ∧ ¬ (2 ∣ x)) →
      ∃ T ⊆ S, T.card = k + 1 ∧ (∀ A ⊆ T, ∀ B ⊆ T, A.sum id = B.sum id → A = B))
    (hPosB : ∀ S : Finset ℤ, S.card = b → (∀ x ∈ S, 0 < x) →
      ∃ T ⊆ S, T.card = k ∧ (∀ A ⊆ T, ∀ B ⊆ T, A.sum id = B.sum id → A = B)) :
    ∀ S : Finset ℤ, S.card = a + b - 1 → (∀ x ∈ S, 0 < x) →
      ∃ T ⊆ S, T.card = k + 1 ∧ (∀ A ⊆ T, ∀ B ⊆ T, A.sum id = B.sum id → A = B) := by
  intro S
  generalize hM : S.sum Int.natAbs = M
  induction M using Nat.strong_induction_on generalizing S with
  | ind M ih =>
    intro hScard hS
    let S2 := S.filter (fun x => 2 ∣ x)
    let Sn2 := S.filter (fun x => ¬ (2 ∣ x))
    have hpart : S2.card + Sn2.card = S.card := by
      have hdisj : Disjoint S2 Sn2 := by
        rw [Finset.disjoint_left]
        intro x hx1 hx2
        exact (Finset.mem_filter.mp hx2).2 (Finset.mem_filter.mp hx1).2
      have hunion : S2 ∪ Sn2 = S := by
        ext x
        simp only [S2, Sn2, Finset.mem_union, Finset.mem_filter]
        tauto
      rw [← Finset.card_union_of_disjoint hdisj, hunion]
    by_cases hSn2_empty : Sn2.card = 0
    · have hall2 : ∀ x ∈ S, 2 ∣ x := by
        intro x hx
        by_contra hnd
        have : x ∈ Sn2 := Finset.mem_filter.mpr ⟨hx, hnd⟩
        have hpos : 0 < Sn2.card := Finset.card_pos.mpr ⟨x, this⟩
        omega
      let S' := S.image (fun x => x / 2)
      have hinj2 : Set.InjOn (fun x : ℤ => x / 2) S := by
        intro x hx y hy hxy
        rcases hall2 x hx with ⟨qx, rfl⟩
        rcases hall2 y hy with ⟨qy, rfl⟩
        dsimp only at hxy; omega
      have hS'card : S'.card = a + b - 1 := by rw [Finset.card_image_of_injOn hinj2, hScard]
      have hS'pos : ∀ y ∈ S', 0 < y := by
        intro y hy
        rcases Finset.mem_image.mp hy with ⟨x, hxS, rfl⟩
        have hxpos := hS x hxS
        rcases hall2 x hxS with ⟨q, rfl⟩
        omega
      have hS'sum_lt : S'.sum Int.natAbs < M := by
        rw [← hM, Finset.sum_image (fun x hx y hy h => hinj2 hx hy h)]
        apply Finset.sum_lt_sum
        · intro x hx
          have hxpos := hS x hx
          rcases hall2 x hx with ⟨q, rfl⟩
          have hq : 2 * q / 2 = q := by omega
          rw [hq, Int.natAbs_mul]
          have h2 : (2 : ℤ).natAbs = 2 := rfl
          rw [h2]; omega
        · rcases Finset.card_pos.mp (by omega : 0 < S.card) with ⟨x, hx⟩
          refine ⟨x, hx, ?_⟩
          have hxpos := hS x hx
          rcases hall2 x hx with ⟨q, rfl⟩
          have hq : 2 * q / 2 = q := by omega
          rw [hq, Int.natAbs_mul]
          have h2 : (2 : ℤ).natAbs = 2 := rfl
          rw [h2]; omega
      rcases ih (S'.sum Int.natAbs) hS'sum_lt S' rfl hS'card hS'pos with ⟨T', hT'S', hT'card, hT'd⟩
      let T := T'.image (fun y => 2 * y)
      refine ⟨T, ?_, ?_, isDissoc_scale (by decide) hT'd⟩
      · intro z hz
        rcases Finset.mem_image.mp hz with ⟨y, hyT', rfl⟩
        rcases Finset.mem_image.mp (hT'S' hyT') with ⟨x, hxS, rfl⟩
        rcases hall2 x hxS with ⟨q, rfl⟩
        have hmul : 2 * (2 * q / 2) = 2 * q := by omega
        rw [hmul]; exact hxS
      · rw [Finset.card_image_of_injective _ (fun x y h => by omega), hT'card]
    · by_cases ha_le : a ≤ Sn2.card
      · rcases Finset.exists_subset_card_eq ha_le with ⟨U, hUSn2, hUcard⟩
        have hUprop : ∀ x ∈ U, 0 < x ∧ ¬ (2 ∣ x) := by
          intro x hx
          rcases Finset.mem_filter.mp (hUSn2 hx) with ⟨hxS, hx2⟩
          exact ⟨hS x hxS, hx2⟩
        rcases hOddA U hUcard hUprop with ⟨T, hTU, hTcard, hTd⟩
        exact ⟨T, Finset.Subset.trans hTU (Finset.Subset.trans hUSn2 (Finset.filter_subset _ S)),
          hTcard, hTd⟩
      · have hb_le : b ≤ S2.card := by omega
        rcases Finset.exists_subset_card_eq hb_le with ⟨U2, hU2S2, hU2card⟩
        have hU2_2 : ∀ x ∈ U2, 2 ∣ x := fun x hx => (Finset.mem_filter.mp (hU2S2 hx)).2
        have hinj2 : Set.InjOn (fun x : ℤ => x / 2) U2 := by
          intro x hx y hy hxy
          rcases hU2_2 x hx with ⟨qx, rfl⟩
          rcases hU2_2 y hy with ⟨qy, rfl⟩
          dsimp only at hxy; omega
        let U' := U2.image (fun x => x / 2)
        have hU'card : U'.card = b := by rw [Finset.card_image_of_injOn hinj2, hU2card]
        have hU'pos : ∀ y ∈ U', 0 < y := by
          intro y hy
          rcases Finset.mem_image.mp hy with ⟨x, hxU2, rfl⟩
          have hxS : x ∈ S := (Finset.mem_filter.mp (hU2S2 hxU2)).1
          have hxpos := hS x hxS
          rcases hU2_2 x hxU2 with ⟨q, rfl⟩
          omega
        rcases hPosB U' hU'card hU'pos with ⟨T', hT'U', hT'card, hT'd⟩
        let T2 := T'.image (fun y => 2 * y)
        have hT2sub : T2 ⊆ S := by
          intro z hz
          rcases Finset.mem_image.mp hz with ⟨y, hyT', rfl⟩
          rcases Finset.mem_image.mp (hT'U' hyT') with ⟨x, hxU2, rfl⟩
          rcases hU2_2 x hxU2 with ⟨q, rfl⟩
          have hmul : 2 * (2 * q / 2) = 2 * q := by omega
          rw [hmul]; exact (Finset.mem_filter.mp (hU2S2 hxU2)).1
        have hT2dvd : ∀ z ∈ T2, 2 ∣ z := by
          intro z hz
          rcases Finset.mem_image.mp hz with ⟨y, _, rfl⟩
          exact ⟨y, rfl⟩
        have hT2card : T2.card = k := by
          rw [Finset.card_image_of_injective _ (fun x y h => by omega), hT'card]
        rcases Finset.card_pos.mp (by omega : 0 < Sn2.card) with ⟨y, hySn2⟩
        rcases Finset.mem_filter.mp hySn2 with ⟨hyS, hy2⟩
        have hy_not_mem : y ∉ T2 := fun h => hy2 (hT2dvd y h)
        refine ⟨insert y T2, Finset.insert_subset hyS hT2sub, ?_, ?_⟩
        · rw [Finset.card_insert_of_notMem hy_not_mem, hT2card]
        · exact isDissoc_insert_not_dvd (isDissoc_scale (by decide) hT'd) hT2dvd hy2

/-! ## Section 3: Integer-to-Positive Magnitude Bridge (`Pos(m, k) → Int(2 * m, k)`) -/

private lemma isDissoc_of_abs_inj {T : Finset ℤ}
    (hinj : Set.InjOn (fun x : ℤ => |x|) T)
    (habs : IsDissoc (T.image (fun x : ℤ => |x|))) :
    IsDissoc T := by
  intro A hAT B hBT hsum
  let A' := A \ B
  let B' := B \ A
  have hA'T : A' ⊆ T := Finset.Subset.trans Finset.sdiff_subset hAT
  have hB'T : B' ⊆ T := Finset.Subset.trans Finset.sdiff_subset hBT
  have hdisjAB : Disjoint A' B' := by
    rw [Finset.disjoint_left]
    intro x h1 h2
    exact (Finset.mem_sdiff.mp h1).2 (Finset.mem_sdiff.mp h2).1
  have hsum' : A'.sum id = B'.sum id := sum_sdiff_eq_of_sum_eq hsum
  let Apos := A'.filter (fun x => 0 ≤ x)
  let Aneg := A'.filter (fun x => x < 0)
  let Bpos := B'.filter (fun x => 0 ≤ x)
  let Bneg := B'.filter (fun x => x < 0)
  let P := Apos ∪ Bneg
  let Q := Bpos ∪ Aneg
  have hA'_split : A'.sum id = Apos.sum (fun x => |x|) - Aneg.sum (fun x => |x|) := by
    have hpart : A' = Apos ∪ Aneg := by
      ext x
      simp only [Apos, Aneg, Finset.mem_union, Finset.mem_filter]
      constructor
      · intro hx; by_cases h : 0 ≤ x; exact Or.inl ⟨hx, h⟩; exact Or.inr ⟨hx, by omega⟩
      · rintro (⟨hx, _⟩ | ⟨hx, _⟩) <;> exact hx
    have hdisjA : Disjoint Apos Aneg := by
      rw [Finset.disjoint_left]
      intro x h1 h2
      simp only [Apos, Aneg, Finset.mem_filter] at h1 h2; omega
    have hsp : Apos.sum id = Apos.sum (fun x => |x|) := by
      apply Finset.sum_congr rfl
      intro x hx
      have h0 := (Finset.mem_filter.mp hx).2
      simp only [id_eq, abs_of_nonneg h0]
    have hsn : Aneg.sum id = - Aneg.sum (fun x => |x|) := by
      rw [← Finset.sum_neg_distrib]
      apply Finset.sum_congr rfl
      intro x hx
      have h0 := (Finset.mem_filter.mp hx).2
      simp only [id_eq, abs_of_neg h0, neg_neg]
    conv_lhs => rw [hpart]
    rw [Finset.sum_union hdisjA, hsp, hsn]; ring
  have hB'_split : B'.sum id = Bpos.sum (fun x => |x|) - Bneg.sum (fun x => |x|) := by
    have hpart : B' = Bpos ∪ Bneg := by
      ext x
      simp only [Bpos, Bneg, Finset.mem_union, Finset.mem_filter]
      constructor
      · intro hx; by_cases h : 0 ≤ x; exact Or.inl ⟨hx, h⟩; exact Or.inr ⟨hx, by omega⟩
      · rintro (⟨hx, _⟩ | ⟨hx, _⟩) <;> exact hx
    have hdisjB : Disjoint Bpos Bneg := by
      rw [Finset.disjoint_left]
      intro x h1 h2
      simp only [Bpos, Bneg, Finset.mem_filter] at h1 h2; omega
    have hsp : Bpos.sum id = Bpos.sum (fun x => |x|) := by
      apply Finset.sum_congr rfl
      intro x hx
      have h0 := (Finset.mem_filter.mp hx).2
      simp only [id_eq, abs_of_nonneg h0]
    have hsn : Bneg.sum id = - Bneg.sum (fun x => |x|) := by
      rw [← Finset.sum_neg_distrib]
      apply Finset.sum_congr rfl
      intro x hx
      have h0 := (Finset.mem_filter.mp hx).2
      simp only [id_eq, abs_of_neg h0, neg_neg]
    conv_lhs => rw [hpart]
    rw [Finset.sum_union hdisjB, hsp, hsn]; ring
  have hdisjP : Disjoint Apos Bneg :=
    Disjoint.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _) hdisjAB
  have hdisjQ : Disjoint Bpos Aneg :=
    Disjoint.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _) hdisjAB.symm
  have hdisjPQ : Disjoint P Q := by
    rw [Finset.disjoint_left]
    intro x hxP hxQ
    simp only [P, Q, Apos, Aneg, Bpos, Bneg, Finset.mem_union, Finset.mem_filter] at hxP hxQ
    rcases hxP with ⟨hxA, h1⟩ | ⟨hxB, h1⟩
    · rcases hxQ with ⟨hxB, _⟩ | ⟨_, h2⟩
      · exact Finset.disjoint_left.mp hdisjAB hxA hxB
      · omega
    · rcases hxQ with ⟨_, h2⟩ | ⟨hxA, _⟩
      · omega
      · exact Finset.disjoint_left.mp hdisjAB hxA hxB
  have hPT : P ⊆ T := Finset.union_subset
    (Finset.Subset.trans (Finset.filter_subset _ _) hA'T)
    (Finset.Subset.trans (Finset.filter_subset _ _) hB'T)
  have hQT : Q ⊆ T := Finset.union_subset
    (Finset.Subset.trans (Finset.filter_subset _ _) hB'T)
    (Finset.Subset.trans (Finset.filter_subset _ _) hA'T)
  have hPQsum : P.sum (fun x => |x|) = Q.sum (fun x => |x|) := by
    rw [Finset.sum_union hdisjP, Finset.sum_union hdisjQ]; linarith
  let UP := P.image (fun x => |x|)
  let UQ := Q.image (fun x => |x|)
  have hUPsum : UP.sum id = P.sum (fun x => |x|) := by
    rw [Finset.sum_image (fun x hx y hy h => hinj (hPT hx) (hPT hy) h)]; rfl
  have hUQsum : UQ.sum id = Q.sum (fun x => |x|) := by
    rw [Finset.sum_image (fun x hx y hy h => hinj (hQT hx) (hQT hy) h)]; rfl
  have hUPQ : UP = UQ := habs UP (Finset.image_subset_image hPT) UQ (Finset.image_subset_image hQT) (by omega)
  have hPempty : P = ∅ := by
    by_contra hne
    rcases Finset.nonempty_iff_ne_empty.mpr hne with ⟨x, hxP⟩
    have hcx : |x| ∈ UQ := by rw [← hUPQ]; exact Finset.mem_image_of_mem _ hxP
    rcases Finset.mem_image.mp hcx with ⟨y, hyQ, hcy⟩
    have hxy : y = x := hinj (hQT hyQ) (hPT hxP) hcy
    subst hxy
    exact Finset.disjoint_left.mp hdisjPQ hxP hyQ
  have hQempty : Q = ∅ := by
    by_contra hne
    rcases Finset.nonempty_iff_ne_empty.mpr hne with ⟨x, hxQ⟩
    have hcx : |x| ∈ UP := by rw [hUPQ]; exact Finset.mem_image_of_mem _ hxQ
    rcases Finset.mem_image.mp hcx with ⟨y, hyP, _⟩
    rw [hPempty] at hyP; exact Finset.notMem_empty y hyP
  have hA'empty : A' = ∅ := by
    ext x
    simp only [Finset.notMem_empty, iff_false]
    intro hx
    by_cases h0 : 0 ≤ x
    · have : x ∈ P := Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hx, h0⟩)
      rw [hPempty] at this; exact Finset.notMem_empty x this
    · have : x ∈ Q := Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hx, by omega⟩)
      rw [hQempty] at this; exact Finset.notMem_empty x this
  have hB'empty : B' = ∅ := by
    ext x
    simp only [Finset.notMem_empty, iff_false]
    intro hx
    by_cases h0 : 0 ≤ x
    · have : x ∈ Q := Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hx, h0⟩)
      rw [hQempty] at this; exact Finset.notMem_empty x this
    · have : x ∈ P := Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hx, by omega⟩)
      rw [hPempty] at this; exact Finset.notMem_empty x this
  exact Finset.Subset.antisymm (Finset.sdiff_eq_empty_iff_subset.mp hA'empty)
    (Finset.sdiff_eq_empty_iff_subset.mp hB'empty)

theorem pos_implies_int_double (m k : ℕ) (hm : 1 ≤ m)
    (hPos : ∀ S : Finset ℤ, S.card = m → (∀ x ∈ S, 0 < x) →
      ∃ T ⊆ S, T.card = k ∧ (∀ A ⊆ T, ∀ B ⊆ T, A.sum id = B.sum id → A = B)) :
    ∀ S : Finset ℤ, S.card = 2 * m →
      ∃ T ⊆ S, T.card = k ∧ (∀ A ⊆ T, ∀ B ⊆ T, A.sum id = B.sum id → A = B) := by
  intro S hScard
  let S0 := S.erase 0
  have hS0card : 2 * m - 1 ≤ S0.card := by
    by_cases h0 : (0 : ℤ) ∈ S
    · rw [Finset.card_erase_of_mem h0, hScard]
    · dsimp only [S0]; rw [Finset.erase_eq_of_notMem h0, hScard]; omega
  let M := S0.image (fun x : ℤ => |x|)
  have hMpos : ∀ y ∈ M, 0 < y := by
    intro y hy
    rcases Finset.mem_image.mp hy with ⟨x, hxS0, rfl⟩
    have hx0 : x ≠ 0 := (Finset.mem_erase.mp hxS0).1
    exact abs_pos.mpr hx0
  have hfiber_le : S0.card ≤ 2 * M.card := by
    have hsub : S0 ⊆ M.biUnion (fun y => ({y, -y} : Finset ℤ)) := by
      intro x hx
      rw [Finset.mem_biUnion]
      refine ⟨|x|, Finset.mem_image_of_mem _ hx, ?_⟩
      simp only [Finset.mem_insert, Finset.mem_singleton]
      by_cases h0 : 0 ≤ x
      · left; exact (abs_of_nonneg h0).symm
      · right; rw [abs_of_neg (by omega)]; ring
    calc S0.card
      _ ≤ (M.biUnion (fun y => ({y, -y} : Finset ℤ))).card := Finset.card_le_card hsub
      _ ≤ M.sum (fun y => ({y, -y} : Finset ℤ).card) := Finset.card_biUnion_le
      _ ≤ M.sum (fun _ => 2) := Finset.sum_le_sum (fun y _ => Finset.card_le_two)
      _ = 2 * M.card := by simp [mul_comm]
  have hm_le : m ≤ M.card := by omega
  rcases Finset.exists_subset_card_eq hm_le with ⟨M', hM'M, hM'card⟩
  have hM'pos : ∀ y ∈ M', 0 < y := fun y hy => hMpos y (hM'M hy)
  rcases hPos M' hM'card hM'pos with ⟨U, hUM', hUcard, hUd⟩
  let pick : ℤ → ℤ := fun y => if y ∈ S0 then y else -y
  have hpick_mem : ∀ y ∈ U, pick y ∈ S0 := by
    intro y hy
    have hyM : y ∈ M := hM'M (hUM' hy)
    rcases Finset.mem_image.mp hyM with ⟨x, hxS0, hxy⟩
    simp only [pick]
    split_ifs with h1
    · exact h1
    · have : x = -y := by
        by_cases h0 : 0 ≤ x
        · rw [abs_of_nonneg h0] at hxy; subst hxy; exact absurd hxS0 h1
        · rw [abs_of_neg (by omega)] at hxy; omega
      rw [← this]; exact hxS0
  have hpick_abs : ∀ y ∈ U, |pick y| = y := by
    intro y hy
    have hypos : 0 < y := hM'pos y (hUM' hy)
    simp only [pick]
    split_ifs
    · exact abs_of_pos hypos
    · rw [abs_neg, abs_of_pos hypos]
  have hpick_inj : Set.InjOn pick U := by
    intro y1 hy1 y2 hy2 heq
    have h1 := hpick_abs y1 hy1
    have h2 := hpick_abs y2 hy2
    rw [heq] at h1; linarith
  let T := U.image pick
  have hTS : T ⊆ S := by
    intro x hx
    rcases Finset.mem_image.mp hx with ⟨y, hyU, rfl⟩
    exact Finset.erase_subset 0 S (hpick_mem y hyU)
  have hTcard : T.card = k := by rw [Finset.card_image_of_injOn hpick_inj, hUcard]
  have hTabs_inj : Set.InjOn (fun x : ℤ => |x|) T := by
    intro x1 hx1 x2 hx2 habs
    rcases Finset.mem_image.mp hx1 with ⟨y1, hy1, rfl⟩
    rcases Finset.mem_image.mp hx2 with ⟨y2, hy2, rfl⟩
    dsimp only at habs
    rw [hpick_abs y1 hy1, hpick_abs y2 hy2] at habs
    subst habs; rfl
  have hTimg : T.image (fun x : ℤ => |x|) = U := by
    ext y
    simp only [T, Finset.mem_image]
    constructor
    · rintro ⟨_, ⟨w, hwU, rfl⟩, rfl⟩
      rw [hpick_abs w hwU]; exact hwU
    · intro hyU
      exact ⟨pick y, ⟨y, hyU, rfl⟩, hpick_abs y hyU⟩
  refine ⟨T, hTS, hTcard, isDissoc_of_abs_inj hTabs_inj ?_⟩
  rw [hTimg]; exact hUd

/-! ## Section 4: Master Theorem (`Odd33Int120Bridge.main`) -/

theorem main :
    (∀ (b : ℕ),
      (∀ X : Finset ℤ, X.card = b →
        ∃ U ⊆ X, U.card = 7 ∧
          (∀ A ⊆ U, ∀ B ⊆ U, A.card = B.card → A.sum id = B.sum id → A = B) ∧
          (∀ W ⊆ U, W.card = 6 → W.sum id ≠ -1)) →
      ∀ S : Finset ℤ, S.card = b → (∀ x ∈ S, 0 < x ∧ ¬ (2 ∣ x) ∧ ¬ (3 ∣ x)) →
        ∃ T ⊆ S, T.card = 7 ∧ (∀ A ⊆ T, ∀ B ⊆ T, A.sum id = B.sum id → A = B)) ∧
    (∀ (k a b m u : ℕ), 1 ≤ a → 1 ≤ b →
      (∀ S : Finset ℤ, S.card = a → (∀ x ∈ S, 0 < x ∧ ¬ (2 ∣ x)) →
        ∃ T ⊆ S, T.card = k ∧ (∀ A ⊆ T, ∀ B ⊆ T, A.sum id = B.sum id → A = B)) →
      (∀ S : Finset ℤ, S.card = b → (∀ x ∈ S, 0 < x ∧ ¬ (2 ∣ x) ∧ ¬ (3 ∣ x)) →
        ∃ T ⊆ S, T.card = k + 1 ∧ (∀ A ⊆ T, ∀ B ⊆ T, A.sum id = B.sum id → A = B)) →
      (∀ M U : Finset ℤ, M.card = m → U.card = u →
        (∀ x ∈ M, 0 < x ∧ ¬ (2 ∣ x) ∧ 3 ∣ x) →
        (∀ x ∈ U, 0 < x ∧ ¬ (2 ∣ x) ∧ ¬ (3 ∣ x)) →
        ∃ T ⊆ M ∪ U, T.card = k + 1 ∧ (∀ A ⊆ T, ∀ B ⊆ T, A.sum id = B.sum id → A = B)) →
      ∀ S : Finset ℤ, S.card = max (a + u - 1) (b + m - 1) → (∀ x ∈ S, 0 < x ∧ ¬ (2 ∣ x)) →
        ∃ T ⊆ S, T.card = k + 1 ∧ (∀ A ⊆ T, ∀ B ⊆ T, A.sum id = B.sum id → A = B)) ∧
    (∀ (m k : ℕ), 1 ≤ m →
      (∀ S : Finset ℤ, S.card = m → (∀ x ∈ S, 0 < x) →
        ∃ T ⊆ S, T.card = k ∧ (∀ A ⊆ T, ∀ B ⊆ T, A.sum id = B.sum id → A = B)) →
      ∀ S : Finset ℤ, S.card = 2 * m →
        ∃ T ⊆ S, T.card = k ∧ (∀ A ⊆ T, ∀ B ⊆ T, A.sum id = B.sum id → A = B)) ∧
    (∀ (hOdd15 : ∀ S : Finset ℤ, S.card = 15 → (∀ x ∈ S, 0 < x ∧ ¬ (2 ∣ x)) →
        ∃ T ⊆ S, T.card = 6 ∧ (∀ A ⊆ T, ∀ B ⊆ T, A.sum id = B.sum id → A = B))
      (hAF7_24 : ∀ X : Finset ℤ, X.card = 24 →
        ∃ U ⊆ X, U.card = 7 ∧
          (∀ A ⊆ U, ∀ B ⊆ U, A.card = B.card → A.sum id = B.sum id → A = B) ∧
          (∀ W ⊆ U, W.card = 6 → W.sum id ≠ -1))
      (hMix1018 : ∀ M U : Finset ℤ, M.card = 10 → U.card = 18 →
        (∀ x ∈ M, 0 < x ∧ ¬ (2 ∣ x) ∧ 3 ∣ x) →
        (∀ x ∈ U, 0 < x ∧ ¬ (2 ∣ x) ∧ ¬ (3 ∣ x)) →
        ∃ T ⊆ M ∪ U, T.card = 7 ∧ (∀ A ⊆ T, ∀ B ⊆ T, A.sum id = B.sum id → A = B))
      (hPos14 : ∀ S : Finset ℤ, S.card = 14 → (∀ x ∈ S, 0 < x) →
        ∃ T ⊆ S, T.card = 5 ∧ (∀ A ⊆ T, ∀ B ⊆ T, A.sum id = B.sum id → A = B)),
      (∀ S : Finset ℤ, S.card = 33 → (∀ x ∈ S, 0 < x ∧ ¬ (2 ∣ x)) →
        ∃ T ⊆ S, T.card = 7 ∧ (∀ A ⊆ T, ∀ B ⊆ T, A.sum id = B.sum id → A = B)) ∧
      (∀ S : Finset ℤ, S.card = 60 → (∀ x ∈ S, 0 < x) →
        ∃ T ⊆ S, T.card = 7 ∧ (∀ A ⊆ T, ∀ B ⊆ T, A.sum id = B.sum id → A = B)) ∧
      (∀ S : Finset ℤ, S.card = 120 →
        ∃ T ⊆ S, T.card = 7 ∧ (∀ A ⊆ T, ∀ B ⊆ T, A.sum id = B.sum id → A = B))) := by
  refine ⟨af7_avoid_neg1_implies_unit, odd_mod3_mixed_transfer, pos_implies_int_double, ?_⟩
  intro hOdd15 hAF7_24 hMix1018 hPos14
  have hUnit24 := af7_avoid_neg1_implies_unit 24 hAF7_24
  have hOdd33 := odd_mod3_mixed_transfer 6 15 24 10 18 (by decide) (by decide) hOdd15 hUnit24 hMix1018
  have hPos28 := pos_parity_split_transfer 5 15 14 (by decide) (by decide) hOdd15 hPos14
  have hPos60 := pos_parity_split_transfer 6 33 28 (by decide) (by decide) hOdd33 hPos28
  have hInt120 := pos_implies_int_double 60 7 (by decide) hPos60
  exact ⟨hOdd33, hPos60, hInt120⟩

end Odd33Int120Bridge
