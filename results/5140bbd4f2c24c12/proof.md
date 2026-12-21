import Mathlib.Data.Finset.Card
import Mathlib.Data.List.Nodup
import Mathlib.Data.List.Sublists
import Init.Data.Nat.Bitwise.Lemmas
import Lean.Elab.Tactic.Omega

namespace OddNineLower

def sums (l : List ℕ) : List ℕ :=
  l.foldr (fun x a => a ++ a.map (fun y => x + y)) [0]

def reach : List ℕ → ℕ
  | [] => 1
  | x :: l => reach l ||| (reach l <<< x)

def test : List ℕ → Bool
  | [] => true
  | x :: l => test l && ((reach l &&& (reach l <<< x)) == 0)

theorem shifted (l : List ℕ) (x n : ℕ)
    (ih : ∀ m, (reach l).testBit m = true ↔ m ∈ sums l) :
    (reach l <<< x).testBit n = true ↔ n ∈ (sums l).map (fun y => x+y) := by
  rw [Nat.testBit_shiftLeft, Bool.and_eq_true, decide_eq_true_eq, ih, List.mem_map]
  constructor
  · rintro ⟨h, hm⟩
    exact ⟨n-x, hm, by omega⟩
  · rintro ⟨y, hy, rfl⟩
    exact ⟨by omega, by simpa using hy⟩

theorem reach_ok (l : List ℕ) (n : ℕ) :
    (reach l).testBit n = true ↔ n ∈ sums l := by
  induction l generalizing n with
  | nil => simp [reach, sums, Nat.testBit_one_eq_true_iff_self_eq_zero]
  | cons x l ih =>
    change (reach l ||| (reach l <<< x)).testBit n = true ↔
      n ∈ sums l ++ (sums l).map (fun y => x + y)
    rw [Nat.testBit_or, Bool.or_eq_true, ih, shifted l x n ih, List.mem_append]

theorem split_ok (l : List ℕ) (x : ℕ) :
    reach l &&& (reach l <<< x) = 0 ↔
      List.Disjoint (sums l) ((sums l).map (fun y => x+y)) := by
  constructor
  · intro hz n hn hm
    have ha := (reach_ok l n).mpr hn
    have hb := (shifted l x n (reach_ok l)).mpr hm
    have he : (reach l &&& (reach l <<< x)).testBit n = true := by
      rw [Nat.testBit_and, ha, hb] <;> rfl
    rw [hz, Nat.zero_testBit] at he
    contradiction
  · intro h
    apply Nat.eq_of_testBit_eq
    intro n
    rw [Nat.zero_testBit]
    cases he : (reach l &&& (reach l <<< x)).testBit n with
    | false => rfl
    | true =>
      rw [Nat.testBit_and, Bool.and_eq_true] at he
      exact (h ((reach_ok l n).mp he.1)
        ((shifted l x n (reach_ok l)).mp he.2)).elim

theorem test_ok (l : List ℕ) : test l = true ↔ (sums l).Nodup := by
  induction l with
  | nil => simp [test, sums]
  | cons x l ih =>
    change (test l && ((reach l &&& (reach l <<< x)) == 0)) = true ↔
      (sums l ++ (sums l).map (fun y => x + y)).Nodup
    rw [Bool.and_eq_true, beq_iff_eq, ih, split_ok, List.nodup_append']
    exact ⟨fun h => ⟨h.1, h.1.map (fun _ _ e => Nat.add_left_cancel e), h.2⟩,
      fun h => ⟨h.1, h.2.2⟩⟩

def mults : List ℕ := [3,9,15,21,27,33,39,57,63]
def units : List ℕ := [1,5,7,11,13,17,19,23,25,29,31,35,37,41,43,47,53,59,65]

def avoid : ℕ → ℕ → List ℕ → Bool
  | 0, _, _ => false
  | _+1, _, [] => true
  | n+1, z, x::l =>
     avoid (n+1) z l &&
       (!(z &&& (z <<< x) == 0) || avoid n (z ||| (z <<< x)) l)

theorem spoiled (A F : List ℕ) (h : test F = false) : test (A ++ F) = false := by
  induction A with
  | nil => exact h
  | cons x A ih => simp [test, ih]

theorem avoids (U G F : List ℕ) (k : ℕ) (h : avoid k (reach F) U = true)
    (hg : G ∈ List.sublistsLen k U) : test (G.reverse ++ F) = false := by
  induction U generalizing G F k with
  | nil =>
    cases k with
    | zero => simp [avoid] at h
    | succ n => simp at hg
  | cons x U ih =>
    cases k with
    | zero => simp [avoid] at h
    | succ n =>
      rw [List.sublistsLen_succ_cons, List.mem_append, List.mem_map] at hg
      rw [avoid, Bool.and_eq_true, Bool.or_eq_true] at h
      rcases hg with hh | ⟨L, hl, rfl⟩
      · exact ih G F (n+1) h.1 hh
      · rw [List.reverse_cons, List.append_assoc, List.singleton_append]
        rcases h.2 with hb | hr
        · apply spoiled
          have hc : ((reach F &&& (reach F <<< x)) == 0) = false := by simpa using hb
          simp only [test, hc, Bool.and_false]
        · exact ih L (x::F) n hr hl

def block (i j : ℕ) : Bool :=
  (List.sublistsLen i mults).all (fun F => !(test F) || avoid j (reach F) units)

theorem b43 : block 4 3 = true := by decide +kernel
theorem b52 : block 5 2 = true := by decide +kernel
theorem b61 : block 6 1 = true := by decide +kernel
theorem b70 : block 7 0 = true := by decide +kernel

theorem blocked (F G : List ℕ) (i j : ℕ) (b : block i j = true)
    (hf : F.Sublist mults) (fi : F.length = i)
    (hg : G.Sublist units) (gj : G.length = j) :
    ¬ (sums (G.reverse ++ F)).Nodup := by
  have q := List.all_eq_true.mp b F (List.mem_sublistsLen.mpr ⟨hf,fi⟩)
  have ht : test (G.reverse ++ F) = false := by
    rw [Bool.or_eq_true] at q
    rcases q with t|t
    · exact spoiled _ F (by simpa using t)
    · exact avoids units G F j t (List.mem_sublistsLen.mpr ⟨hg,gj⟩)
  intro h
  rw [(test_ok _).mpr h] at ht
  contradiction

def rows : List (List ℕ × List ℕ) :=
  [([1,3,7,9,11,19,21,27,39],[2,4,6,8,10,12,14,16,18,20,22,24,26,28,30,32,34,36,38,40,46,48,50,58,60]),
   ([3,7,9,11,13,17,21,27,33],[2,4,6,8,10,12,14,16,18,20,22,24,26,28,30,32,34,36,38,40,44,46,48,50,60]),
   ([5,7,9,11,13,15,27,31,33],[2,4,6,8,10,12,14,16,18,20,22,24,26,28,30,32,34,36,38,40,42,44,46,60]),
   ([7,9,11,13,17,19,21,25,27],[2,4,6,8,10,12,14,16,18,20,22,24,26,28,30,32,34,36,38,40,42,44,46]),
   ([7,9,13,15,17,19,21,25,27],[2,4,6,8,10,12,14,16,18,20,22,24,26,28,30,32,34,36,38,40,42,44,46])]

def covered (P : List ℕ) (d : ℕ) : Bool :=
  (List.sublistsLen 5 P).all (fun F => !(test F) ||
    !(reach F &&& (reach F <<< d) == 0))

theorem covered_spec (P : List ℕ) (d : ℕ) : covered P d = true ↔
    ∀ F ∈ List.sublistsLen 5 P, (sums F).Nodup → ∃ z ∈ sums F, d+z ∈ sums F := by
  rw [covered, List.all_eq_true]
  constructor
  · intro h F hf hg
    have q := h F hf
    rw [Bool.or_eq_true] at q
    rcases q with q|q
    · rw [(test_ok _).mpr hg] at q
      contradiction
    · by_contra nh
      have b : reach F &&& (reach F <<< d) = 0 := by
        apply (split_ok F d).mpr
        intro x hx hm
        obtain ⟨w,hw,rfl⟩ := List.mem_map.mp hm
        exact nh ⟨w,hw,hx⟩
      simp [b] at q
  · intro h F hf
    rw [Bool.or_eq_true]
    cases he : test F with
    | false => exact Or.inl rfl
    | true =>
      right
      obtain ⟨z,hz,hm⟩ := h F hf ((test_ok _).mp he)
      have b : reach F &&& (reach F <<< d) ≠ 0 := by
        intro b
        exact ((split_ok F d).mp b) hm (List.mem_map.mpr ⟨z,hz,rfl⟩)
      simp [b]

theorem sums_le (F : List ℕ) (x : ℕ) (h : x ∈ sums F) : x ≤ F.sum := by
  induction F generalizing x with
  | nil => simpa [sums] using h
  | cons a F ih =>
    change x ∈ sums F ++ (sums F).map (fun y => a+y) at h
    rw [List.sum_cons]
    rcases List.mem_append.mp h with h|h
    · exact (ih _ h).trans (Nat.le_add_left ..)
    · obtain ⟨y,hy,rfl⟩ := List.mem_map.mp h
      exact Nat.add_le_add_left (ih _ hy) a

theorem no_six : rows.all (fun r =>
    (List.sublistsLen 6 r.1).all (fun F => !(test F))) = true := by
  decide +kernel

theorem nonempty_five : rows.all (fun r =>
    (List.sublistsLen 5 r.1).any (fun F => test F && decide (F.sum < 128))) = true := by
  decide +kernel

theorem cap : rows.all (fun r => r.2.all (fun d => decide (d < 128))) = true := by
  decide +kernel

theorem sweep : rows.all (fun r => (List.range 128).all (fun d =>
    decide (d = 0 ∨ d % 2 ≠ 0) || (covered r.1 d == decide (d ∈ r.2)))) = true := by
  decide +kernel

theorem exact_row (r : List ℕ × List ℕ) (hr : r ∈ rows) :
    (∀ F ∈ List.sublistsLen 6 r.1, ¬ (sums F).Nodup) ∧
    (∃ F ∈ List.sublistsLen 5 r.1, (sums F).Nodup) ∧
    (∀ d : ℕ, 0 < d → d % 2 = 0 →
      (d ∈ r.2 ↔ ∀ F ∈ List.sublistsLen 5 r.1, (sums F).Nodup →
        ∃ z ∈ sums F, d+z ∈ sums F)) := by
  obtain ⟨W,hw,hc⟩ := List.any_eq_true.mp (List.all_eq_true.mp nonempty_five r hr)
  rw [Bool.and_eq_true, decide_eq_true_eq, test_ok] at hc
  refine ⟨?_,⟨W,hw,hc.1⟩,?_⟩
  · intro F hf h
    have q := List.all_eq_true.mp (List.all_eq_true.mp no_six r hr) F hf
    rw [(test_ok F).mpr h] at q
    contradiction
  · intro d hp he
    by_cases hd : d < 128
    · have q := List.all_eq_true.mp (List.all_eq_true.mp sweep r hr) d (List.mem_range.mpr hd)
      rw [Bool.or_eq_true, decide_eq_true_eq, beq_iff_eq] at q
      rcases q with q|q
      · omega
      · rw [← covered_spec, q, decide_eq_true_eq]
    · constructor
      · intro h
        have q := List.all_eq_true.mp (List.all_eq_true.mp cap r hr) d h
        exact (hd (of_decide_eq_true q)).elim
      · intro h
        obtain ⟨z,_,hz⟩ := h W hw hc.1
        exact (hd (lt_of_le_of_lt ((Nat.le_add_right d z).trans (sums_le W _ hz)) hc.2)).elim

end OddNineLower

theorem a1_mixed_nine_lower :
    (∀ F : List ℕ, F.Sublist [3,9,15,21,27,33,39,57,63] → 4 ≤ F.length →
      ∀ G : List ℕ, G.Sublist [1,5,7,11,13,17,19,23,25,29,31,35,37,41,43,47,53,59,65] → F.length + G.length = 7 →
      ¬ ((G.reverse ++ F).foldr (fun x a => a ++ a.map (fun y => x+y)) ([0] : List ℕ)).Nodup) ∧
    (∀ r ∈ ([([1,3,7,9,11,19,21,27,39],[2,4,6,8,10,12,14,16,18,20,22,24,26,28,30,32,34,36,38,40,46,48,50,58,60]),
   ([3,7,9,11,13,17,21,27,33],[2,4,6,8,10,12,14,16,18,20,22,24,26,28,30,32,34,36,38,40,44,46,48,50,60]),
   ([5,7,9,11,13,15,27,31,33],[2,4,6,8,10,12,14,16,18,20,22,24,26,28,30,32,34,36,38,40,42,44,46,60]),
   ([7,9,11,13,17,19,21,25,27],[2,4,6,8,10,12,14,16,18,20,22,24,26,28,30,32,34,36,38,40,42,44,46]),
   ([7,9,13,15,17,19,21,25,27],[2,4,6,8,10,12,14,16,18,20,22,24,26,28,30,32,34,36,38,40,42,44,46])] : List (List ℕ × List ℕ)),
      (∀ F ∈ List.sublistsLen 6 r.1, ¬ (F.foldr (fun x a => a ++ a.map (fun y => x+y)) ([0] : List ℕ)).Nodup) ∧
      (∃ F ∈ List.sublistsLen 5 r.1, (F.foldr (fun x a => a ++ a.map (fun y => x+y)) ([0] : List ℕ)).Nodup) ∧
      (∀ d : ℕ, 0 < d → d % 2 = 0 →
        (d ∈ r.2 ↔ ∀ F ∈ List.sublistsLen 5 r.1, (F.foldr (fun x a => a ++ a.map (fun y => x+y)) ([0] : List ℕ)).Nodup →
          ∃ z ∈ (F.foldr (fun x a => a ++ a.map (fun y => x+y)) ([0] : List ℕ)), d+z ∈ (F.foldr (fun x a => a ++ a.map (fun y => x+y)) ([0] : List ℕ))))) := by
  refine ⟨?_, OddNineLower.exact_row⟩
  · intro F hf h G hg he
    rcases (show F.length = 4 ∨ F.length = 5 ∨ F.length = 6 ∨ F.length = 7 by omega) with f|f|f|f
    · exact OddNineLower.blocked F G 4 3 OddNineLower.b43 hf f hg (by omega)
    · exact OddNineLower.blocked F G 5 2 OddNineLower.b52 hf f hg (by omega)
    · exact OddNineLower.blocked F G 6 1 OddNineLower.b61 hf f hg (by omega)
    · exact OddNineLower.blocked F G 7 0 OddNineLower.b70 hf f hg (by omega)
