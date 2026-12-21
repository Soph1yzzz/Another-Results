import Mathlib.Tactic
import Mathlib.Data.Finset.Sort

namespace E6SharpnessA14

open Classical

def A14Nat : Fin 14 → ℕ
  | 0 => 1  | 1 => 3  | 2 => 5  | 3 => 7  | 4 => 9
  | 5 => 11 | 6 => 13 | 7 => 15 | 8 => 17 | 9 => 19
  | 10 => 21 | 11 => 23 | 12 => 27 | 13 => 29

def A14Val (i : Fin 14) : ℝ := (A14Nat i : ℝ)

noncomputable def A14Real : Finset ℝ := Finset.univ.image A14Val

lemma A14Nat_strictMono : ∀ i j : Fin 14, i < j → A14Nat i < A14Nat j := by
  decide

lemma A14Nat_pos : ∀ i : Fin 14, 0 < A14Nat i := by
  decide

lemma A14Val_strictMono : StrictMono A14Val := by
  intro i j hij
  exact Nat.cast_lt.mpr (A14Nat_strictMono i j hij)

lemma A14Val_injective : Function.Injective A14Val :=
  A14Val_strictMono.injective

def findRel6 (a b c d e f : ℕ) : ℤ × ℤ × ℤ × ℤ × ℤ × ℤ :=
  if a + d == b + c then (1, -1, -1, 1, 0, 0)
  else if a + b + c == d then (1, 1, 1, -1, 0, 0)
  else if a + e == b + c then (1, -1, -1, 0, 1, 0)
  else if a + b + c == e then (1, 1, 1, 0, -1, 0)
  else if a + f == b + c then (1, -1, -1, 0, 0, 1)
  else if a + b + c == f then (1, 1, 1, 0, 0, -1)
  else if a + e == b + d then (1, -1, 0, -1, 1, 0)
  else if a + b + d == e then (1, 1, 0, 1, -1, 0)
  else if a + f == b + d then (1, -1, 0, -1, 0, 1)
  else if a + b + d == f then (1, 1, 0, 1, 0, -1)
  else if a + f == b + e then (1, -1, 0, 0, -1, 1)
  else if a + b + e == f then (1, 1, 0, 0, 1, -1)
  else if a + e == c + d then (1, 0, -1, -1, 1, 0)
  else if a + c + d == e then (1, 0, 1, 1, -1, 0)
  else if a + f == c + d then (1, 0, -1, -1, 0, 1)
  else if a + c + d == f then (1, 0, 1, 1, 0, -1)
  else if a + f == c + e then (1, 0, -1, 0, -1, 1)
  else if a + c + e == f then (1, 0, 1, 0, 1, -1)
  else if a + f == d + e then (1, 0, 0, -1, -1, 1)
  else if a + d + e == f then (1, 0, 0, 1, 1, -1)
  else if b + e == c + d then (0, 1, -1, -1, 1, 0)
  else if b + c + d == e then (0, 1, 1, 1, -1, 0)
  else if b + f == c + d then (0, 1, -1, -1, 0, 1)
  else if b + c + d == f then (0, 1, 1, 1, 0, -1)
  else if b + f == c + e then (0, 1, -1, 0, -1, 1)
  else if b + c + e == f then (0, 1, 1, 0, 1, -1)
  else if b + f == d + e then (0, 1, 0, -1, -1, 1)
  else if b + d + e == f then (0, 1, 0, 1, 1, -1)
  else if c + f == d + e then (0, 0, 1, -1, -1, 1)
  else if c + d + e == f then (0, 0, 1, 1, 1, -1)
  else if (a : ℤ) - b - c - d + e + f == 0 then (1, -1, -1, -1, 1, 1)
  else if (a : ℤ) + b + c + d - e - f == 0 then (1, 1, 1, 1, -1, -1)
  else if (a : ℤ) - b + c - d - e + f == 0 then (1, -1, 1, -1, -1, 1)
  else if (a : ℤ) - b - c + d - e + f == 0 then (1, -1, -1, 1, -1, 1)
  else (0, 0, 0, 0, 0, 0)

def isTernary (z : ℤ) : Bool := (z == -1) || (z == 0) || (z == 1)

def nzCount (c0 c1 c2 c3 c4 c5 : ℤ) : ℕ :=
  (if c0 != 0 then 1 else 0) + (if c1 != 0 then 1 else 0) +
  (if c2 != 0 then 1 else 0) + (if c3 != 0 then 1 else 0) +
  (if c4 != 0 then 1 else 0) + (if c5 != 0 then 1 else 0)

def validRel6 (a b c d e f : ℕ) : Bool :=
  let (c0, c1, c2, c3, c4, c5) := findRel6 a b c d e f
  isTernary c0 && isTernary c1 && isTernary c2 &&
  isTernary c3 && isTernary c4 && isTernary c5 &&
  (c0 * (a : ℤ) + c1 * (b : ℤ) + c2 * (c : ℤ) + c3 * (d : ℤ) + c4 * (e : ℤ) + c5 * (f : ℤ) == 0) &&
  ((nzCount c0 c1 c2 c3 c4 c5 == 4) || (nzCount c0 c1 c2 c3 c4 c5 == 6))

def checkAll6 : Bool :=
  (List.finRange 14).all fun i0 =>
  (List.finRange 14).all fun i1 =>
  if !(i0 < i1) then true else
  (List.finRange 14).all fun i2 =>
  if !(i1 < i2) then true else
  (List.finRange 14).all fun i3 =>
  if !(i2 < i3) then true else
  (List.finRange 14).all fun i4 =>
  if !(i3 < i4) then true else
  (List.finRange 14).all fun i5 =>
  if !(i4 < i5) then true else
    validRel6 (A14Nat i0) (A14Nat i1) (A14Nat i2) (A14Nat i3) (A14Nat i4) (A14Nat i5)

lemma checkAll6_true : checkAll6 = true := by decide

lemma validRel6_of_lt (i0 i1 i2 i3 i4 i5 : Fin 14)
    (h01 : i0 < i1) (h12 : i1 < i2) (h23 : i2 < i3) (h34 : i3 < i4) (h45 : i4 < i5) :
    validRel6 (A14Nat i0) (A14Nat i1) (A14Nat i2) (A14Nat i3) (A14Nat i4) (A14Nat i5) = true := by
  have h := checkAll6_true
  unfold checkAll6 at h
  have h0 := (List.all_eq_true.mp h) i0 (List.mem_finRange i0)
  have h1 := (List.all_eq_true.mp h0) i1 (List.mem_finRange i1)
  rw [if_neg (by simpa using h01)] at h1
  have h2 := (List.all_eq_true.mp h1) i2 (List.mem_finRange i2)
  rw [if_neg (by simpa using h12)] at h2
  have h3 := (List.all_eq_true.mp h2) i3 (List.mem_finRange i3)
  rw [if_neg (by simpa using h23)] at h3
  have h4 := (List.all_eq_true.mp h3) i4 (List.mem_finRange i4)
  rw [if_neg (by simpa using h34)] at h4
  have h5 := (List.all_eq_true.mp h4) i5 (List.mem_finRange i5)
  rw [if_neg (by simpa using h45)] at h5
  exact h5

lemma isTernary_iff (z : ℤ) : isTernary z = true ↔ z = -1 ∨ z = 0 ∨ z = 1 := by
  simp [isTernary, or_assoc]

lemma has_even_rel_of_tuple (i0 i1 i2 i3 i4 i5 : Fin 14)
    (h01 : i0 < i1) (h12 : i1 < i2) (h23 : i2 < i3) (h34 : i3 < i4) (h45 : i4 < i5) :
    let S : Finset ℝ := {A14Val i0, A14Val i1, A14Val i2, A14Val i3, A14Val i4, A14Val i5}
    ∃ c : ℝ → ℤ,
      (∀ x ∈ S, c x = -1 ∨ c x = 0 ∨ c x = 1) ∧
      (∑ x ∈ S, (c x : ℝ) * x) = 0 ∧
      (∃ T ⊆ S, Even T.card ∧ T.Nonempty ∧ ∀ x ∈ S, x ∈ T ↔ c x ≠ 0) := by
  have hval := validRel6_of_lt i0 i1 i2 i3 i4 i5 h01 h12 h23 h34 h45
  unfold validRel6 at hval
  rcases hrel : findRel6 (A14Nat i0) (A14Nat i1) (A14Nat i2) (A14Nat i3) (A14Nat i4) (A14Nat i5)
    with ⟨c0, c1, c2, c3, c4, c5⟩
  rw [hrel] at hval
  simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at hval
  rcases hval with ⟨⟨⟨⟨⟨⟨⟨ht0, ht1⟩, ht2⟩, ht3⟩, ht4⟩, ht5⟩, hsum⟩, hnz⟩
  have h01' : A14Val i0 < A14Val i1 := A14Val_strictMono h01
  have h12' : A14Val i1 < A14Val i2 := A14Val_strictMono h12
  have h23' : A14Val i2 < A14Val i3 := A14Val_strictMono h23
  have h34' : A14Val i3 < A14Val i4 := A14Val_strictMono h34
  have h45' : A14Val i4 < A14Val i5 := A14Val_strictMono h45
  have hd01 : A14Val i0 ≠ A14Val i1 := ne_of_lt h01'
  have hd02 : A14Val i0 ≠ A14Val i2 := ne_of_lt (h01'.trans h12')
  have hd03 : A14Val i0 ≠ A14Val i3 := ne_of_lt ((h01'.trans h12').trans h23')
  have hd04 : A14Val i0 ≠ A14Val i4 := ne_of_lt (((h01'.trans h12').trans h23').trans h34')
  have hd05 : A14Val i0 ≠ A14Val i5 := ne_of_lt ((((h01'.trans h12').trans h23').trans h34').trans h45')
  have hd12 : A14Val i1 ≠ A14Val i2 := ne_of_lt h12'
  have hd13 : A14Val i1 ≠ A14Val i3 := ne_of_lt (h12'.trans h23')
  have hd14 : A14Val i1 ≠ A14Val i4 := ne_of_lt ((h12'.trans h23').trans h34')
  have hd15 : A14Val i1 ≠ A14Val i5 := ne_of_lt (((h12'.trans h23').trans h34').trans h45')
  have hd23 : A14Val i2 ≠ A14Val i3 := ne_of_lt h23'
  have hd24 : A14Val i2 ≠ A14Val i4 := ne_of_lt (h23'.trans h34')
  have hd25 : A14Val i2 ≠ A14Val i5 := ne_of_lt ((h23'.trans h34').trans h45')
  have hd34 : A14Val i3 ≠ A14Val i4 := ne_of_lt h34'
  have hd35 : A14Val i3 ≠ A14Val i5 := ne_of_lt (h34'.trans h45')
  have hd45 : A14Val i4 ≠ A14Val i5 := ne_of_lt h45'
  let S : Finset ℝ := {A14Val i0, A14Val i1, A14Val i2, A14Val i3, A14Val i4, A14Val i5}
  let c : ℝ → ℤ := fun x =>
    if x = A14Val i0 then c0
    else if x = A14Val i1 then c1
    else if x = A14Val i2 then c2
    else if x = A14Val i3 then c3
    else if x = A14Val i4 then c4
    else if x = A14Val i5 then c5
    else 0
  have hc0 : c (A14Val i0) = c0 := by simp [c]
  have hc1 : c (A14Val i1) = c1 := by simp [c, hd01.symm]
  have hc2 : c (A14Val i2) = c2 := by simp [c, hd02.symm, hd12.symm]
  have hc3 : c (A14Val i3) = c3 := by simp [c, hd03.symm, hd13.symm, hd23.symm]
  have hc4 : c (A14Val i4) = c4 := by simp [c, hd04.symm, hd14.symm, hd24.symm, hd34.symm]
  have hc5 : c (A14Val i5) = c5 := by simp [c, hd05.symm, hd15.symm, hd25.symm, hd35.symm, hd45.symm]
  have htern : ∀ x ∈ S, c x = -1 ∨ c x = 0 ∨ c x = 1 := by
    intro x hx
    simp only [S, Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
    · rw [hc0]; exact (isTernary_iff _).mp ht0
    · rw [hc1]; exact (isTernary_iff _).mp ht1
    · rw [hc2]; exact (isTernary_iff _).mp ht2
    · rw [hc3]; exact (isTernary_iff _).mp ht3
    · rw [hc4]; exact (isTernary_iff _).mp ht4
    · rw [hc5]; exact (isTernary_iff _).mp ht5
  have hsumR : (∑ x ∈ S, (c x : ℝ) * x) = 0 := by
    change (∑ x ∈ insert (A14Val i0) (insert (A14Val i1) (insert (A14Val i2)
      (insert (A14Val i3) (insert (A14Val i4) {A14Val i5})))), (c x : ℝ) * x) = 0
    rw [Finset.sum_insert (by simp [hd01, hd02, hd03, hd04, hd05])]
    rw [Finset.sum_insert (by simp [hd12, hd13, hd14, hd15])]
    rw [Finset.sum_insert (by simp [hd23, hd24, hd25])]
    rw [Finset.sum_insert (by simp [hd34, hd35])]
    rw [Finset.sum_insert (by simp [hd45])]
    rw [Finset.sum_singleton, hc0, hc1, hc2, hc3, hc4, hc5]
    simp only [A14Val]
    have hcast : ((c0 * (A14Nat i0 : ℤ) + c1 * (A14Nat i1 : ℤ) + c2 * (A14Nat i2 : ℤ) +
        c3 * (A14Nat i3 : ℤ) + c4 * (A14Nat i4 : ℤ) + c5 * (A14Nat i5 : ℤ) : ℤ) : ℝ) = 0 := by
      exact_mod_cast hsum
    push_cast at hcast
    linarith
  have hcard : (S.filter (fun x => c x ≠ 0)).card = nzCount c0 c1 c2 c3 c4 c5 := by
    have hstep : ∀ (a : ℝ) (T : Finset ℝ), a ∉ T →
        ((insert a T).filter (fun x => c x ≠ 0)).card =
          (if c a != 0 then 1 else 0) + (T.filter (fun x => c x ≠ 0)).card := by
      intro a T ha
      by_cases hca : c a = 0
      · simp [Finset.filter_insert, hca]
      · have hnotmem : a ∉ T.filter (fun x => c x ≠ 0) := by
          intro hm; exact ha (Finset.mem_filter.mp hm).1
        simp [Finset.filter_insert, hca, Finset.card_insert_of_notMem hnotmem, add_comm]
    change ((insert (A14Val i0) (insert (A14Val i1) (insert (A14Val i2)
      (insert (A14Val i3) (insert (A14Val i4) (insert (A14Val i5) (∅ : Finset ℝ))))))).filter
        (fun x => c x ≠ 0)).card = nzCount c0 c1 c2 c3 c4 c5
    rw [hstep (A14Val i0) _ (by simp [hd01, hd02, hd03, hd04, hd05])]
    rw [hstep (A14Val i1) _ (by simp [hd12, hd13, hd14, hd15])]
    rw [hstep (A14Val i2) _ (by simp [hd23, hd24, hd25])]
    rw [hstep (A14Val i3) _ (by simp [hd34, hd35])]
    rw [hstep (A14Val i4) _ (by simp [hd45])]
    rw [hstep (A14Val i5) ∅ (by simp)]
    simp [hc0, hc1, hc2, hc3, hc4, hc5, nzCount, add_assoc]
  have heven : Even (S.filter (fun x => c x ≠ 0)).card := by
    rw [hcard]
    rcases hnz with h4 | h6
    · rw [h4]; exact ⟨2, rfl⟩
    · rw [h6]; exact ⟨3, rfl⟩
  have hne : (S.filter (fun x => c x ≠ 0)).Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    intro hemp
    have h0 : (S.filter (fun x => c x ≠ 0)).card = 0 := by simp [hemp]
    rw [hcard] at h0
    rcases hnz with h4 | h6 <;> omega
  refine ⟨c, htern, hsumR, S.filter (fun x => c x ≠ 0), Finset.filter_subset _ _, heven, hne, ?_⟩
  intro x hx
  exact ⟨fun h => (Finset.mem_filter.mp h).2, fun h => Finset.mem_filter.mpr ⟨hx, h⟩⟩

theorem exists_14_pos_no_even_free_six :
    ∃ A : Finset ℝ, A.card = 14 ∧ (∀ x ∈ A, 0 < x) ∧
      ∀ S ⊆ A, S.card = 6 →
        ∃ c : ℝ → ℤ,
          (∀ x ∈ S, c x = -1 ∨ c x = 0 ∨ c x = 1) ∧
          (∑ x ∈ S, (c x : ℝ) * x) = 0 ∧
          (∃ T ⊆ S, Even T.card ∧ T.Nonempty ∧ ∀ x ∈ S, x ∈ T ↔ c x ≠ 0) := by
  refine ⟨A14Real, ?_, ?_, ?_⟩
  · unfold A14Real
    rw [Finset.card_image_of_injective _ A14Val_injective, Finset.card_fin]
  · intro x hx
    rcases Finset.mem_image.mp hx with ⟨i, _, rfl⟩
    exact Nat.cast_pos.mpr (A14Nat_pos i)
  · intro S hSA hScard
    let I : Finset (Fin 14) := Finset.univ.filter (fun i => A14Val i ∈ S)
    have hIS : I.image A14Val = S := by
      ext x
      simp only [I, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨i, hi, rfl⟩; exact hi
      · intro hx
        rcases Finset.mem_image.mp (hSA hx) with ⟨i, _, rfl⟩
        exact ⟨i, hx, rfl⟩
    have hIcard : I.card = 6 := by
      rw [← Finset.card_image_of_injective I A14Val_injective, hIS, hScard]
    have hlen : (I.sort (· ≤ ·)).length = 6 := by
      rw [Finset.length_sort, hIcard]
    have hpair : (I.sort (· ≤ ·)).Pairwise (· ≤ ·) := Finset.pairwise_sort I (· ≤ ·)
    have hnodup : (I.sort (· ≤ ·)).Nodup := Finset.sort_nodup I (· ≤ ·)
    match hL : I.sort (· ≤ ·) with
    | [i0, i1, i2, i3, i4, i5] =>
      rw [hL] at hpair hnodup
      simp only [List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false,
        forall_eq_or_imp, forall_eq, List.Pairwise.nil, and_true] at hpair
      simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
        List.nodup_nil, and_true] at hnodup
      rcases hpair with ⟨⟨h01_le, _⟩, ⟨h12_le, _⟩, ⟨h23_le, _⟩, ⟨h34_le, _⟩, ⟨h45_le, _⟩⟩
      rcases hnodup with ⟨⟨h01_ne, _⟩, ⟨h12_ne, _⟩, ⟨h23_ne, _⟩, ⟨h34_ne, _⟩, ⟨h45_ne, _⟩⟩
      have h01 : i0 < i1 := lt_of_le_of_ne h01_le h01_ne
      have h12 : i1 < i2 := lt_of_le_of_ne h12_le h12_ne
      have h23 : i2 < i3 := lt_of_le_of_ne h23_le h23_ne
      have h34 : i3 < i4 := lt_of_le_of_ne h34_le h34_ne
      have h45 : i4 < i5 := lt_of_le_of_ne h45_le h45_ne
      have hIeq : I = {i0, i1, i2, i3, i4, i5} := by
        ext i
        rw [← Finset.mem_sort (r := (· ≤ ·)), hL]
        simp
      have hSeq : S = {A14Val i0, A14Val i1, A14Val i2, A14Val i3, A14Val i4, A14Val i5} := by
        rw [← hIS, hIeq]
        simp
      rw [hSeq]
      exact has_even_rel_of_tuple i0 i1 i2 i3 i4 i5 h01 h12 h23 h34 h45
    | [] | [_] | [_, _] | [_, _, _] | [_, _, _, _] | [_, _, _, _, _] | _::_::_::_::_::_::_::_ =>
      simp [hL] at hlen

end E6SharpnessA14
