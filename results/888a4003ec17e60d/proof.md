import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Data.Finset.Sort
import Std

def sums : List Nat → List Nat
  | [] => [0]
  | x :: xs => let ys := sums xs; ys ++ ys.map (fun y => x + y)

def choose : Nat → List Nat → List (List Nat)
  | 0, _ => [[]]
  | _+1, [] => []
  | n+1, x::xs => choose (n+1) xs ++ (choose n xs).map (fun ys => x::ys)

def witness13 : List Nat := [1,2,3,4,5,6,7,8,9,10,12,13,15]

theorem choose_complete {xs ys : List Nat} (h : xs.Sublist ys) :
    xs ∈ choose xs.length ys := by
  induction ys generalizing xs with
  | nil =>
    cases h
    simp [choose]
  | cons a ys ih =>
    cases xs with
    | nil => simp [choose]
    | cons b bs =>
      cases h
      · simp only [List.length_cons, choose, List.mem_append]
        left
        apply ih
        assumption
      · simp only [List.length_cons, choose, List.mem_append]
        right
        apply List.mem_map.mpr
        refine ⟨_, ?_, rfl⟩
        apply ih
        assumption

def bad (xs : List Nat) : Bool := !decide (sums xs).Nodup

theorem all_choose_join (n : Nat) (a : Nat) (xs : List Nat) (P : List Nat → Bool)
    (h1 : (choose (n+1) xs).all P = true)
    (h2 : (choose n xs).all (fun ys => P (a::ys)) = true) :
    (choose (n+1) (a::xs)).all P = true := by
  simp [choose, List.all_append, List.all_map, Function.comp_def, h1, h2]

theorem sharp_chunk_1 : (choose 5 [7,8,9,10,12,13,15]).all bad = true := by
  apply all_choose_join
  ·
    apply all_choose_join
    ·
      decide
    ·
      apply all_choose_join
      ·
        decide
      ·
        decide
  ·
    apply all_choose_join
    ·
      apply all_choose_join
      ·
        decide
      ·
        decide
    ·
      apply all_choose_join
      ·
        decide
      ·
        apply all_choose_join
        ·
          decide
        ·
          decide

theorem sharp_chunk_2 : (choose 4 [7,8,9,10,12,13,15]).all (fun ys => bad (6 :: ys)) = true := by
  apply all_choose_join
  ·
    apply all_choose_join
    ·
      apply all_choose_join
      ·
        decide
      ·
        decide
    ·
      apply all_choose_join
      ·
        decide
      ·
        apply all_choose_join
        ·
          decide
        ·
          decide
  ·
    apply all_choose_join
    ·
      apply all_choose_join
      ·
        decide
      ·
        apply all_choose_join
        ·
          decide
        ·
          decide
    ·
      apply all_choose_join
      ·
        apply all_choose_join
        ·
          decide
        ·
          decide
      ·
        decide

theorem sharp_chunk_3 : (choose 4 [7,8,9,10,12,13,15]).all (fun ys => bad (5 :: ys)) = true := by
  apply all_choose_join
  ·
    apply all_choose_join
    ·
      apply all_choose_join
      ·
        decide
      ·
        decide
    ·
      apply all_choose_join
      ·
        decide
      ·
        apply all_choose_join
        ·
          decide
        ·
          decide
  ·
    apply all_choose_join
    ·
      apply all_choose_join
      ·
        decide
      ·
        apply all_choose_join
        ·
          decide
        ·
          decide
    ·
      apply all_choose_join
      ·
        apply all_choose_join
        ·
          decide
        ·
          decide
      ·
        decide

theorem sharp_chunk_4 : (choose 3 [7,8,9,10,12,13,15]).all (fun ys => bad (5 :: 6 :: ys)) = true := by
  apply all_choose_join
  ·
    apply all_choose_join
    ·
      apply all_choose_join
      ·
        decide
      ·
        apply all_choose_join
        ·
          decide
        ·
          decide
    ·
      apply all_choose_join
      ·
        apply all_choose_join
        ·
          decide
        ·
          decide
      ·
        decide
  ·
    apply all_choose_join
    ·
      apply all_choose_join
      ·
        apply all_choose_join
        ·
          decide
        ·
          decide
      ·
        decide
    ·
      apply all_choose_join
      ·
        decide
      ·
        decide

theorem sharp_chunk_5 : (choose 4 [7,8,9,10,12,13,15]).all (fun ys => bad (4 :: ys)) = true := by
  apply all_choose_join
  ·
    apply all_choose_join
    ·
      apply all_choose_join
      ·
        decide
      ·
        decide
    ·
      apply all_choose_join
      ·
        decide
      ·
        apply all_choose_join
        ·
          decide
        ·
          decide
  ·
    apply all_choose_join
    ·
      apply all_choose_join
      ·
        decide
      ·
        apply all_choose_join
        ·
          decide
        ·
          decide
    ·
      apply all_choose_join
      ·
        apply all_choose_join
        ·
          decide
        ·
          decide
      ·
        decide

theorem sharp_chunk_6 : (choose 3 [7,8,9,10,12,13,15]).all (fun ys => bad (4 :: 6 :: ys)) = true := by
  apply all_choose_join
  ·
    apply all_choose_join
    ·
      apply all_choose_join
      ·
        decide
      ·
        apply all_choose_join
        ·
          decide
        ·
          decide
    ·
      apply all_choose_join
      ·
        apply all_choose_join
        ·
          decide
        ·
          decide
      ·
        decide
  ·
    apply all_choose_join
    ·
      apply all_choose_join
      ·
        apply all_choose_join
        ·
          decide
        ·
          decide
      ·
        decide
    ·
      apply all_choose_join
      ·
        decide
      ·
        decide

theorem sharp_chunk_7 : (choose 3 [7,8,9,10,12,13,15]).all (fun ys => bad (4 :: 5 :: ys)) = true := by
  apply all_choose_join
  ·
    apply all_choose_join
    ·
      apply all_choose_join
      ·
        decide
      ·
        apply all_choose_join
        ·
          decide
        ·
          decide
    ·
      apply all_choose_join
      ·
        apply all_choose_join
        ·
          decide
        ·
          decide
      ·
        decide
  ·
    apply all_choose_join
    ·
      apply all_choose_join
      ·
        apply all_choose_join
        ·
          decide
        ·
          decide
      ·
        decide
    ·
      apply all_choose_join
      ·
        decide
      ·
        decide

theorem sharp_chunk_8 : (choose 2 [7,8,9,10,12,13,15]).all (fun ys => bad (4 :: 5 :: 6 :: ys)) = true := by
  apply all_choose_join
  ·
    apply all_choose_join
    ·
      apply all_choose_join
      ·
        apply all_choose_join
        ·
          decide
        ·
          decide
      ·
        decide
    ·
      apply all_choose_join
      ·
        decide
      ·
        decide
  ·
    apply all_choose_join
    ·
      apply all_choose_join
      ·
        decide
      ·
        decide
    ·
      decide

theorem sharp_chunk_9 : (choose 4 [7,8,9,10,12,13,15]).all (fun ys => bad (3 :: ys)) = true := by
  apply all_choose_join
  ·
    apply all_choose_join
    ·
      apply all_choose_join
      ·
        decide
      ·
        decide
    ·
      apply all_choose_join
      ·
        decide
      ·
        apply all_choose_join
        ·
          decide
        ·
          decide
  ·
    apply all_choose_join
    ·
      apply all_choose_join
      ·
        decide
      ·
        apply all_choose_join
        ·
          decide
        ·
          decide
    ·
      apply all_choose_join
      ·
        apply all_choose_join
        ·
          decide
        ·
          decide
      ·
        decide

theorem sharp_chunk_10 : (choose 3 [7,8,9,10,12,13,15]).all (fun ys => bad (3 :: 6 :: ys)) = true := by
  apply all_choose_join
  ·
    apply all_choose_join
    ·
      apply all_choose_join
      ·
        decide
      ·
        apply all_choose_join
        ·
          decide
        ·
          decide
    ·
      apply all_choose_join
      ·
        apply all_choose_join
        ·
          decide
        ·
          decide
      ·
        decide
  ·
    apply all_choose_join
    ·
      apply all_choose_join
      ·
        apply all_choose_join
        ·
          decide
        ·
          decide
      ·
        decide
    ·
      apply all_choose_join
      ·
        decide
      ·
        decide

theorem sharp_chunk_11 : (choose 3 [7,8,9,10,12,13,15]).all (fun ys => bad (3 :: 5 :: ys)) = true := by
  apply all_choose_join
  ·
    apply all_choose_join
    ·
      apply all_choose_join
      ·
        decide
      ·
        apply all_choose_join
        ·
          decide
        ·
          decide
    ·
      apply all_choose_join
      ·
        apply all_choose_join
        ·
          decide
        ·
          decide
      ·
        decide
  ·
    apply all_choose_join
    ·
      apply all_choose_join
      ·
        apply all_choose_join
        ·
          decide
        ·
          decide
      ·
        decide
    ·
      apply all_choose_join
      ·
        decide
      ·
        decide

theorem sharp_chunk_12 : (choose 2 [7,8,9,10,12,13,15]).all (fun ys => bad (3 :: 5 :: 6 :: ys)) = true := by
  apply all_choose_join
  ·
    apply all_choose_join
    ·
      apply all_choose_join
      ·
        apply all_choose_join
        ·
          decide
        ·
          decide
      ·
        decide
    ·
      apply all_choose_join
      ·
        decide
      ·
        decide
  ·
    apply all_choose_join
    ·
      apply all_choose_join
      ·
        decide
      ·
        decide
    ·
      decide

theorem sharp_chunk_13 : (choose 3 [7,8,9,10,12,13,15]).all (fun ys => bad (3 :: 4 :: ys)) = true := by
  apply all_choose_join
  ·
    apply all_choose_join
    ·
      apply all_choose_join
      ·
        decide
      ·
        apply all_choose_join
        ·
          decide
        ·
          decide
    ·
      apply all_choose_join
      ·
        apply all_choose_join
        ·
          decide
        ·
          decide
      ·
        decide
  ·
    apply all_choose_join
    ·
      apply all_choose_join
      ·
        apply all_choose_join
        ·
          decide
        ·
          decide
      ·
        decide
    ·
      apply all_choose_join
      ·
        decide
      ·
        decide

theorem sharp_chunk_14 : (choose 2 [7,8,9,10,12,13,15]).all (fun ys => bad (3 :: 4 :: 6 :: ys)) = true := by
  apply all_choose_join
  ·
    apply all_choose_join
    ·
      apply all_choose_join
      ·
        apply all_choose_join
        ·
          decide
        ·
          decide
      ·
        decide
    ·
      apply all_choose_join
      ·
        decide
      ·
        decide
  ·
    apply all_choose_join
    ·
      apply all_choose_join
      ·
        decide
      ·
        decide
    ·
      decide

theorem sharp_chunk_15 : (choose 2 [6,7,8,9,10,12,13,15]).all (fun ys => bad (3 :: 4 :: 5 :: ys)) = true := by
  apply all_choose_join
  ·
    apply all_choose_join
    ·
      apply all_choose_join
      ·
        apply all_choose_join
        ·
          apply all_choose_join
          ·
            decide
          ·
            decide
        ·
          decide
      ·
        apply all_choose_join
        ·
          decide
        ·
          decide
    ·
      apply all_choose_join
      ·
        apply all_choose_join
        ·
          decide
        ·
          decide
      ·
        decide
  ·
    apply all_choose_join
    ·
      apply all_choose_join
      ·
        apply all_choose_join
        ·
          decide
        ·
          decide
      ·
        decide
    ·
      decide

theorem sharp_chunk_16 : (choose 4 [7,8,9,10,12,13,15]).all (fun ys => bad (2 :: ys)) = true := by
  apply all_choose_join
  ·
    apply all_choose_join
    ·
      apply all_choose_join
      ·
        decide
      ·
        decide
    ·
      apply all_choose_join
      ·
        decide
      ·
        apply all_choose_join
        ·
          decide
        ·
          decide
  ·
    apply all_choose_join
    ·
      apply all_choose_join
      ·
        decide
      ·
        apply all_choose_join
        ·
          decide
        ·
          decide
    ·
      apply all_choose_join
      ·
        apply all_choose_join
        ·
          decide
        ·
          decide
      ·
        decide

theorem sharp_chunk_17 : (choose 3 [7,8,9,10,12,13,15]).all (fun ys => bad (2 :: 6 :: ys)) = true := by
  apply all_choose_join
  ·
    apply all_choose_join
    ·
      apply all_choose_join
      ·
        decide
      ·
        apply all_choose_join
        ·
          decide
        ·
          decide
    ·
      apply all_choose_join
      ·
        apply all_choose_join
        ·
          decide
        ·
          decide
      ·
        decide
  ·
    apply all_choose_join
    ·
      apply all_choose_join
      ·
        apply all_choose_join
        ·
          decide
        ·
          decide
      ·
        decide
    ·
      apply all_choose_join
      ·
        decide
      ·
        decide

theorem sharp_chunk_18 : (choose 3 [7,8,9,10,12,13,15]).all (fun ys => bad (2 :: 5 :: ys)) = true := by
  apply all_choose_join
  ·
    apply all_choose_join
    ·
      apply all_choose_join
      ·
        decide
      ·
        apply all_choose_join
        ·
          decide
        ·
          decide
    ·
      apply all_choose_join
      ·
        apply all_choose_join
        ·
          decide
        ·
          decide
      ·
        decide
  ·
    apply all_choose_join
    ·
      apply all_choose_join
      ·
        apply all_choose_join
        ·
          decide
        ·
          decide
      ·
        decide
    ·
      apply all_choose_join
      ·
        decide
      ·
        decide

theorem sharp_chunk_19 : (choose 2 [7,8,9,10,12,13,15]).all (fun ys => bad (2 :: 5 :: 6 :: ys)) = true := by
  apply all_choose_join
  ·
    apply all_choose_join
    ·
      apply all_choose_join
      ·
        apply all_choose_join
        ·
          decide
        ·
          decide
      ·
        decide
    ·
      apply all_choose_join
      ·
        decide
      ·
        decide
  ·
    apply all_choose_join
    ·
      apply all_choose_join
      ·
        decide
      ·
        decide
    ·
      decide

theorem sharp_chunk_20 : (choose 3 [7,8,9,10,12,13,15]).all (fun ys => bad (2 :: 4 :: ys)) = true := by
  apply all_choose_join
  ·
    apply all_choose_join
    ·
      apply all_choose_join
      ·
        decide
      ·
        apply all_choose_join
        ·
          decide
        ·
          decide
    ·
      apply all_choose_join
      ·
        apply all_choose_join
        ·
          decide
        ·
          decide
      ·
        decide
  ·
    apply all_choose_join
    ·
      apply all_choose_join
      ·
        apply all_choose_join
        ·
          decide
        ·
          decide
      ·
        decide
    ·
      apply all_choose_join
      ·
        decide
      ·
        decide

theorem sharp_chunk_21 : (choose 2 [7,8,9,10,12,13,15]).all (fun ys => bad (2 :: 4 :: 6 :: ys)) = true := by
  apply all_choose_join
  ·
    apply all_choose_join
    ·
      apply all_choose_join
      ·
        apply all_choose_join
        ·
          decide
        ·
          decide
      ·
        decide
    ·
      apply all_choose_join
      ·
        decide
      ·
        decide
  ·
    apply all_choose_join
    ·
      apply all_choose_join
      ·
        decide
      ·
        decide
    ·
      decide

theorem sharp_chunk_22 : (choose 2 [6,7,8,9,10,12,13,15]).all (fun ys => bad (2 :: 4 :: 5 :: ys)) = true := by
  apply all_choose_join
  ·
    apply all_choose_join
    ·
      apply all_choose_join
      ·
        apply all_choose_join
        ·
          apply all_choose_join
          ·
            decide
          ·
            decide
        ·
          decide
      ·
        apply all_choose_join
        ·
          decide
        ·
          decide
    ·
      apply all_choose_join
      ·
        apply all_choose_join
        ·
          decide
        ·
          decide
      ·
        decide
  ·
    apply all_choose_join
    ·
      apply all_choose_join
      ·
        apply all_choose_join
        ·
          decide
        ·
          decide
      ·
        decide
    ·
      decide

theorem sharp_chunk_23 : (choose 3 [7,8,9,10,12,13,15]).all (fun ys => bad (2 :: 3 :: ys)) = true := by
  apply all_choose_join
  ·
    apply all_choose_join
    ·
      apply all_choose_join
      ·
        decide
      ·
        apply all_choose_join
        ·
          decide
        ·
          decide
    ·
      apply all_choose_join
      ·
        apply all_choose_join
        ·
          decide
        ·
          decide
      ·
        decide
  ·
    apply all_choose_join
    ·
      apply all_choose_join
      ·
        apply all_choose_join
        ·
          decide
        ·
          decide
      ·
        decide
    ·
      apply all_choose_join
      ·
        decide
      ·
        decide

theorem sharp_chunk_24 : (choose 2 [7,8,9,10,12,13,15]).all (fun ys => bad (2 :: 3 :: 6 :: ys)) = true := by
  apply all_choose_join
  ·
    apply all_choose_join
    ·
      apply all_choose_join
      ·
        apply all_choose_join
        ·
          decide
        ·
          decide
      ·
        decide
    ·
      apply all_choose_join
      ·
        decide
      ·
        decide
  ·
    apply all_choose_join
    ·
      apply all_choose_join
      ·
        decide
      ·
        decide
    ·
      decide

theorem sharp_chunk_25 : (choose 2 [6,7,8,9,10,12,13,15]).all (fun ys => bad (2 :: 3 :: 5 :: ys)) = true := by
  apply all_choose_join
  ·
    apply all_choose_join
    ·
      apply all_choose_join
      ·
        apply all_choose_join
        ·
          apply all_choose_join
          ·
            decide
          ·
            decide
        ·
          decide
      ·
        apply all_choose_join
        ·
          decide
        ·
          decide
    ·
      apply all_choose_join
      ·
        apply all_choose_join
        ·
          decide
        ·
          decide
      ·
        decide
  ·
    apply all_choose_join
    ·
      apply all_choose_join
      ·
        apply all_choose_join
        ·
          decide
        ·
          decide
      ·
        decide
    ·
      decide

theorem sharp_chunk_26 : (choose 2 [5,6,7,8,9,10,12,13,15]).all (fun ys => bad (2 :: 3 :: 4 :: ys)) = true := by
  apply all_choose_join
  ·
    apply all_choose_join
    ·
      apply all_choose_join
      ·
        apply all_choose_join
        ·
          apply all_choose_join
          ·
            apply all_choose_join
            ·
              decide
            ·
              decide
          ·
            decide
        ·
          apply all_choose_join
          ·
            decide
          ·
            decide
      ·
        apply all_choose_join
        ·
          apply all_choose_join
          ·
            decide
          ·
            decide
        ·
          decide
    ·
      apply all_choose_join
      ·
        apply all_choose_join
        ·
          apply all_choose_join
          ·
            decide
          ·
            decide
        ·
          decide
      ·
        decide
  ·
    apply all_choose_join
    ·
      apply all_choose_join
      ·
        apply all_choose_join
        ·
          apply all_choose_join
          ·
            decide
          ·
            decide
        ·
          decide
      ·
        decide
    ·
      decide

theorem sharp_chunk_27 : (choose 4 [7,8,9,10,12,13,15]).all (fun ys => bad (1 :: ys)) = true := by
  apply all_choose_join
  ·
    apply all_choose_join
    ·
      apply all_choose_join
      ·
        decide
      ·
        decide
    ·
      apply all_choose_join
      ·
        decide
      ·
        apply all_choose_join
        ·
          decide
        ·
          decide
  ·
    apply all_choose_join
    ·
      apply all_choose_join
      ·
        decide
      ·
        apply all_choose_join
        ·
          decide
        ·
          decide
    ·
      apply all_choose_join
      ·
        apply all_choose_join
        ·
          decide
        ·
          decide
      ·
        decide

theorem sharp_chunk_28 : (choose 3 [7,8,9,10,12,13,15]).all (fun ys => bad (1 :: 6 :: ys)) = true := by
  apply all_choose_join
  ·
    apply all_choose_join
    ·
      apply all_choose_join
      ·
        decide
      ·
        apply all_choose_join
        ·
          decide
        ·
          decide
    ·
      apply all_choose_join
      ·
        apply all_choose_join
        ·
          decide
        ·
          decide
      ·
        decide
  ·
    apply all_choose_join
    ·
      apply all_choose_join
      ·
        apply all_choose_join
        ·
          decide
        ·
          decide
      ·
        decide
    ·
      apply all_choose_join
      ·
        decide
      ·
        decide

theorem sharp_chunk_29 : (choose 3 [7,8,9,10,12,13,15]).all (fun ys => bad (1 :: 5 :: ys)) = true := by
  apply all_choose_join
  ·
    apply all_choose_join
    ·
      apply all_choose_join
      ·
        decide
      ·
        apply all_choose_join
        ·
          decide
        ·
          decide
    ·
      apply all_choose_join
      ·
        apply all_choose_join
        ·
          decide
        ·
          decide
      ·
        decide
  ·
    apply all_choose_join
    ·
      apply all_choose_join
      ·
        apply all_choose_join
        ·
          decide
        ·
          decide
      ·
        decide
    ·
      apply all_choose_join
      ·
        decide
      ·
        decide

theorem sharp_chunk_30 : (choose 2 [7,8,9,10,12,13,15]).all (fun ys => bad (1 :: 5 :: 6 :: ys)) = true := by
  apply all_choose_join
  ·
    apply all_choose_join
    ·
      apply all_choose_join
      ·
        apply all_choose_join
        ·
          decide
        ·
          decide
      ·
        decide
    ·
      apply all_choose_join
      ·
        decide
      ·
        decide
  ·
    apply all_choose_join
    ·
      apply all_choose_join
      ·
        decide
      ·
        decide
    ·
      decide

theorem sharp_chunk_31 : (choose 3 [7,8,9,10,12,13,15]).all (fun ys => bad (1 :: 4 :: ys)) = true := by
  apply all_choose_join
  ·
    apply all_choose_join
    ·
      apply all_choose_join
      ·
        decide
      ·
        apply all_choose_join
        ·
          decide
        ·
          decide
    ·
      apply all_choose_join
      ·
        apply all_choose_join
        ·
          decide
        ·
          decide
      ·
        decide
  ·
    apply all_choose_join
    ·
      apply all_choose_join
      ·
        apply all_choose_join
        ·
          decide
        ·
          decide
      ·
        decide
    ·
      apply all_choose_join
      ·
        decide
      ·
        decide

theorem sharp_chunk_32 : (choose 2 [7,8,9,10,12,13,15]).all (fun ys => bad (1 :: 4 :: 6 :: ys)) = true := by
  apply all_choose_join
  ·
    apply all_choose_join
    ·
      apply all_choose_join
      ·
        apply all_choose_join
        ·
          decide
        ·
          decide
      ·
        decide
    ·
      apply all_choose_join
      ·
        decide
      ·
        decide
  ·
    apply all_choose_join
    ·
      apply all_choose_join
      ·
        decide
      ·
        decide
    ·
      decide

theorem sharp_chunk_33 : (choose 2 [6,7,8,9,10,12,13,15]).all (fun ys => bad (1 :: 4 :: 5 :: ys)) = true := by
  apply all_choose_join
  ·
    apply all_choose_join
    ·
      apply all_choose_join
      ·
        apply all_choose_join
        ·
          apply all_choose_join
          ·
            decide
          ·
            decide
        ·
          decide
      ·
        apply all_choose_join
        ·
          decide
        ·
          decide
    ·
      apply all_choose_join
      ·
        apply all_choose_join
        ·
          decide
        ·
          decide
      ·
        decide
  ·
    apply all_choose_join
    ·
      apply all_choose_join
      ·
        apply all_choose_join
        ·
          decide
        ·
          decide
      ·
        decide
    ·
      decide

theorem sharp_chunk_34 : (choose 3 [7,8,9,10,12,13,15]).all (fun ys => bad (1 :: 3 :: ys)) = true := by
  apply all_choose_join
  ·
    apply all_choose_join
    ·
      apply all_choose_join
      ·
        decide
      ·
        apply all_choose_join
        ·
          decide
        ·
          decide
    ·
      apply all_choose_join
      ·
        apply all_choose_join
        ·
          decide
        ·
          decide
      ·
        decide
  ·
    apply all_choose_join
    ·
      apply all_choose_join
      ·
        apply all_choose_join
        ·
          decide
        ·
          decide
      ·
        decide
    ·
      apply all_choose_join
      ·
        decide
      ·
        decide

theorem sharp_chunk_35 : (choose 2 [7,8,9,10,12,13,15]).all (fun ys => bad (1 :: 3 :: 6 :: ys)) = true := by
  apply all_choose_join
  ·
    apply all_choose_join
    ·
      apply all_choose_join
      ·
        apply all_choose_join
        ·
          decide
        ·
          decide
      ·
        decide
    ·
      apply all_choose_join
      ·
        decide
      ·
        decide
  ·
    apply all_choose_join
    ·
      apply all_choose_join
      ·
        decide
      ·
        decide
    ·
      decide

theorem sharp_chunk_36 : (choose 2 [6,7,8,9,10,12,13,15]).all (fun ys => bad (1 :: 3 :: 5 :: ys)) = true := by
  apply all_choose_join
  ·
    apply all_choose_join
    ·
      apply all_choose_join
      ·
        apply all_choose_join
        ·
          apply all_choose_join
          ·
            decide
          ·
            decide
        ·
          decide
      ·
        apply all_choose_join
        ·
          decide
        ·
          decide
    ·
      apply all_choose_join
      ·
        apply all_choose_join
        ·
          decide
        ·
          decide
      ·
        decide
  ·
    apply all_choose_join
    ·
      apply all_choose_join
      ·
        apply all_choose_join
        ·
          decide
        ·
          decide
      ·
        decide
    ·
      decide

theorem sharp_chunk_37 : (choose 2 [5,6,7,8,9,10,12,13,15]).all (fun ys => bad (1 :: 3 :: 4 :: ys)) = true := by
  apply all_choose_join
  ·
    apply all_choose_join
    ·
      apply all_choose_join
      ·
        apply all_choose_join
        ·
          apply all_choose_join
          ·
            apply all_choose_join
            ·
              decide
            ·
              decide
          ·
            decide
        ·
          apply all_choose_join
          ·
            decide
          ·
            decide
      ·
        apply all_choose_join
        ·
          apply all_choose_join
          ·
            decide
          ·
            decide
        ·
          decide
    ·
      apply all_choose_join
      ·
        apply all_choose_join
        ·
          apply all_choose_join
          ·
            decide
          ·
            decide
        ·
          decide
      ·
        decide
  ·
    apply all_choose_join
    ·
      apply all_choose_join
      ·
        apply all_choose_join
        ·
          apply all_choose_join
          ·
            decide
          ·
            decide
        ·
          decide
      ·
        decide
    ·
      decide

theorem sharp_chunk_38 : (choose 3 [7,8,9,10,12,13,15]).all (fun ys => bad (1 :: 2 :: ys)) = true := by
  apply all_choose_join
  ·
    apply all_choose_join
    ·
      apply all_choose_join
      ·
        decide
      ·
        apply all_choose_join
        ·
          decide
        ·
          decide
    ·
      apply all_choose_join
      ·
        apply all_choose_join
        ·
          decide
        ·
          decide
      ·
        decide
  ·
    apply all_choose_join
    ·
      apply all_choose_join
      ·
        apply all_choose_join
        ·
          decide
        ·
          decide
      ·
        decide
    ·
      apply all_choose_join
      ·
        decide
      ·
        decide

theorem sharp_chunk_39 : (choose 2 [7,8,9,10,12,13,15]).all (fun ys => bad (1 :: 2 :: 6 :: ys)) = true := by
  apply all_choose_join
  ·
    apply all_choose_join
    ·
      apply all_choose_join
      ·
        apply all_choose_join
        ·
          decide
        ·
          decide
      ·
        decide
    ·
      apply all_choose_join
      ·
        decide
      ·
        decide
  ·
    apply all_choose_join
    ·
      apply all_choose_join
      ·
        decide
      ·
        decide
    ·
      decide

theorem sharp_chunk_40 : (choose 2 [6,7,8,9,10,12,13,15]).all (fun ys => bad (1 :: 2 :: 5 :: ys)) = true := by
  apply all_choose_join
  ·
    apply all_choose_join
    ·
      apply all_choose_join
      ·
        apply all_choose_join
        ·
          apply all_choose_join
          ·
            decide
          ·
            decide
        ·
          decide
      ·
        apply all_choose_join
        ·
          decide
        ·
          decide
    ·
      apply all_choose_join
      ·
        apply all_choose_join
        ·
          decide
        ·
          decide
      ·
        decide
  ·
    apply all_choose_join
    ·
      apply all_choose_join
      ·
        apply all_choose_join
        ·
          decide
        ·
          decide
      ·
        decide
    ·
      decide

theorem sharp_chunk_41 : (choose 2 [5,6,7,8,9,10,12,13,15]).all (fun ys => bad (1 :: 2 :: 4 :: ys)) = true := by
  apply all_choose_join
  ·
    apply all_choose_join
    ·
      apply all_choose_join
      ·
        apply all_choose_join
        ·
          apply all_choose_join
          ·
            apply all_choose_join
            ·
              decide
            ·
              decide
          ·
            decide
        ·
          apply all_choose_join
          ·
            decide
          ·
            decide
      ·
        apply all_choose_join
        ·
          apply all_choose_join
          ·
            decide
          ·
            decide
        ·
          decide
    ·
      apply all_choose_join
      ·
        apply all_choose_join
        ·
          apply all_choose_join
          ·
            decide
          ·
            decide
        ·
          decide
      ·
        decide
  ·
    apply all_choose_join
    ·
      apply all_choose_join
      ·
        apply all_choose_join
        ·
          apply all_choose_join
          ·
            decide
          ·
            decide
        ·
          decide
      ·
        decide
    ·
      decide

theorem sharp_chunk_42 : (choose 2 [5,6,7,8,9,10,12,13,15]).all (fun ys => bad (1 :: 2 :: 3 :: ys)) = true := by
  apply all_choose_join
  ·
    apply all_choose_join
    ·
      apply all_choose_join
      ·
        apply all_choose_join
        ·
          apply all_choose_join
          ·
            apply all_choose_join
            ·
              decide
            ·
              decide
          ·
            decide
        ·
          apply all_choose_join
          ·
            decide
          ·
            decide
      ·
        apply all_choose_join
        ·
          apply all_choose_join
          ·
            decide
          ·
            decide
        ·
          decide
    ·
      apply all_choose_join
      ·
        apply all_choose_join
        ·
          apply all_choose_join
          ·
            decide
          ·
            decide
        ·
          decide
      ·
        decide
  ·
    apply all_choose_join
    ·
      apply all_choose_join
      ·
        apply all_choose_join
        ·
          apply all_choose_join
          ·
            decide
          ·
            decide
        ·
          decide
      ·
        decide
    ·
      decide

theorem sharp_chunk_43 : (choose 1 [5,6,7,8,9,10,12,13,15]).all (fun ys => bad (1 :: 2 :: 3 :: 4 :: ys)) = true := by
  apply all_choose_join
  ·
    apply all_choose_join
    ·
      apply all_choose_join
      ·
        apply all_choose_join
        ·
          apply all_choose_join
          ·
            decide
          ·
            decide
        ·
          decide
      ·
        decide
    ·
      decide
  ·
    decide

theorem finite_sharpness_check : (choose 5 witness13).all bad = true := by
  change (choose 5 [1,2,3,4,5,6,7,8,9,10,12,13,15]).all bad = true
  apply all_choose_join
  ·
    apply all_choose_join
    ·
      apply all_choose_join
      ·
        apply all_choose_join
        ·
          apply all_choose_join
          ·
            apply all_choose_join
            ·
              exact sharp_chunk_1
            ·
              exact sharp_chunk_2
          ·
            apply all_choose_join
            ·
              exact sharp_chunk_3
            ·
              exact sharp_chunk_4
        ·
          apply all_choose_join
          ·
            apply all_choose_join
            ·
              exact sharp_chunk_5
            ·
              exact sharp_chunk_6
          ·
            apply all_choose_join
            ·
              exact sharp_chunk_7
            ·
              exact sharp_chunk_8
      ·
        apply all_choose_join
        ·
          apply all_choose_join
          ·
            apply all_choose_join
            ·
              exact sharp_chunk_9
            ·
              exact sharp_chunk_10
          ·
            apply all_choose_join
            ·
              exact sharp_chunk_11
            ·
              exact sharp_chunk_12
        ·
          apply all_choose_join
          ·
            apply all_choose_join
            ·
              exact sharp_chunk_13
            ·
              exact sharp_chunk_14
          ·
            exact sharp_chunk_15
    ·
      apply all_choose_join
      ·
        apply all_choose_join
        ·
          apply all_choose_join
          ·
            apply all_choose_join
            ·
              exact sharp_chunk_16
            ·
              exact sharp_chunk_17
          ·
            apply all_choose_join
            ·
              exact sharp_chunk_18
            ·
              exact sharp_chunk_19
        ·
          apply all_choose_join
          ·
            apply all_choose_join
            ·
              exact sharp_chunk_20
            ·
              exact sharp_chunk_21
          ·
            exact sharp_chunk_22
      ·
        apply all_choose_join
        ·
          apply all_choose_join
          ·
            apply all_choose_join
            ·
              exact sharp_chunk_23
            ·
              exact sharp_chunk_24
          ·
            exact sharp_chunk_25
        ·
          exact sharp_chunk_26
  ·
    apply all_choose_join
    ·
      apply all_choose_join
      ·
        apply all_choose_join
        ·
          apply all_choose_join
          ·
            apply all_choose_join
            ·
              exact sharp_chunk_27
            ·
              exact sharp_chunk_28
          ·
            apply all_choose_join
            ·
              exact sharp_chunk_29
            ·
              exact sharp_chunk_30
        ·
          apply all_choose_join
          ·
            apply all_choose_join
            ·
              exact sharp_chunk_31
            ·
              exact sharp_chunk_32
          ·
            exact sharp_chunk_33
      ·
        apply all_choose_join
        ·
          apply all_choose_join
          ·
            apply all_choose_join
            ·
              exact sharp_chunk_34
            ·
              exact sharp_chunk_35
          ·
            exact sharp_chunk_36
        ·
          exact sharp_chunk_37
    ·
      apply all_choose_join
      ·
        apply all_choose_join
        ·
          apply all_choose_join
          ·
            apply all_choose_join
            ·
              exact sharp_chunk_38
            ·
              exact sharp_chunk_39
          ·
            exact sharp_chunk_40
        ·
          exact sharp_chunk_41
      ·
        apply all_choose_join
        ·
          exact sharp_chunk_42
        ·
          exact sharp_chunk_43

theorem sums_foldr (xs : List Nat) : sums xs = xs.foldr (fun x ys => ys ++ ys.map (fun y => x + y)) [0] := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp only [sums, List.foldr_cons, ih]

theorem sharpness13 (xs : List Nat) (h : xs.Sublist [1,2,3,4,5,6,7,8,9,10,12,13,15]) (hlen : xs.length = 5) : ¬ (xs.foldr (fun x ys => ys ++ ys.map (fun y => x + y)) [0]).Nodup := by
  rw [← sums_foldr]
  have hs : xs.Sublist witness13 := h
  have hm := choose_complete hs
  rw [hlen] at hm
  have hb : bad xs = true := (List.all_eq_true.mp finite_sharpness_check) xs hm
  unfold bad at hb
  intro hn
  simp [hn] at hb

noncomputable section
open Classical

def img (f : Nat → ℝ) (xs : List Nat) : Finset ℝ := xs.toFinset.image f

theorem img_cons (f : Nat → ℝ) (x : Nat) (xs : List Nat) :
    img f (x::xs) = insert (f x) (img f xs) := by
  simp [img]

theorem img_not_mem (f : Nat → ℝ) (hf : Function.Injective f) {x : Nat}
    {xs : List Nat} (hx : x ∉ xs) : f x ∉ img f xs := by
  intro h
  obtain ⟨y,hy,he⟩ := Finset.mem_image.mp h
  exact hx (by simpa [hf he] using hy)

theorem sum_represent_signed (f : Nat → ℝ)
    (hf : Function.Injective f) (hs : ∀ n, f n = n ∨ f n = -(n:ℝ))
    (xs : List Nat) (hn : xs.Nodup) :
    ∃ c : ℝ, ∀ n ∈ sums xs, ∃ U : Finset ℝ, U ⊆ img f xs ∧ U.sum id = (n:ℝ)+c := by
  induction xs with
  | nil =>
    refine ⟨0,?_⟩
    intro n hn
    have he : n=0 := by simpa [sums] using hn
    subst n
    exact ⟨∅, by simp, by simp⟩
  | cons x xs ih =>
    obtain ⟨hx,ht⟩ := List.nodup_cons.mp hn
    obtain ⟨c,hc⟩ := ih ht
    have hnot := img_not_mem f hf hx
    rcases hs x with hpos | hneg
    · refine ⟨c,?_⟩
      intro n hm
      rw [sums] at hm
      rcases List.mem_append.mp hm with hm | hm
      · obtain ⟨U,hU,he⟩ := hc n hm
        exact ⟨U, by rw [img_cons]; exact hU.trans (Finset.subset_insert _ _), he⟩
      · obtain ⟨m,hmm,rfl⟩ := List.mem_map.mp hm
        obtain ⟨U,hU,he⟩ := hc m hmm
        refine ⟨insert (f x) U,?_,?_⟩
        · rw [img_cons]
          exact Finset.insert_subset_insert _ hU
        · rw [Finset.sum_insert (fun h => hnot (hU h)),he,hpos]
          simp only [id_eq]
          push_cast
          ring
    · refine ⟨c+f x,?_⟩
      intro n hm
      rw [sums] at hm
      rcases List.mem_append.mp hm with hm | hm
      · obtain ⟨U,hU,he⟩ := hc n hm
        refine ⟨insert (f x) U,?_,?_⟩
        · rw [img_cons]
          exact Finset.insert_subset_insert _ hU
        · rw [Finset.sum_insert (fun h => hnot (hU h)),he]
          simp only [id_eq]
          ring
      · obtain ⟨m,hmm,rfl⟩ := List.mem_map.mp hm
        obtain ⟨U,hU,he⟩ := hc m hmm
        refine ⟨U, by rw [img_cons]; exact hU.trans (Finset.subset_insert _ _), ?_⟩
        rw [he,hneg]
        push_cast
        ring

theorem signed_diss_implies_nodup (f : Nat → ℝ)
    (hf : Function.Injective f) (hs : ∀ n, f n = n ∨ f n = -(n:ℝ))
    (xs : List Nat) (hn : xs.Nodup) (B : Finset ℝ)
    (hB : img f xs ⊆ B)
    (hd : ∀ U V : Finset ℝ, U ⊆ B → V ⊆ B → U.sum id = V.sum id → U=V) :
    (sums xs).Nodup := by
  induction xs with
  | nil => simp [sums]
  | cons x xs ih =>
    obtain ⟨hx,ht⟩ := List.nodup_cons.mp hn
    have hsub : img f xs ⊆ B := by
      rw [img_cons] at hB
      exact (Finset.subset_insert _ _).trans hB
    have hfx : f x ∈ B := hB (by simp [img_cons])
    have hnot := img_not_mem f hf hx
    obtain ⟨c,hc⟩ := sum_represent_signed f hf hs xs ht
    have hi := ih ht hsub
    rw [sums]
    change List.Pairwise (fun a b : Nat => a≠b) (sums xs ++ (sums xs).map (fun y => x+y))
    rw [List.pairwise_append]
    refine ⟨hi,?_,?_⟩
    · rw [List.pairwise_map]
      exact hi.imp (fun h he => h (by omega))
    · intro n hn m hm he
      obtain ⟨k,hk,rfl⟩ := List.mem_map.mp hm
      obtain ⟨U,hU,hu⟩ := hc n hn
      obtain ⟨V,hV,hv⟩ := hc k hk
      have heR : (n:ℝ) = (x:ℝ)+(k:ℝ) := by exact_mod_cast he
      rcases hs x with hp | hm
      · have hEq : U.sum id = (insert (f x) V).sum id := by
          rw [Finset.sum_insert (fun h => hnot (hV h)),hu,hv,hp]
          simp only [id_eq]
          linarith
        have hUV := hd U (insert (f x) V) (hU.trans hsub)
          (Finset.insert_subset_iff.mpr ⟨hfx,hV.trans hsub⟩) hEq
        exact hnot (hU (by rw [hUV]; simp))
      · have hEq : (insert (f x) U).sum id = V.sum id := by
          rw [Finset.sum_insert (fun h => hnot (hU h)),hu,hv,hm]
          simp only [id_eq]
          linarith
        have hUV := hd (insert (f x) U) V
          (Finset.insert_subset_iff.mpr ⟨hfx,hU.trans hsub⟩) (hV.trans hsub) hEq
        exact hnot (hV (by rw [←hUV]; simp))

def W27 : Finset ℝ := {0,1,-1,2,-2,3,-3,4,-4,5,-5,6,-6,7,-7,8,-8,9,-9,10,-10,12,-12,13,-13,15,-15}

theorem W27_card : W27.card = 27 := by
  unfold W27
  norm_num [Finset.card_insert_of_notMem]

theorem W27_cases (z : ℝ) (hz : z ∈ W27) :
    z = 0 ∨ ∃ n ∈ witness13, z = (n:ℝ) ∨ z = -(n:ℝ) := by
  simp only [W27, Finset.mem_insert, Finset.mem_singleton] at hz
  rcases hz with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h
  · exact Or.inl h
  · right; exact ⟨1, by decide, Or.inl (by norm_num; exact h)⟩
  · right; exact ⟨1, by decide, Or.inr (by norm_num; exact h)⟩
  · right; exact ⟨2, by decide, Or.inl (by norm_num; exact h)⟩
  · right; exact ⟨2, by decide, Or.inr (by norm_num; exact h)⟩
  · right; exact ⟨3, by decide, Or.inl (by norm_num; exact h)⟩
  · right; exact ⟨3, by decide, Or.inr (by norm_num; exact h)⟩
  · right; exact ⟨4, by decide, Or.inl (by norm_num; exact h)⟩
  · right; exact ⟨4, by decide, Or.inr (by norm_num; exact h)⟩
  · right; exact ⟨5, by decide, Or.inl (by norm_num; exact h)⟩
  · right; exact ⟨5, by decide, Or.inr (by norm_num; exact h)⟩
  · right; exact ⟨6, by decide, Or.inl (by norm_num; exact h)⟩
  · right; exact ⟨6, by decide, Or.inr (by norm_num; exact h)⟩
  · right; exact ⟨7, by decide, Or.inl (by norm_num; exact h)⟩
  · right; exact ⟨7, by decide, Or.inr (by norm_num; exact h)⟩
  · right; exact ⟨8, by decide, Or.inl (by norm_num; exact h)⟩
  · right; exact ⟨8, by decide, Or.inr (by norm_num; exact h)⟩
  · right; exact ⟨9, by decide, Or.inl (by norm_num; exact h)⟩
  · right; exact ⟨9, by decide, Or.inr (by norm_num; exact h)⟩
  · right; exact ⟨10, by decide, Or.inl (by norm_num; exact h)⟩
  · right; exact ⟨10, by decide, Or.inr (by norm_num; exact h)⟩
  · right; exact ⟨12, by decide, Or.inl (by norm_num; exact h)⟩
  · right; exact ⟨12, by decide, Or.inr (by norm_num; exact h)⟩
  · right; exact ⟨13, by decide, Or.inl (by norm_num; exact h)⟩
  · right; exact ⟨13, by decide, Or.inr (by norm_num; exact h)⟩
  · right; exact ⟨15, by decide, Or.inl (by norm_num; exact h)⟩
  · right; exact ⟨15, by decide, Or.inr (by norm_num; exact h)⟩

theorem real27_sharpness : ∃ A : Finset ℝ, A.card = 27 ∧
    ∀ B : Finset ℝ, B ⊆ A → B.card = 5 →
      ¬ (∀ U V : Finset ℝ, U ⊆ B → V ⊆ B → U.sum id = V.sum id → U=V) := by
  refine ⟨W27,W27_card,?_⟩
  intro B hB hcard hd
  have hzero : (0:ℝ) ∉ B := by
    intro h
    have he := hd {0} ∅ (by simpa) (by simp) (by simp)
    simpa using he
  have hopp : ∀ z : ℝ, z ∈ B → -z ∈ B → False := by
    intro z hz hneg
    have hn : z ≠ 0 := fun h => hzero (h ▸ hz)
    have hne : z ≠ -z := by intro h; apply hn; linarith
    have he := hd {z,-z} ∅ (Finset.insert_subset_iff.mpr ⟨hz,Finset.singleton_subset_iff.mpr hneg⟩) (by simp)
      (by rw [Finset.sum_insert (by simpa using hne)]; simp)
    have hm : z ∈ ({z,-z}:Finset ℝ) := by simp
    rw [he] at hm
    simpa using hm
  let f : Nat → ℝ := fun n => if (n:ℝ)∈B then n else -(n:ℝ)
  have hf : ∀ n, f n = n ∨ f n = -(n:ℝ) := by
    intro n
    by_cases h : (n:ℝ)∈B <;> simp [f,h]
  have hinj : Function.Injective f := by
    intro a b he
    have ha : |f a|=(a:ℝ) := by rcases hf a with h|h <;> rw [h] <;> simp
    have hb : |f b|=(b:ℝ) := by rcases hf b with h|h <;> rw [h] <;> simp
    rw [he,hb] at ha
    exact_mod_cast ha.symm
  let xs : List Nat := witness13.filter (fun (n : Nat) => decide ((n:ℝ)∈B ∨ -(n:ℝ)∈B))
  have hxs : xs.Sublist witness13 := List.filter_sublist ..
  have hnodup : witness13.Nodup := by decide
  have hxnodup := hxs.nodup hnodup
  have hfB : ∀ n∈xs, f n ∈ B := by
    intro n hn
    have h := of_decide_eq_true (List.mem_filter.mp hn).2
    by_cases hp : (n:ℝ)∈B
    · simpa [f,hp] using hp
    · simpa [f,hp] using h.resolve_left hp
  have hcover : B ⊆ img f xs := by
    intro z hz
    rcases W27_cases z (hB hz) with he | ⟨n,hn,hz'⟩
    · exact False.elim (hzero (he ▸ hz))
    · have hs : (n:ℝ)∈B ∨ -(n:ℝ)∈B := by rcases hz' with h|h <;> rw [h] at hz <;> tauto
      have hx : n∈xs := List.mem_filter.mpr ⟨hn,decide_eq_true hs⟩
      apply Finset.mem_image.mpr
      refine ⟨n,by simpa using hx,?_⟩
      rcases hz' with h|h
      · simp [f,h,show (n:ℝ)∈B from h ▸ hz]
      · have hneg : -(n:ℝ)∈B := h ▸ hz
        have hp : ¬ (n:ℝ)∈B := fun hp => hopp n hp hneg
        simp [f,h,hp]
  have hle := Finset.card_le_card hcover
  have hle2 : (img f xs).card ≤ xs.toFinset.card := Finset.card_image_le
  have hlen : 5 ≤ xs.length := by
    rw [List.toFinset_card_of_nodup hxnodup] at hle2
    omega
  let ys := xs.take 5
  have hys : ys.Sublist xs := List.take_sublist _ _
  have hylen : ys.length = 5 := by simp [ys,Nat.min_eq_left hlen]
  have hy : ys.Sublist witness13 := hys.trans hxs
  have hsub : img f ys ⊆ B := by
    intro z hz
    obtain ⟨n,hn,rfl⟩ := Finset.mem_image.mp hz
    exact hfB n (hys.subset (by simpa using hn))
  have hgood := signed_diss_implies_nodup f hinj hf ys (hys.nodup hxnodup) B hsub hd
  have hbad := sharpness13 ys hy hylen
  rw [← sums_foldr] at hbad
  exact hbad hgood
