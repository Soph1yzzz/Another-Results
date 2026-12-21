import Mathlib.Data.Finset.Sort
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Card
import Mathlib.Data.Int.Basic
import Mathlib.Tactic.Ring
import Mathlib.Data.Finset.Powerset
import Mathlib.Tactic.NormNum
import Mathlib.Data.List.Basic
import Mathlib.Algebra.Order.Group.Abs
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.FinCases
import Std
import HubDep_0d050007bec197aa0c83854bae827eea7bc5f16f718ece47f1e3c2a1e074a233
import HubDep_e652ea37a0ca1b3a1af69c660b18dd374fc4a6d4a869435af3c9873ee83ca001
import HubDep_a0c8df6bc4deb6828fcccb554da802e4067067c24ae086f2b15edc307cd703bc
import HubDep_d0324dd7a1534599773f3ab1f0625132bc607a555653108fde792faded139fff
import HubDep_6143cf45fb814a93c2f9363c2f10d18fb0f78475969c284d38a338ba21b93d96

namespace Odd19DirectAll

structure V5 where
  c1 : Int
  c2 : Int
  c3 : Int
  c4 : Int
  c5 : Int

def eval5 (a b c d e : Int) (v : V5) : Int :=
  v.c1 * a + v.c2 * b + v.c3 * c + v.c4 * d + v.c5 * e

def lin6 (k1 k2 k3 k4 k5 k6 : Int) (v0 v1 v2 v3 v4 v5 : V5) : V5 :=
  ⟨k1*v0.c1 + k2*v1.c1 + k3*v2.c1 + k4*v3.c1 + k5*v4.c1 + k6*v5.c1,
   k1*v0.c2 + k2*v1.c2 + k3*v2.c2 + k4*v3.c2 + k5*v4.c2 + k6*v5.c2,
   k1*v0.c3 + k2*v1.c3 + k3*v2.c3 + k4*v3.c3 + k5*v4.c3 + k6*v5.c3,
   k1*v0.c4 + k2*v1.c4 + k3*v2.c4 + k4*v3.c4 + k5*v4.c4 + k6*v5.c4,
   k1*v0.c5 + k2*v1.c5 + k3*v2.c5 + k4*v3.c5 + k5*v4.c5 + k6*v5.c5⟩

private theorem eval5_lin6 (a b c d e k1 k2 k3 k4 k5 k6 : Int) (v0 v1 v2 v3 v4 v5 : V5) :
    eval5 a b c d e (lin6 k1 k2 k3 k4 k5 k6 v0 v1 v2 v3 v4 v5) =
      k1 * eval5 a b c d e v0 + k2 * eval5 a b c d e v1 + k3 * eval5 a b c d e v2 +
      k4 * eval5 a b c d e v3 + k5 * eval5 a b c d e v4 + k6 * eval5 a b c d e v5 := by
  simp only [eval5, lin6, Int.add_mul, Int.mul_add, Int.mul_assoc]; omega

def isMult (v w : V5) : Bool :=
  (v.c1 == w.c1 && v.c2 == w.c2 && v.c3 == w.c3 && v.c4 == w.c4 && v.c5 == w.c5) ||
  (v.c1 == -w.c1 && v.c2 == -w.c2 && v.c3 == -w.c3 && v.c4 == -w.c4 && v.c5 == -w.c5) ||
  (v.c1 == 2*w.c1 && v.c2 == 2*w.c2 && v.c3 == 2*w.c3 && v.c4 == 2*w.c4 && v.c5 == 2*w.c5) ||
  (v.c1 == -2*w.c1 && v.c2 == -2*w.c2 && v.c3 == -2*w.c3 && v.c4 == -2*w.c4 && v.c5 == -2*w.c5) ||
  (v.c1 == 3*w.c1 && v.c2 == 3*w.c2 && v.c3 == 3*w.c3 && v.c4 == 3*w.c4 && v.c5 == 3*w.c5) ||
  (v.c1 == -3*w.c1 && v.c2 == -3*w.c2 && v.c3 == -3*w.c3 && v.c4 == -3*w.c4 && v.c5 == -3*w.c5)

private theorem eval5_eq_zero_of_isMult (a b c d e : Int) (v w : V5)
    (hm : isMult v w = true) (hv : eval5 a b c d e v = 0) : eval5 a b c d e w = 0 := by
  unfold isMult at hm
  simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at hm
  simp only [and_assoc,or_assoc] at hm
  rcases hm with h|h|h|h|h|h <;> obtain ⟨h1,h2,h3,h4,h5⟩ := h <;>
    simp only [eval5] at hv ⊢ <;> rw [h1,h2,h3,h4,h5] at hv <;>
    (try simp only [Int.mul_assoc, Int.neg_mul] at hv) <;> omega

def posOrNeg (v : V5) : Bool :=
  let s4 := v.c5
  let s3 := v.c4 + s4
  let s2 := v.c3 + s3
  let s1 := v.c2 + s2
  let s0 := v.c1 + s1
  ((decide (0 ≤ s0) && decide (0 ≤ s1) && decide (0 ≤ s2) && decide (0 ≤ s3) && decide (0 ≤ s4)) &&
   (decide (0 < s0) || decide (0 < s1) || decide (0 < s2) || decide (0 < s3) || decide (0 < s4))) ||
  ((decide (s0 ≤ 0) && decide (s1 ≤ 0) && decide (s2 ≤ 0) && decide (s3 ≤ 0) && decide (s4 ≤ 0)) &&
   (decide (s0 < 0) || decide (s1 < 0) || decide (s2 < 0) || decide (s3 < 0) || decide (s4 < 0)))

private theorem eval5_ne_zero_of_posOrNeg (a b c d e : Int)
    (h0 : 0 < a) (h1 : a < b) (h2 : b < c) (h3 : c < d) (h4 : d < e)
    (v : V5) (hp : posOrNeg v = true) : eval5 a b c d e v ≠ 0 := by
  have heq : eval5 a b c d e v =
      (v.c1 + v.c2 + v.c3 + v.c4 + v.c5) * a +
      (v.c2 + v.c3 + v.c4 + v.c5) * (b - a) +
      (v.c3 + v.c4 + v.c5) * (c - b) +
      (v.c4 + v.c5) * (d - c) +
      v.c5 * (e - d) := by
    simp only [eval5, Int.add_mul, Int.mul_sub]; omega
  rw [heq]; unfold posOrNeg at hp
  simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hp
  have hd1 : 0 < b - a := by omega
  have hd2 : 0 < c - b := by omega
  have hd3 : 0 < d - c := by omega
  have hd4 : 0 < e - d := by omega
  rcases hp with ⟨⟨⟨⟨⟨hs0, hs1⟩, hs2⟩, hs3⟩, hs4⟩, hpos⟩ | ⟨⟨⟨⟨⟨hs0, hs1⟩, hs2⟩, hs3⟩, hs4⟩, hneg⟩
  · have t0 : 0 ≤ (v.c1 + v.c2 + v.c3 + v.c4 + v.c5) * a := Int.mul_nonneg (by omega) (by omega)
    have t1 : 0 ≤ (v.c2 + v.c3 + v.c4 + v.c5) * (b - a) := Int.mul_nonneg (by omega) (by omega)
    have t2 : 0 ≤ (v.c3 + v.c4 + v.c5) * (c - b) := Int.mul_nonneg (by omega) (by omega)
    have t3 : 0 ≤ (v.c4 + v.c5) * (d - c) := Int.mul_nonneg (by omega) (by omega)
    have t4 : 0 ≤ v.c5 * (e - d) := Int.mul_nonneg (by omega) (by omega)
    rcases hpos with (((h | h) | h) | h) | h
    · have := Int.mul_pos (a := (v.c1 + v.c2 + v.c3 + v.c4 + v.c5)) (by omega) h0; omega
    · have := Int.mul_pos (a := (v.c2 + v.c3 + v.c4 + v.c5)) (by omega) hd1; omega
    · have := Int.mul_pos (a := (v.c3 + v.c4 + v.c5)) (by omega) hd2; omega
    · have := Int.mul_pos (a := (v.c4 + v.c5)) (by omega) hd3; omega
    · have := Int.mul_pos (a := (v.c5)) (by omega) hd4; omega
  · have t0 : (v.c1 + v.c2 + v.c3 + v.c4 + v.c5) * a ≤ 0 := by
      have := Int.mul_nonneg (a := -(v.c1 + v.c2 + v.c3 + v.c4 + v.c5)) (b := a) (by omega) (by omega)
      simp only [Int.neg_mul] at this; omega
    have t1 : (v.c2 + v.c3 + v.c4 + v.c5) * (b - a) ≤ 0 := by
      have := Int.mul_nonneg (a := -(v.c2 + v.c3 + v.c4 + v.c5)) (b := b - a) (by omega) (by omega)
      simp only [Int.neg_mul] at this; omega
    have t2 : (v.c3 + v.c4 + v.c5) * (c - b) ≤ 0 := by
      have := Int.mul_nonneg (a := -(v.c3 + v.c4 + v.c5)) (b := c - b) (by omega) (by omega)
      simp only [Int.neg_mul] at this; omega
    have t3 : (v.c4 + v.c5) * (d - c) ≤ 0 := by
      have := Int.mul_nonneg (a := -(v.c4 + v.c5)) (b := d - c) (by omega) (by omega)
      simp only [Int.neg_mul] at this; omega
    have t4 : v.c5 * (e - d) ≤ 0 := by
      have := Int.mul_nonneg (a := -v.c5) (b := e - d) (by omega) (by omega)
      simp only [Int.neg_mul] at this; omega
    rcases hneg with (((h | h) | h) | h) | h
    · have := Int.mul_pos (a := -(v.c1 + v.c2 + v.c3 + v.c4 + v.c5)) (b := a) (by omega) h0
      simp only [Int.neg_mul] at this; omega
    · have := Int.mul_pos (a := -(v.c2 + v.c3 + v.c4 + v.c5)) (b := b - a) (by omega) hd1
      simp only [Int.neg_mul] at this; omega
    · have := Int.mul_pos (a := -(v.c3 + v.c4 + v.c5)) (b := c - b) (by omega) hd2
      simp only [Int.neg_mul] at this; omega
    · have := Int.mul_pos (a := -(v.c4 + v.c5)) (b := d - c) (by omega) hd3
      simp only [Int.neg_mul] at this; omega
    · have := Int.mul_pos (a := -v.c5) (b := e - d) (by omega) hd4
      simp only [Int.neg_mul] at this; omega

def oddSum (v : V5) : Bool :=
  decide ((v.c1 + v.c2 + v.c3 + v.c4 + v.c5) % 2 ≠ 0)

private theorem mul_two_add_one (x y : Int) : x * (2 * y + 1) = 2 * (x * y) + x := by
  rw [Int.mul_add, Int.mul_one, Int.mul_left_comm]

private theorem eval5_ne_zero_of_oddSum (a b c d e : Int)
    (hoa : a % 2 = 1) (hob : b % 2 = 1) (hoc : c % 2 = 1) (hod : d % 2 = 1) (hoe : e % 2 = 1)
    (v : V5) (ho : oddSum v = true) : eval5 a b c d e v ≠ 0 := by
  unfold oddSum at ho; simp only [decide_eq_true_eq] at ho; simp only [eval5]
  have ha : ∃ qa, a = 2 * qa + 1 := ⟨a / 2, by omega⟩
  have hb : ∃ qb, b = 2 * qb + 1 := ⟨b / 2, by omega⟩
  have hc : ∃ qc, c = 2 * qc + 1 := ⟨c / 2, by omega⟩
  have hd : ∃ qd, d = 2 * qd + 1 := ⟨d / 2, by omega⟩
  have he : ∃ qe, e = 2 * qe + 1 := ⟨e / 2, by omega⟩
  rcases ha with ⟨qa, rfl⟩; rcases hb with ⟨qb, rfl⟩; rcases hc with ⟨qc, rfl⟩; rcases hd with ⟨qd, rfl⟩; rcases he with ⟨qe, rfl⟩
  rw [mul_two_add_one, mul_two_add_one, mul_two_add_one, mul_two_add_one, mul_two_add_one]
  omega

def nzB0 : List V5 := [⟨0,0,0,0,1⟩,⟨0,0,0,1,-1⟩,⟨0,0,0,1,0⟩,⟨0,0,0,1,1⟩,⟨0,0,1,-2,1⟩,⟨0,0,1,-1,0⟩,⟨0,0,1,0,-1⟩,⟨0,0,1,0,0⟩,⟨0,0,1,0,1⟩,⟨0,0,1,1,-2⟩,⟨0,0,1,1,-1⟩,⟨0,0,1,1,0⟩,⟨0,0,1,2,-1⟩]
def nzB13 : List V5 := [⟨0,0,2,-1,-1⟩,⟨0,0,2,1,-1⟩,⟨0,1,-2,0,1⟩,⟨0,1,-2,1,0⟩,⟨0,1,-2,2,-1⟩,⟨0,1,-1,-1,-1⟩,⟨0,1,-1,-1,1⟩,⟨0,1,-1,0,0⟩,⟨0,1,-1,1,-1⟩,⟨0,1,-1,1,1⟩,⟨0,1,0,-2,1⟩,⟨0,1,0,-1,0⟩,⟨0,1,0,0,-1⟩]
def nzB26 : List V5 := [⟨0,1,0,0,0⟩,⟨0,1,0,0,1⟩,⟨0,1,0,1,-2⟩,⟨0,1,0,1,-1⟩,⟨0,1,0,1,0⟩,⟨0,1,0,2,-1⟩,⟨0,1,1,-2,0⟩,⟨0,1,1,-1,-1⟩,⟨0,1,1,-1,0⟩,⟨0,1,1,-1,1⟩,⟨0,1,1,0,-2⟩,⟨0,1,1,0,-1⟩,⟨0,1,1,0,0⟩]
def nzB39 : List V5 := [⟨0,1,1,1,-1⟩,⟨0,1,1,1,1⟩,⟨0,1,1,2,-2⟩,⟨0,1,2,-1,0⟩,⟨0,1,2,0,-1⟩,⟨0,1,2,1,-2⟩,⟨0,2,-2,-1,1⟩,⟨0,2,-1,-2,1⟩,⟨0,2,-1,-1,0⟩,⟨0,2,0,1,-1⟩,⟨0,2,1,-1,0⟩,⟨0,2,1,0,-1⟩,⟨0,2,1,1,-2⟩]
def nzB52 : List V5 := [⟨0,2,2,-1,-1⟩,⟨1,-2,-2,-1,2⟩,⟨1,-2,-2,0,1⟩,⟨1,-2,-1,-2,2⟩,⟨1,-2,-1,-1,1⟩,⟨1,-2,0,1,0⟩,⟨1,-2,0,2,-1⟩,⟨1,-2,1,0,0⟩,⟨1,-2,1,1,-1⟩,⟨1,-1,-2,-2,2⟩,⟨1,-1,-2,-1,1⟩,⟨1,-1,-1,-2,1⟩,⟨1,-1,-1,-1,0⟩]
def nzB65 : List V5 := [⟨1,-1,-1,-1,1⟩,⟨1,-1,-1,-1,2⟩,⟨1,-1,-1,0,-1⟩,⟨1,-1,-1,0,1⟩,⟨1,-1,-1,1,0⟩,⟨1,-1,-1,2,-1⟩,⟨1,-1,0,-1,-1⟩,⟨1,-1,0,-1,1⟩,⟨1,-1,0,0,0⟩,⟨1,-1,0,1,-1⟩,⟨1,-1,0,1,1⟩,⟨1,-1,1,-2,1⟩,⟨1,-1,1,-1,0⟩]
def nzB78 : List V5 := [⟨1,-1,1,0,-1⟩,⟨1,-1,1,0,1⟩,⟨1,-1,1,1,-2⟩,⟨1,-1,1,1,-1⟩,⟨1,-1,1,1,0⟩,⟨1,-1,1,2,-1⟩,⟨1,-1,2,1,-1⟩,⟨1,-1,2,2,-2⟩,⟨1,0,-2,0,1⟩,⟨1,0,-2,1,0⟩,⟨1,0,-2,2,-1⟩,⟨1,0,-1,-1,-1⟩,⟨1,0,-1,-1,1⟩]
def nzB91 : List V5 := [⟨1,0,-1,0,0⟩,⟨1,0,-1,1,-1⟩,⟨1,0,-1,1,1⟩,⟨1,0,0,-2,1⟩,⟨1,0,0,-1,0⟩,⟨1,0,0,0,-1⟩,⟨1,0,0,0,0⟩,⟨1,0,0,0,1⟩,⟨1,0,0,1,-2⟩,⟨1,0,0,1,-1⟩,⟨1,0,0,1,0⟩,⟨1,0,0,2,-1⟩,⟨1,0,1,-2,0⟩]
def nzB104 : List V5 := [⟨1,0,1,-1,-1⟩,⟨1,0,1,-1,0⟩,⟨1,0,1,-1,1⟩,⟨1,0,1,0,-2⟩,⟨1,0,1,0,-1⟩,⟨1,0,1,0,0⟩,⟨1,0,1,1,-1⟩,⟨1,0,1,1,1⟩,⟨1,0,1,2,-2⟩,⟨1,0,2,-1,0⟩,⟨1,0,2,0,-1⟩,⟨1,0,2,1,-2⟩,⟨1,1,-2,-1,1⟩]
def nzB117 : List V5 := [⟨1,1,-2,0,0⟩,⟨1,1,-2,1,-1⟩,⟨1,1,-1,-2,1⟩,⟨1,1,-1,-1,0⟩,⟨1,1,-1,0,-1⟩,⟨1,1,-1,0,0⟩,⟨1,1,-1,0,1⟩,⟨1,1,-1,1,-2⟩,⟨1,1,-1,1,-1⟩,⟨1,1,-1,1,0⟩,⟨1,1,-1,2,-1⟩,⟨1,1,0,-2,0⟩,⟨1,1,0,-1,-1⟩]
def nzB130 : List V5 := [⟨1,1,0,-1,0⟩,⟨1,1,0,-1,1⟩,⟨1,1,0,0,-2⟩,⟨1,1,0,0,-1⟩,⟨1,1,0,0,0⟩,⟨1,1,0,1,-1⟩,⟨1,1,0,1,1⟩,⟨1,1,0,2,-2⟩,⟨1,1,1,-2,-1⟩,⟨1,1,1,-1,-2⟩,⟨1,1,1,-1,-1⟩,⟨1,1,1,-1,0⟩,⟨1,1,1,0,-1⟩]
def nzB143 : List V5 := [⟨1,1,1,0,1⟩,⟨1,1,1,1,-2⟩,⟨1,1,1,1,0⟩,⟨1,1,2,-2,0⟩,⟨1,1,2,-1,-1⟩,⟨1,1,2,0,-2⟩,⟨1,2,-1,0,0⟩,⟨1,2,-1,1,-1⟩,⟨1,2,-1,2,-2⟩,⟨1,2,0,-1,0⟩,⟨1,2,0,0,-1⟩,⟨1,2,0,1,-2⟩,⟨1,2,1,-2,0⟩]
def nzB156 : List V5 := [⟨1,2,1,-1,-1⟩,⟨1,2,1,0,-2⟩,⟨1,2,2,-2,-1⟩,⟨1,2,2,-1,-2⟩,⟨2,-1,-1,-1,1⟩,⟨2,-1,-1,0,0⟩,⟨2,-1,0,-2,1⟩,⟨2,-1,0,-1,0⟩,⟨2,-1,1,1,-1⟩,⟨2,-1,1,2,-2⟩,⟨2,-1,2,0,-1⟩,⟨2,-1,2,1,-2⟩,⟨2,0,-2,-1,1⟩]
def nzB169 : List V5 := [⟨2,0,-1,-2,1⟩,⟨2,0,-1,-1,0⟩,⟨2,0,0,1,-1⟩,⟨2,0,1,-1,0⟩,⟨2,0,1,0,-1⟩,⟨2,0,1,1,-2⟩,⟨2,0,2,-1,-1⟩,⟨2,1,-1,0,0⟩,⟨2,1,-1,1,-1⟩,⟨2,1,-1,2,-2⟩,⟨2,1,0,-1,0⟩,⟨2,1,0,0,-1⟩,⟨2,1,0,1,-2⟩]
def nzB182 : List V5 := [⟨2,1,1,-2,0⟩,⟨2,1,1,-1,-1⟩,⟨2,1,1,0,-2⟩,⟨2,1,2,-2,-1⟩,⟨2,1,2,-1,-2⟩,⟨2,2,-2,1,-1⟩,⟨2,2,-1,-1,0⟩,⟨2,2,-1,0,-1⟩,⟨2,2,-1,1,-2⟩,⟨2,2,0,-1,-1⟩,⟨2,2,1,-2,-1⟩,⟨2,2,1,-1,-2⟩]
def nzList : List V5 := nzB0 ++ (nzB13 ++ (nzB26 ++ (nzB39 ++ (nzB52 ++ (nzB65 ++ (nzB78 ++ (nzB91 ++ (nzB104 ++ (nzB117 ++ (nzB130 ++ (nzB143 ++ (nzB156 ++ (nzB169 ++ (nzB182))))))))))))))

def tern : List Int := [-1,0,1]
def evenKs : List (Int × Int × Int × Int × Int × Int) :=
  tern.flatMap fun i => tern.flatMap fun j => tern.flatMap fun k =>
  tern.flatMap fun l => tern.flatMap fun m => tern.flatMap fun n =>
    if 0 < 243*i+81*j+27*k+9*l+3*m+n ∧ (i+j+k+l+m+n)%2 = 0 then
      [(i,j,k,l,m,n)] else []

private theorem memPos (a b c d e f : Int)
    (ha : -1 ≤ a ∧ a ≤ 1) (hb : -1 ≤ b ∧ b ≤ 1) (hc : -1 ≤ c ∧ c ≤ 1)
    (hd : -1 ≤ d ∧ d ≤ 1) (he : -1 ≤ e ∧ e ≤ 1) (hf : -1 ≤ f ∧ f ≤ 1)
    (hs : (a+b+c+d+e+f)%2=0) (hp : 0 < 243*a+81*b+27*c+9*d+3*e+f) :
    (a,b,c,d,e,f) ∈ evenKs := by
  have ht : ∀ x : Int, -1 ≤ x ∧ x ≤ 1 → x ∈ tern := by
    intro x hx
    simp [tern]
    omega
  unfold evenKs
  refine List.mem_flatMap.mpr ⟨a, ht a ha, ?_⟩
  refine List.mem_flatMap.mpr ⟨b, ht b hb, ?_⟩
  refine List.mem_flatMap.mpr ⟨c, ht c hc, ?_⟩
  refine List.mem_flatMap.mpr ⟨d, ht d hd, ?_⟩
  refine List.mem_flatMap.mpr ⟨e, ht e he, ?_⟩
  refine List.mem_flatMap.mpr ⟨f, ht f hf, ?_⟩
  simp [hp, hs]

def getOpt : List V5 → Nat → Option V5
  | [], _ => none
  | x :: _, 0 => some x
  | _ :: xs, n + 1 => getOpt xs n

private theorem getOpt_mem : ∀ (l : List V5) (i : Nat) (x : V5), getOpt l i = some x → x ∈ l
  | [], _, _, h => by cases h
  | a :: _, 0, x, h => by
    simp only [getOpt, Option.some.injEq] at h
    subst h; exact List.mem_cons.mpr (Or.inl rfl)
  | a :: as, i + 1, x, h => by
    simp only [getOpt] at h
    exact List.mem_cons.mpr (Or.inr (getOpt_mem as i x h))

def checkWit (cList : List V5) (v : V5) (code : Nat) : Bool :=
  if code == 0 then oddSum v
  else if code == 1 then posOrNeg v
  else if code < 1000 then
    match getOpt cList (code - 100) with
    | some w => isMult v w
    | none => false
  else
    match getOpt nzList (code - 1000) with
    | some w => isMult v w
    | none => false

def checkPairs (v0 v1 v2 v3 v4 v5 : V5) (cList : List V5) :
    List (Int × Int × Int × Int × Int × Int) → List Nat → Bool
  | [], [] => true
  | (k1,k2,k3,k4,k5,k6) :: ks, code :: cs =>
      checkWit cList (lin6 k1 k2 k3 k4 k5 k6 v0 v1 v2 v3 v4 v5) code &&
      checkPairs v0 v1 v2 v3 v4 v5 cList ks cs
  | _, _ => false

private theorem checkPairs_mem {v0 v1 v2 v3 v4 v5 : V5} {cList : List V5}
    {ks : List (Int × Int × Int × Int × Int × Int)} {cs : List Nat}
    (h : checkPairs v0 v1 v2 v3 v4 v5 cList ks cs = true)
    {k : Int × Int × Int × Int × Int × Int} (hk : k ∈ ks) :
    ∃ code, checkWit cList (lin6 k.1 k.2.1 k.2.2.1 k.2.2.2.1 k.2.2.2.2.1 k.2.2.2.2.2 v0 v1 v2 v3 v4 v5) code = true := by
  induction ks generalizing cs with
  | nil => cases hk
  | cons hd tl ih =>
    cases cs with
    | nil => simp [checkPairs] at h
    | cons c ctl =>
      rcases hd with ⟨k1, k2, k3, k4, k5, k6⟩
      simp only [checkPairs, Bool.and_eq_true] at h
      simp only [List.mem_cons] at hk
      rcases hk with rfl | htl
      · exact ⟨c, h.1⟩
      · exact ih h.2 htl

private theorem digitBound {x : Int} (h : x = -1 ∨ x = 0 ∨ x = 1) : -1 ≤ x ∧ x ≤ 1 := by omega

private theorem mem_evenKs_of_norm (k1 k2 k3 k4 k5 k6 : Int)
    (hk1 : k1 = -1 ∨ k1 = 0 ∨ k1 = 1) (hk2 : k2 = -1 ∨ k2 = 0 ∨ k2 = 1)
    (hk3 : k3 = -1 ∨ k3 = 0 ∨ k3 = 1) (hk4 : k4 = -1 ∨ k4 = 0 ∨ k4 = 1)
    (hk5 : k5 = -1 ∨ k5 = 0 ∨ k5 = 1) (hk6 : k6 = -1 ∨ k6 = 0 ∨ k6 = 1)
    (heven : (k1 + k2 + k3 + k4 + k5 + k6) % 2 = 0)
    (hne : k1 ≠ 0 ∨ k2 ≠ 0 ∨ k3 ≠ 0 ∨ k4 ≠ 0 ∨ k5 ≠ 0 ∨ k6 ≠ 0) :
    (k1, k2, k3, k4, k5, k6) ∈ evenKs ∨ (-k1, -k2, -k3, -k4, -k5, -k6) ∈ evenKs := by
  have h1 := digitBound hk1
  have h2 := digitBound hk2
  have h3 := digitBound hk3
  have h4 := digitBound hk4
  have h5 := digitBound hk5
  have h6 := digitBound hk6
  clear hk1 hk2 hk3 hk4 hk5 hk6
  by_cases hp : 0 < 243*k1+81*k2+27*k3+9*k4+3*k5+k6
  · exact Or.inl (memPos k1 k2 k3 k4 k5 k6 h1 h2 h3 h4 h5 h6 heven hp)
  · right
    have hneg : 0 < 243*(-k1)+81*(-k2)+27*(-k3)+9*(-k4)+3*(-k5)+(-k6) := by
      apply Classical.byContradiction
      intro h
      have e1 : k1 = 0 := by omega
      have e2 : k2 = 0 := by omega
      have e3 : k3 = 0 := by omega
      have e4 : k4 = 0 := by omega
      have e5 : k5 = 0 := by omega
      omega
    exact memPos _ _ _ _ _ _ (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) hneg

private theorem neg_sum6 (v0 v1 v2 v3 v4 v5 k1 k2 k3 k4 k5 k6 : Int)
    (h : k1 * v0 + k2 * v1 + k3 * v2 + k4 * v3 + k5 * v4 + k6 * v5 = 0) :
    (-k1) * v0 + (-k2) * v1 + (-k3) * v2 + (-k4) * v3 + (-k5) * v4 + (-k6) * v5 = 0 := by
  have h1 : (-k1) * v0 + (-k2) * v1 + (-k3) * v2 + (-k4) * v3 + (-k5) * v4 + (-k6) * v5 =
      -(k1 * v0 + k2 * v1 + k3 * v2 + k4 * v3 + k5 * v4 + k6 * v5) := by
    simp only [Int.neg_mul, Int.neg_add, Int.add_assoc]
  rw [h1, h]; rfl

private theorem checkWit_sound (a b c d e : Int)
    (h0 : 0 < a) (h1 : a < b) (h2 : b < c) (h3 : c < d) (h4 : d < e)
    (hoa : a % 2 = 1) (hob : b % 2 = 1) (hoc : c % 2 = 1) (hod : d % 2 = 1) (hoe : e % 2 = 1)
    (hNZL : ∀ w ∈ nzList, eval5 a b c d e w ≠ 0)
    (cList : List V5) (v : V5) (code : Nat)
    (hwit : checkWit cList v code = true) (hv0 : eval5 a b c d e v = 0) :
    ∃ w ∈ cList, eval5 a b c d e w = 0 := by
  unfold checkWit at hwit
  by_cases h0c : (code == 0) = true
  · rw [if_pos h0c] at hwit
    exact False.elim (eval5_ne_zero_of_oddSum a b c d e hoa hob hoc hod hoe v hwit hv0)
  · rw [if_neg h0c] at hwit
    by_cases h1c : (code == 1) = true
    · rw [if_pos h1c] at hwit
      exact False.elim (eval5_ne_zero_of_posOrNeg a b c d e h0 h1 h2 h3 h4 v hwit hv0)
    · rw [if_neg h1c] at hwit
      by_cases hlt : code < 1000
      · rw [if_pos hlt] at hwit
        cases hm : getOpt cList (code - 100) with
        | none => rw [hm] at hwit; cases hwit
        | some w =>
          rw [hm] at hwit
          exact ⟨w, getOpt_mem cList (code - 100) w hm, eval5_eq_zero_of_isMult a b c d e v w hwit hv0⟩
      · rw [if_neg hlt] at hwit
        cases hm : getOpt nzList (code - 1000) with
        | none => rw [hm] at hwit; cases hwit
        | some w =>
          rw [hm] at hwit
          exact False.elim (hNZL w (getOpt_mem nzList (code - 1000) w hm) (eval5_eq_zero_of_isMult a b c d e v w hwit hv0))

private theorem check6_sound (a b c d e : Int)
    (h0 : 0 < a) (h1 : a < b) (h2 : b < c) (h3 : c < d) (h4 : d < e)
    (hoa : a % 2 = 1) (hob : b % 2 = 1) (hoc : c % 2 = 1) (hod : d % 2 = 1) (hoe : e % 2 = 1)
    (hNZL : ∀ w ∈ nzList, eval5 a b c d e w ≠ 0)
    (v0 v1 v2 v3 v4 v5 : V5) (cList : List V5) (cs : List Nat)
    (hchk : checkPairs v0 v1 v2 v3 v4 v5 cList evenKs cs = true)
    (k1 k2 k3 k4 k5 k6 : Int)
    (hk1 : k1 = -1 ∨ k1 = 0 ∨ k1 = 1) (hk2 : k2 = -1 ∨ k2 = 0 ∨ k2 = 1)
    (hk3 : k3 = -1 ∨ k3 = 0 ∨ k3 = 1) (hk4 : k4 = -1 ∨ k4 = 0 ∨ k4 = 1)
    (hk5 : k5 = -1 ∨ k5 = 0 ∨ k5 = 1) (hk6 : k6 = -1 ∨ k6 = 0 ∨ k6 = 1)
    (heven : (k1 + k2 + k3 + k4 + k5 + k6) % 2 = 0)
    (hne : k1 ≠ 0 ∨ k2 ≠ 0 ∨ k3 ≠ 0 ∨ k4 ≠ 0 ∨ k5 ≠ 0 ∨ k6 ≠ 0)
    (hsum : k1 * eval5 a b c d e v0 + k2 * eval5 a b c d e v1 + k3 * eval5 a b c d e v2 +
            k4 * eval5 a b c d e v3 + k5 * eval5 a b c d e v4 + k6 * eval5 a b c d e v5 = 0) :
    ∃ w ∈ cList, eval5 a b c d e w = 0 := by
  rcases mem_evenKs_of_norm k1 k2 k3 k4 k5 k6 hk1 hk2 hk3 hk4 hk5 hk6 heven hne with hm | hm
  · rcases checkPairs_mem hchk hm with ⟨code, hwit⟩
    exact checkWit_sound a b c d e h0 h1 h2 h3 h4 hoa hob hoc hod hoe hNZL cList _ code hwit (by rw [eval5_lin6]; exact hsum)
  · rcases checkPairs_mem hchk hm with ⟨code, hwit⟩
    exact checkWit_sound a b c d e h0 h1 h2 h3 h4 hoa hob hoc hod hoe hNZL cList _ code hwit (by rw [eval5_lin6]; exact neg_sum6 _ _ _ _ _ _ _ _ _ _ _ _ hsum)

private theorem allCons (u : V5) (us : List V5) (p : V5 → Prop) :
    (∀ w ∈ u::us, p w) ↔ p u ∧ (∀ w ∈ us, p w) := by
  constructor
  · intro h
    exact ⟨h u (List.mem_cons.mpr (.inl rfl)),fun w hw => h w (List.mem_cons.mpr (.inr hw))⟩
  · rintro ⟨hu,h⟩ w hw
    rcases List.mem_cons.mp hw with rfl|t
    · exact hu
    · exact h w t

private theorem allNil (p : V5 → Prop) : (∀ w ∈ ([] : List V5), p w) ↔ True := by simp

private theorem minusOneTerm (i : Int) : (-1)*i = -i := by rw [Int.neg_mul,Int.one_mul]

private theorem block0 (a b c d e : Int)
    (s0 : (e) ≠ 0)
    (s1 : (d + -e) ≠ 0)
    (s2 : (d) ≠ 0)
    (s3 : (d + e) ≠ 0)
    (s4 : (c + -2*d + e) ≠ 0)
    (s5 : (c + -d) ≠ 0)
    (s6 : (c + -e) ≠ 0)
    (s7 : (c) ≠ 0)
    (s8 : (c + e) ≠ 0)
    (s9 : (c + d + -2*e) ≠ 0)
    (s10 : (c + d + -e) ≠ 0)
    (s11 : (c + d) ≠ 0)
    (s12 : (c + 2*d + -e) ≠ 0) :
    ∀ w ∈ nzB0, eval5 a b c d e w ≠ 0 := by
  simp only [nzB0, allCons, allNil, and_true, eval5, Int.zero_mul, Int.one_mul, minusOneTerm, Int.zero_add, Int.add_zero]
  exact ⟨s0,s1,s2,s3,s4,s5,s6,s7,s8,s9,s10,s11,s12⟩

private theorem block13 (a b c d e : Int)
    (s13 : (2*c + -d + -e) ≠ 0)
    (s14 : (2*c + d + -e) ≠ 0)
    (s15 : (b + -2*c + e) ≠ 0)
    (s16 : (b + -2*c + d) ≠ 0)
    (s17 : (b + -2*c + 2*d + -e) ≠ 0)
    (s18 : (b + -c + -d + -e) ≠ 0)
    (s19 : (b + -c + -d + e) ≠ 0)
    (s20 : (b + -c) ≠ 0)
    (s21 : (b + -c + d + -e) ≠ 0)
    (s22 : (b + -c + d + e) ≠ 0)
    (s23 : (b + -2*d + e) ≠ 0)
    (s24 : (b + -d) ≠ 0)
    (s25 : (b + -e) ≠ 0) :
    ∀ w ∈ nzB13, eval5 a b c d e w ≠ 0 := by
  simp only [nzB13, allCons, allNil, and_true, eval5, Int.zero_mul, Int.one_mul, minusOneTerm, Int.zero_add, Int.add_zero]
  exact ⟨s13,s14,s15,s16,s17,s18,s19,s20,s21,s22,s23,s24,s25⟩

private theorem block26 (a b c d e : Int)
    (s26 : (b) ≠ 0)
    (s27 : (b + e) ≠ 0)
    (s28 : (b + d + -2*e) ≠ 0)
    (s29 : (b + d + -e) ≠ 0)
    (s30 : (b + d) ≠ 0)
    (s31 : (b + 2*d + -e) ≠ 0)
    (s32 : (b + c + -2*d) ≠ 0)
    (s33 : (b + c + -d + -e) ≠ 0)
    (s34 : (b + c + -d) ≠ 0)
    (s35 : (b + c + -d + e) ≠ 0)
    (s36 : (b + c + -2*e) ≠ 0)
    (s37 : (b + c + -e) ≠ 0)
    (s38 : (b + c) ≠ 0) :
    ∀ w ∈ nzB26, eval5 a b c d e w ≠ 0 := by
  simp only [nzB26, allCons, allNil, and_true, eval5, Int.zero_mul, Int.one_mul, minusOneTerm, Int.zero_add, Int.add_zero]
  exact ⟨s26,s27,s28,s29,s30,s31,s32,s33,s34,s35,s36,s37,s38⟩

private theorem block39 (a b c d e : Int)
    (s39 : (b + c + d + -e) ≠ 0)
    (s40 : (b + c + d + e) ≠ 0)
    (s41 : (b + c + 2*d + -2*e) ≠ 0)
    (s42 : (b + 2*c + -d) ≠ 0)
    (s43 : (b + 2*c + -e) ≠ 0)
    (s44 : (b + 2*c + d + -2*e) ≠ 0)
    (s45 : (2*b + -2*c + -d + e) ≠ 0)
    (s46 : (2*b + -c + -2*d + e) ≠ 0)
    (s47 : (2*b + -c + -d) ≠ 0)
    (s48 : (2*b + d + -e) ≠ 0)
    (s49 : (2*b + c + -d) ≠ 0)
    (s50 : (2*b + c + -e) ≠ 0)
    (s51 : (2*b + c + d + -2*e) ≠ 0) :
    ∀ w ∈ nzB39, eval5 a b c d e w ≠ 0 := by
  simp only [nzB39, allCons, allNil, and_true, eval5, Int.zero_mul, Int.one_mul, minusOneTerm, Int.zero_add, Int.add_zero]
  exact ⟨s39,s40,s41,s42,s43,s44,s45,s46,s47,s48,s49,s50,s51⟩

private theorem block52 (a b c d e : Int)
    (s52 : (2*b + 2*c + -d + -e) ≠ 0)
    (s53 : (a + -2*b + -2*c + -d + 2*e) ≠ 0)
    (s54 : (a + -2*b + -2*c + e) ≠ 0)
    (s55 : (a + -2*b + -c + -2*d + 2*e) ≠ 0)
    (s56 : (a + -2*b + -c + -d + e) ≠ 0)
    (s57 : (a + -2*b + d) ≠ 0)
    (s58 : (a + -2*b + 2*d + -e) ≠ 0)
    (s59 : (a + -2*b + c) ≠ 0)
    (s60 : (a + -2*b + c + d + -e) ≠ 0)
    (s61 : (a + -b + -2*c + -2*d + 2*e) ≠ 0)
    (s62 : (a + -b + -2*c + -d + e) ≠ 0)
    (s63 : (a + -b + -c + -2*d + e) ≠ 0)
    (s64 : (a + -b + -c + -d) ≠ 0) :
    ∀ w ∈ nzB52, eval5 a b c d e w ≠ 0 := by
  simp only [nzB52, allCons, allNil, and_true, eval5, Int.zero_mul, Int.one_mul, minusOneTerm, Int.zero_add, Int.add_zero]
  exact ⟨s52,s53,s54,s55,s56,s57,s58,s59,s60,s61,s62,s63,s64⟩

private theorem block65 (a b c d e : Int)
    (s65 : (a + -b + -c + -d + e) ≠ 0)
    (s66 : (a + -b + -c + -d + 2*e) ≠ 0)
    (s67 : (a + -b + -c + -e) ≠ 0)
    (s68 : (a + -b + -c + e) ≠ 0)
    (s69 : (a + -b + -c + d) ≠ 0)
    (s70 : (a + -b + -c + 2*d + -e) ≠ 0)
    (s71 : (a + -b + -d + -e) ≠ 0)
    (s72 : (a + -b + -d + e) ≠ 0)
    (s73 : (a + -b) ≠ 0)
    (s74 : (a + -b + d + -e) ≠ 0)
    (s75 : (a + -b + d + e) ≠ 0)
    (s76 : (a + -b + c + -2*d + e) ≠ 0)
    (s77 : (a + -b + c + -d) ≠ 0) :
    ∀ w ∈ nzB65, eval5 a b c d e w ≠ 0 := by
  simp only [nzB65, allCons, allNil, and_true, eval5, Int.zero_mul, Int.one_mul, minusOneTerm, Int.zero_add, Int.add_zero]
  exact ⟨s65,s66,s67,s68,s69,s70,s71,s72,s73,s74,s75,s76,s77⟩

private theorem block78 (a b c d e : Int)
    (s78 : (a + -b + c + -e) ≠ 0)
    (s79 : (a + -b + c + e) ≠ 0)
    (s80 : (a + -b + c + d + -2*e) ≠ 0)
    (s81 : (a + -b + c + d + -e) ≠ 0)
    (s82 : (a + -b + c + d) ≠ 0)
    (s83 : (a + -b + c + 2*d + -e) ≠ 0)
    (s84 : (a + -b + 2*c + d + -e) ≠ 0)
    (s85 : (a + -b + 2*c + 2*d + -2*e) ≠ 0)
    (s86 : (a + -2*c + e) ≠ 0)
    (s87 : (a + -2*c + d) ≠ 0)
    (s88 : (a + -2*c + 2*d + -e) ≠ 0)
    (s89 : (a + -c + -d + -e) ≠ 0)
    (s90 : (a + -c + -d + e) ≠ 0) :
    ∀ w ∈ nzB78, eval5 a b c d e w ≠ 0 := by
  simp only [nzB78, allCons, allNil, and_true, eval5, Int.zero_mul, Int.one_mul, minusOneTerm, Int.zero_add, Int.add_zero]
  exact ⟨s78,s79,s80,s81,s82,s83,s84,s85,s86,s87,s88,s89,s90⟩

private theorem block91 (a b c d e : Int)
    (s91 : (a + -c) ≠ 0)
    (s92 : (a + -c + d + -e) ≠ 0)
    (s93 : (a + -c + d + e) ≠ 0)
    (s94 : (a + -2*d + e) ≠ 0)
    (s95 : (a + -d) ≠ 0)
    (s96 : (a + -e) ≠ 0)
    (s97 : (a) ≠ 0)
    (s98 : (a + e) ≠ 0)
    (s99 : (a + d + -2*e) ≠ 0)
    (s100 : (a + d + -e) ≠ 0)
    (s101 : (a + d) ≠ 0)
    (s102 : (a + 2*d + -e) ≠ 0)
    (s103 : (a + c + -2*d) ≠ 0) :
    ∀ w ∈ nzB91, eval5 a b c d e w ≠ 0 := by
  simp only [nzB91, allCons, allNil, and_true, eval5, Int.zero_mul, Int.one_mul, minusOneTerm, Int.zero_add, Int.add_zero]
  exact ⟨s91,s92,s93,s94,s95,s96,s97,s98,s99,s100,s101,s102,s103⟩

private theorem block104 (a b c d e : Int)
    (s104 : (a + c + -d + -e) ≠ 0)
    (s105 : (a + c + -d) ≠ 0)
    (s106 : (a + c + -d + e) ≠ 0)
    (s107 : (a + c + -2*e) ≠ 0)
    (s108 : (a + c + -e) ≠ 0)
    (s109 : (a + c) ≠ 0)
    (s110 : (a + c + d + -e) ≠ 0)
    (s111 : (a + c + d + e) ≠ 0)
    (s112 : (a + c + 2*d + -2*e) ≠ 0)
    (s113 : (a + 2*c + -d) ≠ 0)
    (s114 : (a + 2*c + -e) ≠ 0)
    (s115 : (a + 2*c + d + -2*e) ≠ 0)
    (s116 : (a + b + -2*c + -d + e) ≠ 0) :
    ∀ w ∈ nzB104, eval5 a b c d e w ≠ 0 := by
  simp only [nzB104, allCons, allNil, and_true, eval5, Int.zero_mul, Int.one_mul, minusOneTerm, Int.zero_add, Int.add_zero]
  exact ⟨s104,s105,s106,s107,s108,s109,s110,s111,s112,s113,s114,s115,s116⟩

private theorem block117 (a b c d e : Int)
    (s117 : (a + b + -2*c) ≠ 0)
    (s118 : (a + b + -2*c + d + -e) ≠ 0)
    (s119 : (a + b + -c + -2*d + e) ≠ 0)
    (s120 : (a + b + -c + -d) ≠ 0)
    (s121 : (a + b + -c + -e) ≠ 0)
    (s122 : (a + b + -c) ≠ 0)
    (s123 : (a + b + -c + e) ≠ 0)
    (s124 : (a + b + -c + d + -2*e) ≠ 0)
    (s125 : (a + b + -c + d + -e) ≠ 0)
    (s126 : (a + b + -c + d) ≠ 0)
    (s127 : (a + b + -c + 2*d + -e) ≠ 0)
    (s128 : (a + b + -2*d) ≠ 0)
    (s129 : (a + b + -d + -e) ≠ 0) :
    ∀ w ∈ nzB117, eval5 a b c d e w ≠ 0 := by
  simp only [nzB117, allCons, allNil, and_true, eval5, Int.zero_mul, Int.one_mul, minusOneTerm, Int.zero_add, Int.add_zero]
  exact ⟨s117,s118,s119,s120,s121,s122,s123,s124,s125,s126,s127,s128,s129⟩

private theorem block130 (a b c d e : Int)
    (s130 : (a + b + -d) ≠ 0)
    (s131 : (a + b + -d + e) ≠ 0)
    (s132 : (a + b + -2*e) ≠ 0)
    (s133 : (a + b + -e) ≠ 0)
    (s134 : (a + b) ≠ 0)
    (s135 : (a + b + d + -e) ≠ 0)
    (s136 : (a + b + d + e) ≠ 0)
    (s137 : (a + b + 2*d + -2*e) ≠ 0)
    (s138 : (a + b + c + -2*d + -e) ≠ 0)
    (s139 : (a + b + c + -d + -2*e) ≠ 0)
    (s140 : (a + b + c + -d + -e) ≠ 0)
    (s141 : (a + b + c + -d) ≠ 0)
    (s142 : (a + b + c + -e) ≠ 0) :
    ∀ w ∈ nzB130, eval5 a b c d e w ≠ 0 := by
  simp only [nzB130, allCons, allNil, and_true, eval5, Int.zero_mul, Int.one_mul, minusOneTerm, Int.zero_add, Int.add_zero]
  exact ⟨s130,s131,s132,s133,s134,s135,s136,s137,s138,s139,s140,s141,s142⟩

private theorem block143 (a b c d e : Int)
    (s143 : (a + b + c + e) ≠ 0)
    (s144 : (a + b + c + d + -2*e) ≠ 0)
    (s145 : (a + b + c + d) ≠ 0)
    (s146 : (a + b + 2*c + -2*d) ≠ 0)
    (s147 : (a + b + 2*c + -d + -e) ≠ 0)
    (s148 : (a + b + 2*c + -2*e) ≠ 0)
    (s149 : (a + 2*b + -c) ≠ 0)
    (s150 : (a + 2*b + -c + d + -e) ≠ 0)
    (s151 : (a + 2*b + -c + 2*d + -2*e) ≠ 0)
    (s152 : (a + 2*b + -d) ≠ 0)
    (s153 : (a + 2*b + -e) ≠ 0)
    (s154 : (a + 2*b + d + -2*e) ≠ 0)
    (s155 : (a + 2*b + c + -2*d) ≠ 0) :
    ∀ w ∈ nzB143, eval5 a b c d e w ≠ 0 := by
  simp only [nzB143, allCons, allNil, and_true, eval5, Int.zero_mul, Int.one_mul, minusOneTerm, Int.zero_add, Int.add_zero]
  exact ⟨s143,s144,s145,s146,s147,s148,s149,s150,s151,s152,s153,s154,s155⟩

private theorem block156 (a b c d e : Int)
    (s156 : (a + 2*b + c + -d + -e) ≠ 0)
    (s157 : (a + 2*b + c + -2*e) ≠ 0)
    (s158 : (a + 2*b + 2*c + -2*d + -e) ≠ 0)
    (s159 : (a + 2*b + 2*c + -d + -2*e) ≠ 0)
    (s160 : (2*a + -b + -c + -d + e) ≠ 0)
    (s161 : (2*a + -b + -c) ≠ 0)
    (s162 : (2*a + -b + -2*d + e) ≠ 0)
    (s163 : (2*a + -b + -d) ≠ 0)
    (s164 : (2*a + -b + c + d + -e) ≠ 0)
    (s165 : (2*a + -b + c + 2*d + -2*e) ≠ 0)
    (s166 : (2*a + -b + 2*c + -e) ≠ 0)
    (s167 : (2*a + -b + 2*c + d + -2*e) ≠ 0)
    (s168 : (2*a + -2*c + -d + e) ≠ 0) :
    ∀ w ∈ nzB156, eval5 a b c d e w ≠ 0 := by
  simp only [nzB156, allCons, allNil, and_true, eval5, Int.zero_mul, Int.one_mul, minusOneTerm, Int.zero_add, Int.add_zero]
  exact ⟨s156,s157,s158,s159,s160,s161,s162,s163,s164,s165,s166,s167,s168⟩

private theorem block169 (a b c d e : Int)
    (s169 : (2*a + -c + -2*d + e) ≠ 0)
    (s170 : (2*a + -c + -d) ≠ 0)
    (s171 : (2*a + d + -e) ≠ 0)
    (s172 : (2*a + c + -d) ≠ 0)
    (s173 : (2*a + c + -e) ≠ 0)
    (s174 : (2*a + c + d + -2*e) ≠ 0)
    (s175 : (2*a + 2*c + -d + -e) ≠ 0)
    (s176 : (2*a + b + -c) ≠ 0)
    (s177 : (2*a + b + -c + d + -e) ≠ 0)
    (s178 : (2*a + b + -c + 2*d + -2*e) ≠ 0)
    (s179 : (2*a + b + -d) ≠ 0)
    (s180 : (2*a + b + -e) ≠ 0)
    (s181 : (2*a + b + d + -2*e) ≠ 0) :
    ∀ w ∈ nzB169, eval5 a b c d e w ≠ 0 := by
  simp only [nzB169, allCons, allNil, and_true, eval5, Int.zero_mul, Int.one_mul, minusOneTerm, Int.zero_add, Int.add_zero]
  exact ⟨s169,s170,s171,s172,s173,s174,s175,s176,s177,s178,s179,s180,s181⟩

private theorem block182 (a b c d e : Int)
    (s182 : (2*a + b + c + -2*d) ≠ 0)
    (s183 : (2*a + b + c + -d + -e) ≠ 0)
    (s184 : (2*a + b + c + -2*e) ≠ 0)
    (s185 : (2*a + b + 2*c + -2*d + -e) ≠ 0)
    (s186 : (2*a + b + 2*c + -d + -2*e) ≠ 0)
    (s187 : (2*a + 2*b + -2*c + d + -e) ≠ 0)
    (s188 : (2*a + 2*b + -c + -d) ≠ 0)
    (s189 : (2*a + 2*b + -c + -e) ≠ 0)
    (s190 : (2*a + 2*b + -c + d + -2*e) ≠ 0)
    (s191 : (2*a + 2*b + -d + -e) ≠ 0)
    (s192 : (2*a + 2*b + c + -2*d + -e) ≠ 0)
    (s193 : (2*a + 2*b + c + -d + -2*e) ≠ 0) :
    ∀ w ∈ nzB182, eval5 a b c d e w ≠ 0 := by
  simp only [nzB182, allCons, allNil, and_true, eval5, Int.zero_mul, Int.one_mul, minusOneTerm, Int.zero_add, Int.add_zero]
  exact ⟨s182,s183,s184,s185,s186,s187,s188,s189,s190,s191,s192,s193⟩

private theorem nzList_sound (a b c d e : Int)
    (h0 : 0<a) (h1 : a<b) (h2 : b<c) (h3 : c<d) (h4 : d<e)
    (hNZ : ∀ x ∈ ([(a), (b), (c), (d), (e), (a + b + -c), (a + b + -d), (a + b + -e), (a + c + -d), (a + c + -e), (a + d + -e), (b + c + -d), (b + c + -e), (b + d + -e), (c + d + -e), (a + -b + -c + -d + e), (-a + b + -c + -d + e), (-a + -b + c + -d + e), (-a + -b + -c + d + e)] : List Int), x ≠ 0)
    (hPair : ∀ i j : Nat, i < j → j < 19 → ([(a), (b), (c), (d), (e), (a + b + -c), (a + b + -d), (a + b + -e), (a + c + -d), (a + c + -e), (a + d + -e), (b + c + -d), (b + c + -e), (b + d + -e), (c + d + -e), (a + -b + -c + -d + e), (-a + b + -c + -d + e), (-a + -b + c + -d + e), (-a + -b + -c + d + e)] : List Int).getD i 0 ≠ ([(a), (b), (c), (d), (e), (a + b + -c), (a + b + -d), (a + b + -e), (a + c + -d), (a + c + -e), (a + d + -e), (b + c + -d), (b + c + -e), (b + d + -e), (c + d + -e), (a + -b + -c + -d + e), (-a + b + -c + -d + e), (-a + -b + c + -d + e), (-a + -b + -c + d + e)] : List Int).getD j 0 ∧ ([(a), (b), (c), (d), (e), (a + b + -c), (a + b + -d), (a + b + -e), (a + c + -d), (a + c + -e), (a + d + -e), (b + c + -d), (b + c + -e), (b + d + -e), (c + d + -e), (a + -b + -c + -d + e), (-a + b + -c + -d + e), (-a + -b + c + -d + e), (-a + -b + -c + d + e)] : List Int).getD i 0 ≠ -([(a), (b), (c), (d), (e), (a + b + -c), (a + b + -d), (a + b + -e), (a + c + -d), (a + c + -e), (a + d + -e), (b + c + -d), (b + c + -e), (b + d + -e), (c + d + -e), (a + -b + -c + -d + e), (-a + b + -c + -d + e), (-a + -b + c + -d + e), (-a + -b + -c + d + e)] : List Int).getD j 0)
    (hBase : ∀ k1 k2 k3 k4 k5 : Int, (k1=-1 ∨ k1=0 ∨ k1=1) → (k2=-1 ∨ k2=0 ∨ k2=1) → (k3=-1 ∨ k3=0 ∨ k3=1) → (k4=-1 ∨ k4=0 ∨ k4=1) → (k5=-1 ∨ k5=0 ∨ k5=1) → (k1+k2+k3+k4+k5)%2=0 → (k1≠0 ∨ k2≠0 ∨ k3≠0 ∨ k4≠0 ∨ k5≠0) → k1*a+k2*b+k3*c+k4*d+k5*e≠0)
    (hBound : ∀ i : Nat, 5 ≤ i → i < 19 → -([0, 0, 0, 0, 0, a, a, a, a, a, a, b, b, b, c, a, a, a, a] : List Int).getD i 0 < ([(a), (b), (c), (d), (e), (a + b + -c), (a + b + -d), (a + b + -e), (a + c + -d), (a + c + -e), (a + d + -e), (b + c + -d), (b + c + -e), (b + d + -e), (c + d + -e), (a + -b + -c + -d + e), (-a + b + -c + -d + e), (-a + -b + c + -d + e), (-a + -b + -c + d + e)] : List Int).getD i 0 ∧ ([(a), (b), (c), (d), (e), (a + b + -c), (a + b + -d), (a + b + -e), (a + c + -d), (a + c + -e), (a + d + -e), (b + c + -d), (b + c + -e), (b + d + -e), (c + d + -e), (a + -b + -c + -d + e), (-a + b + -c + -d + e), (-a + -b + c + -d + e), (-a + -b + -c + d + e)] : List Int).getD i 0 < ([0, 0, 0, 0, 0, a, a, a, a, a, a, b, b, b, c, a, a, a, a] : List Int).getD i 0) :
    ∀ w ∈ nzList, eval5 a b c d e w ≠ 0 := by
  rcases odd19_envelope_structural a b c d e h0 h1 h2 h3 h4 hNZ hPair hBase hBound with ⟨s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19, s20, s21, s22, s23, s24, s25, s26, s27, s28, s29, s30, s31, s32, s33, s34, s35, s36, s37, s38, s39, s40, s41, s42, s43, s44, s45, s46, s47, s48, s49, s50, s51, s52, s53, s54, s55, s56, s57, s58, s59, s60, s61, s62, s63, s64, s65, s66, s67, s68, s69, s70, s71, s72, s73, s74, s75, s76, s77, s78, s79, s80, s81, s82, s83, s84, s85, s86, s87, s88, s89, s90, s91, s92, s93, s94, s95, s96, s97, s98, s99, s100, s101, s102, s103, s104, s105, s106, s107, s108, s109, s110, s111, s112, s113, s114, s115, s116, s117, s118, s119, s120, s121, s122, s123, s124, s125, s126, s127, s128, s129, s130, s131, s132, s133, s134, s135, s136, s137, s138, s139, s140, s141, s142, s143, s144, s145, s146, s147, s148, s149, s150, s151, s152, s153, s154, s155, s156, s157, s158, s159, s160, s161, s162, s163, s164, s165, s166, s167, s168, s169, s170, s171, s172, s173, s174, s175, s176, s177, s178, s179, s180, s181, s182, s183, s184, s185, s186, s187, s188, s189, s190, s191, s192, s193, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _⟩
  intro w hw
  simp only [nzList, List.mem_append] at hw
  rcases hw with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h
  · exact block0 a b c d e s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 s12 w h
  · exact block13 a b c d e s13 s14 s15 s16 s17 s18 s19 s20 s21 s22 s23 s24 s25 w h
  · exact block26 a b c d e s26 s27 s28 s29 s30 s31 s32 s33 s34 s35 s36 s37 s38 w h
  · exact block39 a b c d e s39 s40 s41 s42 s43 s44 s45 s46 s47 s48 s49 s50 s51 w h
  · exact block52 a b c d e s52 s53 s54 s55 s56 s57 s58 s59 s60 s61 s62 s63 s64 w h
  · exact block65 a b c d e s65 s66 s67 s68 s69 s70 s71 s72 s73 s74 s75 s76 s77 w h
  · exact block78 a b c d e s78 s79 s80 s81 s82 s83 s84 s85 s86 s87 s88 s89 s90 w h
  · exact block91 a b c d e s91 s92 s93 s94 s95 s96 s97 s98 s99 s100 s101 s102 s103 w h
  · exact block104 a b c d e s104 s105 s106 s107 s108 s109 s110 s111 s112 s113 s114 s115 s116 w h
  · exact block117 a b c d e s117 s118 s119 s120 s121 s122 s123 s124 s125 s126 s127 s128 s129 w h
  · exact block130 a b c d e s130 s131 s132 s133 s134 s135 s136 s137 s138 s139 s140 s141 s142 w h
  · exact block143 a b c d e s143 s144 s145 s146 s147 s148 s149 s150 s151 s152 s153 s154 s155 w h
  · exact block156 a b c d e s156 s157 s158 s159 s160 s161 s162 s163 s164 s165 s166 s167 s168 w h
  · exact block169 a b c d e s169 s170 s171 s172 s173 s174 s175 s176 s177 s178 s179 s180 s181 w h
  · exact block182 a b c d e s182 s183 s184 s185 s186 s187 s188 s189 s190 s191 s192 s193 w h

def cList_0 : List V5 := [⟨0,1,-1,-2,2⟩,⟨0,2,1,-2,1⟩,⟨1,-2,-1,2,0⟩,⟨1,-2,1,2,-2⟩,⟨1,0,-1,-2,2⟩,⟨1,1,1,-2,1⟩,⟨1,2,-1,-2,2⟩,⟨1,2,-1,-1,1⟩,⟨1,2,0,-2,1⟩,⟨2,1,-1,-1,1⟩,⟨2,1,1,1,-1⟩,⟨2,2,1,-1,0⟩,⟨2,2,1,0,-1⟩,⟨3,0,-1,0,0⟩,⟨3,0,0,0,-1⟩,⟨3,0,1,0,-2⟩,⟨3,1,-1,0,-1⟩,⟨3,1,0,0,-2⟩,⟨3,1,1,0,-1⟩,⟨3,2,-1,0,-2⟩,⟨3,2,-1,0,0⟩,⟨3,2,0,0,-1⟩,⟨3,2,1,0,-2⟩]
def wList_0 : List Nat := [1023,1180,1129,1099,1101,1131,1176,100,1006,1032,1184,1120,1092,1110,1141,1,1,1008,1,1,1106,1082,1124,1,1173,1004,1020,1046,1189,1104,1080,1126,107,1097,1001,1025,1024,1133,1095,1074,1135,1152,1096,1002,1027,1,1134,1090,1069,1144,1156,1,1012,1038,101,112,1089,1,1145,1,1,1,1067,1,1,1049,1039,1,1170,1157,102,1068,104,113,1,1030,1,1,1153,1058,1073,1094,114,1,1028,1,1,1149,103,1078,1103,115,1047,1021,1164,1172,1,1,1079,1,1,1035,1011,1,1,1142,1070,1091,1119,116,1033,1009,1,109,1134,1,1096,1128,117,1024,1001,1171,1179,1132,1,1098,1,1,1019,1005,1174,1183,1121,1083,1109,105,118,1018,1,1,1,1109,1,1121,1,119,1005,1019,1177,1188,1107,1,1123,106,120,1001,1024,1181,1191,1096,1102,1134,108,121,1003,1,1,1,1091,1112,1142,1155,122,1011,1035,110,111,1,1,1143,1,1]
def cList_1 : List V5 := [⟨0,1,2,-2,1⟩,⟨1,-1,-2,2,0⟩,⟨1,-1,0,-2,2⟩,⟨1,0,2,-2,1⟩,⟨1,1,1,-2,1⟩,⟨2,-1,2,-1,0⟩,⟨2,1,1,1,-1⟩,⟨2,1,2,-1,0⟩,⟨2,1,2,0,-1⟩,⟨3,-1,0,0,0⟩,⟨3,-1,1,0,-1⟩,⟨3,-1,2,0,-2⟩,⟨3,0,0,0,-1⟩,⟨3,0,1,0,-2⟩,⟨3,0,2,0,-1⟩,⟨3,1,0,0,-2⟩,⟨3,1,1,0,-1⟩,⟨3,1,2,0,-2⟩]
def wList_1 : List Nat := [1004,1173,1104,1099,1101,1106,1097,1001,1006,1005,1108,1095,1092,1110,1113,1096,1002,1008,1,1109,1,1082,1124,1129,1166,1017,1020,1023,1180,1,1080,1126,1131,1,1,1025,1032,1184,1077,1074,1135,1141,1,1,1027,1,1,1072,1069,1144,1147,1,1031,1038,100,108,1071,1,1145,1,1,1,1067,1,1,1042,1039,1,1163,1148,101,1068,102,109,1035,1030,1,1,1142,1070,1073,1076,110,1033,1028,1,1,1134,1,1078,1,111,1024,1021,1164,105,1132,1,1079,1,1,1,1011,1,1,1114,1088,1091,1094,112,1013,1009,1,1,1109,1,1096,1103,113,1005,1001,1171,1172,1107,1,1098,1,1,1001,1005,1174,1175,1096,1102,1109,103,114,1003,1,1,1,1,1,1121,1128,115,1016,1019,1177,1179,1,1,1123,1,1,1021,1024,1181,1183,1078,1127,1134,104,116,1022,1,1,1,1073,1137,1142,1146,117,1030,1035,106,107,1,1,1143,1,1]
def cList_2 : List V5 := [⟨0,0,3,0,-1⟩,⟨0,1,-3,0,2⟩,⟨0,1,-2,-1,2⟩,⟨0,1,-1,-2,2⟩,⟨0,1,3,0,-2⟩,⟨1,-1,0,-2,2⟩,⟨1,-1,3,0,-1⟩,⟨1,0,-2,-1,2⟩,⟨1,0,-1,-2,2⟩,⟨1,0,3,0,-2⟩,⟨1,1,1,-2,1⟩,⟨1,1,2,1,-1⟩,⟨1,1,3,0,-1⟩,⟨2,-1,-1,-2,2⟩,⟨2,-1,2,-1,0⟩,⟨2,-1,3,0,-2⟩,⟨2,0,1,-2,1⟩,⟨2,0,3,0,-1⟩,⟨2,1,-1,-2,2⟩,⟨2,1,0,-2,1⟩,⟨2,1,2,-1,0⟩,⟨2,1,2,0,-1⟩,⟨2,1,3,0,-2⟩]
def wList_2 : List Nat := [1094,1114,1104,1009,1011,1106,1109,108,1006,1103,109,1095,1001,1014,1113,1107,1,1008,1,1,1,1,1028,1129,106,1076,1020,1119,1142,1,102,1030,1131,1,105,1025,1128,1148,1077,1019,1039,1141,1,1,1027,1,1,1072,1024,1044,1147,1078,1063,1038,110,112,1071,1,1,1,1,1,1067,1,1,1042,1062,1074,1163,104,1032,1068,113,1,1035,1064,1080,1,1043,1023,1073,1162,1166,1033,1066,1082,1,1038,103,1078,1,115,1024,1072,1084,114,1036,1,1079,1,1,1,1,1099,1,100,1004,1091,1169,1173,1013,107,1101,1,1007,1001,1096,1095,1108,1005,1090,1110,1172,1006,1002,1098,1,1109,1001,1095,1115,1175,1006,1012,1109,116,117,1003,1,1,1,1,1,1121,1,1184,1016,1116,1135,1179,101,1,1123,118,1,1021,1120,1144,1183,1015,1031,1134,119,121,1022,1,1145,1,1020,1041,1142,1182,122,1030,1131,111,120,1,1,1143,1,1]
def cList_3 : List V5 := [⟨0,0,3,0,-1⟩,⟨0,1,-2,-1,2⟩,⟨0,1,-1,-2,2⟩,⟨0,1,3,0,-2⟩,⟨0,2,1,-2,1⟩,⟨0,2,3,0,-1⟩,⟨1,-2,-3,0,2⟩,⟨1,-2,-2,1,0⟩,⟨1,-2,-1,0,2⟩,⟨1,-2,-1,1,1⟩,⟨1,-2,-1,2,0⟩,⟨1,-2,1,2,-2⟩,⟨1,-1,-3,0,1⟩,⟨1,-1,-2,0,2⟩,⟨1,-1,-2,1,1⟩,⟨1,0,-3,0,2⟩,⟨1,0,-2,-1,2⟩,⟨1,0,-1,-2,2⟩,⟨1,0,3,0,-2⟩,⟨1,1,1,-2,1⟩,⟨1,1,2,1,-1⟩,⟨1,1,3,0,-1⟩,⟨1,2,-1,-2,2⟩,⟨1,2,0,-2,1⟩,⟨1,2,2,-1,0⟩,⟨1,2,2,0,-1⟩,⟨1,2,3,0,-2⟩]
def wList_3 : List Nat := [1023,1043,1033,1009,1011,1035,1038,102,1006,1032,103,1024,1001,1014,1042,1036,1,1008,1,1,1,1,1028,1,100,1004,1020,1046,1050,1013,101,1030,1,1007,1001,1025,1024,1037,1005,1019,1039,1049,1006,1002,1027,1,1038,1001,1024,1044,1052,1006,1012,1038,104,105,1003,1,1,1,1,1,1067,1,1107,107,1062,1074,1095,106,110,1068,117,1109,1,1064,1080,1104,1054,1058,1073,1094,1114,109,1066,1082,1106,1,111,1078,1103,118,1057,1072,1084,1113,108,1,1079,1,1,1,1,1099,1129,112,1070,1091,1119,1142,114,116,1101,1131,1,1,1096,1128,1148,1069,1090,1110,1141,113,1,1098,1,1,1074,1095,1115,1147,1068,1083,1109,119,121,1075,1,1,1,1,1,1121,1,1157,1087,1116,1135,1152,115,1,1123,122,1,1092,1120,1144,1156,1086,1102,1134,123,125,1093,1,1145,1,1091,1112,1142,1155,126,1101,1131,120,124,1,1,1143,1,1]
def cList_4 : List V5 := [⟨1,-2,2,-2,1⟩,⟨1,-2,2,-1,0⟩,⟨1,-2,2,0,-1⟩,⟨1,0,2,-2,1⟩,⟨1,1,1,-2,1⟩,⟨1,2,-2,0,1⟩,⟨1,2,-2,1,0⟩,⟨1,2,-2,2,-1⟩,⟨1,2,-1,-1,1⟩,⟨1,2,0,-2,1⟩,⟨2,0,1,-2,1⟩,⟨2,1,-1,-1,1⟩,⟨2,1,0,-2,1⟩,⟨3,0,0,-2,1⟩,⟨3,0,0,-1,0⟩,⟨3,0,0,0,-1⟩,⟨3,1,0,-2,0⟩,⟨3,1,0,-1,-1⟩,⟨3,2,0,-2,-1⟩,⟨3,2,0,-2,1⟩,⟨3,2,0,-1,0⟩,⟨3,2,0,0,-1⟩]
def wList_4 : List Nat := [1016,1179,1121,1104,1106,1123,112,1015,1001,1017,1180,1120,1103,1109,1126,1,1,1003,1,1,1093,1079,1138,1,1097,1005,1024,1020,1130,1092,1078,104,108,1,1013,1025,1,1191,1091,1077,1141,1149,1,1,1027,1,1,1090,1076,1142,1150,1095,1007,1030,1,1134,1089,1,1143,1,1,1,1071,1,1,1,1038,1,1170,1153,100,1072,1086,113,1,1035,1,1,1152,101,1073,1087,114,1,1033,1,1,109,102,1074,1088,115,1047,1032,1,1,1,1,1075,1,1,1022,1008,1,1,1134,1,1095,1117,116,1021,1006,110,111,1131,1,1096,1118,117,1020,1005,1172,1176,1129,1,1098,1,1,1019,1004,1173,1177,1128,1,1101,1,1,1018,1,1,1,1098,1,1129,1,118,1005,1020,1182,1188,1096,103,1131,105,119,1006,1021,1183,1189,1095,1113,1134,106,120,1008,1022,1,1,1094,1114,1135,107,121,1011,1,1,1,1,1,1136,1,1]
def cList_5 : List V5 := [⟨0,1,-2,-1,2⟩,⟨1,-2,2,-1,0⟩,⟨1,-2,2,0,-1⟩,⟨1,-2,2,1,-2⟩,⟨1,0,-2,-1,2⟩,⟨1,2,-2,-1,2⟩,⟨1,2,-2,0,1⟩,⟨1,2,-2,1,0⟩,⟨1,2,-1,-1,1⟩,⟨2,1,-1,-1,1⟩,⟨2,1,1,1,-1⟩,⟨2,2,0,1,-1⟩,⟨3,0,0,-1,0⟩,⟨3,0,0,0,-1⟩,⟨3,0,0,1,-2⟩,⟨3,1,0,-1,-1⟩,⟨3,1,0,0,-2⟩,⟨3,1,0,1,-1⟩,⟨3,2,0,-1,-2⟩,⟨3,2,0,-1,0⟩,⟨3,2,0,0,-1⟩,⟨3,2,0,1,-2⟩]
def wList_5 : List Nat := [1015,1180,1121,1107,1109,1123,1179,100,1001,1016,1181,1120,1104,1110,1126,1,1,1003,1,1,1093,1082,1139,1,1171,1013,1024,1045,1191,1092,1080,1141,108,1097,1006,1025,1020,1133,1091,1078,1142,1149,1096,1007,1027,1,1134,1090,1077,1144,1150,1,1014,1030,1,111,1089,1,1145,1,1,1,1071,1,1,1,1039,1,1170,1154,101,1072,104,112,1,1038,1,1,1153,102,1073,1086,113,1,1036,1,1,1152,103,1074,1087,114,1047,1033,1164,1,1,1,1075,1,1,1022,1011,1,1,1135,1,1095,1116,115,1021,1009,1172,109,1134,1,1096,1117,116,1020,1006,1173,1176,1132,1,1098,1,1,1019,1005,1174,1177,1129,1084,1101,1,117,1018,1,1,1,1101,1,1129,1,118,1005,1019,1183,1188,1099,1113,1131,105,119,1006,1020,1184,1189,1096,1114,1134,106,120,1008,1,1,1,1095,1115,1135,107,121,1011,1022,110,1,1,1,1136,1,1]
def cList_6 : List V5 := [⟨0,1,2,-2,1⟩,⟨0,2,1,-2,1⟩,⟨0,3,0,-2,1⟩,⟨0,3,0,-1,0⟩,⟨0,3,0,0,-1⟩,⟨1,-2,-1,1,1⟩,⟨1,-2,-1,2,0⟩,⟨1,-1,-2,1,1⟩,⟨1,-1,-2,2,0⟩,⟨1,1,1,-2,1⟩,⟨1,2,-1,-1,1⟩,⟨1,2,0,-2,1⟩,⟨1,3,0,-2,0⟩,⟨1,3,0,-1,-1⟩,⟨2,-1,-2,0,1⟩,⟨2,-1,-2,1,0⟩,⟨2,-1,-2,2,-1⟩,⟨2,1,-2,0,1⟩,⟨2,1,-2,1,0⟩,⟨2,1,-2,2,-1⟩,⟨2,1,-1,-1,1⟩,⟨2,1,0,-2,1⟩,⟨2,3,0,-2,-1⟩,⟨2,3,0,-2,1⟩,⟨2,3,0,-1,0⟩,⟨2,3,0,0,-1⟩]
def wList_6 : List Nat := [1087,1152,1121,1033,1035,1123,111,1086,1001,1088,1153,1120,1032,1038,1126,1,1,1003,1,1,1093,1008,1,1,1134,108,1024,1117,112,1092,1006,101,110,1131,107,1025,1118,113,1091,1005,1049,1149,1129,1,1027,1,1,1090,1004,1050,1150,1128,1,1030,1,1,1089,1,1,1,1,1,1071,1,1,1,1,1103,1170,104,1017,1072,114,121,1,1,1104,1,103,1016,1073,115,1179,1,105,1106,1,102,1015,1074,116,1180,1047,106,1109,1,1,1,1075,1,1,1022,1067,1138,1,1026,1005,1095,1091,1130,1021,1068,109,120,1,1013,1096,1,1191,1020,1069,1141,1176,1,1,1098,1,1,1019,1070,1142,1177,1024,1007,1101,1,1134,1018,1,1143,1,1027,1,1129,1,122,1005,1091,1155,1188,1025,100,1131,117,123,1006,1092,1156,1189,1024,1042,1134,118,124,1008,1093,1,1,1023,1043,1135,119,125,1011,1,1,1,1,1,1136,1,1]
def cList_7 : List V5 := [⟨0,1,-2,-1,2⟩,⟨0,3,0,-1,0⟩,⟨0,3,0,0,-1⟩,⟨0,3,0,1,-2⟩,⟨1,-2,-1,0,2⟩,⟨1,-2,-1,1,1⟩,⟨1,-1,-2,0,2⟩,⟨1,-1,-2,1,1⟩,⟨1,0,-2,-1,2⟩,⟨1,2,-1,-1,1⟩,⟨1,2,1,1,-1⟩,⟨1,3,0,-1,-1⟩,⟨1,3,0,0,-2⟩,⟨1,3,0,1,-1⟩,⟨2,-1,-2,-1,2⟩,⟨2,-1,-2,0,1⟩,⟨2,-1,-2,1,0⟩,⟨2,1,-2,-1,2⟩,⟨2,1,-2,0,1⟩,⟨2,1,-2,1,0⟩,⟨2,1,-1,-1,1⟩,⟨2,2,0,1,-1⟩,⟨2,3,0,-1,-2⟩,⟨2,3,0,-1,0⟩,⟨2,3,0,0,-1⟩,⟨2,3,0,1,-2⟩]
def wList_7 : List Nat := [1086,1153,1121,1036,1038,1123,1152,108,1001,1087,1154,1120,1033,1039,1126,1,1,1003,1,1,1093,1011,1,1,1135,107,1024,1116,111,1092,1009,1049,109,1134,106,1025,1117,112,1091,1006,1050,1149,1132,1,1027,1,1,1090,1005,1051,1150,1129,1062,1030,1,113,1089,1,1,1,1,1,1071,1,1,1,1056,1104,1170,103,1016,1072,114,1179,1,1,1107,1,102,1015,1073,115,1180,1,104,1109,1,101,100,1074,116,1181,1047,105,1110,1,1,1,1075,1,1,1022,1064,1139,1,1048,1013,1095,1168,1191,1021,1066,1141,120,1026,1006,1096,1091,1133,1020,1068,1142,1176,1025,1007,1098,1,1134,1019,1069,1144,1177,1,1014,1101,1,121,1018,1,1145,1,1030,1,1129,1,122,1005,1090,1156,1188,1028,1042,1131,117,123,1006,1091,1157,1189,1025,1043,1134,118,124,1008,1,1,1,1024,1044,1135,119,125,1011,1093,110,1,1,1,1136,1,1]
def cList_8 : List V5 := [⟨0,0,0,3,-1⟩,⟨0,1,-2,-1,2⟩,⟨0,1,-1,-2,2⟩,⟨0,1,0,-3,2⟩,⟨0,1,0,3,-2⟩,⟨1,-1,0,-3,1⟩,⟨1,-1,0,-2,2⟩,⟨1,0,-1,-2,2⟩,⟨1,0,0,-3,2⟩,⟨1,1,0,-3,1⟩,⟨1,1,1,-2,1⟩,⟨1,1,1,2,-1⟩,⟨1,1,2,1,-1⟩,⟨2,-1,0,-3,2⟩,⟨2,-1,2,-1,0⟩,⟨2,0,0,-3,1⟩,⟨2,0,1,-2,1⟩,⟨2,0,2,1,-1⟩,⟨2,1,0,-3,2⟩,⟨2,1,0,-2,1⟩,⟨2,1,2,-1,0⟩,⟨2,1,2,0,-1⟩,⟨2,1,2,1,-2⟩]
def wList_8 : List Nat := [1094,1114,1104,1009,1011,1106,1113,108,1001,1095,1115,1103,1006,1012,1109,1,1,1003,1,1,1079,1,1036,1138,1084,1072,1024,109,1147,1078,102,1038,110,1,106,1025,1128,1148,1077,1019,1039,1141,1,1,1027,1,1,1076,1020,1041,1142,1,105,1030,1131,112,1,1,1,1143,1,1,1071,1,1,1038,1063,1078,1,1044,1024,1072,113,114,1035,1064,1080,1,1043,1023,1073,1162,1166,1033,1066,1082,1,1042,103,1074,1163,1167,1032,1068,1083,1,1,1,1075,1,1,1008,1,1107,1,1014,1001,1095,115,1175,1006,107,1109,116,1007,1001,1096,1095,1108,1005,1090,1110,1172,1006,1002,1098,1,1109,1004,1091,1112,1173,1013,100,1101,1,117,1,1,1,1,1,1028,1129,1,1186,1020,1119,1142,1182,101,1030,1131,118,120,1021,1120,1144,1183,1015,1031,1134,119,121,1022,1,1145,1,1016,104,1135,1179,122,1,1123,111,1,1,1,1136,1,1]
def cList_9 : List V5 := [⟨0,0,0,3,-1⟩,⟨0,1,-1,-2,2⟩,⟨0,1,0,-3,2⟩,⟨0,2,0,-3,1⟩,⟨1,-2,0,3,-2⟩,⟨1,-2,1,2,-2⟩,⟨1,-2,2,-1,0⟩,⟨1,-2,2,0,-1⟩,⟨1,-2,2,1,-2⟩,⟨1,-1,0,3,-1⟩,⟨1,0,0,-3,2⟩,⟨1,0,0,3,-2⟩,⟨1,1,0,-3,1⟩,⟨1,1,1,-2,1⟩,⟨1,2,0,-3,2⟩,⟨1,2,0,-2,1⟩,⟨2,-2,1,2,-1⟩,⟨2,-2,2,1,-1⟩,⟨2,-1,2,-1,0⟩,⟨2,0,1,-2,1⟩,⟨2,0,1,2,-1⟩,⟨2,0,2,1,-1⟩,⟨3,-2,2,-1,0⟩,⟨3,-2,2,0,-1⟩,⟨3,-2,2,1,-2⟩,⟨3,-1,2,-1,-1⟩,⟨3,-1,2,0,-2⟩,⟨3,-1,2,1,-1⟩,⟨3,0,2,-1,-2⟩,⟨3,0,2,-1,0⟩,⟨3,0,2,0,-1⟩,⟨3,0,2,1,-2⟩]
def wList_9 : List Nat := [1166,1023,1104,1082,1080,1106,102,118,1001,1167,1024,1103,1083,1078,1109,1,1,1003,1,1,1079,1107,1,1138,1001,117,1024,1175,103,1078,1109,105,113,1001,1,1025,1108,1024,1077,1110,1060,1141,1002,1078,1027,1109,1,1076,1112,1059,1142,100,1,1030,121,1,1,1,1,1143,1,1,1071,1,1,1038,1,1012,1,1057,1115,1072,122,110,1035,1,1011,1,1058,1114,1073,123,1094,1033,1,1009,1,104,1113,1074,124,1095,1032,116,1006,1,1,1,1075,1,1,1008,1,1,1,1074,1084,1095,125,112,1006,1,101,119,1,1,1096,126,1128,1005,1164,1019,1172,1,1,1098,1,1,1004,1165,1020,1173,109,1,1101,127,1131,1,1,1,1,1099,1,1129,128,1,1020,1173,1046,1182,1101,108,1131,129,114,1021,1174,1047,1183,1102,107,1134,130,115,1022,1,1,1,111,106,1135,131,1152,1,120,1,1,1,1,1136,1,1]
def cList_10 : List V5 := [⟨0,0,3,-2,1⟩,⟨0,0,3,-1,0⟩,⟨0,0,3,0,-1⟩,⟨0,1,2,-2,1⟩,⟨0,2,1,-2,1⟩,⟨1,-1,-2,1,1⟩,⟨1,-1,-2,2,0⟩,⟨1,0,-3,1,1⟩,⟨1,0,-3,2,0⟩,⟨1,1,1,-2,1⟩,⟨1,2,-1,-1,1⟩,⟨1,2,0,-2,1⟩,⟨2,0,-3,0,1⟩,⟨2,0,-3,1,0⟩,⟨2,0,-3,2,-1⟩,⟨2,0,-1,2,-1⟩,⟨2,1,-2,0,1⟩,⟨2,1,-2,1,0⟩,⟨2,1,-1,-1,1⟩,⟨2,2,-1,-2,1⟩,⟨2,2,1,-2,1⟩,⟨2,2,1,-1,0⟩,⟨2,2,1,0,-1⟩]
def wList_10 : List Nat := [1087,1152,1121,1033,1035,1123,111,1086,1001,1088,1153,1120,1032,1038,1126,1,1,1003,1,1,1,1027,1,1129,1149,108,1005,1091,1155,1118,1025,103,1131,110,107,1006,1092,1156,1117,1024,1042,1134,1,1,1008,1093,1,1116,1023,1043,1135,1,1,1011,1,1,1,1,1,1136,1,1,1089,1,1,1030,1,1128,1,1050,1004,1090,112,119,1027,1,1129,1,1049,1005,1091,113,1188,1025,105,1131,116,104,1006,1092,114,1189,1024,106,1134,117,1,1008,1093,1,1,1022,1067,1138,1,1026,1005,1095,1091,1130,1021,1068,109,118,1,1013,1096,1,1191,1020,1069,1141,1176,1,1,1098,1,1,1019,1070,1142,1177,1024,1007,1101,1,1134,1018,1,1143,1,1,1,1104,1,1192,1016,1073,1146,1179,1,100,1106,1,120,1015,1074,1147,1180,1047,101,1109,1,121,1,1075,1,1,1046,102,1110,115,122,1,1,1,1,1,1,1111,1,1]
def cList_11 : List V5 := [⟨0,0,3,-1,0⟩,⟨0,0,3,0,-1⟩,⟨0,0,3,1,-2⟩,⟨1,-1,-2,0,2⟩,⟨1,-1,-2,1,1⟩,⟨1,0,-3,-1,1⟩,⟨1,0,-3,0,2⟩,⟨1,0,-3,1,1⟩,⟨1,0,-2,-1,2⟩,⟨1,1,2,1,-1⟩,⟨1,2,1,1,-1⟩,⟨2,0,-3,-1,2⟩,⟨2,0,-3,0,1⟩,⟨2,0,-3,1,0⟩,⟨2,1,-2,0,1⟩,⟨2,1,-2,1,0⟩,⟨2,1,-1,-1,1⟩,⟨2,2,0,1,-1⟩,⟨2,2,1,-1,0⟩,⟨2,2,1,0,-1⟩,⟨2,2,1,1,-2⟩]
def wList_11 : List Nat := [1086,1153,1121,1036,1038,1123,1152,108,1001,1087,1154,1120,1033,1039,1126,1,1,1003,1,1,1,1030,1,1129,1150,107,1005,1090,1156,1118,1028,1042,1131,1149,106,1006,1091,1157,1117,1025,1043,1134,1,1,1008,1,1,1116,1024,1044,1135,1,105,1011,1093,110,1,1,1,1136,1,1,1089,1,1,1030,1062,1129,1,1051,1005,1090,111,1188,1027,1,1132,1,1050,1006,1091,112,1189,1025,103,1134,114,1049,1009,1092,113,1190,1024,104,1135,115,1,1011,1093,1,1,1022,1064,1139,1,1048,1013,1095,1168,1191,1021,1066,1141,116,1026,1006,1096,1091,1133,1020,1068,1142,1176,1025,1007,1098,1,1134,1019,1069,1144,1177,1,1014,1101,1,117,1018,1,1145,1,1,1,1104,1170,1193,1016,1072,1147,1179,1,100,1106,1,118,1015,1073,1148,1180,1,101,1109,1,119,1,1,1,1,1047,102,1110,1,120,1,1075,109,1,1,1,1111,1,1]
def cList_12 : List V5 := [⟨0,0,3,-1,0⟩,⟨0,0,3,0,-1⟩,⟨1,0,-3,0,2⟩,⟨1,0,-3,1,1⟩,⟨1,0,-3,2,0⟩,⟨1,0,3,-2,0⟩,⟨1,0,3,-1,-1⟩,⟨1,0,3,0,-2⟩,⟨2,1,-2,0,1⟩,⟨2,1,-2,1,0⟩,⟨2,1,-1,-1,1⟩,⟨2,1,2,-1,0⟩,⟨2,1,2,0,-1⟩,⟨2,2,1,-1,0⟩,⟨2,2,1,0,-1⟩,⟨3,2,-1,-2,0⟩,⟨3,2,-1,-1,-1⟩,⟨3,2,-1,0,-2⟩,⟨3,2,-1,0,0⟩,⟨3,2,0,-2,-1⟩,⟨3,2,0,-1,-2⟩,⟨3,2,0,-1,0⟩,⟨3,2,0,0,-1⟩,⟨3,2,1,-2,-2⟩,⟨3,2,1,-2,0⟩,⟨3,2,1,-1,-1⟩,⟨3,2,1,0,-2⟩]
def wList_12 : List Nat := [1191,1013,1121,1141,1139,1123,1006,1130,1001,1133,1005,1120,1142,1138,1126,1007,1129,1003,1134,1,1,1,1134,1129,1,1189,1005,1192,1006,1118,1146,1132,1131,1,1188,1006,1193,1005,1117,1147,1129,1134,100,1,1008,113,1,1116,1148,1128,1135,101,1,1011,114,1,1,1,1,1136,1,1,1089,1,1,1030,1,1043,1,1103,1157,1090,115,102,1027,1,1042,1,1104,1156,1091,116,103,1025,1179,1,108,1107,1155,1092,117,104,1024,1180,1,109,1109,1,1093,118,1,1022,1,1038,1,1,1153,1095,119,1086,1021,1182,1036,110,1,1152,1096,120,1087,1020,1183,1033,1176,1113,1,1098,121,1,1019,1184,1032,1177,1114,1,1101,122,1,1018,1,1,1,1,1149,1104,123,1091,1016,1185,1025,1179,105,1,1106,124,1,1015,1186,1024,1180,106,1,1109,125,1093,1,111,1,1,107,1,1110,126,1,1,112,1,1,1,1,1111,1,1]
def cList_13 : List V5 := [⟨0,0,0,3,-1⟩,⟨0,0,1,-3,2⟩,⟨0,0,1,3,-2⟩,⟨1,-1,0,-2,2⟩,⟨1,0,-1,-3,1⟩,⟨1,0,-1,-2,2⟩,⟨1,0,0,-3,2⟩,⟨1,0,1,-3,1⟩,⟨1,1,1,-2,1⟩,⟨1,1,1,2,-1⟩,⟨1,2,1,1,-1⟩,⟨2,0,-1,-3,2⟩,⟨2,0,0,-3,1⟩,⟨2,0,1,-3,2⟩,⟨2,0,1,-2,1⟩,⟨2,1,-1,-1,1⟩,⟨2,1,0,-2,1⟩,⟨2,2,0,1,-1⟩,⟨2,2,1,-1,0⟩,⟨2,2,1,0,-1⟩,⟨2,2,1,1,-2⟩]
def wList_13 : List Nat := [1094,1153,1129,1028,1030,1131,1152,106,1001,1095,1154,1128,1025,1031,1134,1,1,1003,1,1,1123,1,1036,1138,1150,1090,1005,107,1156,1121,1,1038,108,1149,105,1006,1103,1157,1120,1021,1039,1141,1,1,1008,1,1,1119,1020,1041,1142,1,104,1011,1106,110,1,1,1,1143,1,1,1089,1,1,1038,1063,1121,1,1051,1005,1090,111,1188,1035,1064,1124,1,1050,1004,1091,1169,1189,1033,1066,1126,115,1049,101,1092,1170,1190,1032,1068,1127,1176,1,1,1093,1,1,1027,1,1132,1,1048,1001,1095,112,1191,1025,103,1134,116,1026,1001,1096,1095,1133,1024,1072,1135,1179,1025,1002,1098,1,1134,1023,1073,1137,1180,1,100,1101,1,117,1,1,1,1,1,1009,1104,1,1193,1020,1076,1142,1182,1,1011,1106,113,118,1019,1077,1144,1183,1,1012,1109,114,119,1018,1,1145,1,1047,102,1110,1172,120,1,1079,109,1,1,1,1111,1,1]
def cList_14 : List V5 := [⟨0,0,0,3,-1⟩,⟨0,0,1,-3,2⟩,⟨0,0,2,-3,1⟩,⟨1,0,-2,3,-2⟩,⟨1,0,-1,3,-1⟩,⟨1,0,0,-3,2⟩,⟨1,0,0,3,-2⟩,⟨1,0,1,-3,1⟩,⟨1,0,2,-3,2⟩,⟨1,0,2,-2,1⟩,⟨1,1,1,-2,1⟩,⟨1,2,-2,1,0⟩,⟨2,1,-2,1,0⟩,⟨2,1,-2,2,-1⟩,⟨2,1,-1,-1,1⟩,⟨2,1,0,-2,1⟩,⟨2,1,0,2,-1⟩,⟨2,2,0,1,-1⟩,⟨3,2,-2,-1,0⟩,⟨3,2,-2,0,-1⟩,⟨3,2,-2,1,-2⟩,⟨3,2,-2,1,0⟩,⟨3,2,-1,-1,-1⟩,⟨3,2,-1,0,-2⟩,⟨3,2,-1,0,0⟩,⟨3,2,-1,1,-1⟩,⟨3,2,0,-1,-2⟩,⟨3,2,0,-1,0⟩,⟨3,2,0,0,-1⟩,⟨3,2,0,1,-2⟩]
def wList_14 : List Nat := [1189,1004,1129,1126,1124,1131,101,1188,1001,1190,1005,1128,1127,1121,1134,1,1,1003,1,1,1123,1132,1,1138,1001,1187,1005,1191,102,1121,1134,1,110,1001,1122,1006,1133,1005,1120,1135,1118,1141,1002,1121,1008,1134,1,1119,1137,1117,1142,100,1,1011,117,1,1,1,1,1143,1,1,1089,1,1,1038,1,1031,1,1087,1154,1090,118,105,1035,1,1030,1,1088,1153,1091,119,1094,1033,112,1028,114,103,1152,1092,120,1095,1032,113,1025,1176,1,1,1093,121,1,1027,1,1,1,1092,1150,1095,122,107,1025,1176,1,115,1,1149,1096,123,1103,1024,1177,1021,1179,1,1,1098,124,1,1023,1178,1020,1180,104,1,1101,125,1106,1,1,1,1,1099,111,1104,126,1,1020,1180,1017,1182,1101,1,1106,127,108,1019,1181,1016,1183,1102,1,1109,128,109,1018,1,1,1,106,1,1110,129,1113,1,116,1,1,1,1,1111,1,1]
def cList_15 : List V5 := [⟨0,0,3,-2,1⟩,⟨0,0,3,-1,0⟩,⟨0,0,3,0,-1⟩,⟨0,1,-3,1,1⟩,⟨0,1,-3,2,0⟩,⟨0,2,-3,0,1⟩,⟨0,2,-3,1,0⟩,⟨0,2,-3,2,-1⟩,⟨0,2,-1,2,-1⟩,⟨1,0,2,-2,1⟩,⟨1,1,1,-2,1⟩,⟨1,2,-2,0,1⟩,⟨1,2,-2,1,0⟩,⟨1,2,-1,-1,1⟩,⟨2,0,1,-2,1⟩,⟨2,1,-1,-1,1⟩,⟨2,1,0,-2,1⟩,⟨2,2,-1,-2,1⟩,⟨2,2,1,-2,1⟩,⟨2,2,1,-1,0⟩,⟨2,2,1,0,-1⟩]
def wList_15 : List Nat := [1016,1179,1121,1104,1106,1123,116,1015,1001,1017,1180,1120,1103,1109,1126,1,1,1003,1,1,1,1098,1,1129,1176,104,1005,1020,1182,1118,1096,109,1131,115,103,1006,1021,1183,1117,1095,1113,1134,1,1,1008,1022,1,1116,1094,1114,1135,1,1,1011,1,1,1,1,1,1136,1,1,1018,1,1,1101,1,1128,1,1173,1004,1019,105,117,1098,1,1129,1,1172,1005,1020,106,1188,1096,1,1131,111,114,1006,1021,107,1189,1095,1,1134,112,1,1008,1022,1,1,1093,1079,1138,1,1097,1005,1024,1020,1130,1092,1078,110,113,1,1013,1025,1,1191,1091,1077,1141,1149,1,1,1027,1,1,1090,1076,1142,1150,1095,1007,1030,1,1134,1089,1,1143,1,1,1,1033,1,1192,1087,1073,1146,1152,1,100,1035,1,118,1086,1072,1147,1153,1170,101,1038,1,119,1,1071,1,1,1169,102,1039,108,120,1,1,1,1,1,1,1040,1,1]
def cList_16 : List V5 := [⟨0,0,3,-1,0⟩,⟨0,0,3,0,-1⟩,⟨0,0,3,1,-2⟩,⟨0,1,-3,-1,1⟩,⟨0,1,-3,0,2⟩,⟨0,1,-3,1,1⟩,⟨0,1,-2,-1,2⟩,⟨0,2,-3,-1,2⟩,⟨0,2,-3,0,1⟩,⟨0,2,-3,1,0⟩,⟨1,1,2,1,-1⟩,⟨1,2,-2,0,1⟩,⟨1,2,-2,1,0⟩,⟨1,2,-1,-1,1⟩,⟨2,1,1,1,-1⟩,⟨2,2,0,1,-1⟩,⟨2,2,1,-1,0⟩,⟨2,2,1,0,-1⟩,⟨2,2,1,1,-2⟩]
def wList_16 : List Nat := [1015,1180,1121,1107,1109,1123,1179,106,1001,1016,1181,1120,1104,1110,1126,1,1,1003,1,1,1,1101,1,1129,1177,105,1005,1019,1183,1118,1099,1113,1131,1176,104,1006,1020,1184,1117,1096,1114,1134,1,1,1008,1,1,1116,1095,1115,1135,1,103,1011,1022,114,1,1,1,1136,1,1,1018,1,1,1101,1084,1129,1,1174,1005,1019,107,1188,1098,1,1132,1,1173,1006,1020,108,1189,1096,1,1134,111,1172,1009,1021,109,1190,1095,1,1135,112,1,1011,1022,1,1,1093,1082,1139,1,1171,1013,1024,1045,1191,1092,1080,1141,113,1097,1006,1025,1020,1133,1091,1078,1142,1149,1096,1007,1027,1,1134,1090,1077,1144,1150,1,1014,1030,1,115,1089,1,1145,1,1,1,1033,1047,1193,1087,1074,1147,1152,1,100,1035,1,116,1086,1073,1148,1153,1,101,1038,1,117,1,1,1,1,1170,102,1039,1,118,1,1071,110,1,1,1,1040,1,1]
def cList_17 : List V5 := [⟨0,0,0,3,-1⟩,⟨0,0,1,-3,2⟩,⟨0,0,1,3,-2⟩,⟨0,1,-1,-3,1⟩,⟨0,1,-1,-2,2⟩,⟨0,1,0,-3,2⟩,⟨0,1,1,-3,1⟩,⟨0,2,-1,-3,2⟩,⟨0,2,0,-3,1⟩,⟨0,2,1,-3,2⟩,⟨0,2,1,-2,1⟩,⟨1,1,1,-2,1⟩,⟨1,1,1,2,-1⟩,⟨1,2,-1,-1,1⟩,⟨1,2,0,-2,1⟩,⟨2,1,1,1,-1⟩,⟨2,2,0,1,-1⟩,⟨2,2,1,-1,0⟩,⟨2,2,1,0,-1⟩,⟨2,2,1,1,-2⟩]
def wList_17 : List Nat := [1023,1180,1129,1099,1101,1131,1179,105,1001,1024,1181,1128,1096,1102,1134,1,1,1003,1,1,1123,1,1107,1138,1177,1019,1005,106,1183,1121,1,1109,111,1176,104,1006,1032,1184,1120,1092,1110,1141,1,1,1008,1,1,1119,1091,1112,1142,1,103,1011,1035,115,1,1,1,1143,1,1,1018,1,1,1109,1083,1121,1,1174,1005,1019,107,1188,1106,1082,1124,1,1173,1004,1020,1046,1189,1104,1080,1126,113,1172,101,1021,1047,1190,1103,1078,1127,1149,1,1,1022,1,1,1098,1,1132,1,1171,1001,1024,108,1191,1096,1,1134,114,1097,1001,1025,1024,1133,1095,1074,1135,1152,1096,1002,1027,1,1134,1094,1073,1137,1153,1,100,1030,1,116,1,1,1,1,1,1009,1033,1,1193,1091,1070,1142,1155,1,1011,1035,109,117,1090,1069,1144,1156,1,1012,1038,110,118,1089,1,1145,1,1170,102,1039,1049,119,1,1067,112,1,1,1,1040,1,1]
def cList_18 : List V5 := [⟨0,0,0,3,-1⟩,⟨0,0,1,-3,2⟩,⟨0,0,2,-3,1⟩,⟨0,1,-2,3,-2⟩,⟨0,1,-1,3,-1⟩,⟨0,1,0,-3,2⟩,⟨0,1,0,3,-2⟩,⟨0,1,1,-3,1⟩,⟨0,1,2,-3,2⟩,⟨0,1,2,-2,1⟩,⟨1,0,2,-2,1⟩,⟨1,1,1,-2,1⟩,⟨1,1,1,2,-1⟩,⟨2,-1,2,-1,0⟩,⟨2,0,2,1,-1⟩,⟨2,1,1,1,-1⟩,⟨2,1,2,-1,0⟩,⟨2,1,2,0,-1⟩,⟨2,1,2,1,-2⟩]
def wList_18 : List Nat := [1004,1173,1104,1099,1101,1106,1172,101,1001,1005,1174,1103,1096,1102,1109,1,1,1003,1,1,1098,1,1107,1,1171,1001,1005,102,1175,1096,1,1109,110,1097,1001,1006,1005,1108,1095,1092,1110,1113,1096,1002,1008,1,1109,1094,1091,1112,1114,1,100,1011,1,114,1,1,1,1,1,1,1018,1,1,1,1083,1121,1128,1167,1016,1019,105,1179,1,1082,1124,1129,1166,1017,1020,1023,1180,1,1080,1126,1131,113,103,1021,1024,1181,1,1078,1127,1134,1,1,1022,1,1,1079,1,1132,1138,1164,1021,1024,107,1183,1078,1,1134,111,1,1,1025,1032,1184,1077,1074,1135,1141,1,1,1027,1,1,1076,1073,1137,1142,1,104,1030,1035,115,1,1,1,1143,1,1028,1033,1,1186,1073,1070,1142,1146,1,1030,1035,108,116,1072,1069,1144,1147,1,1031,1038,109,117,1071,1,1145,1,1163,106,1039,1042,118,1,1067,112,1,1,1,1040,1,1]
def cList_19 : List V5 := [⟨0,0,1,-3,2⟩,⟨0,0,2,-3,1⟩,⟨0,0,3,-3,2⟩,⟨0,0,3,-2,1⟩,⟨0,0,3,-1,0⟩,⟨0,1,-3,2,0⟩,⟨0,1,-3,3,-1⟩,⟨0,1,-2,3,-2⟩,⟨0,1,-1,3,-1⟩,⟨0,2,-3,1,0⟩,⟨0,2,-3,2,-1⟩,⟨0,2,-3,3,-2⟩,⟨0,2,-2,3,-1⟩,⟨0,2,-1,2,-1⟩,⟨0,2,-1,3,-2⟩,⟨1,0,2,-2,1⟩,⟨1,1,1,-2,1⟩,⟨1,2,-2,1,0⟩,⟨1,2,-2,2,-1⟩,⟨1,2,0,2,-1⟩,⟨2,1,1,1,-1⟩,⟨2,2,0,1,-1⟩,⟨2,2,1,-1,0⟩,⟨2,2,1,0,-1⟩,⟨2,2,1,1,-2⟩]
def wList_19 : List Nat := [1180,1017,1104,1126,1124,1106,107,1179,1001,1181,1016,1103,1127,1121,1109,1,1,1003,1,1,1098,1132,1,1,1021,1177,1005,1183,106,1096,1134,1,115,1,1176,1006,1184,105,1095,1135,1118,1113,1,1,1008,1,1,1094,1137,1117,1114,108,1,1011,120,1,1,1,1,1,1,1,1018,1,1,1,1,1102,1128,109,1174,1019,1188,100,1,1,1101,1129,110,1173,1020,1189,1004,1,117,1099,1131,111,1172,1021,1190,1005,1,118,1096,1134,1,1,1022,1,1,1079,1,1,1138,1,1171,1024,1191,101,1078,1149,1,116,1021,1097,1025,1133,1005,1077,1150,1092,1141,1,1096,1027,1134,1,1076,1151,1091,1142,112,1,1030,121,1,1,1,1,1143,1,1,1033,1193,1005,1073,1153,1088,1146,1,1,1035,122,102,1072,1154,1087,1147,113,1,1038,123,103,1071,1,1,1,114,1170,1039,124,104,1,119,1,1,1,1,1040,1,1]
def cList_20 : List V5 := [⟨0,0,0,3,-1⟩,⟨0,0,2,-3,1⟩,⟨0,1,1,-3,1⟩,⟨0,1,2,-2,1⟩,⟨0,2,0,-3,1⟩,⟨0,2,1,-2,1⟩,⟨0,2,2,-3,1⟩,⟨1,1,1,2,-1⟩,⟨1,2,2,-1,0⟩,⟨1,2,2,0,-1⟩,⟨2,0,2,1,-3⟩,⟨2,0,2,1,-1⟩,⟨2,1,1,1,-3⟩,⟨2,1,1,1,-1⟩,⟨2,1,2,0,-3⟩,⟨2,1,2,0,-1⟩,⟨2,1,2,1,-2⟩,⟨2,2,0,1,-3⟩,⟨2,2,0,1,-1⟩,⟨2,2,1,0,-3⟩,⟨2,2,1,0,-1⟩,⟨2,2,1,1,-2⟩,⟨2,2,2,-1,-3⟩,⟨2,2,2,-1,-1⟩,⟨2,2,2,1,-3⟩,⟨2,2,2,1,-1⟩]
def wList_20 : List Nat := [1184,1032,1099,1141,1139,1101,1033,1183,1001,112,102,1096,1142,1138,1102,1035,1,1003,113,1,1,1,1134,1107,1,1181,1005,1186,1024,1,1146,1132,1109,1,1180,1006,114,1023,1092,1147,1129,1110,103,1,1008,115,1,1091,1148,1128,1112,1042,1,1011,116,1,1,1,1,1,1,111,1018,1,1,1083,1,1114,1121,104,110,1019,1191,1013,1082,1,1113,1124,1024,1108,1020,1133,1005,1080,1152,1,1126,1,1175,1021,117,101,1078,1153,1,1127,1,1,1022,118,1,1,1,1109,1132,1,1174,1024,1193,1005,1,1155,1107,1134,1,1173,1025,119,1004,1074,1156,1104,1135,105,1,1027,120,1,1073,1157,1103,1137,1049,1,1030,121,1,1,1,1,1,1,1171,1033,122,1001,1070,1158,1096,1142,106,1,1035,123,1003,1069,1159,1095,1144,1034,1096,1038,1142,1002,1,108,1,1145,1052,1,1039,124,100,1067,109,1,107,1,1,1040,125,1]

private theorem chk_0 : checkPairs ⟨1,0,0,0,0⟩ ⟨0,1,0,0,0⟩ ⟨0,0,1,0,0⟩ ⟨0,0,0,0,1⟩ ⟨1,1,0,-1,0⟩ ⟨1,0,0,1,-1⟩ cList_0 evenKs wList_0 = true := by decide +kernel
private theorem chk_1 : checkPairs ⟨1,0,0,0,0⟩ ⟨0,1,0,0,0⟩ ⟨0,0,1,0,0⟩ ⟨0,0,0,0,1⟩ ⟨1,0,1,-1,0⟩ ⟨1,0,0,1,-1⟩ cList_1 evenKs wList_1 = true := by decide +kernel
private theorem chk_2 : checkPairs ⟨1,0,0,0,0⟩ ⟨0,1,0,0,0⟩ ⟨0,0,1,0,0⟩ ⟨0,0,0,0,1⟩ ⟨1,0,1,-1,0⟩ ⟨0,0,1,1,-1⟩ cList_2 evenKs wList_2 = true := by decide +kernel
private theorem chk_3 : checkPairs ⟨1,0,0,0,0⟩ ⟨0,1,0,0,0⟩ ⟨0,0,1,0,0⟩ ⟨0,0,0,0,1⟩ ⟨0,1,1,-1,0⟩ ⟨0,0,1,1,-1⟩ cList_3 evenKs wList_3 = true := by decide +kernel
private theorem chk_4 : checkPairs ⟨1,0,0,0,0⟩ ⟨0,1,0,0,0⟩ ⟨0,0,0,1,0⟩ ⟨0,0,0,0,1⟩ ⟨1,1,-1,0,0⟩ ⟨1,0,1,-1,0⟩ cList_4 evenKs wList_4 = true := by decide +kernel
private theorem chk_5 : checkPairs ⟨1,0,0,0,0⟩ ⟨0,1,0,0,0⟩ ⟨0,0,0,1,0⟩ ⟨0,0,0,0,1⟩ ⟨1,1,-1,0,0⟩ ⟨1,0,1,0,-1⟩ cList_5 evenKs wList_5 = true := by decide +kernel
private theorem chk_6 : checkPairs ⟨1,0,0,0,0⟩ ⟨0,1,0,0,0⟩ ⟨0,0,0,1,0⟩ ⟨0,0,0,0,1⟩ ⟨1,1,-1,0,0⟩ ⟨0,1,1,-1,0⟩ cList_6 evenKs wList_6 = true := by decide +kernel
private theorem chk_7 : checkPairs ⟨1,0,0,0,0⟩ ⟨0,1,0,0,0⟩ ⟨0,0,0,1,0⟩ ⟨0,0,0,0,1⟩ ⟨1,1,-1,0,0⟩ ⟨0,1,1,0,-1⟩ cList_7 evenKs wList_7 = true := by decide +kernel
private theorem chk_8 : checkPairs ⟨1,0,0,0,0⟩ ⟨0,1,0,0,0⟩ ⟨0,0,0,1,0⟩ ⟨0,0,0,0,1⟩ ⟨1,0,1,-1,0⟩ ⟨0,0,1,1,-1⟩ cList_8 evenKs wList_8 = true := by decide +kernel
private theorem chk_9 : checkPairs ⟨1,0,0,0,0⟩ ⟨0,1,0,0,0⟩ ⟨0,0,0,1,0⟩ ⟨0,0,0,0,1⟩ ⟨1,0,1,-1,0⟩ ⟨-1,1,-1,-1,1⟩ cList_9 evenKs wList_9 = true := by decide +kernel
private theorem chk_10 : checkPairs ⟨1,0,0,0,0⟩ ⟨0,0,1,0,0⟩ ⟨0,0,0,1,0⟩ ⟨0,0,0,0,1⟩ ⟨1,1,-1,0,0⟩ ⟨0,1,1,-1,0⟩ cList_10 evenKs wList_10 = true := by decide +kernel
private theorem chk_11 : checkPairs ⟨1,0,0,0,0⟩ ⟨0,0,1,0,0⟩ ⟨0,0,0,1,0⟩ ⟨0,0,0,0,1⟩ ⟨1,1,-1,0,0⟩ ⟨0,1,1,0,-1⟩ cList_11 evenKs wList_11 = true := by decide +kernel
private theorem chk_12 : checkPairs ⟨1,0,0,0,0⟩ ⟨0,0,1,0,0⟩ ⟨0,0,0,1,0⟩ ⟨0,0,0,0,1⟩ ⟨1,1,-1,0,0⟩ ⟨-1,-1,-1,1,1⟩ cList_12 evenKs wList_12 = true := by decide +kernel
private theorem chk_13 : checkPairs ⟨1,0,0,0,0⟩ ⟨0,0,1,0,0⟩ ⟨0,0,0,1,0⟩ ⟨0,0,0,0,1⟩ ⟨1,1,0,-1,0⟩ ⟨0,1,0,1,-1⟩ cList_13 evenKs wList_13 = true := by decide +kernel
private theorem chk_14 : checkPairs ⟨1,0,0,0,0⟩ ⟨0,0,1,0,0⟩ ⟨0,0,0,1,0⟩ ⟨0,0,0,0,1⟩ ⟨1,1,0,-1,0⟩ ⟨-1,-1,1,-1,1⟩ cList_14 evenKs wList_14 = true := by decide +kernel
private theorem chk_15 : checkPairs ⟨0,1,0,0,0⟩ ⟨0,0,1,0,0⟩ ⟨0,0,0,1,0⟩ ⟨0,0,0,0,1⟩ ⟨1,1,-1,0,0⟩ ⟨1,0,1,-1,0⟩ cList_15 evenKs wList_15 = true := by decide +kernel
private theorem chk_16 : checkPairs ⟨0,1,0,0,0⟩ ⟨0,0,1,0,0⟩ ⟨0,0,0,1,0⟩ ⟨0,0,0,0,1⟩ ⟨1,1,-1,0,0⟩ ⟨1,0,1,0,-1⟩ cList_16 evenKs wList_16 = true := by decide +kernel
private theorem chk_17 : checkPairs ⟨0,1,0,0,0⟩ ⟨0,0,1,0,0⟩ ⟨0,0,0,1,0⟩ ⟨0,0,0,0,1⟩ ⟨1,1,0,-1,0⟩ ⟨1,0,0,1,-1⟩ cList_17 evenKs wList_17 = true := by decide +kernel
private theorem chk_18 : checkPairs ⟨0,1,0,0,0⟩ ⟨0,0,1,0,0⟩ ⟨0,0,0,1,0⟩ ⟨0,0,0,0,1⟩ ⟨1,0,1,-1,0⟩ ⟨1,0,0,1,-1⟩ cList_18 evenKs wList_18 = true := by decide +kernel
private theorem chk_19 : checkPairs ⟨0,1,0,0,0⟩ ⟨0,0,1,0,0⟩ ⟨0,0,0,1,0⟩ ⟨0,0,0,0,1⟩ ⟨1,0,1,-1,0⟩ ⟨-1,-1,1,-1,1⟩ cList_19 evenKs wList_19 = true := by decide +kernel
private theorem chk_20 : checkPairs ⟨0,1,0,0,0⟩ ⟨0,0,1,0,0⟩ ⟨0,0,0,1,0⟩ ⟨0,0,0,0,1⟩ ⟨1,0,0,1,-1⟩ ⟨-1,-1,-1,1,1⟩ cList_20 evenKs wList_20 = true := by decide +kernel

def orEval (a b c d e : Int) : List V5 → Prop
  | [] => False
  | [v] => eval5 a b c d e v = 0
  | v :: vs => eval5 a b c d e v = 0 ∨ orEval a b c d e vs

private theorem orEval_of_exists (a b c d e : Int) : ∀ l : List V5, (∃ w ∈ l, eval5 a b c d e w = 0) → orEval a b c d e l
  | [], ⟨_, hw, _⟩ => by cases hw
  | [v], ⟨w, hw, hew⟩ => by simp at hw; subst hw; exact hew
  | v :: v' :: vs, ⟨w, hw, hew⟩ => by
    rcases List.mem_cons.mp hw with rfl | htl
    · exact Or.inl hew
    · exact Or.inr (orEval_of_exists a b c d e (v' :: vs) ⟨w, htl, hew⟩)

private theorem orM {P1 P2 Q1 Q2 : Prop} (h1 : P1 → Q1) (h2 : P2 → Q2) : P1 ∨ P2 → Q1 ∨ Q2 :=
  fun h => h.elim (fun x => Or.inl (h1 x)) (fun y => Or.inr (h2 y))

abbrev C0 (a b c d e : Int) : Prop := ((b + -c + -2*d + 2*e) = 0 ∨ (2*b + c + -2*d + e) = 0 ∨ (a + -2*b + -c + 2*d) = 0 ∨ (a + -2*b + c + 2*d + -2*e) = 0 ∨ (a + -c + -2*d + 2*e) = 0 ∨ (a + b + c + -2*d + e) = 0 ∨ (a + 2*b + -c + -2*d + 2*e) = 0 ∨ (a + 2*b + -c + -d + e) = 0 ∨ (a + 2*b + -2*d + e) = 0 ∨ (2*a + b + -c + -d + e) = 0 ∨ (2*a + b + c + d + -e) = 0 ∨ (2*a + 2*b + c + -d) = 0 ∨ (2*a + 2*b + c + -e) = 0 ∨ (3*a + -c) = 0 ∨ (3*a + -e) = 0 ∨ (3*a + c + -2*e) = 0 ∨ (3*a + b + -c + -e) = 0 ∨ (3*a + b + -2*e) = 0 ∨ (3*a + b + c + -e) = 0 ∨ (3*a + 2*b + -c + -2*e) = 0 ∨ (3*a + 2*b + -c) = 0 ∨ (3*a + 2*b + -e) = 0 ∨ (3*a + 2*b + c + -2*e) = 0)
abbrev C1 (a b c d e : Int) : Prop := ((b + 2*c + -2*d + e) = 0 ∨ (a + -b + -2*c + 2*d) = 0 ∨ (a + -b + -2*d + 2*e) = 0 ∨ (a + 2*c + -2*d + e) = 0 ∨ (a + b + c + -2*d + e) = 0 ∨ (2*a + -b + 2*c + -d) = 0 ∨ (2*a + b + c + d + -e) = 0 ∨ (2*a + b + 2*c + -d) = 0 ∨ (2*a + b + 2*c + -e) = 0 ∨ (3*a + -b) = 0 ∨ (3*a + -b + c + -e) = 0 ∨ (3*a + -b + 2*c + -2*e) = 0 ∨ (3*a + -e) = 0 ∨ (3*a + c + -2*e) = 0 ∨ (3*a + 2*c + -e) = 0 ∨ (3*a + b + -2*e) = 0 ∨ (3*a + b + c + -e) = 0 ∨ (3*a + b + 2*c + -2*e) = 0)
abbrev C2 (a b c d e : Int) : Prop := ((3*c + -e) = 0 ∨ (b + -3*c + 2*e) = 0 ∨ (b + -2*c + -d + 2*e) = 0 ∨ (b + -c + -2*d + 2*e) = 0 ∨ (b + 3*c + -2*e) = 0 ∨ (a + -b + -2*d + 2*e) = 0 ∨ (a + -b + 3*c + -e) = 0 ∨ (a + -2*c + -d + 2*e) = 0 ∨ (a + -c + -2*d + 2*e) = 0 ∨ (a + 3*c + -2*e) = 0 ∨ (a + b + c + -2*d + e) = 0 ∨ (a + b + 2*c + d + -e) = 0 ∨ (a + b + 3*c + -e) = 0 ∨ (2*a + -b + -c + -2*d + 2*e) = 0 ∨ (2*a + -b + 2*c + -d) = 0 ∨ (2*a + -b + 3*c + -2*e) = 0 ∨ (2*a + c + -2*d + e) = 0 ∨ (2*a + 3*c + -e) = 0 ∨ (2*a + b + -c + -2*d + 2*e) = 0 ∨ (2*a + b + -2*d + e) = 0 ∨ (2*a + b + 2*c + -d) = 0 ∨ (2*a + b + 2*c + -e) = 0 ∨ (2*a + b + 3*c + -2*e) = 0)
abbrev C3 (a b c d e : Int) : Prop := ((3*c + -e) = 0 ∨ (b + -2*c + -d + 2*e) = 0 ∨ (b + -c + -2*d + 2*e) = 0 ∨ (b + 3*c + -2*e) = 0 ∨ (2*b + c + -2*d + e) = 0 ∨ (2*b + 3*c + -e) = 0 ∨ (a + -2*b + -3*c + 2*e) = 0 ∨ (a + -2*b + -2*c + d) = 0 ∨ (a + -2*b + -c + 2*e) = 0 ∨ (a + -2*b + -c + d + e) = 0 ∨ (a + -2*b + -c + 2*d) = 0 ∨ (a + -2*b + c + 2*d + -2*e) = 0 ∨ (a + -b + -3*c + e) = 0 ∨ (a + -b + -2*c + 2*e) = 0 ∨ (a + -b + -2*c + d + e) = 0 ∨ (a + -3*c + 2*e) = 0 ∨ (a + -2*c + -d + 2*e) = 0 ∨ (a + -c + -2*d + 2*e) = 0 ∨ (a + 3*c + -2*e) = 0 ∨ (a + b + c + -2*d + e) = 0 ∨ (a + b + 2*c + d + -e) = 0 ∨ (a + b + 3*c + -e) = 0 ∨ (a + 2*b + -c + -2*d + 2*e) = 0 ∨ (a + 2*b + -2*d + e) = 0 ∨ (a + 2*b + 2*c + -d) = 0 ∨ (a + 2*b + 2*c + -e) = 0 ∨ (a + 2*b + 3*c + -2*e) = 0)
abbrev C4 (a b c d e : Int) : Prop := ((a + -2*b + 2*c + -2*d + e) = 0 ∨ (a + -2*b + 2*c + -d) = 0 ∨ (a + -2*b + 2*c + -e) = 0 ∨ (a + 2*c + -2*d + e) = 0 ∨ (a + b + c + -2*d + e) = 0 ∨ (a + 2*b + -2*c + e) = 0 ∨ (a + 2*b + -2*c + d) = 0 ∨ (a + 2*b + -2*c + 2*d + -e) = 0 ∨ (a + 2*b + -c + -d + e) = 0 ∨ (a + 2*b + -2*d + e) = 0 ∨ (2*a + c + -2*d + e) = 0 ∨ (2*a + b + -c + -d + e) = 0 ∨ (2*a + b + -2*d + e) = 0 ∨ (3*a + -2*d + e) = 0 ∨ (3*a + -d) = 0 ∨ (3*a + -e) = 0 ∨ (3*a + b + -2*d) = 0 ∨ (3*a + b + -d + -e) = 0 ∨ (3*a + 2*b + -2*d + -e) = 0 ∨ (3*a + 2*b + -2*d + e) = 0 ∨ (3*a + 2*b + -d) = 0 ∨ (3*a + 2*b + -e) = 0)
abbrev C5 (a b c d e : Int) : Prop := ((b + -2*c + -d + 2*e) = 0 ∨ (a + -2*b + 2*c + -d) = 0 ∨ (a + -2*b + 2*c + -e) = 0 ∨ (a + -2*b + 2*c + d + -2*e) = 0 ∨ (a + -2*c + -d + 2*e) = 0 ∨ (a + 2*b + -2*c + -d + 2*e) = 0 ∨ (a + 2*b + -2*c + e) = 0 ∨ (a + 2*b + -2*c + d) = 0 ∨ (a + 2*b + -c + -d + e) = 0 ∨ (2*a + b + -c + -d + e) = 0 ∨ (2*a + b + c + d + -e) = 0 ∨ (2*a + 2*b + d + -e) = 0 ∨ (3*a + -d) = 0 ∨ (3*a + -e) = 0 ∨ (3*a + d + -2*e) = 0 ∨ (3*a + b + -d + -e) = 0 ∨ (3*a + b + -2*e) = 0 ∨ (3*a + b + d + -e) = 0 ∨ (3*a + 2*b + -d + -2*e) = 0 ∨ (3*a + 2*b + -d) = 0 ∨ (3*a + 2*b + -e) = 0 ∨ (3*a + 2*b + d + -2*e) = 0)
abbrev C6 (a b c d e : Int) : Prop := ((b + 2*c + -2*d + e) = 0 ∨ (2*b + c + -2*d + e) = 0 ∨ (3*b + -2*d + e) = 0 ∨ (3*b + -d) = 0 ∨ (3*b + -e) = 0 ∨ (a + -2*b + -c + d + e) = 0 ∨ (a + -2*b + -c + 2*d) = 0 ∨ (a + -b + -2*c + d + e) = 0 ∨ (a + -b + -2*c + 2*d) = 0 ∨ (a + b + c + -2*d + e) = 0 ∨ (a + 2*b + -c + -d + e) = 0 ∨ (a + 2*b + -2*d + e) = 0 ∨ (a + 3*b + -2*d) = 0 ∨ (a + 3*b + -d + -e) = 0 ∨ (2*a + -b + -2*c + e) = 0 ∨ (2*a + -b + -2*c + d) = 0 ∨ (2*a + -b + -2*c + 2*d + -e) = 0 ∨ (2*a + b + -2*c + e) = 0 ∨ (2*a + b + -2*c + d) = 0 ∨ (2*a + b + -2*c + 2*d + -e) = 0 ∨ (2*a + b + -c + -d + e) = 0 ∨ (2*a + b + -2*d + e) = 0 ∨ (2*a + 3*b + -2*d + -e) = 0 ∨ (2*a + 3*b + -2*d + e) = 0 ∨ (2*a + 3*b + -d) = 0 ∨ (2*a + 3*b + -e) = 0)
abbrev C7 (a b c d e : Int) : Prop := ((b + -2*c + -d + 2*e) = 0 ∨ (3*b + -d) = 0 ∨ (3*b + -e) = 0 ∨ (3*b + d + -2*e) = 0 ∨ (a + -2*b + -c + 2*e) = 0 ∨ (a + -2*b + -c + d + e) = 0 ∨ (a + -b + -2*c + 2*e) = 0 ∨ (a + -b + -2*c + d + e) = 0 ∨ (a + -2*c + -d + 2*e) = 0 ∨ (a + 2*b + -c + -d + e) = 0 ∨ (a + 2*b + c + d + -e) = 0 ∨ (a + 3*b + -d + -e) = 0 ∨ (a + 3*b + -2*e) = 0 ∨ (a + 3*b + d + -e) = 0 ∨ (2*a + -b + -2*c + -d + 2*e) = 0 ∨ (2*a + -b + -2*c + e) = 0 ∨ (2*a + -b + -2*c + d) = 0 ∨ (2*a + b + -2*c + -d + 2*e) = 0 ∨ (2*a + b + -2*c + e) = 0 ∨ (2*a + b + -2*c + d) = 0 ∨ (2*a + b + -c + -d + e) = 0 ∨ (2*a + 2*b + d + -e) = 0 ∨ (2*a + 3*b + -d + -2*e) = 0 ∨ (2*a + 3*b + -d) = 0 ∨ (2*a + 3*b + -e) = 0 ∨ (2*a + 3*b + d + -2*e) = 0)
abbrev C8 (a b c d e : Int) : Prop := ((3*d + -e) = 0 ∨ (b + -2*c + -d + 2*e) = 0 ∨ (b + -c + -2*d + 2*e) = 0 ∨ (b + -3*d + 2*e) = 0 ∨ (b + 3*d + -2*e) = 0 ∨ (a + -b + -3*d + e) = 0 ∨ (a + -b + -2*d + 2*e) = 0 ∨ (a + -c + -2*d + 2*e) = 0 ∨ (a + -3*d + 2*e) = 0 ∨ (a + b + -3*d + e) = 0 ∨ (a + b + c + -2*d + e) = 0 ∨ (a + b + c + 2*d + -e) = 0 ∨ (a + b + 2*c + d + -e) = 0 ∨ (2*a + -b + -3*d + 2*e) = 0 ∨ (2*a + -b + 2*c + -d) = 0 ∨ (2*a + -3*d + e) = 0 ∨ (2*a + c + -2*d + e) = 0 ∨ (2*a + 2*c + d + -e) = 0 ∨ (2*a + b + -3*d + 2*e) = 0 ∨ (2*a + b + -2*d + e) = 0 ∨ (2*a + b + 2*c + -d) = 0 ∨ (2*a + b + 2*c + -e) = 0 ∨ (2*a + b + 2*c + d + -2*e) = 0)
abbrev C9 (a b c d e : Int) : Prop := ((3*d + -e) = 0 ∨ (b + -c + -2*d + 2*e) = 0 ∨ (b + -3*d + 2*e) = 0 ∨ (2*b + -3*d + e) = 0 ∨ (a + -2*b + 3*d + -2*e) = 0 ∨ (a + -2*b + c + 2*d + -2*e) = 0 ∨ (a + -2*b + 2*c + -d) = 0 ∨ (a + -2*b + 2*c + -e) = 0 ∨ (a + -2*b + 2*c + d + -2*e) = 0 ∨ (a + -b + 3*d + -e) = 0 ∨ (a + -3*d + 2*e) = 0 ∨ (a + 3*d + -2*e) = 0 ∨ (a + b + -3*d + e) = 0 ∨ (a + b + c + -2*d + e) = 0 ∨ (a + 2*b + -3*d + 2*e) = 0 ∨ (a + 2*b + -2*d + e) = 0 ∨ (2*a + -2*b + c + 2*d + -e) = 0 ∨ (2*a + -2*b + 2*c + d + -e) = 0 ∨ (2*a + -b + 2*c + -d) = 0 ∨ (2*a + c + -2*d + e) = 0 ∨ (2*a + c + 2*d + -e) = 0 ∨ (2*a + 2*c + d + -e) = 0 ∨ (3*a + -2*b + 2*c + -d) = 0 ∨ (3*a + -2*b + 2*c + -e) = 0 ∨ (3*a + -2*b + 2*c + d + -2*e) = 0 ∨ (3*a + -b + 2*c + -d + -e) = 0 ∨ (3*a + -b + 2*c + -2*e) = 0 ∨ (3*a + -b + 2*c + d + -e) = 0 ∨ (3*a + 2*c + -d + -2*e) = 0 ∨ (3*a + 2*c + -d) = 0 ∨ (3*a + 2*c + -e) = 0 ∨ (3*a + 2*c + d + -2*e) = 0)
abbrev C10 (a b c d e : Int) : Prop := ((3*c + -2*d + e) = 0 ∨ (3*c + -d) = 0 ∨ (3*c + -e) = 0 ∨ (b + 2*c + -2*d + e) = 0 ∨ (2*b + c + -2*d + e) = 0 ∨ (a + -b + -2*c + d + e) = 0 ∨ (a + -b + -2*c + 2*d) = 0 ∨ (a + -3*c + d + e) = 0 ∨ (a + -3*c + 2*d) = 0 ∨ (a + b + c + -2*d + e) = 0 ∨ (a + 2*b + -c + -d + e) = 0 ∨ (a + 2*b + -2*d + e) = 0 ∨ (2*a + -3*c + e) = 0 ∨ (2*a + -3*c + d) = 0 ∨ (2*a + -3*c + 2*d + -e) = 0 ∨ (2*a + -c + 2*d + -e) = 0 ∨ (2*a + b + -2*c + e) = 0 ∨ (2*a + b + -2*c + d) = 0 ∨ (2*a + b + -c + -d + e) = 0 ∨ (2*a + 2*b + -c + -2*d + e) = 0 ∨ (2*a + 2*b + c + -2*d + e) = 0 ∨ (2*a + 2*b + c + -d) = 0 ∨ (2*a + 2*b + c + -e) = 0)
abbrev C11 (a b c d e : Int) : Prop := ((3*c + -d) = 0 ∨ (3*c + -e) = 0 ∨ (3*c + d + -2*e) = 0 ∨ (a + -b + -2*c + 2*e) = 0 ∨ (a + -b + -2*c + d + e) = 0 ∨ (a + -3*c + -d + e) = 0 ∨ (a + -3*c + 2*e) = 0 ∨ (a + -3*c + d + e) = 0 ∨ (a + -2*c + -d + 2*e) = 0 ∨ (a + b + 2*c + d + -e) = 0 ∨ (a + 2*b + c + d + -e) = 0 ∨ (2*a + -3*c + -d + 2*e) = 0 ∨ (2*a + -3*c + e) = 0 ∨ (2*a + -3*c + d) = 0 ∨ (2*a + b + -2*c + e) = 0 ∨ (2*a + b + -2*c + d) = 0 ∨ (2*a + b + -c + -d + e) = 0 ∨ (2*a + 2*b + d + -e) = 0 ∨ (2*a + 2*b + c + -d) = 0 ∨ (2*a + 2*b + c + -e) = 0 ∨ (2*a + 2*b + c + d + -2*e) = 0)
abbrev C12 (a b c d e : Int) : Prop := ((3*c + -d) = 0 ∨ (3*c + -e) = 0 ∨ (a + -3*c + 2*e) = 0 ∨ (a + -3*c + d + e) = 0 ∨ (a + -3*c + 2*d) = 0 ∨ (a + 3*c + -2*d) = 0 ∨ (a + 3*c + -d + -e) = 0 ∨ (a + 3*c + -2*e) = 0 ∨ (2*a + b + -2*c + e) = 0 ∨ (2*a + b + -2*c + d) = 0 ∨ (2*a + b + -c + -d + e) = 0 ∨ (2*a + b + 2*c + -d) = 0 ∨ (2*a + b + 2*c + -e) = 0 ∨ (2*a + 2*b + c + -d) = 0 ∨ (2*a + 2*b + c + -e) = 0 ∨ (3*a + 2*b + -c + -2*d) = 0 ∨ (3*a + 2*b + -c + -d + -e) = 0 ∨ (3*a + 2*b + -c + -2*e) = 0 ∨ (3*a + 2*b + -c) = 0 ∨ (3*a + 2*b + -2*d + -e) = 0 ∨ (3*a + 2*b + -d + -2*e) = 0 ∨ (3*a + 2*b + -d) = 0 ∨ (3*a + 2*b + -e) = 0 ∨ (3*a + 2*b + c + -2*d + -2*e) = 0 ∨ (3*a + 2*b + c + -2*d) = 0 ∨ (3*a + 2*b + c + -d + -e) = 0 ∨ (3*a + 2*b + c + -2*e) = 0)
abbrev C13 (a b c d e : Int) : Prop := ((3*d + -e) = 0 ∨ (c + -3*d + 2*e) = 0 ∨ (c + 3*d + -2*e) = 0 ∨ (a + -b + -2*d + 2*e) = 0 ∨ (a + -c + -3*d + e) = 0 ∨ (a + -c + -2*d + 2*e) = 0 ∨ (a + -3*d + 2*e) = 0 ∨ (a + c + -3*d + e) = 0 ∨ (a + b + c + -2*d + e) = 0 ∨ (a + b + c + 2*d + -e) = 0 ∨ (a + 2*b + c + d + -e) = 0 ∨ (2*a + -c + -3*d + 2*e) = 0 ∨ (2*a + -3*d + e) = 0 ∨ (2*a + c + -3*d + 2*e) = 0 ∨ (2*a + c + -2*d + e) = 0 ∨ (2*a + b + -c + -d + e) = 0 ∨ (2*a + b + -2*d + e) = 0 ∨ (2*a + 2*b + d + -e) = 0 ∨ (2*a + 2*b + c + -d) = 0 ∨ (2*a + 2*b + c + -e) = 0 ∨ (2*a + 2*b + c + d + -2*e) = 0)
abbrev C14 (a b c d e : Int) : Prop := ((3*d + -e) = 0 ∨ (c + -3*d + 2*e) = 0 ∨ (2*c + -3*d + e) = 0 ∨ (a + -2*c + 3*d + -2*e) = 0 ∨ (a + -c + 3*d + -e) = 0 ∨ (a + -3*d + 2*e) = 0 ∨ (a + 3*d + -2*e) = 0 ∨ (a + c + -3*d + e) = 0 ∨ (a + 2*c + -3*d + 2*e) = 0 ∨ (a + 2*c + -2*d + e) = 0 ∨ (a + b + c + -2*d + e) = 0 ∨ (a + 2*b + -2*c + d) = 0 ∨ (2*a + b + -2*c + d) = 0 ∨ (2*a + b + -2*c + 2*d + -e) = 0 ∨ (2*a + b + -c + -d + e) = 0 ∨ (2*a + b + -2*d + e) = 0 ∨ (2*a + b + 2*d + -e) = 0 ∨ (2*a + 2*b + d + -e) = 0 ∨ (3*a + 2*b + -2*c + -d) = 0 ∨ (3*a + 2*b + -2*c + -e) = 0 ∨ (3*a + 2*b + -2*c + d + -2*e) = 0 ∨ (3*a + 2*b + -2*c + d) = 0 ∨ (3*a + 2*b + -c + -d + -e) = 0 ∨ (3*a + 2*b + -c + -2*e) = 0 ∨ (3*a + 2*b + -c) = 0 ∨ (3*a + 2*b + -c + d + -e) = 0 ∨ (3*a + 2*b + -d + -2*e) = 0 ∨ (3*a + 2*b + -d) = 0 ∨ (3*a + 2*b + -e) = 0 ∨ (3*a + 2*b + d + -2*e) = 0)
abbrev C15 (a b c d e : Int) : Prop := ((3*c + -2*d + e) = 0 ∨ (3*c + -d) = 0 ∨ (3*c + -e) = 0 ∨ (b + -3*c + d + e) = 0 ∨ (b + -3*c + 2*d) = 0 ∨ (2*b + -3*c + e) = 0 ∨ (2*b + -3*c + d) = 0 ∨ (2*b + -3*c + 2*d + -e) = 0 ∨ (2*b + -c + 2*d + -e) = 0 ∨ (a + 2*c + -2*d + e) = 0 ∨ (a + b + c + -2*d + e) = 0 ∨ (a + 2*b + -2*c + e) = 0 ∨ (a + 2*b + -2*c + d) = 0 ∨ (a + 2*b + -c + -d + e) = 0 ∨ (2*a + c + -2*d + e) = 0 ∨ (2*a + b + -c + -d + e) = 0 ∨ (2*a + b + -2*d + e) = 0 ∨ (2*a + 2*b + -c + -2*d + e) = 0 ∨ (2*a + 2*b + c + -2*d + e) = 0 ∨ (2*a + 2*b + c + -d) = 0 ∨ (2*a + 2*b + c + -e) = 0)
abbrev C16 (a b c d e : Int) : Prop := ((3*c + -d) = 0 ∨ (3*c + -e) = 0 ∨ (3*c + d + -2*e) = 0 ∨ (b + -3*c + -d + e) = 0 ∨ (b + -3*c + 2*e) = 0 ∨ (b + -3*c + d + e) = 0 ∨ (b + -2*c + -d + 2*e) = 0 ∨ (2*b + -3*c + -d + 2*e) = 0 ∨ (2*b + -3*c + e) = 0 ∨ (2*b + -3*c + d) = 0 ∨ (a + b + 2*c + d + -e) = 0 ∨ (a + 2*b + -2*c + e) = 0 ∨ (a + 2*b + -2*c + d) = 0 ∨ (a + 2*b + -c + -d + e) = 0 ∨ (2*a + b + c + d + -e) = 0 ∨ (2*a + 2*b + d + -e) = 0 ∨ (2*a + 2*b + c + -d) = 0 ∨ (2*a + 2*b + c + -e) = 0 ∨ (2*a + 2*b + c + d + -2*e) = 0)
abbrev C17 (a b c d e : Int) : Prop := ((3*d + -e) = 0 ∨ (c + -3*d + 2*e) = 0 ∨ (c + 3*d + -2*e) = 0 ∨ (b + -c + -3*d + e) = 0 ∨ (b + -c + -2*d + 2*e) = 0 ∨ (b + -3*d + 2*e) = 0 ∨ (b + c + -3*d + e) = 0 ∨ (2*b + -c + -3*d + 2*e) = 0 ∨ (2*b + -3*d + e) = 0 ∨ (2*b + c + -3*d + 2*e) = 0 ∨ (2*b + c + -2*d + e) = 0 ∨ (a + b + c + -2*d + e) = 0 ∨ (a + b + c + 2*d + -e) = 0 ∨ (a + 2*b + -c + -d + e) = 0 ∨ (a + 2*b + -2*d + e) = 0 ∨ (2*a + b + c + d + -e) = 0 ∨ (2*a + 2*b + d + -e) = 0 ∨ (2*a + 2*b + c + -d) = 0 ∨ (2*a + 2*b + c + -e) = 0 ∨ (2*a + 2*b + c + d + -2*e) = 0)
abbrev C18 (a b c d e : Int) : Prop := ((3*d + -e) = 0 ∨ (c + -3*d + 2*e) = 0 ∨ (2*c + -3*d + e) = 0 ∨ (b + -2*c + 3*d + -2*e) = 0 ∨ (b + -c + 3*d + -e) = 0 ∨ (b + -3*d + 2*e) = 0 ∨ (b + 3*d + -2*e) = 0 ∨ (b + c + -3*d + e) = 0 ∨ (b + 2*c + -3*d + 2*e) = 0 ∨ (b + 2*c + -2*d + e) = 0 ∨ (a + 2*c + -2*d + e) = 0 ∨ (a + b + c + -2*d + e) = 0 ∨ (a + b + c + 2*d + -e) = 0 ∨ (2*a + -b + 2*c + -d) = 0 ∨ (2*a + 2*c + d + -e) = 0 ∨ (2*a + b + c + d + -e) = 0 ∨ (2*a + b + 2*c + -d) = 0 ∨ (2*a + b + 2*c + -e) = 0 ∨ (2*a + b + 2*c + d + -2*e) = 0)
abbrev C19 (a b c d e : Int) : Prop := ((c + -3*d + 2*e) = 0 ∨ (2*c + -3*d + e) = 0 ∨ (3*c + -3*d + 2*e) = 0 ∨ (3*c + -2*d + e) = 0 ∨ (3*c + -d) = 0 ∨ (b + -3*c + 2*d) = 0 ∨ (b + -3*c + 3*d + -e) = 0 ∨ (b + -2*c + 3*d + -2*e) = 0 ∨ (b + -c + 3*d + -e) = 0 ∨ (2*b + -3*c + d) = 0 ∨ (2*b + -3*c + 2*d + -e) = 0 ∨ (2*b + -3*c + 3*d + -2*e) = 0 ∨ (2*b + -2*c + 3*d + -e) = 0 ∨ (2*b + -c + 2*d + -e) = 0 ∨ (2*b + -c + 3*d + -2*e) = 0 ∨ (a + 2*c + -2*d + e) = 0 ∨ (a + b + c + -2*d + e) = 0 ∨ (a + 2*b + -2*c + d) = 0 ∨ (a + 2*b + -2*c + 2*d + -e) = 0 ∨ (a + 2*b + 2*d + -e) = 0 ∨ (2*a + b + c + d + -e) = 0 ∨ (2*a + 2*b + d + -e) = 0 ∨ (2*a + 2*b + c + -d) = 0 ∨ (2*a + 2*b + c + -e) = 0 ∨ (2*a + 2*b + c + d + -2*e) = 0)
abbrev C20 (a b c d e : Int) : Prop := ((3*d + -e) = 0 ∨ (2*c + -3*d + e) = 0 ∨ (b + c + -3*d + e) = 0 ∨ (b + 2*c + -2*d + e) = 0 ∨ (2*b + -3*d + e) = 0 ∨ (2*b + c + -2*d + e) = 0 ∨ (2*b + 2*c + -3*d + e) = 0 ∨ (a + b + c + 2*d + -e) = 0 ∨ (a + 2*b + 2*c + -d) = 0 ∨ (a + 2*b + 2*c + -e) = 0 ∨ (2*a + 2*c + d + -3*e) = 0 ∨ (2*a + 2*c + d + -e) = 0 ∨ (2*a + b + c + d + -3*e) = 0 ∨ (2*a + b + c + d + -e) = 0 ∨ (2*a + b + 2*c + -3*e) = 0 ∨ (2*a + b + 2*c + -e) = 0 ∨ (2*a + b + 2*c + d + -2*e) = 0 ∨ (2*a + 2*b + d + -3*e) = 0 ∨ (2*a + 2*b + d + -e) = 0 ∨ (2*a + 2*b + c + -3*e) = 0 ∨ (2*a + 2*b + c + -e) = 0 ∨ (2*a + 2*b + c + d + -2*e) = 0 ∨ (2*a + 2*b + 2*c + -d + -3*e) = 0 ∨ (2*a + 2*b + 2*c + -d + -e) = 0 ∨ (2*a + 2*b + 2*c + d + -3*e) = 0 ∨ (2*a + 2*b + 2*c + d + -e) = 0)

private theorem cList_0_to_prop (a b c d e : Int) (h : ∃ w ∈ cList_0, eval5 a b c d e w = 0) : C0 a b c d e := by
  have ho := orEval_of_exists a b c d e cList_0 h
  simp only [cList_0, orEval, eval5, Int.zero_mul, Int.one_mul, minusOneTerm, Int.zero_add, Int.add_zero] at ho
  exact ho
private theorem cList_1_to_prop (a b c d e : Int) (h : ∃ w ∈ cList_1, eval5 a b c d e w = 0) : C1 a b c d e := by
  have ho := orEval_of_exists a b c d e cList_1 h
  simp only [cList_1, orEval, eval5, Int.zero_mul, Int.one_mul, minusOneTerm, Int.zero_add, Int.add_zero] at ho
  exact ho
private theorem cList_2_to_prop (a b c d e : Int) (h : ∃ w ∈ cList_2, eval5 a b c d e w = 0) : C2 a b c d e := by
  have ho := orEval_of_exists a b c d e cList_2 h
  simp only [cList_2, orEval, eval5, Int.zero_mul, Int.one_mul, minusOneTerm, Int.zero_add, Int.add_zero] at ho
  exact ho
private theorem cList_3_to_prop (a b c d e : Int) (h : ∃ w ∈ cList_3, eval5 a b c d e w = 0) : C3 a b c d e := by
  have ho := orEval_of_exists a b c d e cList_3 h
  simp only [cList_3, orEval, eval5, Int.zero_mul, Int.one_mul, minusOneTerm, Int.zero_add, Int.add_zero] at ho
  exact ho
private theorem cList_4_to_prop (a b c d e : Int) (h : ∃ w ∈ cList_4, eval5 a b c d e w = 0) : C4 a b c d e := by
  have ho := orEval_of_exists a b c d e cList_4 h
  simp only [cList_4, orEval, eval5, Int.zero_mul, Int.one_mul, minusOneTerm, Int.zero_add, Int.add_zero] at ho
  exact ho
private theorem cList_5_to_prop (a b c d e : Int) (h : ∃ w ∈ cList_5, eval5 a b c d e w = 0) : C5 a b c d e := by
  have ho := orEval_of_exists a b c d e cList_5 h
  simp only [cList_5, orEval, eval5, Int.zero_mul, Int.one_mul, minusOneTerm, Int.zero_add, Int.add_zero] at ho
  exact ho
private theorem cList_6_to_prop (a b c d e : Int) (h : ∃ w ∈ cList_6, eval5 a b c d e w = 0) : C6 a b c d e := by
  have ho := orEval_of_exists a b c d e cList_6 h
  simp only [cList_6, orEval, eval5, Int.zero_mul, Int.one_mul, minusOneTerm, Int.zero_add, Int.add_zero] at ho
  exact ho
private theorem cList_7_to_prop (a b c d e : Int) (h : ∃ w ∈ cList_7, eval5 a b c d e w = 0) : C7 a b c d e := by
  have ho := orEval_of_exists a b c d e cList_7 h
  simp only [cList_7, orEval, eval5, Int.zero_mul, Int.one_mul, minusOneTerm, Int.zero_add, Int.add_zero] at ho
  exact ho
private theorem cList_8_to_prop (a b c d e : Int) (h : ∃ w ∈ cList_8, eval5 a b c d e w = 0) : C8 a b c d e := by
  have ho := orEval_of_exists a b c d e cList_8 h
  simp only [cList_8, orEval, eval5, Int.zero_mul, Int.one_mul, minusOneTerm, Int.zero_add, Int.add_zero] at ho
  exact ho
private theorem cList_9_to_prop (a b c d e : Int) (h : ∃ w ∈ cList_9, eval5 a b c d e w = 0) : C9 a b c d e := by
  have ho := orEval_of_exists a b c d e cList_9 h
  simp only [cList_9, orEval, eval5, Int.zero_mul, Int.one_mul, minusOneTerm, Int.zero_add, Int.add_zero] at ho
  exact ho
private theorem cList_10_to_prop (a b c d e : Int) (h : ∃ w ∈ cList_10, eval5 a b c d e w = 0) : C10 a b c d e := by
  have ho := orEval_of_exists a b c d e cList_10 h
  simp only [cList_10, orEval, eval5, Int.zero_mul, Int.one_mul, minusOneTerm, Int.zero_add, Int.add_zero] at ho
  exact ho
private theorem cList_11_to_prop (a b c d e : Int) (h : ∃ w ∈ cList_11, eval5 a b c d e w = 0) : C11 a b c d e := by
  have ho := orEval_of_exists a b c d e cList_11 h
  simp only [cList_11, orEval, eval5, Int.zero_mul, Int.one_mul, minusOneTerm, Int.zero_add, Int.add_zero] at ho
  exact ho
private theorem cList_12_to_prop (a b c d e : Int) (h : ∃ w ∈ cList_12, eval5 a b c d e w = 0) : C12 a b c d e := by
  have ho := orEval_of_exists a b c d e cList_12 h
  simp only [cList_12, orEval, eval5, Int.zero_mul, Int.one_mul, minusOneTerm, Int.zero_add, Int.add_zero] at ho
  exact ho
private theorem cList_13_to_prop (a b c d e : Int) (h : ∃ w ∈ cList_13, eval5 a b c d e w = 0) : C13 a b c d e := by
  have ho := orEval_of_exists a b c d e cList_13 h
  simp only [cList_13, orEval, eval5, Int.zero_mul, Int.one_mul, minusOneTerm, Int.zero_add, Int.add_zero] at ho
  exact ho
private theorem cList_14_to_prop (a b c d e : Int) (h : ∃ w ∈ cList_14, eval5 a b c d e w = 0) : C14 a b c d e := by
  have ho := orEval_of_exists a b c d e cList_14 h
  simp only [cList_14, orEval, eval5, Int.zero_mul, Int.one_mul, minusOneTerm, Int.zero_add, Int.add_zero] at ho
  exact ho
private theorem cList_15_to_prop (a b c d e : Int) (h : ∃ w ∈ cList_15, eval5 a b c d e w = 0) : C15 a b c d e := by
  have ho := orEval_of_exists a b c d e cList_15 h
  simp only [cList_15, orEval, eval5, Int.zero_mul, Int.one_mul, minusOneTerm, Int.zero_add, Int.add_zero] at ho
  exact ho
private theorem cList_16_to_prop (a b c d e : Int) (h : ∃ w ∈ cList_16, eval5 a b c d e w = 0) : C16 a b c d e := by
  have ho := orEval_of_exists a b c d e cList_16 h
  simp only [cList_16, orEval, eval5, Int.zero_mul, Int.one_mul, minusOneTerm, Int.zero_add, Int.add_zero] at ho
  exact ho
private theorem cList_17_to_prop (a b c d e : Int) (h : ∃ w ∈ cList_17, eval5 a b c d e w = 0) : C17 a b c d e := by
  have ho := orEval_of_exists a b c d e cList_17 h
  simp only [cList_17, orEval, eval5, Int.zero_mul, Int.one_mul, minusOneTerm, Int.zero_add, Int.add_zero] at ho
  exact ho
private theorem cList_18_to_prop (a b c d e : Int) (h : ∃ w ∈ cList_18, eval5 a b c d e w = 0) : C18 a b c d e := by
  have ho := orEval_of_exists a b c d e cList_18 h
  simp only [cList_18, orEval, eval5, Int.zero_mul, Int.one_mul, minusOneTerm, Int.zero_add, Int.add_zero] at ho
  exact ho
private theorem cList_19_to_prop (a b c d e : Int) (h : ∃ w ∈ cList_19, eval5 a b c d e w = 0) : C19 a b c d e := by
  have ho := orEval_of_exists a b c d e cList_19 h
  simp only [cList_19, orEval, eval5, Int.zero_mul, Int.one_mul, minusOneTerm, Int.zero_add, Int.add_zero] at ho
  exact ho
private theorem cList_20_to_prop (a b c d e : Int) (h : ∃ w ∈ cList_20, eval5 a b c d e w = 0) : C20 a b c d e := by
  have ho := orEval_of_exists a b c d e cList_20 h
  simp only [cList_20, orEval, eval5, Int.zero_mul, Int.one_mul, minusOneTerm, Int.zero_add, Int.add_zero] at ho
  exact ho

theorem direct_clauses_all (a b c d e : Int)
    (h0 : 0<a) (h1 : a<b) (h2 : b<c) (h3 : c<d) (h4 : d<e)
    (hoa : a % 2 = 1) (hob : b % 2 = 1) (hoc : c % 2 = 1) (hod : d % 2 = 1) (hoe : e % 2 = 1)
    (hNZ : ∀ x ∈ ([(a), (b), (c), (d), (e), (a + b + -c), (a + b + -d), (a + b + -e), (a + c + -d), (a + c + -e), (a + d + -e), (b + c + -d), (b + c + -e), (b + d + -e), (c + d + -e), (a + -b + -c + -d + e), (-a + b + -c + -d + e), (-a + -b + c + -d + e), (-a + -b + -c + d + e)] : List Int), x ≠ 0)
    (hPair : ∀ i j : Nat, i < j → j < 19 → ([(a), (b), (c), (d), (e), (a + b + -c), (a + b + -d), (a + b + -e), (a + c + -d), (a + c + -e), (a + d + -e), (b + c + -d), (b + c + -e), (b + d + -e), (c + d + -e), (a + -b + -c + -d + e), (-a + b + -c + -d + e), (-a + -b + c + -d + e), (-a + -b + -c + d + e)] : List Int).getD i 0 ≠ ([(a), (b), (c), (d), (e), (a + b + -c), (a + b + -d), (a + b + -e), (a + c + -d), (a + c + -e), (a + d + -e), (b + c + -d), (b + c + -e), (b + d + -e), (c + d + -e), (a + -b + -c + -d + e), (-a + b + -c + -d + e), (-a + -b + c + -d + e), (-a + -b + -c + d + e)] : List Int).getD j 0 ∧ ([(a), (b), (c), (d), (e), (a + b + -c), (a + b + -d), (a + b + -e), (a + c + -d), (a + c + -e), (a + d + -e), (b + c + -d), (b + c + -e), (b + d + -e), (c + d + -e), (a + -b + -c + -d + e), (-a + b + -c + -d + e), (-a + -b + c + -d + e), (-a + -b + -c + d + e)] : List Int).getD i 0 ≠ -([(a), (b), (c), (d), (e), (a + b + -c), (a + b + -d), (a + b + -e), (a + c + -d), (a + c + -e), (a + d + -e), (b + c + -d), (b + c + -e), (b + d + -e), (c + d + -e), (a + -b + -c + -d + e), (-a + b + -c + -d + e), (-a + -b + c + -d + e), (-a + -b + -c + d + e)] : List Int).getD j 0)
    (hBase : ∀ k1 k2 k3 k4 k5 : Int, (k1=-1 ∨ k1=0 ∨ k1=1) → (k2=-1 ∨ k2=0 ∨ k2=1) → (k3=-1 ∨ k3=0 ∨ k3=1) → (k4=-1 ∨ k4=0 ∨ k4=1) → (k5=-1 ∨ k5=0 ∨ k5=1) → (k1+k2+k3+k4+k5)%2=0 → (k1≠0 ∨ k2≠0 ∨ k3≠0 ∨ k4≠0 ∨ k5≠0) → k1*a+k2*b+k3*c+k4*d+k5*e≠0)
    (hBound : ∀ i : Nat, 5 ≤ i → i < 19 → -([0, 0, 0, 0, 0, a, a, a, a, a, a, b, b, b, c, a, a, a, a] : List Int).getD i 0 < ([(a), (b), (c), (d), (e), (a + b + -c), (a + b + -d), (a + b + -e), (a + c + -d), (a + c + -e), (a + d + -e), (b + c + -d), (b + c + -e), (b + d + -e), (c + d + -e), (a + -b + -c + -d + e), (-a + b + -c + -d + e), (-a + -b + c + -d + e), (-a + -b + -c + d + e)] : List Int).getD i 0 ∧ ([(a), (b), (c), (d), (e), (a + b + -c), (a + b + -d), (a + b + -e), (a + c + -d), (a + c + -e), (a + d + -e), (b + c + -d), (b + c + -e), (b + d + -e), (c + d + -e), (a + -b + -c + -d + e), (-a + b + -c + -d + e), (-a + -b + c + -d + e), (-a + -b + -c + d + e)] : List Int).getD i 0 < ([0, 0, 0, 0, 0, a, a, a, a, a, a, b, b, b, c, a, a, a, a] : List Int).getD i 0)
    (hd0 : ∃ k1 k2 k3 k4 k5 k6 : Int, (k1=-1 ∨ k1=0 ∨ k1=1) ∧ (k2=-1 ∨ k2=0 ∨ k2=1) ∧ (k3=-1 ∨ k3=0 ∨ k3=1) ∧ (k4=-1 ∨ k4=0 ∨ k4=1) ∧ (k5=-1 ∨ k5=0 ∨ k5=1) ∧ (k6=-1 ∨ k6=0 ∨ k6=1) ∧ (k1+k2+k3+k4+k5+k6)%2=0 ∧ (k1≠0 ∨ k2≠0 ∨ k3≠0 ∨ k4≠0 ∨ k5≠0 ∨ k6≠0) ∧ k1 * (a) + k2 * (b) + k3 * (c) + k4 * (e) + k5 * (a + b + -d) + k6 * (a + d + -e) = 0)
    (hd1 : ∃ k1 k2 k3 k4 k5 k6 : Int, (k1=-1 ∨ k1=0 ∨ k1=1) ∧ (k2=-1 ∨ k2=0 ∨ k2=1) ∧ (k3=-1 ∨ k3=0 ∨ k3=1) ∧ (k4=-1 ∨ k4=0 ∨ k4=1) ∧ (k5=-1 ∨ k5=0 ∨ k5=1) ∧ (k6=-1 ∨ k6=0 ∨ k6=1) ∧ (k1+k2+k3+k4+k5+k6)%2=0 ∧ (k1≠0 ∨ k2≠0 ∨ k3≠0 ∨ k4≠0 ∨ k5≠0 ∨ k6≠0) ∧ k1 * (a) + k2 * (b) + k3 * (c) + k4 * (e) + k5 * (a + c + -d) + k6 * (a + d + -e) = 0)
    (hd2 : ∃ k1 k2 k3 k4 k5 k6 : Int, (k1=-1 ∨ k1=0 ∨ k1=1) ∧ (k2=-1 ∨ k2=0 ∨ k2=1) ∧ (k3=-1 ∨ k3=0 ∨ k3=1) ∧ (k4=-1 ∨ k4=0 ∨ k4=1) ∧ (k5=-1 ∨ k5=0 ∨ k5=1) ∧ (k6=-1 ∨ k6=0 ∨ k6=1) ∧ (k1+k2+k3+k4+k5+k6)%2=0 ∧ (k1≠0 ∨ k2≠0 ∨ k3≠0 ∨ k4≠0 ∨ k5≠0 ∨ k6≠0) ∧ k1 * (a) + k2 * (b) + k3 * (c) + k4 * (e) + k5 * (a + c + -d) + k6 * (c + d + -e) = 0)
    (hd3 : ∃ k1 k2 k3 k4 k5 k6 : Int, (k1=-1 ∨ k1=0 ∨ k1=1) ∧ (k2=-1 ∨ k2=0 ∨ k2=1) ∧ (k3=-1 ∨ k3=0 ∨ k3=1) ∧ (k4=-1 ∨ k4=0 ∨ k4=1) ∧ (k5=-1 ∨ k5=0 ∨ k5=1) ∧ (k6=-1 ∨ k6=0 ∨ k6=1) ∧ (k1+k2+k3+k4+k5+k6)%2=0 ∧ (k1≠0 ∨ k2≠0 ∨ k3≠0 ∨ k4≠0 ∨ k5≠0 ∨ k6≠0) ∧ k1 * (a) + k2 * (b) + k3 * (c) + k4 * (e) + k5 * (b + c + -d) + k6 * (c + d + -e) = 0)
    (hd4 : ∃ k1 k2 k3 k4 k5 k6 : Int, (k1=-1 ∨ k1=0 ∨ k1=1) ∧ (k2=-1 ∨ k2=0 ∨ k2=1) ∧ (k3=-1 ∨ k3=0 ∨ k3=1) ∧ (k4=-1 ∨ k4=0 ∨ k4=1) ∧ (k5=-1 ∨ k5=0 ∨ k5=1) ∧ (k6=-1 ∨ k6=0 ∨ k6=1) ∧ (k1+k2+k3+k4+k5+k6)%2=0 ∧ (k1≠0 ∨ k2≠0 ∨ k3≠0 ∨ k4≠0 ∨ k5≠0 ∨ k6≠0) ∧ k1 * (a) + k2 * (b) + k3 * (d) + k4 * (e) + k5 * (a + b + -c) + k6 * (a + c + -d) = 0)
    (hd5 : ∃ k1 k2 k3 k4 k5 k6 : Int, (k1=-1 ∨ k1=0 ∨ k1=1) ∧ (k2=-1 ∨ k2=0 ∨ k2=1) ∧ (k3=-1 ∨ k3=0 ∨ k3=1) ∧ (k4=-1 ∨ k4=0 ∨ k4=1) ∧ (k5=-1 ∨ k5=0 ∨ k5=1) ∧ (k6=-1 ∨ k6=0 ∨ k6=1) ∧ (k1+k2+k3+k4+k5+k6)%2=0 ∧ (k1≠0 ∨ k2≠0 ∨ k3≠0 ∨ k4≠0 ∨ k5≠0 ∨ k6≠0) ∧ k1 * (a) + k2 * (b) + k3 * (d) + k4 * (e) + k5 * (a + b + -c) + k6 * (a + c + -e) = 0)
    (hd6 : ∃ k1 k2 k3 k4 k5 k6 : Int, (k1=-1 ∨ k1=0 ∨ k1=1) ∧ (k2=-1 ∨ k2=0 ∨ k2=1) ∧ (k3=-1 ∨ k3=0 ∨ k3=1) ∧ (k4=-1 ∨ k4=0 ∨ k4=1) ∧ (k5=-1 ∨ k5=0 ∨ k5=1) ∧ (k6=-1 ∨ k6=0 ∨ k6=1) ∧ (k1+k2+k3+k4+k5+k6)%2=0 ∧ (k1≠0 ∨ k2≠0 ∨ k3≠0 ∨ k4≠0 ∨ k5≠0 ∨ k6≠0) ∧ k1 * (a) + k2 * (b) + k3 * (d) + k4 * (e) + k5 * (a + b + -c) + k6 * (b + c + -d) = 0)
    (hd7 : ∃ k1 k2 k3 k4 k5 k6 : Int, (k1=-1 ∨ k1=0 ∨ k1=1) ∧ (k2=-1 ∨ k2=0 ∨ k2=1) ∧ (k3=-1 ∨ k3=0 ∨ k3=1) ∧ (k4=-1 ∨ k4=0 ∨ k4=1) ∧ (k5=-1 ∨ k5=0 ∨ k5=1) ∧ (k6=-1 ∨ k6=0 ∨ k6=1) ∧ (k1+k2+k3+k4+k5+k6)%2=0 ∧ (k1≠0 ∨ k2≠0 ∨ k3≠0 ∨ k4≠0 ∨ k5≠0 ∨ k6≠0) ∧ k1 * (a) + k2 * (b) + k3 * (d) + k4 * (e) + k5 * (a + b + -c) + k6 * (b + c + -e) = 0)
    (hd8 : ∃ k1 k2 k3 k4 k5 k6 : Int, (k1=-1 ∨ k1=0 ∨ k1=1) ∧ (k2=-1 ∨ k2=0 ∨ k2=1) ∧ (k3=-1 ∨ k3=0 ∨ k3=1) ∧ (k4=-1 ∨ k4=0 ∨ k4=1) ∧ (k5=-1 ∨ k5=0 ∨ k5=1) ∧ (k6=-1 ∨ k6=0 ∨ k6=1) ∧ (k1+k2+k3+k4+k5+k6)%2=0 ∧ (k1≠0 ∨ k2≠0 ∨ k3≠0 ∨ k4≠0 ∨ k5≠0 ∨ k6≠0) ∧ k1 * (a) + k2 * (b) + k3 * (d) + k4 * (e) + k5 * (a + c + -d) + k6 * (c + d + -e) = 0)
    (hd9 : ∃ k1 k2 k3 k4 k5 k6 : Int, (k1=-1 ∨ k1=0 ∨ k1=1) ∧ (k2=-1 ∨ k2=0 ∨ k2=1) ∧ (k3=-1 ∨ k3=0 ∨ k3=1) ∧ (k4=-1 ∨ k4=0 ∨ k4=1) ∧ (k5=-1 ∨ k5=0 ∨ k5=1) ∧ (k6=-1 ∨ k6=0 ∨ k6=1) ∧ (k1+k2+k3+k4+k5+k6)%2=0 ∧ (k1≠0 ∨ k2≠0 ∨ k3≠0 ∨ k4≠0 ∨ k5≠0 ∨ k6≠0) ∧ k1 * (a) + k2 * (b) + k3 * (d) + k4 * (e) + k5 * (a + c + -d) + k6 * (-a + b + -c + -d + e) = 0)
    (hd10 : ∃ k1 k2 k3 k4 k5 k6 : Int, (k1=-1 ∨ k1=0 ∨ k1=1) ∧ (k2=-1 ∨ k2=0 ∨ k2=1) ∧ (k3=-1 ∨ k3=0 ∨ k3=1) ∧ (k4=-1 ∨ k4=0 ∨ k4=1) ∧ (k5=-1 ∨ k5=0 ∨ k5=1) ∧ (k6=-1 ∨ k6=0 ∨ k6=1) ∧ (k1+k2+k3+k4+k5+k6)%2=0 ∧ (k1≠0 ∨ k2≠0 ∨ k3≠0 ∨ k4≠0 ∨ k5≠0 ∨ k6≠0) ∧ k1 * (a) + k2 * (c) + k3 * (d) + k4 * (e) + k5 * (a + b + -c) + k6 * (b + c + -d) = 0)
    (hd11 : ∃ k1 k2 k3 k4 k5 k6 : Int, (k1=-1 ∨ k1=0 ∨ k1=1) ∧ (k2=-1 ∨ k2=0 ∨ k2=1) ∧ (k3=-1 ∨ k3=0 ∨ k3=1) ∧ (k4=-1 ∨ k4=0 ∨ k4=1) ∧ (k5=-1 ∨ k5=0 ∨ k5=1) ∧ (k6=-1 ∨ k6=0 ∨ k6=1) ∧ (k1+k2+k3+k4+k5+k6)%2=0 ∧ (k1≠0 ∨ k2≠0 ∨ k3≠0 ∨ k4≠0 ∨ k5≠0 ∨ k6≠0) ∧ k1 * (a) + k2 * (c) + k3 * (d) + k4 * (e) + k5 * (a + b + -c) + k6 * (b + c + -e) = 0)
    (hd12 : ∃ k1 k2 k3 k4 k5 k6 : Int, (k1=-1 ∨ k1=0 ∨ k1=1) ∧ (k2=-1 ∨ k2=0 ∨ k2=1) ∧ (k3=-1 ∨ k3=0 ∨ k3=1) ∧ (k4=-1 ∨ k4=0 ∨ k4=1) ∧ (k5=-1 ∨ k5=0 ∨ k5=1) ∧ (k6=-1 ∨ k6=0 ∨ k6=1) ∧ (k1+k2+k3+k4+k5+k6)%2=0 ∧ (k1≠0 ∨ k2≠0 ∨ k3≠0 ∨ k4≠0 ∨ k5≠0 ∨ k6≠0) ∧ k1 * (a) + k2 * (c) + k3 * (d) + k4 * (e) + k5 * (a + b + -c) + k6 * (-a + -b + -c + d + e) = 0)
    (hd13 : ∃ k1 k2 k3 k4 k5 k6 : Int, (k1=-1 ∨ k1=0 ∨ k1=1) ∧ (k2=-1 ∨ k2=0 ∨ k2=1) ∧ (k3=-1 ∨ k3=0 ∨ k3=1) ∧ (k4=-1 ∨ k4=0 ∨ k4=1) ∧ (k5=-1 ∨ k5=0 ∨ k5=1) ∧ (k6=-1 ∨ k6=0 ∨ k6=1) ∧ (k1+k2+k3+k4+k5+k6)%2=0 ∧ (k1≠0 ∨ k2≠0 ∨ k3≠0 ∨ k4≠0 ∨ k5≠0 ∨ k6≠0) ∧ k1 * (a) + k2 * (c) + k3 * (d) + k4 * (e) + k5 * (a + b + -d) + k6 * (b + d + -e) = 0)
    (hd14 : ∃ k1 k2 k3 k4 k5 k6 : Int, (k1=-1 ∨ k1=0 ∨ k1=1) ∧ (k2=-1 ∨ k2=0 ∨ k2=1) ∧ (k3=-1 ∨ k3=0 ∨ k3=1) ∧ (k4=-1 ∨ k4=0 ∨ k4=1) ∧ (k5=-1 ∨ k5=0 ∨ k5=1) ∧ (k6=-1 ∨ k6=0 ∨ k6=1) ∧ (k1+k2+k3+k4+k5+k6)%2=0 ∧ (k1≠0 ∨ k2≠0 ∨ k3≠0 ∨ k4≠0 ∨ k5≠0 ∨ k6≠0) ∧ k1 * (a) + k2 * (c) + k3 * (d) + k4 * (e) + k5 * (a + b + -d) + k6 * (-a + -b + c + -d + e) = 0)
    (hd15 : ∃ k1 k2 k3 k4 k5 k6 : Int, (k1=-1 ∨ k1=0 ∨ k1=1) ∧ (k2=-1 ∨ k2=0 ∨ k2=1) ∧ (k3=-1 ∨ k3=0 ∨ k3=1) ∧ (k4=-1 ∨ k4=0 ∨ k4=1) ∧ (k5=-1 ∨ k5=0 ∨ k5=1) ∧ (k6=-1 ∨ k6=0 ∨ k6=1) ∧ (k1+k2+k3+k4+k5+k6)%2=0 ∧ (k1≠0 ∨ k2≠0 ∨ k3≠0 ∨ k4≠0 ∨ k5≠0 ∨ k6≠0) ∧ k1 * (b) + k2 * (c) + k3 * (d) + k4 * (e) + k5 * (a + b + -c) + k6 * (a + c + -d) = 0)
    (hd16 : ∃ k1 k2 k3 k4 k5 k6 : Int, (k1=-1 ∨ k1=0 ∨ k1=1) ∧ (k2=-1 ∨ k2=0 ∨ k2=1) ∧ (k3=-1 ∨ k3=0 ∨ k3=1) ∧ (k4=-1 ∨ k4=0 ∨ k4=1) ∧ (k5=-1 ∨ k5=0 ∨ k5=1) ∧ (k6=-1 ∨ k6=0 ∨ k6=1) ∧ (k1+k2+k3+k4+k5+k6)%2=0 ∧ (k1≠0 ∨ k2≠0 ∨ k3≠0 ∨ k4≠0 ∨ k5≠0 ∨ k6≠0) ∧ k1 * (b) + k2 * (c) + k3 * (d) + k4 * (e) + k5 * (a + b + -c) + k6 * (a + c + -e) = 0)
    (hd17 : ∃ k1 k2 k3 k4 k5 k6 : Int, (k1=-1 ∨ k1=0 ∨ k1=1) ∧ (k2=-1 ∨ k2=0 ∨ k2=1) ∧ (k3=-1 ∨ k3=0 ∨ k3=1) ∧ (k4=-1 ∨ k4=0 ∨ k4=1) ∧ (k5=-1 ∨ k5=0 ∨ k5=1) ∧ (k6=-1 ∨ k6=0 ∨ k6=1) ∧ (k1+k2+k3+k4+k5+k6)%2=0 ∧ (k1≠0 ∨ k2≠0 ∨ k3≠0 ∨ k4≠0 ∨ k5≠0 ∨ k6≠0) ∧ k1 * (b) + k2 * (c) + k3 * (d) + k4 * (e) + k5 * (a + b + -d) + k6 * (a + d + -e) = 0)
    (hd18 : ∃ k1 k2 k3 k4 k5 k6 : Int, (k1=-1 ∨ k1=0 ∨ k1=1) ∧ (k2=-1 ∨ k2=0 ∨ k2=1) ∧ (k3=-1 ∨ k3=0 ∨ k3=1) ∧ (k4=-1 ∨ k4=0 ∨ k4=1) ∧ (k5=-1 ∨ k5=0 ∨ k5=1) ∧ (k6=-1 ∨ k6=0 ∨ k6=1) ∧ (k1+k2+k3+k4+k5+k6)%2=0 ∧ (k1≠0 ∨ k2≠0 ∨ k3≠0 ∨ k4≠0 ∨ k5≠0 ∨ k6≠0) ∧ k1 * (b) + k2 * (c) + k3 * (d) + k4 * (e) + k5 * (a + c + -d) + k6 * (a + d + -e) = 0)
    (hd19 : ∃ k1 k2 k3 k4 k5 k6 : Int, (k1=-1 ∨ k1=0 ∨ k1=1) ∧ (k2=-1 ∨ k2=0 ∨ k2=1) ∧ (k3=-1 ∨ k3=0 ∨ k3=1) ∧ (k4=-1 ∨ k4=0 ∨ k4=1) ∧ (k5=-1 ∨ k5=0 ∨ k5=1) ∧ (k6=-1 ∨ k6=0 ∨ k6=1) ∧ (k1+k2+k3+k4+k5+k6)%2=0 ∧ (k1≠0 ∨ k2≠0 ∨ k3≠0 ∨ k4≠0 ∨ k5≠0 ∨ k6≠0) ∧ k1 * (b) + k2 * (c) + k3 * (d) + k4 * (e) + k5 * (a + c + -d) + k6 * (-a + -b + c + -d + e) = 0)
    (hd20 : ∃ k1 k2 k3 k4 k5 k6 : Int, (k1=-1 ∨ k1=0 ∨ k1=1) ∧ (k2=-1 ∨ k2=0 ∨ k2=1) ∧ (k3=-1 ∨ k3=0 ∨ k3=1) ∧ (k4=-1 ∨ k4=0 ∨ k4=1) ∧ (k5=-1 ∨ k5=0 ∨ k5=1) ∧ (k6=-1 ∨ k6=0 ∨ k6=1) ∧ (k1+k2+k3+k4+k5+k6)%2=0 ∧ (k1≠0 ∨ k2≠0 ∨ k3≠0 ∨ k4≠0 ∨ k5≠0 ∨ k6≠0) ∧ k1 * (b) + k2 * (c) + k3 * (d) + k4 * (e) + k5 * (a + d + -e) + k6 * (-a + -b + -c + d + e) = 0)
    : C0 a b c d e ∧ C1 a b c d e ∧ C2 a b c d e ∧ C3 a b c d e ∧ C4 a b c d e ∧ C5 a b c d e ∧ C6 a b c d e ∧ C7 a b c d e ∧ C8 a b c d e ∧ C9 a b c d e ∧ C10 a b c d e ∧ C11 a b c d e ∧ C12 a b c d e ∧ C13 a b c d e ∧ C14 a b c d e ∧ C15 a b c d e ∧ C16 a b c d e ∧ C17 a b c d e ∧ C18 a b c d e ∧ C19 a b c d e ∧ C20 a b c d e := by
  have hNZL := nzList_sound a b c d e h0 h1 h2 h3 h4 hNZ hPair hBase hBound
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rcases hd0 with ⟨k1, k2, k3, k4, k5, k6, hk1, hk2, hk3, hk4, hk5, hk6, hev, hne, hsum⟩
    apply cList_0_to_prop
    exact check6_sound a b c d e h0 h1 h2 h3 h4 hoa hob hoc hod hoe hNZL ⟨1,0,0,0,0⟩ ⟨0,1,0,0,0⟩ ⟨0,0,1,0,0⟩ ⟨0,0,0,0,1⟩ ⟨1,1,0,-1,0⟩ ⟨1,0,0,1,-1⟩ cList_0 wList_0 chk_0 k1 k2 k3 k4 k5 k6 hk1 hk2 hk3 hk4 hk5 hk6 hev hne (by simpa only [eval5, Int.zero_mul, Int.one_mul, minusOneTerm, Int.zero_add, Int.add_zero] using hsum)
  · rcases hd1 with ⟨k1, k2, k3, k4, k5, k6, hk1, hk2, hk3, hk4, hk5, hk6, hev, hne, hsum⟩
    apply cList_1_to_prop
    exact check6_sound a b c d e h0 h1 h2 h3 h4 hoa hob hoc hod hoe hNZL ⟨1,0,0,0,0⟩ ⟨0,1,0,0,0⟩ ⟨0,0,1,0,0⟩ ⟨0,0,0,0,1⟩ ⟨1,0,1,-1,0⟩ ⟨1,0,0,1,-1⟩ cList_1 wList_1 chk_1 k1 k2 k3 k4 k5 k6 hk1 hk2 hk3 hk4 hk5 hk6 hev hne (by simpa only [eval5, Int.zero_mul, Int.one_mul, minusOneTerm, Int.zero_add, Int.add_zero] using hsum)
  · rcases hd2 with ⟨k1, k2, k3, k4, k5, k6, hk1, hk2, hk3, hk4, hk5, hk6, hev, hne, hsum⟩
    apply cList_2_to_prop
    exact check6_sound a b c d e h0 h1 h2 h3 h4 hoa hob hoc hod hoe hNZL ⟨1,0,0,0,0⟩ ⟨0,1,0,0,0⟩ ⟨0,0,1,0,0⟩ ⟨0,0,0,0,1⟩ ⟨1,0,1,-1,0⟩ ⟨0,0,1,1,-1⟩ cList_2 wList_2 chk_2 k1 k2 k3 k4 k5 k6 hk1 hk2 hk3 hk4 hk5 hk6 hev hne (by simpa only [eval5, Int.zero_mul, Int.one_mul, minusOneTerm, Int.zero_add, Int.add_zero] using hsum)
  · rcases hd3 with ⟨k1, k2, k3, k4, k5, k6, hk1, hk2, hk3, hk4, hk5, hk6, hev, hne, hsum⟩
    apply cList_3_to_prop
    exact check6_sound a b c d e h0 h1 h2 h3 h4 hoa hob hoc hod hoe hNZL ⟨1,0,0,0,0⟩ ⟨0,1,0,0,0⟩ ⟨0,0,1,0,0⟩ ⟨0,0,0,0,1⟩ ⟨0,1,1,-1,0⟩ ⟨0,0,1,1,-1⟩ cList_3 wList_3 chk_3 k1 k2 k3 k4 k5 k6 hk1 hk2 hk3 hk4 hk5 hk6 hev hne (by simpa only [eval5, Int.zero_mul, Int.one_mul, minusOneTerm, Int.zero_add, Int.add_zero] using hsum)
  · rcases hd4 with ⟨k1, k2, k3, k4, k5, k6, hk1, hk2, hk3, hk4, hk5, hk6, hev, hne, hsum⟩
    apply cList_4_to_prop
    exact check6_sound a b c d e h0 h1 h2 h3 h4 hoa hob hoc hod hoe hNZL ⟨1,0,0,0,0⟩ ⟨0,1,0,0,0⟩ ⟨0,0,0,1,0⟩ ⟨0,0,0,0,1⟩ ⟨1,1,-1,0,0⟩ ⟨1,0,1,-1,0⟩ cList_4 wList_4 chk_4 k1 k2 k3 k4 k5 k6 hk1 hk2 hk3 hk4 hk5 hk6 hev hne (by simpa only [eval5, Int.zero_mul, Int.one_mul, minusOneTerm, Int.zero_add, Int.add_zero] using hsum)
  · rcases hd5 with ⟨k1, k2, k3, k4, k5, k6, hk1, hk2, hk3, hk4, hk5, hk6, hev, hne, hsum⟩
    apply cList_5_to_prop
    exact check6_sound a b c d e h0 h1 h2 h3 h4 hoa hob hoc hod hoe hNZL ⟨1,0,0,0,0⟩ ⟨0,1,0,0,0⟩ ⟨0,0,0,1,0⟩ ⟨0,0,0,0,1⟩ ⟨1,1,-1,0,0⟩ ⟨1,0,1,0,-1⟩ cList_5 wList_5 chk_5 k1 k2 k3 k4 k5 k6 hk1 hk2 hk3 hk4 hk5 hk6 hev hne (by simpa only [eval5, Int.zero_mul, Int.one_mul, minusOneTerm, Int.zero_add, Int.add_zero] using hsum)
  · rcases hd6 with ⟨k1, k2, k3, k4, k5, k6, hk1, hk2, hk3, hk4, hk5, hk6, hev, hne, hsum⟩
    apply cList_6_to_prop
    exact check6_sound a b c d e h0 h1 h2 h3 h4 hoa hob hoc hod hoe hNZL ⟨1,0,0,0,0⟩ ⟨0,1,0,0,0⟩ ⟨0,0,0,1,0⟩ ⟨0,0,0,0,1⟩ ⟨1,1,-1,0,0⟩ ⟨0,1,1,-1,0⟩ cList_6 wList_6 chk_6 k1 k2 k3 k4 k5 k6 hk1 hk2 hk3 hk4 hk5 hk6 hev hne (by simpa only [eval5, Int.zero_mul, Int.one_mul, minusOneTerm, Int.zero_add, Int.add_zero] using hsum)
  · rcases hd7 with ⟨k1, k2, k3, k4, k5, k6, hk1, hk2, hk3, hk4, hk5, hk6, hev, hne, hsum⟩
    apply cList_7_to_prop
    exact check6_sound a b c d e h0 h1 h2 h3 h4 hoa hob hoc hod hoe hNZL ⟨1,0,0,0,0⟩ ⟨0,1,0,0,0⟩ ⟨0,0,0,1,0⟩ ⟨0,0,0,0,1⟩ ⟨1,1,-1,0,0⟩ ⟨0,1,1,0,-1⟩ cList_7 wList_7 chk_7 k1 k2 k3 k4 k5 k6 hk1 hk2 hk3 hk4 hk5 hk6 hev hne (by simpa only [eval5, Int.zero_mul, Int.one_mul, minusOneTerm, Int.zero_add, Int.add_zero] using hsum)
  · rcases hd8 with ⟨k1, k2, k3, k4, k5, k6, hk1, hk2, hk3, hk4, hk5, hk6, hev, hne, hsum⟩
    apply cList_8_to_prop
    exact check6_sound a b c d e h0 h1 h2 h3 h4 hoa hob hoc hod hoe hNZL ⟨1,0,0,0,0⟩ ⟨0,1,0,0,0⟩ ⟨0,0,0,1,0⟩ ⟨0,0,0,0,1⟩ ⟨1,0,1,-1,0⟩ ⟨0,0,1,1,-1⟩ cList_8 wList_8 chk_8 k1 k2 k3 k4 k5 k6 hk1 hk2 hk3 hk4 hk5 hk6 hev hne (by simpa only [eval5, Int.zero_mul, Int.one_mul, minusOneTerm, Int.zero_add, Int.add_zero] using hsum)
  · rcases hd9 with ⟨k1, k2, k3, k4, k5, k6, hk1, hk2, hk3, hk4, hk5, hk6, hev, hne, hsum⟩
    apply cList_9_to_prop
    exact check6_sound a b c d e h0 h1 h2 h3 h4 hoa hob hoc hod hoe hNZL ⟨1,0,0,0,0⟩ ⟨0,1,0,0,0⟩ ⟨0,0,0,1,0⟩ ⟨0,0,0,0,1⟩ ⟨1,0,1,-1,0⟩ ⟨-1,1,-1,-1,1⟩ cList_9 wList_9 chk_9 k1 k2 k3 k4 k5 k6 hk1 hk2 hk3 hk4 hk5 hk6 hev hne (by simpa only [eval5, Int.zero_mul, Int.one_mul, minusOneTerm, Int.zero_add, Int.add_zero] using hsum)
  · rcases hd10 with ⟨k1, k2, k3, k4, k5, k6, hk1, hk2, hk3, hk4, hk5, hk6, hev, hne, hsum⟩
    apply cList_10_to_prop
    exact check6_sound a b c d e h0 h1 h2 h3 h4 hoa hob hoc hod hoe hNZL ⟨1,0,0,0,0⟩ ⟨0,0,1,0,0⟩ ⟨0,0,0,1,0⟩ ⟨0,0,0,0,1⟩ ⟨1,1,-1,0,0⟩ ⟨0,1,1,-1,0⟩ cList_10 wList_10 chk_10 k1 k2 k3 k4 k5 k6 hk1 hk2 hk3 hk4 hk5 hk6 hev hne (by simpa only [eval5, Int.zero_mul, Int.one_mul, minusOneTerm, Int.zero_add, Int.add_zero] using hsum)
  · rcases hd11 with ⟨k1, k2, k3, k4, k5, k6, hk1, hk2, hk3, hk4, hk5, hk6, hev, hne, hsum⟩
    apply cList_11_to_prop
    exact check6_sound a b c d e h0 h1 h2 h3 h4 hoa hob hoc hod hoe hNZL ⟨1,0,0,0,0⟩ ⟨0,0,1,0,0⟩ ⟨0,0,0,1,0⟩ ⟨0,0,0,0,1⟩ ⟨1,1,-1,0,0⟩ ⟨0,1,1,0,-1⟩ cList_11 wList_11 chk_11 k1 k2 k3 k4 k5 k6 hk1 hk2 hk3 hk4 hk5 hk6 hev hne (by simpa only [eval5, Int.zero_mul, Int.one_mul, minusOneTerm, Int.zero_add, Int.add_zero] using hsum)
  · rcases hd12 with ⟨k1, k2, k3, k4, k5, k6, hk1, hk2, hk3, hk4, hk5, hk6, hev, hne, hsum⟩
    apply cList_12_to_prop
    exact check6_sound a b c d e h0 h1 h2 h3 h4 hoa hob hoc hod hoe hNZL ⟨1,0,0,0,0⟩ ⟨0,0,1,0,0⟩ ⟨0,0,0,1,0⟩ ⟨0,0,0,0,1⟩ ⟨1,1,-1,0,0⟩ ⟨-1,-1,-1,1,1⟩ cList_12 wList_12 chk_12 k1 k2 k3 k4 k5 k6 hk1 hk2 hk3 hk4 hk5 hk6 hev hne (by simpa only [eval5, Int.zero_mul, Int.one_mul, minusOneTerm, Int.zero_add, Int.add_zero] using hsum)
  · rcases hd13 with ⟨k1, k2, k3, k4, k5, k6, hk1, hk2, hk3, hk4, hk5, hk6, hev, hne, hsum⟩
    apply cList_13_to_prop
    exact check6_sound a b c d e h0 h1 h2 h3 h4 hoa hob hoc hod hoe hNZL ⟨1,0,0,0,0⟩ ⟨0,0,1,0,0⟩ ⟨0,0,0,1,0⟩ ⟨0,0,0,0,1⟩ ⟨1,1,0,-1,0⟩ ⟨0,1,0,1,-1⟩ cList_13 wList_13 chk_13 k1 k2 k3 k4 k5 k6 hk1 hk2 hk3 hk4 hk5 hk6 hev hne (by simpa only [eval5, Int.zero_mul, Int.one_mul, minusOneTerm, Int.zero_add, Int.add_zero] using hsum)
  · rcases hd14 with ⟨k1, k2, k3, k4, k5, k6, hk1, hk2, hk3, hk4, hk5, hk6, hev, hne, hsum⟩
    apply cList_14_to_prop
    exact check6_sound a b c d e h0 h1 h2 h3 h4 hoa hob hoc hod hoe hNZL ⟨1,0,0,0,0⟩ ⟨0,0,1,0,0⟩ ⟨0,0,0,1,0⟩ ⟨0,0,0,0,1⟩ ⟨1,1,0,-1,0⟩ ⟨-1,-1,1,-1,1⟩ cList_14 wList_14 chk_14 k1 k2 k3 k4 k5 k6 hk1 hk2 hk3 hk4 hk5 hk6 hev hne (by simpa only [eval5, Int.zero_mul, Int.one_mul, minusOneTerm, Int.zero_add, Int.add_zero] using hsum)
  · rcases hd15 with ⟨k1, k2, k3, k4, k5, k6, hk1, hk2, hk3, hk4, hk5, hk6, hev, hne, hsum⟩
    apply cList_15_to_prop
    exact check6_sound a b c d e h0 h1 h2 h3 h4 hoa hob hoc hod hoe hNZL ⟨0,1,0,0,0⟩ ⟨0,0,1,0,0⟩ ⟨0,0,0,1,0⟩ ⟨0,0,0,0,1⟩ ⟨1,1,-1,0,0⟩ ⟨1,0,1,-1,0⟩ cList_15 wList_15 chk_15 k1 k2 k3 k4 k5 k6 hk1 hk2 hk3 hk4 hk5 hk6 hev hne (by simpa only [eval5, Int.zero_mul, Int.one_mul, minusOneTerm, Int.zero_add, Int.add_zero] using hsum)
  · rcases hd16 with ⟨k1, k2, k3, k4, k5, k6, hk1, hk2, hk3, hk4, hk5, hk6, hev, hne, hsum⟩
    apply cList_16_to_prop
    exact check6_sound a b c d e h0 h1 h2 h3 h4 hoa hob hoc hod hoe hNZL ⟨0,1,0,0,0⟩ ⟨0,0,1,0,0⟩ ⟨0,0,0,1,0⟩ ⟨0,0,0,0,1⟩ ⟨1,1,-1,0,0⟩ ⟨1,0,1,0,-1⟩ cList_16 wList_16 chk_16 k1 k2 k3 k4 k5 k6 hk1 hk2 hk3 hk4 hk5 hk6 hev hne (by simpa only [eval5, Int.zero_mul, Int.one_mul, minusOneTerm, Int.zero_add, Int.add_zero] using hsum)
  · rcases hd17 with ⟨k1, k2, k3, k4, k5, k6, hk1, hk2, hk3, hk4, hk5, hk6, hev, hne, hsum⟩
    apply cList_17_to_prop
    exact check6_sound a b c d e h0 h1 h2 h3 h4 hoa hob hoc hod hoe hNZL ⟨0,1,0,0,0⟩ ⟨0,0,1,0,0⟩ ⟨0,0,0,1,0⟩ ⟨0,0,0,0,1⟩ ⟨1,1,0,-1,0⟩ ⟨1,0,0,1,-1⟩ cList_17 wList_17 chk_17 k1 k2 k3 k4 k5 k6 hk1 hk2 hk3 hk4 hk5 hk6 hev hne (by simpa only [eval5, Int.zero_mul, Int.one_mul, minusOneTerm, Int.zero_add, Int.add_zero] using hsum)
  · rcases hd18 with ⟨k1, k2, k3, k4, k5, k6, hk1, hk2, hk3, hk4, hk5, hk6, hev, hne, hsum⟩
    apply cList_18_to_prop
    exact check6_sound a b c d e h0 h1 h2 h3 h4 hoa hob hoc hod hoe hNZL ⟨0,1,0,0,0⟩ ⟨0,0,1,0,0⟩ ⟨0,0,0,1,0⟩ ⟨0,0,0,0,1⟩ ⟨1,0,1,-1,0⟩ ⟨1,0,0,1,-1⟩ cList_18 wList_18 chk_18 k1 k2 k3 k4 k5 k6 hk1 hk2 hk3 hk4 hk5 hk6 hev hne (by simpa only [eval5, Int.zero_mul, Int.one_mul, minusOneTerm, Int.zero_add, Int.add_zero] using hsum)
  · rcases hd19 with ⟨k1, k2, k3, k4, k5, k6, hk1, hk2, hk3, hk4, hk5, hk6, hev, hne, hsum⟩
    apply cList_19_to_prop
    exact check6_sound a b c d e h0 h1 h2 h3 h4 hoa hob hoc hod hoe hNZL ⟨0,1,0,0,0⟩ ⟨0,0,1,0,0⟩ ⟨0,0,0,1,0⟩ ⟨0,0,0,0,1⟩ ⟨1,0,1,-1,0⟩ ⟨-1,-1,1,-1,1⟩ cList_19 wList_19 chk_19 k1 k2 k3 k4 k5 k6 hk1 hk2 hk3 hk4 hk5 hk6 hev hne (by simpa only [eval5, Int.zero_mul, Int.one_mul, minusOneTerm, Int.zero_add, Int.add_zero] using hsum)
  · rcases hd20 with ⟨k1, k2, k3, k4, k5, k6, hk1, hk2, hk3, hk4, hk5, hk6, hev, hne, hsum⟩
    apply cList_20_to_prop
    exact check6_sound a b c d e h0 h1 h2 h3 h4 hoa hob hoc hod hoe hNZL ⟨0,1,0,0,0⟩ ⟨0,0,1,0,0⟩ ⟨0,0,0,1,0⟩ ⟨0,0,0,0,1⟩ ⟨1,0,0,1,-1⟩ ⟨-1,-1,-1,1,1⟩ cList_20 wList_20 chk_20 k1 k2 k3 k4 k5 k6 hk1 hk2 hk3 hk4 hk5 hk6 hev hne (by simpa only [eval5, Int.zero_mul, Int.one_mul, minusOneTerm, Int.zero_add, Int.add_zero] using hsum)

end Odd19DirectAll

def Odd19NoRaw : Prop := ∀ (a b c d e : Int)
    (h0 : 0<a) (h1 : a<b) (h2 : b<c) (h3 : c<d) (h4 : d<e)
    (hoa : a % 2 = 1) (hob : b % 2 = 1) (hoc : c % 2 = 1) (hod : d % 2 = 1) (hoe : e % 2 = 1)
    (hNZ : ∀ x ∈ ([(a), (b), (c), (d), (e), (a + b + -c), (a + b + -d), (a + b + -e), (a + c + -d), (a + c + -e), (a + d + -e), (b + c + -d), (b + c + -e), (b + d + -e), (c + d + -e), (a + -b + -c + -d + e), (-a + b + -c + -d + e), (-a + -b + c + -d + e), (-a + -b + -c + d + e)] : List Int), x ≠ 0)
    (hPair : ∀ i j : Nat, i < j → j < 19 → ([(a), (b), (c), (d), (e), (a + b + -c), (a + b + -d), (a + b + -e), (a + c + -d), (a + c + -e), (a + d + -e), (b + c + -d), (b + c + -e), (b + d + -e), (c + d + -e), (a + -b + -c + -d + e), (-a + b + -c + -d + e), (-a + -b + c + -d + e), (-a + -b + -c + d + e)] : List Int).getD i 0 ≠ ([(a), (b), (c), (d), (e), (a + b + -c), (a + b + -d), (a + b + -e), (a + c + -d), (a + c + -e), (a + d + -e), (b + c + -d), (b + c + -e), (b + d + -e), (c + d + -e), (a + -b + -c + -d + e), (-a + b + -c + -d + e), (-a + -b + c + -d + e), (-a + -b + -c + d + e)] : List Int).getD j 0 ∧ ([(a), (b), (c), (d), (e), (a + b + -c), (a + b + -d), (a + b + -e), (a + c + -d), (a + c + -e), (a + d + -e), (b + c + -d), (b + c + -e), (b + d + -e), (c + d + -e), (a + -b + -c + -d + e), (-a + b + -c + -d + e), (-a + -b + c + -d + e), (-a + -b + -c + d + e)] : List Int).getD i 0 ≠ -([(a), (b), (c), (d), (e), (a + b + -c), (a + b + -d), (a + b + -e), (a + c + -d), (a + c + -e), (a + d + -e), (b + c + -d), (b + c + -e), (b + d + -e), (c + d + -e), (a + -b + -c + -d + e), (-a + b + -c + -d + e), (-a + -b + c + -d + e), (-a + -b + -c + d + e)] : List Int).getD j 0)
    (hBase : ∀ k1 k2 k3 k4 k5 : Int, (k1=-1 ∨ k1=0 ∨ k1=1) → (k2=-1 ∨ k2=0 ∨ k2=1) → (k3=-1 ∨ k3=0 ∨ k3=1) → (k4=-1 ∨ k4=0 ∨ k4=1) → (k5=-1 ∨ k5=0 ∨ k5=1) → (k1+k2+k3+k4+k5)%2=0 → (k1≠0 ∨ k2≠0 ∨ k3≠0 ∨ k4≠0 ∨ k5≠0) → k1*a+k2*b+k3*c+k4*d+k5*e≠0)
    (hBound : ∀ i : Nat, 5 ≤ i → i < 19 → -([0, 0, 0, 0, 0, a, a, a, a, a, a, b, b, b, c, a, a, a, a] : List Int).getD i 0 < ([(a), (b), (c), (d), (e), (a + b + -c), (a + b + -d), (a + b + -e), (a + c + -d), (a + c + -e), (a + d + -e), (b + c + -d), (b + c + -e), (b + d + -e), (c + d + -e), (a + -b + -c + -d + e), (-a + b + -c + -d + e), (-a + -b + c + -d + e), (-a + -b + -c + d + e)] : List Int).getD i 0 ∧ ([(a), (b), (c), (d), (e), (a + b + -c), (a + b + -d), (a + b + -e), (a + c + -d), (a + c + -e), (a + d + -e), (b + c + -d), (b + c + -e), (b + d + -e), (c + d + -e), (a + -b + -c + -d + e), (-a + b + -c + -d + e), (-a + -b + c + -d + e), (-a + -b + -c + d + e)] : List Int).getD i 0 < ([0, 0, 0, 0, 0, a, a, a, a, a, a, b, b, b, c, a, a, a, a] : List Int).getD i 0)
    (hd0 : ∃ k1 k2 k3 k4 k5 k6 : Int, (k1=-1 ∨ k1=0 ∨ k1=1) ∧ (k2=-1 ∨ k2=0 ∨ k2=1) ∧ (k3=-1 ∨ k3=0 ∨ k3=1) ∧ (k4=-1 ∨ k4=0 ∨ k4=1) ∧ (k5=-1 ∨ k5=0 ∨ k5=1) ∧ (k6=-1 ∨ k6=0 ∨ k6=1) ∧ (k1+k2+k3+k4+k5+k6)%2=0 ∧ (k1≠0 ∨ k2≠0 ∨ k3≠0 ∨ k4≠0 ∨ k5≠0 ∨ k6≠0) ∧ k1 * (a) + k2 * (b) + k3 * (c) + k4 * (e) + k5 * (a + b + -d) + k6 * (a + d + -e) = 0)
    (hd1 : ∃ k1 k2 k3 k4 k5 k6 : Int, (k1=-1 ∨ k1=0 ∨ k1=1) ∧ (k2=-1 ∨ k2=0 ∨ k2=1) ∧ (k3=-1 ∨ k3=0 ∨ k3=1) ∧ (k4=-1 ∨ k4=0 ∨ k4=1) ∧ (k5=-1 ∨ k5=0 ∨ k5=1) ∧ (k6=-1 ∨ k6=0 ∨ k6=1) ∧ (k1+k2+k3+k4+k5+k6)%2=0 ∧ (k1≠0 ∨ k2≠0 ∨ k3≠0 ∨ k4≠0 ∨ k5≠0 ∨ k6≠0) ∧ k1 * (a) + k2 * (b) + k3 * (c) + k4 * (e) + k5 * (a + c + -d) + k6 * (a + d + -e) = 0)
    (hd2 : ∃ k1 k2 k3 k4 k5 k6 : Int, (k1=-1 ∨ k1=0 ∨ k1=1) ∧ (k2=-1 ∨ k2=0 ∨ k2=1) ∧ (k3=-1 ∨ k3=0 ∨ k3=1) ∧ (k4=-1 ∨ k4=0 ∨ k4=1) ∧ (k5=-1 ∨ k5=0 ∨ k5=1) ∧ (k6=-1 ∨ k6=0 ∨ k6=1) ∧ (k1+k2+k3+k4+k5+k6)%2=0 ∧ (k1≠0 ∨ k2≠0 ∨ k3≠0 ∨ k4≠0 ∨ k5≠0 ∨ k6≠0) ∧ k1 * (a) + k2 * (b) + k3 * (c) + k4 * (e) + k5 * (a + c + -d) + k6 * (c + d + -e) = 0)
    (hd3 : ∃ k1 k2 k3 k4 k5 k6 : Int, (k1=-1 ∨ k1=0 ∨ k1=1) ∧ (k2=-1 ∨ k2=0 ∨ k2=1) ∧ (k3=-1 ∨ k3=0 ∨ k3=1) ∧ (k4=-1 ∨ k4=0 ∨ k4=1) ∧ (k5=-1 ∨ k5=0 ∨ k5=1) ∧ (k6=-1 ∨ k6=0 ∨ k6=1) ∧ (k1+k2+k3+k4+k5+k6)%2=0 ∧ (k1≠0 ∨ k2≠0 ∨ k3≠0 ∨ k4≠0 ∨ k5≠0 ∨ k6≠0) ∧ k1 * (a) + k2 * (b) + k3 * (c) + k4 * (e) + k5 * (b + c + -d) + k6 * (c + d + -e) = 0)
    (hd4 : ∃ k1 k2 k3 k4 k5 k6 : Int, (k1=-1 ∨ k1=0 ∨ k1=1) ∧ (k2=-1 ∨ k2=0 ∨ k2=1) ∧ (k3=-1 ∨ k3=0 ∨ k3=1) ∧ (k4=-1 ∨ k4=0 ∨ k4=1) ∧ (k5=-1 ∨ k5=0 ∨ k5=1) ∧ (k6=-1 ∨ k6=0 ∨ k6=1) ∧ (k1+k2+k3+k4+k5+k6)%2=0 ∧ (k1≠0 ∨ k2≠0 ∨ k3≠0 ∨ k4≠0 ∨ k5≠0 ∨ k6≠0) ∧ k1 * (a) + k2 * (b) + k3 * (d) + k4 * (e) + k5 * (a + b + -c) + k6 * (a + c + -d) = 0)
    (hd5 : ∃ k1 k2 k3 k4 k5 k6 : Int, (k1=-1 ∨ k1=0 ∨ k1=1) ∧ (k2=-1 ∨ k2=0 ∨ k2=1) ∧ (k3=-1 ∨ k3=0 ∨ k3=1) ∧ (k4=-1 ∨ k4=0 ∨ k4=1) ∧ (k5=-1 ∨ k5=0 ∨ k5=1) ∧ (k6=-1 ∨ k6=0 ∨ k6=1) ∧ (k1+k2+k3+k4+k5+k6)%2=0 ∧ (k1≠0 ∨ k2≠0 ∨ k3≠0 ∨ k4≠0 ∨ k5≠0 ∨ k6≠0) ∧ k1 * (a) + k2 * (b) + k3 * (d) + k4 * (e) + k5 * (a + b + -c) + k6 * (a + c + -e) = 0)
    (hd6 : ∃ k1 k2 k3 k4 k5 k6 : Int, (k1=-1 ∨ k1=0 ∨ k1=1) ∧ (k2=-1 ∨ k2=0 ∨ k2=1) ∧ (k3=-1 ∨ k3=0 ∨ k3=1) ∧ (k4=-1 ∨ k4=0 ∨ k4=1) ∧ (k5=-1 ∨ k5=0 ∨ k5=1) ∧ (k6=-1 ∨ k6=0 ∨ k6=1) ∧ (k1+k2+k3+k4+k5+k6)%2=0 ∧ (k1≠0 ∨ k2≠0 ∨ k3≠0 ∨ k4≠0 ∨ k5≠0 ∨ k6≠0) ∧ k1 * (a) + k2 * (b) + k3 * (d) + k4 * (e) + k5 * (a + b + -c) + k6 * (b + c + -d) = 0)
    (hd7 : ∃ k1 k2 k3 k4 k5 k6 : Int, (k1=-1 ∨ k1=0 ∨ k1=1) ∧ (k2=-1 ∨ k2=0 ∨ k2=1) ∧ (k3=-1 ∨ k3=0 ∨ k3=1) ∧ (k4=-1 ∨ k4=0 ∨ k4=1) ∧ (k5=-1 ∨ k5=0 ∨ k5=1) ∧ (k6=-1 ∨ k6=0 ∨ k6=1) ∧ (k1+k2+k3+k4+k5+k6)%2=0 ∧ (k1≠0 ∨ k2≠0 ∨ k3≠0 ∨ k4≠0 ∨ k5≠0 ∨ k6≠0) ∧ k1 * (a) + k2 * (b) + k3 * (d) + k4 * (e) + k5 * (a + b + -c) + k6 * (b + c + -e) = 0)
    (hd8 : ∃ k1 k2 k3 k4 k5 k6 : Int, (k1=-1 ∨ k1=0 ∨ k1=1) ∧ (k2=-1 ∨ k2=0 ∨ k2=1) ∧ (k3=-1 ∨ k3=0 ∨ k3=1) ∧ (k4=-1 ∨ k4=0 ∨ k4=1) ∧ (k5=-1 ∨ k5=0 ∨ k5=1) ∧ (k6=-1 ∨ k6=0 ∨ k6=1) ∧ (k1+k2+k3+k4+k5+k6)%2=0 ∧ (k1≠0 ∨ k2≠0 ∨ k3≠0 ∨ k4≠0 ∨ k5≠0 ∨ k6≠0) ∧ k1 * (a) + k2 * (b) + k3 * (d) + k4 * (e) + k5 * (a + c + -d) + k6 * (c + d + -e) = 0)
    (hd9 : ∃ k1 k2 k3 k4 k5 k6 : Int, (k1=-1 ∨ k1=0 ∨ k1=1) ∧ (k2=-1 ∨ k2=0 ∨ k2=1) ∧ (k3=-1 ∨ k3=0 ∨ k3=1) ∧ (k4=-1 ∨ k4=0 ∨ k4=1) ∧ (k5=-1 ∨ k5=0 ∨ k5=1) ∧ (k6=-1 ∨ k6=0 ∨ k6=1) ∧ (k1+k2+k3+k4+k5+k6)%2=0 ∧ (k1≠0 ∨ k2≠0 ∨ k3≠0 ∨ k4≠0 ∨ k5≠0 ∨ k6≠0) ∧ k1 * (a) + k2 * (b) + k3 * (d) + k4 * (e) + k5 * (a + c + -d) + k6 * (-a + b + -c + -d + e) = 0)
    (hd10 : ∃ k1 k2 k3 k4 k5 k6 : Int, (k1=-1 ∨ k1=0 ∨ k1=1) ∧ (k2=-1 ∨ k2=0 ∨ k2=1) ∧ (k3=-1 ∨ k3=0 ∨ k3=1) ∧ (k4=-1 ∨ k4=0 ∨ k4=1) ∧ (k5=-1 ∨ k5=0 ∨ k5=1) ∧ (k6=-1 ∨ k6=0 ∨ k6=1) ∧ (k1+k2+k3+k4+k5+k6)%2=0 ∧ (k1≠0 ∨ k2≠0 ∨ k3≠0 ∨ k4≠0 ∨ k5≠0 ∨ k6≠0) ∧ k1 * (a) + k2 * (c) + k3 * (d) + k4 * (e) + k5 * (a + b + -c) + k6 * (b + c + -d) = 0)
    (hd11 : ∃ k1 k2 k3 k4 k5 k6 : Int, (k1=-1 ∨ k1=0 ∨ k1=1) ∧ (k2=-1 ∨ k2=0 ∨ k2=1) ∧ (k3=-1 ∨ k3=0 ∨ k3=1) ∧ (k4=-1 ∨ k4=0 ∨ k4=1) ∧ (k5=-1 ∨ k5=0 ∨ k5=1) ∧ (k6=-1 ∨ k6=0 ∨ k6=1) ∧ (k1+k2+k3+k4+k5+k6)%2=0 ∧ (k1≠0 ∨ k2≠0 ∨ k3≠0 ∨ k4≠0 ∨ k5≠0 ∨ k6≠0) ∧ k1 * (a) + k2 * (c) + k3 * (d) + k4 * (e) + k5 * (a + b + -c) + k6 * (b + c + -e) = 0)
    (hd12 : ∃ k1 k2 k3 k4 k5 k6 : Int, (k1=-1 ∨ k1=0 ∨ k1=1) ∧ (k2=-1 ∨ k2=0 ∨ k2=1) ∧ (k3=-1 ∨ k3=0 ∨ k3=1) ∧ (k4=-1 ∨ k4=0 ∨ k4=1) ∧ (k5=-1 ∨ k5=0 ∨ k5=1) ∧ (k6=-1 ∨ k6=0 ∨ k6=1) ∧ (k1+k2+k3+k4+k5+k6)%2=0 ∧ (k1≠0 ∨ k2≠0 ∨ k3≠0 ∨ k4≠0 ∨ k5≠0 ∨ k6≠0) ∧ k1 * (a) + k2 * (c) + k3 * (d) + k4 * (e) + k5 * (a + b + -c) + k6 * (-a + -b + -c + d + e) = 0)
    (hd13 : ∃ k1 k2 k3 k4 k5 k6 : Int, (k1=-1 ∨ k1=0 ∨ k1=1) ∧ (k2=-1 ∨ k2=0 ∨ k2=1) ∧ (k3=-1 ∨ k3=0 ∨ k3=1) ∧ (k4=-1 ∨ k4=0 ∨ k4=1) ∧ (k5=-1 ∨ k5=0 ∨ k5=1) ∧ (k6=-1 ∨ k6=0 ∨ k6=1) ∧ (k1+k2+k3+k4+k5+k6)%2=0 ∧ (k1≠0 ∨ k2≠0 ∨ k3≠0 ∨ k4≠0 ∨ k5≠0 ∨ k6≠0) ∧ k1 * (a) + k2 * (c) + k3 * (d) + k4 * (e) + k5 * (a + b + -d) + k6 * (b + d + -e) = 0)
    (hd14 : ∃ k1 k2 k3 k4 k5 k6 : Int, (k1=-1 ∨ k1=0 ∨ k1=1) ∧ (k2=-1 ∨ k2=0 ∨ k2=1) ∧ (k3=-1 ∨ k3=0 ∨ k3=1) ∧ (k4=-1 ∨ k4=0 ∨ k4=1) ∧ (k5=-1 ∨ k5=0 ∨ k5=1) ∧ (k6=-1 ∨ k6=0 ∨ k6=1) ∧ (k1+k2+k3+k4+k5+k6)%2=0 ∧ (k1≠0 ∨ k2≠0 ∨ k3≠0 ∨ k4≠0 ∨ k5≠0 ∨ k6≠0) ∧ k1 * (a) + k2 * (c) + k3 * (d) + k4 * (e) + k5 * (a + b + -d) + k6 * (-a + -b + c + -d + e) = 0)
    (hd15 : ∃ k1 k2 k3 k4 k5 k6 : Int, (k1=-1 ∨ k1=0 ∨ k1=1) ∧ (k2=-1 ∨ k2=0 ∨ k2=1) ∧ (k3=-1 ∨ k3=0 ∨ k3=1) ∧ (k4=-1 ∨ k4=0 ∨ k4=1) ∧ (k5=-1 ∨ k5=0 ∨ k5=1) ∧ (k6=-1 ∨ k6=0 ∨ k6=1) ∧ (k1+k2+k3+k4+k5+k6)%2=0 ∧ (k1≠0 ∨ k2≠0 ∨ k3≠0 ∨ k4≠0 ∨ k5≠0 ∨ k6≠0) ∧ k1 * (b) + k2 * (c) + k3 * (d) + k4 * (e) + k5 * (a + b + -c) + k6 * (a + c + -d) = 0)
    (hd16 : ∃ k1 k2 k3 k4 k5 k6 : Int, (k1=-1 ∨ k1=0 ∨ k1=1) ∧ (k2=-1 ∨ k2=0 ∨ k2=1) ∧ (k3=-1 ∨ k3=0 ∨ k3=1) ∧ (k4=-1 ∨ k4=0 ∨ k4=1) ∧ (k5=-1 ∨ k5=0 ∨ k5=1) ∧ (k6=-1 ∨ k6=0 ∨ k6=1) ∧ (k1+k2+k3+k4+k5+k6)%2=0 ∧ (k1≠0 ∨ k2≠0 ∨ k3≠0 ∨ k4≠0 ∨ k5≠0 ∨ k6≠0) ∧ k1 * (b) + k2 * (c) + k3 * (d) + k4 * (e) + k5 * (a + b + -c) + k6 * (a + c + -e) = 0)
    (hd17 : ∃ k1 k2 k3 k4 k5 k6 : Int, (k1=-1 ∨ k1=0 ∨ k1=1) ∧ (k2=-1 ∨ k2=0 ∨ k2=1) ∧ (k3=-1 ∨ k3=0 ∨ k3=1) ∧ (k4=-1 ∨ k4=0 ∨ k4=1) ∧ (k5=-1 ∨ k5=0 ∨ k5=1) ∧ (k6=-1 ∨ k6=0 ∨ k6=1) ∧ (k1+k2+k3+k4+k5+k6)%2=0 ∧ (k1≠0 ∨ k2≠0 ∨ k3≠0 ∨ k4≠0 ∨ k5≠0 ∨ k6≠0) ∧ k1 * (b) + k2 * (c) + k3 * (d) + k4 * (e) + k5 * (a + b + -d) + k6 * (a + d + -e) = 0)
    (hd18 : ∃ k1 k2 k3 k4 k5 k6 : Int, (k1=-1 ∨ k1=0 ∨ k1=1) ∧ (k2=-1 ∨ k2=0 ∨ k2=1) ∧ (k3=-1 ∨ k3=0 ∨ k3=1) ∧ (k4=-1 ∨ k4=0 ∨ k4=1) ∧ (k5=-1 ∨ k5=0 ∨ k5=1) ∧ (k6=-1 ∨ k6=0 ∨ k6=1) ∧ (k1+k2+k3+k4+k5+k6)%2=0 ∧ (k1≠0 ∨ k2≠0 ∨ k3≠0 ∨ k4≠0 ∨ k5≠0 ∨ k6≠0) ∧ k1 * (b) + k2 * (c) + k3 * (d) + k4 * (e) + k5 * (a + c + -d) + k6 * (a + d + -e) = 0)
    (hd19 : ∃ k1 k2 k3 k4 k5 k6 : Int, (k1=-1 ∨ k1=0 ∨ k1=1) ∧ (k2=-1 ∨ k2=0 ∨ k2=1) ∧ (k3=-1 ∨ k3=0 ∨ k3=1) ∧ (k4=-1 ∨ k4=0 ∨ k4=1) ∧ (k5=-1 ∨ k5=0 ∨ k5=1) ∧ (k6=-1 ∨ k6=0 ∨ k6=1) ∧ (k1+k2+k3+k4+k5+k6)%2=0 ∧ (k1≠0 ∨ k2≠0 ∨ k3≠0 ∨ k4≠0 ∨ k5≠0 ∨ k6≠0) ∧ k1 * (b) + k2 * (c) + k3 * (d) + k4 * (e) + k5 * (a + c + -d) + k6 * (-a + -b + c + -d + e) = 0)
    (hd20 : ∃ k1 k2 k3 k4 k5 k6 : Int, (k1=-1 ∨ k1=0 ∨ k1=1) ∧ (k2=-1 ∨ k2=0 ∨ k2=1) ∧ (k3=-1 ∨ k3=0 ∨ k3=1) ∧ (k4=-1 ∨ k4=0 ∨ k4=1) ∧ (k5=-1 ∨ k5=0 ∨ k5=1) ∧ (k6=-1 ∨ k6=0 ∨ k6=1) ∧ (k1+k2+k3+k4+k5+k6)%2=0 ∧ (k1≠0 ∨ k2≠0 ∨ k3≠0 ∨ k4≠0 ∨ k5≠0 ∨ k6≠0) ∧ k1 * (b) + k2 * (c) + k3 * (d) + k4 * (e) + k5 * (a + d + -e) + k6 * (-a + -b + -c + d + e) = 0)
, False

theorem closeRaw : Odd19NoRaw := by
  intro a b c d e h0 h1 h2 h3 h4 hoa hob hoc hod hoe hNZ hPair hBase hBound
  intro s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 s12 s13 s14 s15 s16 s17 s18 s19 s20
  have t := Odd19DirectAll.direct_clauses_all a b c d e h0 h1 h2 h3 h4 hoa hob hoc hod hoe hNZ hPair hBase hBound
    s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 s12 s13 s14 s15 s16 s17 s18 s19 s20
  obtain ⟨cs0, cs1, cs2, cs3, cs4, cs5, cs6, cs7, cs8, cs9, cs10, cs11, cs12, cs13, cs14, cs15, cs16, cs17, cs18, cs19, cs20⟩ := t
  exact odd19_structural_core_uncond a b c d e h0 h1 h2 h3 h4 hNZ hPair hBase hBound
    cs0 cs1 cs2 cs3 cs4 cs5 cs6 cs7 cs8 cs9 cs10 cs11 cs12 cs13 cs14 cs15 cs16 cs17 cs18 cs19 cs20

private theorem adjusted (x k : Int) (hx : |x| % 2 = 1)
    (hk : k = -1 ∨ k = 0 ∨ k = 1) :
    ∃ j q : Int, (j = -1 ∨ j = 0 ∨ j = 1) ∧ (j = 0 ↔ k = 0) ∧
      j*x = k*|x| ∧ j*x = 2*q+j := by
  have h : ∃ j : Int, (j = -1 ∨ j = 0 ∨ j = 1) ∧ (j = 0 ↔ k = 0) ∧ j*x = k*|x| := by
    rcases le_total 0 x with h|h
    · rw [abs_of_nonneg h]
      exact ⟨k,hk,Iff.rfl,rfl⟩
    · rw [abs_of_nonpos h]
      exact ⟨-k,by omega,by omega,by rw [neg_mul,mul_neg]⟩
  obtain ⟨j,hj,hz,he⟩ := h
  have ho : x % 2 = 1 := by
    rcases le_total 0 x with t|t
    · rw [abs_of_nonneg t] at hx; exact hx
    · rw [abs_of_nonpos t] at hx; omega
  refine ⟨j,(j*x-j)/2,hj,hz,he,?_⟩
  rcases hj with rfl|rfl|rfl <;> simp only [neg_one_mul,zero_mul,one_mul] <;> omega

private theorem allSignedSix (xs : List Int) (hodd : ∀ x ∈ xs, x % 2 = 1)
    (hno : ¬ (∃ a b c d e z : Int, a ∈ xs ∧ b ∈ xs ∧ c ∈ xs ∧ d ∈ xs ∧ e ∈ xs ∧ z ∈ xs ∧
      (∀ k1 k2 k3 k4 k5 k6 : Int,
        (k1 = -1 ∨ k1 = 0 ∨ k1 = 1) →
        (k2 = -1 ∨ k2 = 0 ∨ k2 = 1) →
        (k3 = -1 ∨ k3 = 0 ∨ k3 = 1) →
        (k4 = -1 ∨ k4 = 0 ∨ k4 = 1) →
        (k5 = -1 ∨ k5 = 0 ∨ k5 = 1) →
        (k6 = -1 ∨ k6 = 0 ∨ k6 = 1) →
        k1 * a + k2 * b + k3 * c + k4 * d + k5 * e + k6 * z = 0 →
        k1 = 0 ∧ k2 = 0 ∧ k3 = 0 ∧ k4 = 0 ∧ k5 = 0 ∧ k6 = 0)))
    (x1 x2 x3 x4 x5 x6 : Int)
    (m1 : |x1| ∈ xs) (m2 : |x2| ∈ xs) (m3 : |x3| ∈ xs) (m4 : |x4| ∈ xs) (m5 : |x5| ∈ xs) (m6 : |x6| ∈ xs) :
    ∃ k1 k2 k3 k4 k5 k6 : Int, (k1=-1 ∨ k1=0 ∨ k1=1) ∧ (k2=-1 ∨ k2=0 ∨ k2=1) ∧ (k3=-1 ∨ k3=0 ∨ k3=1) ∧ (k4=-1 ∨ k4=0 ∨ k4=1) ∧ (k5=-1 ∨ k5=0 ∨ k5=1) ∧ (k6=-1 ∨ k6=0 ∨ k6=1) ∧ (k1+k2+k3+k4+k5+k6)%2=0 ∧ (k1≠0 ∨ k2≠0 ∨ k3≠0 ∨ k4≠0 ∨ k5≠0 ∨ k6≠0) ∧ k1 * x1 + k2 * x2 + k3 * x3 + k4 * x4 + k5 * x5 + k6 * x6 = 0 := by
  classical
  by_contra hbad
  apply hno
  refine ⟨|x1|,|x2|,|x3|,|x4|,|x5|,|x6|,m1,m2,m3,m4,m5,m6,?_⟩
  intro k1 k2 k3 k4 k5 k6 hk1 hk2 hk3 hk4 hk5 hk6 hsum
  by_contra hnz
  apply hbad
  obtain ⟨j1,q1,hj1,hz1,he1,hq1⟩ := adjusted x1 k1 (hodd _ m1) hk1
  obtain ⟨j2,q2,hj2,hz2,he2,hq2⟩ := adjusted x2 k2 (hodd _ m2) hk2
  obtain ⟨j3,q3,hj3,hz3,he3,hq3⟩ := adjusted x3 k3 (hodd _ m3) hk3
  obtain ⟨j4,q4,hj4,hz4,he4,hq4⟩ := adjusted x4 k4 (hodd _ m4) hk4
  obtain ⟨j5,q5,hj5,hz5,he5,hq5⟩ := adjusted x5 k5 (hodd _ m5) hk5
  obtain ⟨j6,q6,hj6,hz6,he6,hq6⟩ := adjusted x6 k6 (hodd _ m6) hk6
  refine ⟨j1,j2,j3,j4,j5,j6,hj1,hj2,hj3,hj4,hj5,hj6,?_,?_,?_⟩
  · rw [← he1, ← he2, ← he3, ← he4, ← he5, ← he6] at hsum
    rw [hq1,hq2,hq3,hq4,hq5,hq6] at hsum
    clear hj1 hj2 hj3 hj4 hj5 hj6 hnz hk1 hk2 hk3 hk4 hk5 hk6 hz1 hz2 hz3 hz4 hz5 hz6
    omega
  · apply Classical.byContradiction
    intro bad
    apply hnz
    refine ⟨hz1.mp ?_, hz2.mp ?_, hz3.mp ?_, hz4.mp ?_, hz5.mp ?_, hz6.mp ?_⟩
    · apply Classical.byContradiction; intro h; exact bad (Or.inl h)
    · apply Classical.byContradiction; intro h; exact bad (Or.inr (Or.inl h))
    · apply Classical.byContradiction; intro h; exact bad (Or.inr (Or.inr (Or.inl h)))
    · apply Classical.byContradiction; intro h; exact bad (Or.inr (Or.inr (Or.inr (Or.inl h))))
    · apply Classical.byContradiction; intro h; exact bad (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))
    · apply Classical.byContradiction; intro h; exact bad (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h)))))
  · rw [he1,he2,he3,he4,he5,he6]; exact hsum

private lemma card_eq_six_decomp (B : Finset ℤ) (hc : B.card = 6) :
    ∃ x0 x1 x2 x3 x4 x5 : ℤ,
      x0 ∉ ({x1, x2, x3, x4, x5} : Finset ℤ) ∧
      x1 ∉ ({x2, x3, x4, x5} : Finset ℤ) ∧
      x2 ∉ ({x3, x4, x5} : Finset ℤ) ∧
      x3 ∉ ({x4, x5} : Finset ℤ) ∧
      x4 ≠ x5 ∧
      B = {x0, x1, x2, x3, x4, x5} := by
  rcases Finset.card_eq_succ.mp hc with ⟨x0, s1, hx0, rfl, hc1⟩
  rcases Finset.card_eq_succ.mp hc1 with ⟨x1, s2, hx1, rfl, hc2⟩
  rcases Finset.card_eq_succ.mp hc2 with ⟨x2, s3, hx2, rfl, hc3⟩
  rcases Finset.card_eq_succ.mp hc3 with ⟨x3, s4, hx3, rfl, hc4⟩
  rcases Finset.card_eq_succ.mp hc4 with ⟨x4, s5, hx4, rfl, hc5⟩
  rcases Finset.card_eq_one.mp hc5 with ⟨x5, rfl⟩
  refine ⟨x0, x1, x2, x3, x4, x5, hx0, hx1, hx2, hx3, ?_, rfl⟩
  simpa using hx4

private lemma odd_finset_even_support (B : Finset ℤ) (f : ℤ → ℤ)
    (hodd : ∀ x ∈ B, x % 2 = 1)
    (hf : ∀ x ∈ B, f x = -1 ∨ f x = 0 ∨ f x = 1)
    (hs : ∑ x ∈ B, f x * x = 0) :
    (B.filter (fun x => f x ≠ 0)).card % 2 = 0 := by
  classical
  let T := B.filter (fun x => f x ≠ 0)
  change T.card % 2 = 0
  have hsum : ∑ x ∈ T, f x * x = 0 := by
    rw [← hs]
    apply Finset.sum_subset (Finset.filter_subset _ _)
    intro x hx hxt
    have h0 : f x = 0 := by
      by_contra h
      exact hxt (Finset.mem_filter.mpr ⟨hx, h⟩)
    rw [h0, zero_mul]
  have hmod : ∀ x ∈ T, (f x * x) % 2 = 1 := by
    intro x hx
    have hxb := (Finset.mem_filter.mp hx).1
    have hfn := (Finset.mem_filter.mp hx).2
    have ho := hodd x hxb
    rcases hf x hxb with h | h | h
    · rw [h, neg_one_mul]; omega
    · exact False.elim (hfn h)
    · rw [h, one_mul]; exact ho
  have hs2 : (∑ x ∈ T, f x * x) = 2 * (∑ x ∈ T, (f x * x) / 2) + (T.card : ℤ) := by
    calc
      (∑ x ∈ T, f x * x) = ∑ x ∈ T, (2 * ((f x * x) / 2) + 1) := by
        apply Finset.sum_congr rfl
        intro x hx
        have hh := hmod x hx
        omega
      _ = _ := by rw [Finset.sum_add_distrib, Finset.mul_sum]; simp
  omega

private theorem rawFromNoSix (xs : List Int)
    (hpos : ∀ x ∈ xs, 0 < x) (hodd : ∀ x ∈ xs, x % 2 = 1)
    (hno : ¬ (∃ a b c d e z : Int, a ∈ xs ∧ b ∈ xs ∧ c ∈ xs ∧ d ∈ xs ∧ e ∈ xs ∧ z ∈ xs ∧
      (∀ k1 k2 k3 k4 k5 k6 : Int,
        (k1 = -1 ∨ k1 = 0 ∨ k1 = 1) →
        (k2 = -1 ∨ k2 = 0 ∨ k2 = 1) →
        (k3 = -1 ∨ k3 = 0 ∨ k3 = 1) →
        (k4 = -1 ∨ k4 = 0 ∨ k4 = 1) →
        (k5 = -1 ∨ k5 = 0 ∨ k5 = 1) →
        (k6 = -1 ∨ k6 = 0 ∨ k6 = 1) →
        k1 * a + k2 * b + k3 * c + k4 * d + k5 * e + k6 * z = 0 →
        k1 = 0 ∧ k2 = 0 ∧ k3 = 0 ∧ k4 = 0 ∧ k5 = 0 ∧ k6 = 0))) : ∀ B : Finset ℤ, B ⊆ xs.toFinset → B.card = 6 →
      ∃ f : ℤ → ℤ, (∀ x ∈ B, f x = -1 ∨ f x = 0 ∨ f x = 1) ∧
        (∃ x ∈ B, f x ≠ 0) ∧ ∑ x ∈ B, f x * x = 0 := by
    intro B hBP hBc
    obtain ⟨x0, x1, x2, x3, x4, x5, hx0, hx1, hx2, hx3, hx45, rfl⟩ := card_eq_six_decomp B hBc
    have m0 : x0 ∈ xs := List.mem_toFinset.mp (hBP (by simp))
    have m1 : x1 ∈ xs := List.mem_toFinset.mp (hBP (by simp))
    have m2 : x2 ∈ xs := List.mem_toFinset.mp (hBP (by simp))
    have m3 : x3 ∈ xs := List.mem_toFinset.mp (hBP (by simp))
    have m4 : x4 ∈ xs := List.mem_toFinset.mp (hBP (by simp))
    have m5 : x5 ∈ xs := List.mem_toFinset.mp (hBP (by simp))
    obtain ⟨k1, k2, k3, k4, k5, k6, hk1, hk2, hk3, hk4, hk5, hk6, _, hknz, hksum⟩ :=
      allSignedSix xs hodd hno x0 x1 x2 x3 x4 x5
        (by rw [abs_of_pos (hpos x0 m0)]; exact m0)
        (by rw [abs_of_pos (hpos x1 m1)]; exact m1)
        (by rw [abs_of_pos (hpos x2 m2)]; exact m2)
        (by rw [abs_of_pos (hpos x3 m3)]; exact m3)
        (by rw [abs_of_pos (hpos x4 m4)]; exact m4)
        (by rw [abs_of_pos (hpos x5 m5)]; exact m5)
    have hne01 : x0 ≠ x1 := fun h => hx0 (by simp [h])
    have hne02 : x0 ≠ x2 := fun h => hx0 (by simp [h])
    have hne03 : x0 ≠ x3 := fun h => hx0 (by simp [h])
    have hne04 : x0 ≠ x4 := fun h => hx0 (by simp [h])
    have hne05 : x0 ≠ x5 := fun h => hx0 (by simp [h])
    have hne12 : x1 ≠ x2 := fun h => hx1 (by simp [h])
    have hne13 : x1 ≠ x3 := fun h => hx1 (by simp [h])
    have hne14 : x1 ≠ x4 := fun h => hx1 (by simp [h])
    have hne15 : x1 ≠ x5 := fun h => hx1 (by simp [h])
    have hne23 : x2 ≠ x3 := fun h => hx2 (by simp [h])
    have hne24 : x2 ≠ x4 := fun h => hx2 (by simp [h])
    have hne25 : x2 ≠ x5 := fun h => hx2 (by simp [h])
    have hne34 : x3 ≠ x4 := fun h => hx3 (by simp [h])
    have hne35 : x3 ≠ x5 := fun h => hx3 (by simp [h])
    let f : ℤ → ℤ := fun z =>
      if z = x0 then k1 else if z = x1 then k2 else if z = x2 then k3
      else if z = x3 then k4 else if z = x4 then k5 else k6
    have hf0 : f x0 = k1 := by simp [f]
    have hf1 : f x1 = k2 := by simp [f, hne01.symm]
    have hf2 : f x2 = k3 := by simp [f, hne02.symm, hne12.symm]
    have hf3 : f x3 = k4 := by simp [f, hne03.symm, hne13.symm, hne23.symm]
    have hf4 : f x4 = k5 := by simp [f, hne04.symm, hne14.symm, hne24.symm, hne34.symm]
    have hf5 : f x5 = k6 := by simp [f, hne05.symm, hne15.symm, hne25.symm, hne35.symm, hx45.symm]
    refine ⟨f, ?_, ?_, ?_⟩
    · intro z hz
      simp only [Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with rfl | rfl | rfl | rfl | rfl | rfl
      · simpa [hf0] using hk1
      · simpa [hf1] using hk2
      · simpa [hf2] using hk3
      · simpa [hf3] using hk4
      · simpa [hf4] using hk5
      · simpa [hf5] using hk6
    · rcases hknz with c | c | c | c | c | c
      · exact ⟨x0, by simp, by rwa [hf0]⟩
      · exact ⟨x1, by simp, by rwa [hf1]⟩
      · exact ⟨x2, by simp, by rwa [hf2]⟩
      · exact ⟨x3, by simp, by rwa [hf3]⟩
      · exact ⟨x4, by simp, by rwa [hf4]⟩
      · exact ⟨x5, by simp, by rwa [hf5]⟩
    · rw [Finset.sum_insert hx0, Finset.sum_insert hx1, Finset.sum_insert hx2,
          Finset.sum_insert hx3, Finset.sum_insert (show x4 ∉ ({x5} : Finset ℤ) by simpa using hx45),
          Finset.sum_singleton, hf0, hf1, hf2, hf3, hf4, hf5]
      omega

theorem odd19_uncond
    (xs : List Int)
    (hsort : xs.Pairwise (fun x y => x < y))
    (hpos : ∀ x ∈ xs, 0 < x)
    (hodd : ∀ x ∈ xs, x % 2 = 1)
    (hlen : 19 ≤ xs.length) :
    ∃ a b c d e z : Int, a ∈ xs ∧ b ∈ xs ∧ c ∈ xs ∧ d ∈ xs ∧ e ∈ xs ∧ z ∈ xs ∧
      (∀ k1 k2 k3 k4 k5 k6 : Int,
        (k1 = -1 ∨ k1 = 0 ∨ k1 = 1) →
        (k2 = -1 ∨ k2 = 0 ∨ k2 = 1) →
        (k3 = -1 ∨ k3 = 0 ∨ k3 = 1) →
        (k4 = -1 ∨ k4 = 0 ∨ k4 = 1) →
        (k5 = -1 ∨ k5 = 0 ∨ k5 = 1) →
        (k6 = -1 ∨ k6 = 0 ∨ k6 = 1) →
        k1 * a + k2 * b + k3 * c + k4 * d + k5 * e + k6 * z = 0 →
        k1 = 0 ∧ k2 = 0 ∧ k3 = 0 ∧ k4 = 0 ∧ k5 = 0 ∧ k6 = 0) := by
  classical
  by_contra hno
  have hnd : xs.Nodup := hsort.imp (fun h => ne_of_lt h)
  let P : Finset ℤ := xs.toFinset
  have hPcard : 19 ≤ P.card := by simpa [P, List.toFinset_card_of_nodup hnd] using hlen
  have hPpos : ∀ x ∈ P, 0 < x := fun x hx => hpos x (List.mem_toFinset.mp hx)
  have hPodd : ∀ x ∈ P, x % 2 = 1 := fun x hx => hodd x (List.mem_toFinset.mp hx)
  have hbad_even : ∀ C : Finset ℤ, C ⊆ P → C.card = 6 → ∃ f : ℤ → ℤ,
      (∀ x ∈ C, f x = -1 ∨ f x = 0 ∨ f x = 1) ∧
      (∃ x ∈ C, f x ≠ 0) ∧ (C.filter (fun x => f x ≠ 0)).card % 2 = 0 ∧
      ∑ x ∈ C, f x * x = 0 := by
    intro C hCP hCc
    obtain ⟨f, hf, hnz, hs⟩ := rawFromNoSix xs hpos hodd hno C hCP hCc
    exact ⟨f, hf, hnz, odd_finset_even_support C f (fun x hx => hPodd x (hCP hx)) hf hs, hs⟩
  obtain ⟨a, b, c, d, e, h0, h1, h2, h3, h4, hB, ⟨hPeq, hNodupAbs, hStar⟩, hTriple⟩ :=
    evenfree19_counterexample_envelope P hPcard hPpos hbad_even
  let L : List ℤ := [(a), (b), (c), (d), (e), (a + b + -c), (a + b + -d), (a + b + -e), (a + c + -d), (a + c + -e), (a + d + -e), (b + c + -d), (b + c + -e), (b + d + -e), (c + d + -e), (a + -b + -c + -d + e), (-a + b + -c + -d + e), (-a + -b + c + -d + e), (-a + -b + -c + d + e)]
  have hLmap : L.map (fun x => |x|) =
      [a,b,c,d,e,|a+b-c|,|a+b-d|,|a+b-e|,|a+c-d|,|a+c-e|,|a+d-e|,|b+c-d|,|b+c-e|,|b+d-e|,|c+d-e|,|a-b-c-d+e|,|-a+b-c-d+e|,|-a-b+c-d+e|,|-a-b-c+d+e|] := by
    have ha' : |a| = a := abs_of_pos h0
    have hb' : |b| = b := abs_of_pos (by omega)
    have hc' : |c| = c := abs_of_pos (by omega)
    have hd' : |d| = d := abs_of_pos (by omega)
    have he' : |e| = e := abs_of_pos (by omega)
    simp only [L, List.map_cons, List.map_nil, ha', hb', hc', hd', he', sub_eq_add_neg]
  have hNodupL : (L.map fun x => |x|).Nodup := by rw [hLmap]; exact hNodupAbs
  have hPosL : ∀ z ∈ L.map (fun x => |x|), 0 < z := by
    intro z hz
    rw [hLmap] at hz
    exact hPpos z (by rw [hPeq]; exact List.mem_toFinset.mpr hz)
  have hIdx := signed_envelope_index_constraints L hNodupL hPosL
  have hNZ : ∀ x ∈ L, x ≠ 0 := hIdx.1
  have hPair : ∀ i j : Nat, i < j → j < 19 → L.getD i 0 ≠ L.getD j 0 ∧ L.getD i 0 ≠ -(L.getD j 0) := by
    intro i j hij hj
    exact hIdx.2 i j hij hj
  have hBase := evenfree_five_explicit_base a b c d e h1 h2 h3 h4 hB
  have hBound : ∀ i : Nat, 5 ≤ i → i < 19 →
      -([0, 0, 0, 0, 0, a, a, a, a, a, a, b, b, b, c, a, a, a, a] : List Int).getD i 0 < L.getD i 0 ∧
      L.getD i 0 < ([0, 0, 0, 0, 0, a, a, a, a, a, a, b, b, b, c, a, a, a, a] : List Int).getD i 0 := by
    intro i hi5 hi19
    interval_cases i
    · have hh := (hTriple (|a+b-c|, a) (by simp)).2
      change -a < (a+b+ -c) ∧ (a+b+ -c) < a
      simpa only [sub_eq_add_neg] using abs_lt.mp hh
    · have hh := (hTriple (|a+b-d|, a) (by simp)).2
      change -a < (a+b+ -d) ∧ (a+b+ -d) < a
      simpa only [sub_eq_add_neg] using abs_lt.mp hh
    · have hh := (hTriple (|a+b-e|, a) (by simp)).2
      change -a < (a+b+ -e) ∧ (a+b+ -e) < a
      simpa only [sub_eq_add_neg] using abs_lt.mp hh
    · have hh := (hTriple (|a+c-d|, a) (by simp)).2
      change -a < (a+c+ -d) ∧ (a+c+ -d) < a
      simpa only [sub_eq_add_neg] using abs_lt.mp hh
    · have hh := (hTriple (|a+c-e|, a) (by simp)).2
      change -a < (a+c+ -e) ∧ (a+c+ -e) < a
      simpa only [sub_eq_add_neg] using abs_lt.mp hh
    · have hh := (hTriple (|a+d-e|, a) (by simp)).2
      change -a < (a+d+ -e) ∧ (a+d+ -e) < a
      simpa only [sub_eq_add_neg] using abs_lt.mp hh
    · have hh := (hTriple (|b+c-d|, b) (by simp)).2
      change -b < (b+c+ -d) ∧ (b+c+ -d) < b
      simpa only [sub_eq_add_neg] using abs_lt.mp hh
    · have hh := (hTriple (|b+c-e|, b) (by simp)).2
      change -b < (b+c+ -e) ∧ (b+c+ -e) < b
      simpa only [sub_eq_add_neg] using abs_lt.mp hh
    · have hh := (hTriple (|b+d-e|, b) (by simp)).2
      change -b < (b+d+ -e) ∧ (b+d+ -e) < b
      simpa only [sub_eq_add_neg] using abs_lt.mp hh
    · have hh := (hTriple (|c+d-e|, c) (by simp)).2
      change -c < (c+d+ -e) ∧ (c+d+ -e) < c
      simpa only [sub_eq_add_neg] using abs_lt.mp hh
    · have hh := hStar |a + (-b) + (-c) + (-d) + e| (by simp)
      change -a < (a+ -b+ -c+ -d+e) ∧ (a+ -b+ -c+ -d+e) < a
      simpa only [sub_eq_add_neg] using abs_lt.mp hh
    · have hh := hStar |(-a) + b + (-c) + (-d) + e| (by simp)
      change -a < (-a+b+ -c+ -d+e) ∧ (-a+b+ -c+ -d+e) < a
      simpa only [sub_eq_add_neg] using abs_lt.mp hh
    · have hh := hStar |(-a) + (-b) + c + (-d) + e| (by simp)
      change -a < (-a+ -b+c+ -d+e) ∧ (-a+ -b+c+ -d+e) < a
      simpa only [sub_eq_add_neg] using abs_lt.mp hh
    · have hh := hStar |(-a) + (-b) + (-c) + d + e| (by simp)
      change -a < (-a+ -b+ -c+d+e) ∧ (-a+ -b+ -c+d+e) < a
      simpa only [sub_eq_add_neg] using abs_lt.mp hh
  have hoa : a % 2 = 1 := hPodd a (by rw [hPeq]; simp)
  have hob : b % 2 = 1 := hPodd b (by rw [hPeq]; simp)
  have hoc : c % 2 = 1 := hPodd c (by rw [hPeq]; simp)
  have hod : d % 2 = 1 := hPodd d (by rw [hPeq]; simp)
  have hoe : e % 2 = 1 := hPodd e (by rw [hPeq]; simp)
  have hLmem : ∀ i : Nat, i < 19 → |L.getD i 0| ∈ P := by
    intro i hi
    have hmem : L.getD i 0 ∈ L := by
      interval_cases i <;> simp [L]
    have hmap : |L.getD i 0| ∈ L.map (fun x => |x|) := List.mem_map.mpr ⟨L.getD i 0, hmem, rfl⟩
    rw [hLmap] at hmap
    rw [hPeq]
    exact List.mem_toFinset.mpr hmap
  have m : ∀ n : Nat, n < 19 → |L.getD n 0| ∈ xs :=
    fun n hn => List.mem_toFinset.mp (hLmem n hn)
  exact closeRaw a b c d e h0 h1 h2 h3 h4 hoa hob hoc hod hoe hNZ hPair hBase hBound
    (allSignedSix xs hodd hno _ _ _ _ _ _ (m 0 (by decide)) (m 1 (by decide)) (m 2 (by decide)) (m 4 (by decide)) (m 6 (by decide)) (m 10 (by decide)))
    (allSignedSix xs hodd hno _ _ _ _ _ _ (m 0 (by decide)) (m 1 (by decide)) (m 2 (by decide)) (m 4 (by decide)) (m 8 (by decide)) (m 10 (by decide)))
    (allSignedSix xs hodd hno _ _ _ _ _ _ (m 0 (by decide)) (m 1 (by decide)) (m 2 (by decide)) (m 4 (by decide)) (m 8 (by decide)) (m 14 (by decide)))
    (allSignedSix xs hodd hno _ _ _ _ _ _ (m 0 (by decide)) (m 1 (by decide)) (m 2 (by decide)) (m 4 (by decide)) (m 11 (by decide)) (m 14 (by decide)))
    (allSignedSix xs hodd hno _ _ _ _ _ _ (m 0 (by decide)) (m 1 (by decide)) (m 3 (by decide)) (m 4 (by decide)) (m 5 (by decide)) (m 8 (by decide)))
    (allSignedSix xs hodd hno _ _ _ _ _ _ (m 0 (by decide)) (m 1 (by decide)) (m 3 (by decide)) (m 4 (by decide)) (m 5 (by decide)) (m 9 (by decide)))
    (allSignedSix xs hodd hno _ _ _ _ _ _ (m 0 (by decide)) (m 1 (by decide)) (m 3 (by decide)) (m 4 (by decide)) (m 5 (by decide)) (m 11 (by decide)))
    (allSignedSix xs hodd hno _ _ _ _ _ _ (m 0 (by decide)) (m 1 (by decide)) (m 3 (by decide)) (m 4 (by decide)) (m 5 (by decide)) (m 12 (by decide)))
    (allSignedSix xs hodd hno _ _ _ _ _ _ (m 0 (by decide)) (m 1 (by decide)) (m 3 (by decide)) (m 4 (by decide)) (m 8 (by decide)) (m 14 (by decide)))
    (allSignedSix xs hodd hno _ _ _ _ _ _ (m 0 (by decide)) (m 1 (by decide)) (m 3 (by decide)) (m 4 (by decide)) (m 8 (by decide)) (m 16 (by decide)))
    (allSignedSix xs hodd hno _ _ _ _ _ _ (m 0 (by decide)) (m 2 (by decide)) (m 3 (by decide)) (m 4 (by decide)) (m 5 (by decide)) (m 11 (by decide)))
    (allSignedSix xs hodd hno _ _ _ _ _ _ (m 0 (by decide)) (m 2 (by decide)) (m 3 (by decide)) (m 4 (by decide)) (m 5 (by decide)) (m 12 (by decide)))
    (allSignedSix xs hodd hno _ _ _ _ _ _ (m 0 (by decide)) (m 2 (by decide)) (m 3 (by decide)) (m 4 (by decide)) (m 5 (by decide)) (m 18 (by decide)))
    (allSignedSix xs hodd hno _ _ _ _ _ _ (m 0 (by decide)) (m 2 (by decide)) (m 3 (by decide)) (m 4 (by decide)) (m 6 (by decide)) (m 13 (by decide)))
    (allSignedSix xs hodd hno _ _ _ _ _ _ (m 0 (by decide)) (m 2 (by decide)) (m 3 (by decide)) (m 4 (by decide)) (m 6 (by decide)) (m 17 (by decide)))
    (allSignedSix xs hodd hno _ _ _ _ _ _ (m 1 (by decide)) (m 2 (by decide)) (m 3 (by decide)) (m 4 (by decide)) (m 5 (by decide)) (m 8 (by decide)))
    (allSignedSix xs hodd hno _ _ _ _ _ _ (m 1 (by decide)) (m 2 (by decide)) (m 3 (by decide)) (m 4 (by decide)) (m 5 (by decide)) (m 9 (by decide)))
    (allSignedSix xs hodd hno _ _ _ _ _ _ (m 1 (by decide)) (m 2 (by decide)) (m 3 (by decide)) (m 4 (by decide)) (m 6 (by decide)) (m 10 (by decide)))
    (allSignedSix xs hodd hno _ _ _ _ _ _ (m 1 (by decide)) (m 2 (by decide)) (m 3 (by decide)) (m 4 (by decide)) (m 8 (by decide)) (m 10 (by decide)))
    (allSignedSix xs hodd hno _ _ _ _ _ _ (m 1 (by decide)) (m 2 (by decide)) (m 3 (by decide)) (m 4 (by decide)) (m 8 (by decide)) (m 17 (by decide)))
    (allSignedSix xs hodd hno _ _ _ _ _ _ (m 1 (by decide)) (m 2 (by decide)) (m 3 (by decide)) (m 4 (by decide)) (m 10 (by decide)) (m 18 (by decide)))
