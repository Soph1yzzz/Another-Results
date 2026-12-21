import Mathlib.Data.Finset.Sort
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Algebra.Algebra.Rat
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Algebra.Ring.Rat
import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Tactic.NormNum
import Std

namespace E963Integer

def Bad4 (a b c d : Int) : Prop := d = a+b+c ∨ a+d=b+c
def Bad5 (a b c d e : Int) : Prop :=
  Bad4 a b c d ∨ Bad4 a b c e ∨ Bad4 a b d e ∨ Bad4 a c d e ∨ Bad4 b c d e

def cand (p q r : Int) : Int := if p+q ≤ r then r-p-q else p+q-r

theorem cand_of_bad4 (x p q r : Int) (hx : 0 < x) (h : Bad4 x p q r) :
    x = cand p q r := by
  unfold Bad4 at h
  unfold cand
  split <;> omega

theorem repr_of_bad5 (x a b c d : Int) (hx : 0 < x) (h : Bad5 x a b c d)
    (hn : ¬ Bad4 a b c d) :
    x = cand a b c ∨ x = cand a b d ∨ x = cand a c d ∨ x = cand b c d := by
  rcases h with h | h | h | h | h
  · exact Or.inl (cand_of_bad4 x a b c hx h)
  · exact Or.inr (Or.inl (cand_of_bad4 x a b d hx h))
  · exact Or.inr (Or.inr (Or.inl (cand_of_bad4 x a c d hx h)))
  · exact Or.inr (Or.inr (Or.inr (cand_of_bad4 x b c d hx h)))
  · exact False.elim (hn h)

def Ternary (k : Int) : Prop := (k = -1 ∨ k = 0 ∨ k = 1)
def Diss5 (a b c d e : Int) : Prop :=
  ∀ k1 k2 k3 k4 k5 : Int, Ternary k1 → Ternary k2 → Ternary k3 → Ternary k4 → Ternary k5 →
  k1*a+k2*b+k3*c+k4*d+k5*e=0 →
  k1=0 ∧ k2=0 ∧ k3=0 ∧ k4=0 ∧ k5=0

def Diss2 (a b : Int) : Prop :=
  ∀ k1 k2 : Int, Ternary k1 → Ternary k2 →
    k1*a+k2*b=0 → k1=0 ∧ k2=0

def Diss3 (a b c : Int) : Prop :=
  ∀ k1 k2 k3 : Int, Ternary k1 → Ternary k2 → Ternary k3 →
    k1*a+k2*b+k3*c=0 → k1=0 ∧ k2=0 ∧ k3=0

def Diss4 (a b c d : Int) : Prop :=
  ∀ k1 k2 k3 k4 : Int, Ternary k1 → Ternary k2 → Ternary k3 → Ternary k4 →
    k1*a+k2*b+k3*c+k4*d=0 → k1=0 ∧ k2=0 ∧ k3=0 ∧ k4=0

def HasDiss2 (xs : List Int) : Prop :=
  ∃ a b : Int, a ∈ xs ∧ b ∈ xs ∧ Diss2 a b

def HasDiss3 (xs : List Int) : Prop :=
  ∃ a b c : Int, a ∈ xs ∧ b ∈ xs ∧ c ∈ xs ∧ Diss3 a b c

def HasDiss4 (xs : List Int) : Prop :=
  ∃ a b c d : Int, a ∈ xs ∧ b ∈ xs ∧ c ∈ xs ∧ d ∈ xs ∧ Diss4 a b c d

def HasDiss5 (xs : List Int) : Prop :=
  ∃ a b c d e : Int, a ∈ xs ∧ b ∈ xs ∧ c ∈ xs ∧ d ∈ xs ∧ e ∈ xs ∧ Diss5 a b c d e

theorem pos2_good (a b : Int) (ha : 0<a) (hab : a<b)   : Diss2 a b := by
  intro k1 k2 ht1 ht2 hs
  rcases ht1 with h1 | h1 | h1 <;> rcases ht2 with h2 | h2 | h2 <;>
    subst k1 <;> subst k2 <;> simp only [Int.neg_mul, Int.one_mul, Int.zero_mul] at hs <;> omega

theorem odd3_good (a b c : Int) (ha : 0<a) (hab : a<b) (hbc : b<c) (hoa : a%2=1) (hob : b%2=1) (hoc : c%2=1)  : Diss3 a b c := by
  intro k1 k2 k3 ht1 ht2 ht3 hs
  rcases ht1 with h1 | h1 | h1 <;> rcases ht2 with h2 | h2 | h2 <;> rcases ht3 with h3 | h3 | h3 <;>
    subst k1 <;> subst k2 <;> subst k3 <;> simp only [Int.neg_mul, Int.one_mul, Int.zero_mul] at hs <;> omega

theorem odd4_fixed0 (a b c d : Int) (ha : 0<a) (hab : a<b) (hbc : b<c) (hcd : c<d) (hoa : a%2=1) (hob : b%2=1) (hoc : c%2=1) (hod : d%2=1) (hn : ¬ Bad4 a b c d)
    (k2 k3 k4 : Int) (ht2 : Ternary k2) (ht3 : Ternary k3) (ht4 : Ternary k4)
    (hs : (-1 : Int)*a+k2*b+k3*c+k4*d=0) : (-1 : Int)=0 ∧ k2=0 ∧ k3=0 ∧ k4=0 := by
  unfold Bad4 at hn
  rcases ht2 with h2 | h2 | h2 <;> rcases ht3 with h3 | h3 | h3 <;> rcases ht4 with h4 | h4 | h4 <;>
    subst k2 <;> subst k3 <;> subst k4 <;> simp only [Int.neg_mul, Int.one_mul, Int.zero_mul] at hs <;> omega

theorem odd4_fixed1 (a b c d : Int) (ha : 0<a) (hab : a<b) (hbc : b<c) (hcd : c<d) (hoa : a%2=1) (hob : b%2=1) (hoc : c%2=1) (hod : d%2=1) (hn : ¬ Bad4 a b c d)
    (k2 k3 k4 : Int) (ht2 : Ternary k2) (ht3 : Ternary k3) (ht4 : Ternary k4)
    (hs : (0 : Int)*a+k2*b+k3*c+k4*d=0) : (0 : Int)=0 ∧ k2=0 ∧ k3=0 ∧ k4=0 := by
  unfold Bad4 at hn
  rcases ht2 with h2 | h2 | h2 <;> rcases ht3 with h3 | h3 | h3 <;> rcases ht4 with h4 | h4 | h4 <;>
    subst k2 <;> subst k3 <;> subst k4 <;> simp only [Int.neg_mul, Int.one_mul, Int.zero_mul] at hs <;> omega

theorem odd4_fixed2 (a b c d : Int) (ha : 0<a) (hab : a<b) (hbc : b<c) (hcd : c<d) (hoa : a%2=1) (hob : b%2=1) (hoc : c%2=1) (hod : d%2=1) (hn : ¬ Bad4 a b c d)
    (k2 k3 k4 : Int) (ht2 : Ternary k2) (ht3 : Ternary k3) (ht4 : Ternary k4)
    (hs : (1 : Int)*a+k2*b+k3*c+k4*d=0) : (1 : Int)=0 ∧ k2=0 ∧ k3=0 ∧ k4=0 := by
  unfold Bad4 at hn
  rcases ht2 with h2 | h2 | h2 <;> rcases ht3 with h3 | h3 | h3 <;> rcases ht4 with h4 | h4 | h4 <;>
    subst k2 <;> subst k3 <;> subst k4 <;> simp only [Int.neg_mul, Int.one_mul, Int.zero_mul] at hs <;> omega

theorem odd4_good (a b c d : Int) (ha : 0<a) (hab : a<b) (hbc : b<c) (hcd : c<d) (hoa : a%2=1) (hob : b%2=1) (hoc : c%2=1) (hod : d%2=1) (hn : ¬ Bad4 a b c d) : Diss4 a b c d := by
  intro k1 k2 k3 k4 ht1 ht2 ht3 ht4 hs
  rcases ht1 with h1 | h1 | h1 <;> subst k1
  · exact odd4_fixed0 a b c d ha hab hbc hcd hoa hob hoc hod hn k2 k3 k4 ht2 ht3 ht4 hs
  · exact odd4_fixed1 a b c d ha hab hbc hcd hoa hob hoc hod hn k2 k3 k4 ht2 ht3 ht4 hs
  · exact odd4_fixed2 a b c d ha hab hbc hcd hoa hob hoc hod hn k2 k3 k4 ht2 ht3 ht4 hs

theorem odd5_has4 (a b c d e : Int) (ha : 0<a) (hab : a<b) (hbc : b<c) (hcd : c<d) (hde : d<e)
    (hoa:a%2=1) (hob:b%2=1) (hoc:c%2=1) (hod:d%2=1) (hoe:e%2=1) :
    HasDiss4 [a,b,c,d,e] := by
  by_cases h0 : Bad4 a b c d
  ·
    by_cases h1 : Bad4 a b c e
    ·
      by_cases h2 : Bad4 a b d e
      ·
        by_cases h3 : Bad4 a c d e
        ·
          by_cases h4 : Bad4 b c d e
          ·
            unfold Bad4 at h0 h1 h2 h3 h4
            omega
          · exact ⟨b,c,d,e,(by simp),(by simp),(by simp),(by simp),odd4_good b c d e (by omega) (by omega) (by omega) (by omega) hob hoc hod hoe h4⟩
        · exact ⟨a,c,d,e,(by simp),(by simp),(by simp),(by simp),odd4_good a c d e (by omega) (by omega) (by omega) (by omega) hoa hoc hod hoe h3⟩
      · exact ⟨a,b,d,e,(by simp),(by simp),(by simp),(by simp),odd4_good a b d e (by omega) (by omega) (by omega) (by omega) hoa hob hod hoe h2⟩
    · exact ⟨a,b,c,e,(by simp),(by simp),(by simp),(by simp),odd4_good a b c e (by omega) (by omega) (by omega) (by omega) hoa hob hoc hoe h1⟩
  · exact ⟨a,b,c,d,(by simp),(by simp),(by simp),(by simp),odd4_good a b c d (by omega) (by omega) (by omega) (by omega) hoa hob hoc hod h0⟩

theorem has3_mono {xs ys : List Int} (hsub : ∀ x ∈ xs, x∈ys) (h : HasDiss3 xs) : HasDiss3 ys := by
  rcases h with ⟨a,b,c,ma,mb,mc,hd⟩
  exact ⟨a,b,c,hsub a ma,hsub b mb,hsub c mc,hd⟩

theorem scale3 (a b c : Int) (h : Diss3 a b c) : Diss3 (2*a) (2*b) (2*c) := by
  intro k1 k2 k3 ht1 ht2 ht3 hs
  have e1 : k1*(2*a) = 2*(k1*a) := by ac_rfl
  have e2 : k2*(2*b) = 2*(k2*b) := by ac_rfl
  have e3 : k3*(2*c) = 2*(k3*c) := by ac_rfl
  rw [e1,e2,e3] at hs
  exact h k1 k2 k3 ht1 ht2 ht3 (by omega)

theorem extend3 (o a b : Int) (ho : o%2=1) (hea : a%2=0) (heb : b%2=0) (hd : Diss2 a b) : Diss3 o a b := by
  intro k1 k2 k3 ht1 ht2 ht3 hs
  have e2 : k2*a = 2*(k2*(a/2)) := by
    calc
      k2*a = k2*(2*(a/2)) := congrArg (fun z : Int => k2*z) (by omega)
      _ = 2*(k2*(a/2)) := by ac_rfl
  have e3 : k3*b = 2*(k3*(b/2)) := by
    calc
      k3*b = k3*(2*(b/2)) := congrArg (fun z : Int => k3*z) (by omega)
      _ = 2*(k3*(b/2)) := by ac_rfl
  have hzero : k1=0 := by
    rw [e2,e3] at hs
    rcases ht1 with h1 | h1 | h1 <;> rw [h1] at hs <;> simp only [Int.neg_mul, Int.one_mul, Int.zero_mul] at hs <;> omega
  rw [hzero] at hs
  simp only [Int.zero_mul] at hs
  exact ⟨hzero, hd k2 k3 ht2 ht3 (by omega)⟩

theorem has4_mono {xs ys : List Int} (hsub : ∀ x ∈ xs, x∈ys) (h : HasDiss4 xs) : HasDiss4 ys := by
  rcases h with ⟨a,b,c,d,ma,mb,mc,md,hd⟩
  exact ⟨a,b,c,d,hsub a ma,hsub b mb,hsub c mc,hsub d md,hd⟩

theorem scale4 (a b c d : Int) (h : Diss4 a b c d) : Diss4 (2*a) (2*b) (2*c) (2*d) := by
  intro k1 k2 k3 k4 ht1 ht2 ht3 ht4 hs
  have e1 : k1*(2*a) = 2*(k1*a) := by ac_rfl
  have e2 : k2*(2*b) = 2*(k2*b) := by ac_rfl
  have e3 : k3*(2*c) = 2*(k3*c) := by ac_rfl
  have e4 : k4*(2*d) = 2*(k4*d) := by ac_rfl
  rw [e1,e2,e3,e4] at hs
  exact h k1 k2 k3 k4 ht1 ht2 ht3 ht4 (by omega)

theorem extend4 (o a b c : Int) (ho : o%2=1) (hea : a%2=0) (heb : b%2=0) (hec : c%2=0) (hd : Diss3 a b c) : Diss4 o a b c := by
  intro k1 k2 k3 k4 ht1 ht2 ht3 ht4 hs
  have e2 : k2*a = 2*(k2*(a/2)) := by
    calc
      k2*a = k2*(2*(a/2)) := congrArg (fun z : Int => k2*z) (by omega)
      _ = 2*(k2*(a/2)) := by ac_rfl
  have e3 : k3*b = 2*(k3*(b/2)) := by
    calc
      k3*b = k3*(2*(b/2)) := congrArg (fun z : Int => k3*z) (by omega)
      _ = 2*(k3*(b/2)) := by ac_rfl
  have e4 : k4*c = 2*(k4*(c/2)) := by
    calc
      k4*c = k4*(2*(c/2)) := congrArg (fun z : Int => k4*z) (by omega)
      _ = 2*(k4*(c/2)) := by ac_rfl
  have hzero : k1=0 := by
    rw [e2,e3,e4] at hs
    rcases ht1 with h1 | h1 | h1 <;> rw [h1] at hs <;> simp only [Int.neg_mul, Int.one_mul, Int.zero_mul] at hs <;> omega
  rw [hzero] at hs
  simp only [Int.zero_mul] at hs
  exact ⟨hzero, hd k2 k3 k4 ht2 ht3 ht4 (by omega)⟩

theorem has5_mono {xs ys : List Int} (hsub : ∀ x ∈ xs, x∈ys) (h : HasDiss5 xs) : HasDiss5 ys := by
  rcases h with ⟨a,b,c,d,e,ma,mb,mc,md,me,hd⟩
  exact ⟨a,b,c,d,e,hsub a ma,hsub b mb,hsub c mc,hsub d md,hsub e me,hd⟩

theorem scale5 (a b c d e : Int) (h : Diss5 a b c d e) : Diss5 (2*a) (2*b) (2*c) (2*d) (2*e) := by
  intro k1 k2 k3 k4 k5 ht1 ht2 ht3 ht4 ht5 hs
  have e1 : k1*(2*a) = 2*(k1*a) := by ac_rfl
  have e2 : k2*(2*b) = 2*(k2*b) := by ac_rfl
  have e3 : k3*(2*c) = 2*(k3*c) := by ac_rfl
  have e4 : k4*(2*d) = 2*(k4*d) := by ac_rfl
  have e5 : k5*(2*e) = 2*(k5*e) := by ac_rfl
  rw [e1,e2,e3,e4,e5] at hs
  exact h k1 k2 k3 k4 k5 ht1 ht2 ht3 ht4 ht5 (by omega)

theorem extend5 (o a b c d : Int) (ho : o%2=1) (hea : a%2=0) (heb : b%2=0) (hec : c%2=0) (hed : d%2=0) (hd : Diss4 a b c d) : Diss5 o a b c d := by
  intro k1 k2 k3 k4 k5 ht1 ht2 ht3 ht4 ht5 hs
  have e2 : k2*a = 2*(k2*(a/2)) := by
    calc
      k2*a = k2*(2*(a/2)) := congrArg (fun z : Int => k2*z) (by omega)
      _ = 2*(k2*(a/2)) := by ac_rfl
  have e3 : k3*b = 2*(k3*(b/2)) := by
    calc
      k3*b = k3*(2*(b/2)) := congrArg (fun z : Int => k3*z) (by omega)
      _ = 2*(k3*(b/2)) := by ac_rfl
  have e4 : k4*c = 2*(k4*(c/2)) := by
    calc
      k4*c = k4*(2*(c/2)) := congrArg (fun z : Int => k4*z) (by omega)
      _ = 2*(k4*(c/2)) := by ac_rfl
  have e5 : k5*d = 2*(k5*(d/2)) := by
    calc
      k5*d = k5*(2*(d/2)) := congrArg (fun z : Int => k5*z) (by omega)
      _ = 2*(k5*(d/2)) := by ac_rfl
  have hzero : k1=0 := by
    rw [e2,e3,e4,e5] at hs
    rcases ht1 with h1 | h1 | h1 <;> rw [h1] at hs <;> simp only [Int.neg_mul, Int.one_mul, Int.zero_mul] at hs <;> omega
  rw [hzero] at hs
  simp only [Int.zero_mul] at hs
  exact ⟨hzero, hd k2 k3 k4 k5 ht2 ht3 ht4 ht5 (by omega)⟩

theorem extract2_2 (xs : List Int) (hs : xs.Pairwise (fun x y => x<y))
    (hp : ∀ x∈xs, 0<x) 
    (hn : 2≤xs.length) : HasDiss2 xs := by
  cases xs with
  | nil => simp at hn
  | cons z1 rest =>
    cases rest with
    | nil => simp at hn
    | cons z2 rest =>
      have hlt1 : z1 < z2 := (List.pairwise_cons.mp hs).1 _ (by simp)
      have hs1 := (List.pairwise_cons.mp hs).2
      exact ⟨z1,z2,(by simp),(by simp),pos2_good z1 z2 (hp _ (by simp)) hlt1 ⟩

theorem extract3_3 (xs : List Int) (hs : xs.Pairwise (fun x y => x<y))
    (hp : ∀ x∈xs, 0<x) (ho : ∀ x∈xs, x%2=1)
    (hn : 3≤xs.length) : HasDiss3 xs := by
  cases xs with
  | nil => simp at hn
  | cons z1 rest =>
    cases rest with
    | nil => simp at hn
    | cons z2 rest =>
      cases rest with
      | nil => simp at hn
      | cons z3 rest =>
        have hlt1 : z1 < z2 := (List.pairwise_cons.mp hs).1 _ (by simp)
        have hs1 := (List.pairwise_cons.mp hs).2
        have hlt2 : z2 < z3 := (List.pairwise_cons.mp hs1).1 _ (by simp)
        have hs2 := (List.pairwise_cons.mp hs1).2
        exact ⟨z1,z2,z3,(by simp),(by simp),(by simp),odd3_good z1 z2 z3 (hp _ (by simp)) hlt1 hlt2 (ho _ (by simp)) (ho _ (by simp)) (ho _ (by simp))⟩

theorem extract4_5 (xs : List Int) (hs : xs.Pairwise (fun x y => x<y))
    (hp : ∀ x∈xs, 0<x) (ho : ∀ x∈xs, x%2=1)
    (hn : 5≤xs.length) : HasDiss4 xs := by
  cases xs with
  | nil => simp at hn
  | cons z1 rest =>
    cases rest with
    | nil => simp at hn
    | cons z2 rest =>
      cases rest with
      | nil => simp at hn
      | cons z3 rest =>
        cases rest with
        | nil => simp at hn
        | cons z4 rest =>
          cases rest with
          | nil => simp at hn
          | cons z5 rest =>
            have hlt1 : z1 < z2 := (List.pairwise_cons.mp hs).1 _ (by simp)
            have hs1 := (List.pairwise_cons.mp hs).2
            have hlt2 : z2 < z3 := (List.pairwise_cons.mp hs1).1 _ (by simp)
            have hs2 := (List.pairwise_cons.mp hs1).2
            have hlt3 : z3 < z4 := (List.pairwise_cons.mp hs2).1 _ (by simp)
            have hs3 := (List.pairwise_cons.mp hs2).2
            have hlt4 : z4 < z5 := (List.pairwise_cons.mp hs3).1 _ (by simp)
            have hs4 := (List.pairwise_cons.mp hs3).2
            have hh := odd5_has4 z1 z2 z3 z4 z5 (hp _ (by simp)) hlt1 hlt2 hlt3 hlt4 (ho _ (by simp)) (ho _ (by simp)) (ho _ (by simp)) (ho _ (by simp)) (ho _ (by simp))
            apply has4_mono _ hh
            intro x hx
            exact List.mem_append_left rest hx

def oddB (x : Int) : Bool := x%2 == 1

theorem oddB_true (x : Int) (h : oddB x = true) : x%2=1 := by
  simpa [oddB] using h

theorem oddB_false (x : Int) (h : oddB x = false) : x%2=0 := by
  have hn : x%2 ≠ 1 := by simpa [oddB] using h
  omega

theorem parity_count (xs : List Int) :
    (xs.filter oddB).length + (xs.filter (fun x => !oddB x)).length = xs.length := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    cases h : oddB x <;> simp [List.filter_cons, h, ih] <;> omega

theorem pairwise_filter (xs : List Int) (f : Int → Bool)
    (h : xs.Pairwise (fun x y => x<y)) :
    (xs.filter f).Pairwise (fun x y => x<y) := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    have hs := List.pairwise_cons.mp h
    cases hx : f x
    · simpa [List.filter_cons, hx] using ih hs.2
    · simp only [List.filter_cons, hx, if_true, List.pairwise_cons]
      exact ⟨fun y hy => hs.1 y (List.mem_filter.mp hy).1, ih hs.2⟩

theorem half_pairwise (xs : List Int) (h : xs.Pairwise (fun x y => x<y))
    (he : ∀ x∈xs, x%2=0) : (xs.map (fun x => x/2)).Pairwise (fun x y => x<y) := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    have hs := List.pairwise_cons.mp h
    simp only [List.map_cons, List.pairwise_cons]
    refine ⟨?_, ih hs.2 (fun z hz => he z (by simp [hz]))⟩
    intro y hy
    obtain ⟨z,hz,rfl⟩ := List.mem_map.mp hy
    have hlt := hs.1 z hz
    have he1 := he x (by simp)
    have he2 := he z (by simp [hz])
    omega

theorem none_odd_even (xs : List Int) (hn : xs.filter oddB = []) :
    ∀ x∈xs, x%2=0 := by
  intro x hx
  cases hp : oddB x
  · exact oddB_false x hp
  · have hm : x∈xs.filter oddB := List.mem_filter.mpr ⟨hx,hp⟩
    rw [hn] at hm
    simp at hm

theorem all_in_even (xs : List Int) (x : Int) (hx : x∈xs.filter (fun z => !oddB z)) : x%2=0 := by
  have h := (List.mem_filter.mp hx).2
  cases hp : oddB x
  · exact oddB_false x hp
  · simp [hp] at h

theorem half_bound (xs : List Int) (B : Nat) (hB : ∀ x∈xs, 0<x ∧ x≤(B+1 : Nat))
    (he : ∀ x∈xs, x%2=0) :
    ∀ x : Int, x ∈ xs.map (fun z : Int => z/2) → 0<x ∧ x≤(B : Int) := by
  intro x hx
  obtain ⟨z,hz,rfl⟩ := List.mem_map.mp hx
  have hb := hB z hz
  have hev := he z hz
  omega

theorem impossible_zero_bound (xs : List Int) (hB : ∀ x∈xs, 0<x ∧ x≤(0 : Nat))
    (hn : 1≤xs.length) : False := by
  cases xs with
  | nil => simp at hn
  | cons x rest =>
    have hh := hB x (by simp)
    omega

theorem pos2_bounded (B : Nat) (xs : List Int) (hB : ∀ x∈xs, 0<x ∧ x≤(B : Nat))
    (hS : xs.Pairwise (fun x y => x<y)) (hn : 2≤xs.length) : HasDiss2 xs :=
  extract2_2 xs hS (fun x hx => (hB x hx).1) hn

theorem pos3_bounded (B : Nat) (xs : List Int) (hB : ∀ x∈xs, 0<x ∧ x≤(B : Nat))
    (hS : xs.Pairwise (fun x y => x<y)) (hn : 4≤xs.length) : HasDiss3 xs := by
  induction B generalizing xs with
  | zero => exact False.elim (impossible_zero_bound xs hB (by omega))
  | succ B ih =>
    have htotal := parity_count xs
    by_cases hmany : 3 ≤ (xs.filter oddB).length
    · apply has3_mono (fun x hx => (List.mem_filter.mp hx).1)
      exact extract3_3 (xs.filter oddB) (pairwise_filter xs oddB hS)
        (fun x hx => (hB x (List.mem_filter.mp hx).1).1)
        (fun x hx => oddB_true x (List.mem_filter.mp hx).2) hmany
    · by_cases hnone : xs.filter oddB = []
      · have he := none_odd_even xs hnone
        have half := ih (xs.map (fun z : Int => z/2)) (half_bound xs B hB he)
          (half_pairwise xs hS he) (by simpa using hn)
        rcases half with ⟨a,b,c,ma,mb,mc,hd⟩
        obtain ⟨za,mza,ea⟩ := List.mem_map.mp ma
        have hea : za = 2*a := by
          have hh := he za mza
          omega
        obtain ⟨zb,mzb,eb⟩ := List.mem_map.mp mb
        have heb : zb = 2*b := by
          have hh := he zb mzb
          omega
        obtain ⟨zc,mzc,ec⟩ := List.mem_map.mp mc
        have hec : zc = 2*c := by
          have hh := he zc mzc
          omega
        refine ⟨za,zb,zc,mza,mzb,mzc,?_⟩
        rw [hea,heb,hec]
        exact scale3 a b c hd
      · have hEven : 2 ≤ (xs.filter (fun x => !oddB x)).length := by omega
        have hh := pos2_bounded (B+1) (xs.filter (fun x => !oddB x))
          (fun x hx => hB x (List.mem_filter.mp hx).1) (pairwise_filter xs _ hS) hEven
        rcases hh with ⟨a,b,ma,mb,hd⟩
        cases ho : xs.filter oddB with
        | nil => exact False.elim (hnone ho)
        | cons o rest =>
          have hm : o∈xs.filter oddB := by rw [ho]; simp
          have hodd := oddB_true o (List.mem_filter.mp hm).2
          exact ⟨o,a,b,(List.mem_filter.mp hm).1,(List.mem_filter.mp ma).1,(List.mem_filter.mp mb).1,extend3 o a b hodd (all_in_even xs a ma) (all_in_even xs b mb) hd⟩

theorem finite_bound (xs : List Int) : ∃ B : Nat, ∀ x∈xs, x≤(B : Nat) := by
  induction xs with
  | nil => exact ⟨0, by simp⟩
  | cons a xs ih =>
    obtain ⟨B,hB⟩ := ih
    refine ⟨B+a.toNat,?_⟩
    intro x hx
    rcases List.mem_cons.mp hx with h | h
    · subst x
      omega
    · have hb := hB x h
      omega

theorem mixed3odd1even_good (a b c v : Int) (ha : 0<a) (hab : a<b) (hbc : b<c) (hv : 0<v)
    (hoa : a%2=1) (hob : b%2=1) (hoc : c%2=1) (hev : v%2=0)
    (hn : ¬ (v=a+b ∨ v=b-a ∨ v=a+c ∨ v=c-a ∨ v=b+c ∨ v=c-b)) : Diss4 a b c v := by
  intro k1 k2 k3 k4 ht1 ht2 ht3 ht4 hs
  rcases ht1 with h1 | h1 | h1 <;> rcases ht2 with h2 | h2 | h2 <;>
    rcases ht3 with h3 | h3 | h3 <;> rcases ht4 with h4 | h4 | h4 <;>
    subst k1 <;> subst k2 <;> subst k3 <;> subst k4 <;>
    simp only [Int.neg_mul, Int.one_mul, Int.zero_mul] at hs <;> omega

theorem pos3_nonadd_good (a b c : Int) (ha : 0<a) (hab : a<b) (hbc : b<c) (hn : c≠a+b) : Diss3 a b c := by
  intro k1 k2 k3 ht1 ht2 ht3 hs
  rcases ht1 with h1 | h1 | h1 <;> rcases ht2 with h2 | h2 | h2 <;> rcases ht3 with h3 | h3 | h3 <;>
    subst k1 <;> subst k2 <;> subst k3 <;> simp only [Int.neg_mul, Int.one_mul, Int.zero_mul] at hs <;> omega

theorem label_of_mixed_bad (a b c v : Int) (ha : 0<a) (hab : a<b) (hbc : b<c) (hv : 0<v)
    (hoa : a%2=1) (hob : b%2=1) (hoc : c%2=1) (hev : v%2=0)
    (hn : ¬ Diss4 a b c v) : v=a+b ∨ v=b-a ∨ v=a+c ∨ v=c-a ∨ v=b+c ∨ v=c-b := by
  by_cases h : v=a+b ∨ v=b-a ∨ v=a+c ∨ v=c-a ∨ v=b+c ∨ v=c-b
  · exact h
  · exact False.elim (hn (mixed3odd1even_good a b c v ha hab hbc hv hoa hob hoc hev h))

theorem label_sum_case (a b c d v : Int) (ha : 0<a) (hab : a<b) (hbc : b<c) (hcd : c<d)
    (hd : d=a+b+c)
    (h1 : v=a+b ∨ v=b-a ∨ v=a+c ∨ v=c-a ∨ v=b+c ∨ v=c-b)
    (h2 : v=a+b ∨ v=b-a ∨ v=a+d ∨ v=d-a ∨ v=b+d ∨ v=d-b)
    (h3 : v=a+c ∨ v=c-a ∨ v=a+d ∨ v=d-a ∨ v=c+d ∨ v=d-c)
    (h4 : v=b+c ∨ v=c-b ∨ v=b+d ∨ v=d-b ∨ v=c+d ∨ v=d-c)
    : v=a+b ∨ v=a+c ∨ v=b+c := by
  rcases h1 with h|h|h|h|h|h <;> omega

theorem label_balanced_case (a b c d v : Int) (ha : 0<a) (hab : a<b) (hbc : b<c) (hcd : c<d)
    (hd : a+d=b+c)
    (h1 : v=a+b ∨ v=b-a ∨ v=a+c ∨ v=c-a ∨ v=b+c ∨ v=c-b)
    (h2 : v=a+b ∨ v=b-a ∨ v=a+d ∨ v=d-a ∨ v=b+d ∨ v=d-b)
    (h3 : v=a+c ∨ v=c-a ∨ v=a+d ∨ v=d-a ∨ v=c+d ∨ v=d-c)
    (h4 : v=b+c ∨ v=c-b ∨ v=b+d ∨ v=d-b ∨ v=c+d ∨ v=d-c)
    : v=b-a ∨ v=c-a ∨ v=b+c := by
  rcases h1 with h|h|h|h|h|h <;> omega

theorem mixed_seven (a b c d p q r : Int) (ha : 0<a) (hab : a<b) (hbc : b<c) (hcd : c<d)
    (hp : 0<p) (hpq : p<q) (hqr : q<r)
    (hoa : a%2=1) (hob : b%2=1) (hoc : c%2=1) (hod : d%2=1)
    (hep : p%2=0) (heq : q%2=0) (her : r%2=0) : HasDiss4 [a,b,c,d,p,q,r] := by
  by_cases h : HasDiss4 [a,b,c,d,p,q,r]
  · exact h
  · exfalso
    have hbad : Bad4 a b c d := by
      by_cases hb : Bad4 a b c d
      · exact hb
      · exact False.elim (h ⟨a,b,c,d,by simp,by simp,by simp,by simp,odd4_good a b c d ha hab hbc hcd hoa hob hoc hod hb⟩)
    have hr : r=p+q := by
      by_cases hh : r=p+q
      · exact hh
      · have hgood := pos3_nonadd_good p q r hp hpq hqr hh
        exact False.elim (h ⟨a,p,q,r,by simp,by simp,by simp,by simp,extend4 a p q r hoa hep heq her hgood⟩)
    have hp1 := label_of_mixed_bad a b c p (by omega) (by omega) (by omega) (by omega) hoa hob hoc hep (fun hh => h ⟨a,b,c,p,by simp,by simp,by simp,by simp,hh⟩)
    have hp2 := label_of_mixed_bad a b d p (by omega) (by omega) (by omega) (by omega) hoa hob hod hep (fun hh => h ⟨a,b,d,p,by simp,by simp,by simp,by simp,hh⟩)
    have hp3 := label_of_mixed_bad a c d p (by omega) (by omega) (by omega) (by omega) hoa hoc hod hep (fun hh => h ⟨a,c,d,p,by simp,by simp,by simp,by simp,hh⟩)
    have hp4 := label_of_mixed_bad b c d p (by omega) (by omega) (by omega) (by omega) hob hoc hod hep (fun hh => h ⟨b,c,d,p,by simp,by simp,by simp,by simp,hh⟩)
    have hq1 := label_of_mixed_bad a b c q (by omega) (by omega) (by omega) (by omega) hoa hob hoc heq (fun hh => h ⟨a,b,c,q,by simp,by simp,by simp,by simp,hh⟩)
    have hq2 := label_of_mixed_bad a b d q (by omega) (by omega) (by omega) (by omega) hoa hob hod heq (fun hh => h ⟨a,b,d,q,by simp,by simp,by simp,by simp,hh⟩)
    have hq3 := label_of_mixed_bad a c d q (by omega) (by omega) (by omega) (by omega) hoa hoc hod heq (fun hh => h ⟨a,c,d,q,by simp,by simp,by simp,by simp,hh⟩)
    have hq4 := label_of_mixed_bad b c d q (by omega) (by omega) (by omega) (by omega) hob hoc hod heq (fun hh => h ⟨b,c,d,q,by simp,by simp,by simp,by simp,hh⟩)
    have hr1 := label_of_mixed_bad a b c r (by omega) (by omega) (by omega) (by omega) hoa hob hoc her (fun hh => h ⟨a,b,c,r,by simp,by simp,by simp,by simp,hh⟩)
    have hr2 := label_of_mixed_bad a b d r (by omega) (by omega) (by omega) (by omega) hoa hob hod her (fun hh => h ⟨a,b,d,r,by simp,by simp,by simp,by simp,hh⟩)
    have hr3 := label_of_mixed_bad a c d r (by omega) (by omega) (by omega) (by omega) hoa hoc hod her (fun hh => h ⟨a,c,d,r,by simp,by simp,by simp,by simp,hh⟩)
    have hr4 := label_of_mixed_bad b c d r (by omega) (by omega) (by omega) (by omega) hob hoc hod her (fun hh => h ⟨b,c,d,r,by simp,by simp,by simp,by simp,hh⟩)
    rcases hbad with hd | hd
    · have hpl := label_sum_case a b c d p ha hab hbc hcd hd hp1 hp2 hp3 hp4
      have hql := label_sum_case a b c d q ha hab hbc hcd hd hq1 hq2 hq3 hq4
      have hrl := label_sum_case a b c d r ha hab hbc hcd hd hr1 hr2 hr3 hr4
      clear hp1 hp2 hp3 hp4 hq1 hq2 hq3 hq4 hr1 hr2 hr3 hr4
      omega
    · have hpl := label_balanced_case a b c d p ha hab hbc hcd hd hp1 hp2 hp3 hp4
      have hql := label_balanced_case a b c d q ha hab hbc hcd hd hq1 hq2 hq3 hq4
      have hrl := label_balanced_case a b c d r ha hab hbc hcd hd hr1 hr2 hr3 hr4
      clear hp1 hp2 hp3 hp4 hq1 hq2 hq3 hq4 hr1 hr2 hr3 hr4
      omega

theorem mixed_extract (os es : List Int)
    (hso : os.Pairwise (fun x y => x<y)) (hse : es.Pairwise (fun x y => x<y))
    (hpo : ∀ x∈os, 0<x) (hpe : ∀ x∈es, 0<x)
    (ho : ∀ x∈os, x%2=1) (he : ∀ x∈es, x%2=0)
    (hlo : os.length=4) (hle : es.length=3) : HasDiss4 (os++es) := by
  cases os with
  | nil => simp at hlo
  | cons a rest =>
    cases rest with
    | nil => simp at hlo
    | cons b rest =>
      cases rest with
      | nil => simp at hlo
      | cons c rest =>
        cases rest with
        | nil => simp at hlo
        | cons d rest =>
          cases rest with
          | cons x rest => simp at hlo
          | nil =>
            cases es with
            | nil => simp at hle
            | cons p rest =>
              cases rest with
              | nil => simp at hle
              | cons q rest =>
                cases rest with
                | nil => simp at hle
                | cons r rest =>
                  cases rest with
                  | cons x rest => simp at hle
                  | nil =>
                    have hab := (List.pairwise_cons.mp hso).1 b (by simp)
                    have hso2 := (List.pairwise_cons.mp hso).2
                    have hbc := (List.pairwise_cons.mp hso2).1 c (by simp)
                    have hcd := (List.pairwise_cons.mp (List.pairwise_cons.mp hso2).2).1 d (by simp)
                    have hpq := (List.pairwise_cons.mp hse).1 q (by simp)
                    have hqr := (List.pairwise_cons.mp (List.pairwise_cons.mp hse).2).1 r (by simp)
                    exact mixed_seven a b c d p q r (hpo a (by simp)) hab hbc hcd (hpe p (by simp)) hpq hqr (ho a (by simp)) (ho b (by simp)) (ho c (by simp)) (ho d (by simp)) (he p (by simp)) (he q (by simp)) (he r (by simp))

theorem pos4_sharp_bounded (B : Nat) (xs : List Int) (hB : ∀ x∈xs, 0<x ∧ x≤(B : Nat))
    (hS : xs.Pairwise (fun x y => x<y)) (hn : 7≤xs.length) : HasDiss4 xs := by
  induction B generalizing xs with
  | zero => exact False.elim (impossible_zero_bound xs hB (by omega))
  | succ B ih =>
    have htotal := parity_count xs
    by_cases hmany : 5 ≤ (xs.filter oddB).length
    · apply has4_mono (fun x hx => (List.mem_filter.mp hx).1)
      exact extract4_5 (xs.filter oddB) (pairwise_filter xs oddB hS)
        (fun x hx => (hB x (List.mem_filter.mp hx).1).1)
        (fun x hx => oddB_true x (List.mem_filter.mp hx).2) hmany
    · by_cases hnone : xs.filter oddB = []
      · have he := none_odd_even xs hnone
        have half := ih (xs.map (fun z : Int => z/2)) (half_bound xs B hB he)
          (half_pairwise xs hS he) (by simpa using hn)
        rcases half with ⟨a,b,c,d,ma,mb,mc,md,hd⟩
        obtain ⟨za,mza,ea⟩ := List.mem_map.mp ma
        have hea : za = 2*a := by
          have hh := he za mza
          omega
        obtain ⟨zb,mzb,eb⟩ := List.mem_map.mp mb
        have heb : zb = 2*b := by
          have hh := he zb mzb
          omega
        obtain ⟨zc,mzc,ec⟩ := List.mem_map.mp mc
        have hec : zc = 2*c := by
          have hh := he zc mzc
          omega
        obtain ⟨zd,mzd,ed⟩ := List.mem_map.mp md
        have hed : zd = 2*d := by
          have hh := he zd mzd
          omega
        refine ⟨za,zb,zc,zd,mza,mzb,mzc,mzd,?_⟩
        rw [hea,heb,hec,hed]
        exact scale4 a b c d hd
      · by_cases hEven : 4 ≤ (xs.filter (fun x => !oddB x)).length
        ·
          have hh := pos3_bounded (B+1) (xs.filter (fun x => !oddB x))
            (fun x hx => hB x (List.mem_filter.mp hx).1) (pairwise_filter xs _ hS) hEven
          rcases hh with ⟨a,b,c,ma,mb,mc,hd⟩
          cases ho : xs.filter oddB with
          | nil => exact False.elim (hnone ho)
          | cons o rest =>
            have hm : o∈xs.filter oddB := by rw [ho]; simp
            have hodd := oddB_true o (List.mem_filter.mp hm).2
            exact ⟨o,a,b,c,(List.mem_filter.mp hm).1,(List.mem_filter.mp ma).1,(List.mem_filter.mp mb).1,(List.mem_filter.mp mc).1,extend4 o a b c hodd (all_in_even xs a ma) (all_in_even xs b mb) (all_in_even xs c mc) hd⟩

        · have hLo : (xs.filter oddB).length=4 := by omega
          have hLe : (xs.filter (fun x => !oddB x)).length=3 := by omega
          have hh := mixed_extract (xs.filter oddB) (xs.filter (fun x => !oddB x))
            (pairwise_filter xs oddB hS) (pairwise_filter xs _ hS)
            (fun x hx => (hB x (List.mem_filter.mp hx).1).1)
            (fun x hx => (hB x (List.mem_filter.mp hx).1).1)
            (fun x hx => oddB_true x (List.mem_filter.mp hx).2)
            (fun x hx => all_in_even xs x hx) hLo hLe
          apply has4_mono _ hh
          intro x hx
          rcases List.mem_append.mp hx with hm | hm
          · exact (List.mem_filter.mp hm).1
          · exact (List.mem_filter.mp hm).1

def Odd8Hyp : Prop := ∀ xs : List Int, xs.Pairwise (fun x y => x<y) → (∀ x∈xs, 0<x) → (∀ x∈xs, x%2=1) → 8≤xs.length → ∃ a b c d e : Int, a∈xs ∧ b∈xs ∧ c∈xs ∧ d∈xs ∧ e∈xs ∧
      (∀ k1 k2 k3 k4 k5 : Int, (k1=-1 ∨ k1=0 ∨ k1=1) → (k2=-1 ∨ k2=0 ∨ k2=1) → (k3=-1 ∨ k3=0 ∨ k3=1) → (k4=-1 ∨ k4=0 ∨ k4=1) → (k5=-1 ∨ k5=0 ∨ k5=1) → k1*a+k2*b+k3*c+k4*d+k5*e=0 → k1=0 ∧ k2=0 ∧ k3=0 ∧ k4=0 ∧ k5=0)

theorem pos5_sharp_bounded (hodd8 : Odd8Hyp) (B : Nat) (xs : List Int) (hB : ∀ x∈xs, 0<x ∧ x≤(B : Nat))
    (hS : xs.Pairwise (fun x y => x<y)) (hn : 14≤xs.length) : HasDiss5 xs := by
  induction B generalizing xs with
  | zero => exact False.elim (impossible_zero_bound xs hB (by omega))
  | succ B ih =>
    have htotal := parity_count xs
    by_cases hmany : 8 ≤ (xs.filter oddB).length
    · apply has5_mono (fun x hx => (List.mem_filter.mp hx).1)
      exact hodd8 (xs.filter oddB) (pairwise_filter xs oddB hS)
        (fun x hx => (hB x (List.mem_filter.mp hx).1).1)
        (fun x hx => oddB_true x (List.mem_filter.mp hx).2) hmany
    · by_cases hnone : xs.filter oddB = []
      · have he := none_odd_even xs hnone
        have half := ih (xs.map (fun z : Int => z/2)) (half_bound xs B hB he)
          (half_pairwise xs hS he) (by simpa using hn)
        rcases half with ⟨a,b,c,d,e,ma,mb,mc,md,me,hd⟩
        obtain ⟨za,mza,ea⟩ := List.mem_map.mp ma
        have hea : za = 2*a := by
          have hh := he za mza
          omega
        obtain ⟨zb,mzb,eb⟩ := List.mem_map.mp mb
        have heb : zb = 2*b := by
          have hh := he zb mzb
          omega
        obtain ⟨zc,mzc,ec⟩ := List.mem_map.mp mc
        have hec : zc = 2*c := by
          have hh := he zc mzc
          omega
        obtain ⟨zd,mzd,ed⟩ := List.mem_map.mp md
        have hed : zd = 2*d := by
          have hh := he zd mzd
          omega
        obtain ⟨ze,mze,ee⟩ := List.mem_map.mp me
        have hee : ze = 2*e := by
          have hh := he ze mze
          omega
        refine ⟨za,zb,zc,zd,ze,mza,mzb,mzc,mzd,mze,?_⟩
        rw [hea,heb,hec,hed,hee]
        exact scale5 a b c d e hd
      · have hEven : 7 ≤ (xs.filter (fun x => !oddB x)).length := by omega
        have hh := pos4_sharp_bounded (B+1) (xs.filter (fun x => !oddB x))
          (fun x hx => hB x (List.mem_filter.mp hx).1) (pairwise_filter xs _ hS) hEven
        rcases hh with ⟨a,b,c,d,ma,mb,mc,md,hd⟩
        cases ho : xs.filter oddB with
        | nil => exact False.elim (hnone ho)
        | cons o rest =>
          have hm : o∈xs.filter oddB := by rw [ho]; simp
          have hodd := oddB_true o (List.mem_filter.mp hm).2
          exact ⟨o,a,b,c,d,(List.mem_filter.mp hm).1,(List.mem_filter.mp ma).1,(List.mem_filter.mp mb).1,(List.mem_filter.mp mc).1,(List.mem_filter.mp md).1,extend5 o a b c d hodd (all_in_even xs a ma) (all_in_even xs b mb) (all_in_even xs c mc) (all_in_even xs d md) hd⟩

theorem positive14_dissociated5 (hodd8 : Odd8Hyp) (xs : List Int)
    (hs : xs.Pairwise (fun x y => x<y)) (hp : ∀ x∈xs, 0<x)
    (hn : 14≤xs.length) : HasDiss5 xs := by
  obtain ⟨B,hB⟩ := finite_bound xs
  exact pos5_sharp_bounded hodd8 B xs (fun x hx => ⟨hp x hx,hB x hx⟩) hs hn

theorem e5_m1m1m1m1 (_a _b _c _d : Int)
    (_p1 : ((-1) * _a + (1) * _b) > 0)
    (_p4 : ((-1) * _a + (-1) * _b + (1) * _c) > 0)
    (_p7 : ((-1) * _b + (-1) * _c + (1) * _d) > 0)
    (_p9 : ((2) * _a + (1) * _b + (-1) * _d) > 0)
    : False := by
  omega

theorem e5_m1m1m11 (_a _b _c _d : Int)
    (_p4 : ((-1) * _a + (-1) * _b + (1) * _c) > 0)
    (_p6 : ((-1) * _a + (-1) * _c + (1) * _d) > 0)
    (_p9 : ((2) * _a + (1) * _b + (-1) * _d) > 0)
    : False := by
  omega

theorem e5_m1m11m1 (_a _b _c _d : Int)
    (_p1 : ((-1) * _a + (1) * _b) > 0)
    (_p6 : ((1) * _a + (1) * _c + (-1) * _d) > 0)
    (_p7 : ((-1) * _b + (-1) * _c + (1) * _d) > 0)
    : False := by
  omega

theorem e5_m1m111 (_a _b _c _d : Int)
    (_n26 : ((-1) * _a + (-2) * _b + (-1) * _c + (2) * _d) ≠ 0)
    (_f36 : ((1) * _b + (-3) * _c + (2) * _d) = 0)
    (_f45 : ((1) * _a + (3) * _b + (-2) * _c) = 0)
    : False := by
  rcases _f36 with e0_4
  · rcases _f45 with e1_23
    · skip
      omega

theorem e5_m11m1m1 (_a _b _c _d : Int)
    (_p3 : ((-1) * _c + (1) * _d) > 0)
    (_p4 : ((-1) * _a + (-1) * _b + (1) * _c) > 0)
    (_p5 : ((1) * _a + (1) * _b + (-1) * _d) > 0)
    : False := by
  omega

theorem e5_m11m11 (_a _b _c _d : Int)
    (_p3 : ((-1) * _c + (1) * _d) > 0)
    (_p4 : ((-1) * _a + (-1) * _b + (1) * _c) > 0)
    (_p5 : ((1) * _a + (1) * _b + (-1) * _d) > 0)
    : False := by
  omega

theorem e5_m111m1 (_a _b _c _d : Int)
    (_p3 : ((-1) * _c + (1) * _d) > 0)
    (_p4 : ((-1) * _a + (-1) * _b + (1) * _c) > 0)
    (_p5 : ((1) * _a + (1) * _b + (-1) * _d) > 0)
    : False := by
  omega

theorem e5_m1111 (_a _b _c _d : Int)
    (_p3 : ((-1) * _c + (1) * _d) > 0)
    (_p4 : ((-1) * _a + (-1) * _b + (1) * _c) > 0)
    (_p5 : ((1) * _a + (1) * _b + (-1) * _d) > 0)
    : False := by
  omega

theorem e5_1m1m1m1 (_a _b _c _d : Int)
    (_f12 : False)
    : False := by
  exact _f12

theorem e5_1m1m11 (_a _b _c _d : Int)
    (_f45 : False)
    : False := by
  exact _f45

theorem e5_1m11m1 (_a _b _c _d : Int)
    (_p1 : ((-1) * _a + (1) * _b) > 0)
    (_p6 : ((1) * _a + (1) * _c + (-1) * _d) > 0)
    (_p7 : ((-1) * _b + (-1) * _c + (1) * _d) > 0)
    : False := by
  omega

theorem e5_1m111 (_a _b _c _d : Int)
    (_f45 : False)
    : False := by
  exact _f45

theorem e5_11m1m1 (_a _b _c _d : Int)
    (_p2 : ((-1) * _b + (1) * _c) > 0)
    (_p5 : ((1) * _a + (1) * _b + (-1) * _d) > 0)
    (_p6 : ((-1) * _a + (-1) * _c + (1) * _d) > 0)
    : False := by
  omega

theorem e5_11m11 (_a _b _c _d : Int)
    (_p2 : ((-1) * _b + (1) * _c) > 0)
    (_p5 : ((1) * _a + (1) * _b + (-1) * _d) > 0)
    (_p6 : ((-1) * _a + (-1) * _c + (1) * _d) > 0)
    : False := by
  omega

theorem e5_111m1 (_a _b _c _d : Int)
    (_p1 : ((-1) * _a + (1) * _b) > 0)
    (_p2 : ((-1) * _b + (1) * _c) > 0)
    (_p5 : ((1) * _a + (1) * _b + (-1) * _d) > 0)
    (_p7 : ((-1) * _b + (-1) * _c + (1) * _d) > 0)
    : False := by
  omega

theorem e5_1111 (_a _b _c _d : Int)
    (_p1 : ((-1) * _a + (1) * _b) > 0)
    (_p2 : ((-1) * _b + (1) * _c) > 0)
    (_p3 : ((-1) * _c + (1) * _d) > 0)
    (_p5 : ((1) * _a + (1) * _b + (-1) * _d) > 0)
    (_n6 : ((1) * _a + (-1) * _b + (-1) * _c + (1) * _d) ≠ 0)
    (_n24 : ((1) * _a + (-2) * _c + (1) * _d) ≠ 0)
    (_odd0 : _a % 2 = 1)
    (_f11 : ((1) * _a + (-2) * _b + (2) * _c + (-1) * _d) = 0 ∨ ((3) * _a + (-1) * _d) = 0 ∨ ((3) * _a + (1) * _b + (-2) * _d) = 0)
    (_f22 : ((1) * _a + (-1) * _b + (-2) * _c + (2) * _d) = 0 ∨ ((1) * _a + (-3) * _c + (2) * _d) = 0 ∨ ((2) * _a + (-3) * _c + (1) * _d) = 0)
    (_f28 : ((1) * _a + (-2) * _b + (1) * _c) = 0 ∨ ((1) * _a + (-3) * _c + (2) * _d) = 0 ∨ ((1) * _a + (1) * _b + (-3) * _c + (1) * _d) = 0 ∨ ((2) * _a + (-3) * _c + (1) * _d) = 0 ∨ ((3) * _a + (-1) * _c) = 0 ∨ ((3) * _a + (1) * _b + (-1) * _c + (-1) * _d) = 0)
    (_f36 : ((1) * _b + (-3) * _c + (2) * _d) = 0 ∨ ((2) * _b + (-3) * _c + (1) * _d) = 0)
    (_f54 : ((1) * _a + (1) * _b + (-3) * _c + (1) * _d) = 0 ∨ ((1) * _a + (1) * _b + (3) * _c + (-3) * _d) = 0 ∨ ((2) * _a + (2) * _b + (1) * _c + (-3) * _d) = 0 ∨ ((2) * _a + (3) * _b + (-1) * _c + (-2) * _d) = 0 ∨ ((3) * _a + (1) * _b + (-1) * _c + (-1) * _d) = 0 ∨ ((3) * _a + (2) * _b + (-1) * _c + (-2) * _d) = 0)
    : False := by
  rcases _f36 with e0_4 | e0_8
  · rcases _f22 with e1_11 | e1_15 | e1_28
    · rcases _f11 with e2_10 | e2_32 | e2_33
      · clear _p1 _p2 _p5 _n6 _n24 _odd0 _f28 _f54
        omega
      · clear _p1 _p2 _n6 _n24 _odd0 _f28 _f54
        omega
      · clear _p1 _p2 _p3 _p5 _n6 _n24 _f28 _f54
        omega
    · clear _p2 _p3 _p5 _n6 _n24 _odd0 _f11 _f28 _f54
      omega
    · clear _p2 _p5 _n6 _n24 _odd0 _f11 _f28 _f54
      omega
  · rcases _f11 with e1_10 | e1_32 | e1_33
    · clear _p3 _p5 _n6 _n24 _odd0 _f22 _f28 _f54
      omega
    · rcases _f28 with e2_10 | e2_13 | e2_17 | e2_26 | e2_32 | e2_33
      · clear _p1 _p3 _n6 _n24 _odd0 _f22 _f54
        omega
      · clear _p1 _p2 _p3 _n6 _n24 _odd0 _f22 _f54
        omega
      · clear _p1 _p3 _n6 _n24 _odd0 e0_8 _f22 _f54
        omega
      · clear _p1 _p3 _n6 _n24 _odd0 _f22 _f54
        omega
      · clear _p1 _p3 _p5 _n6 _n24 _odd0 _f22 _f54
        omega
      · clear _p1 _p3 _p5 _n6 _n24 _odd0 e0_8 _f22 _f54
        omega
    · rcases _f54 with e2_17 | e2_20 | e2_28 | e2_30 | e2_32 | e2_33
      · clear _p1 _p2 _p3 _n6 _n24 _odd0 _f22 _f28
        omega
      · clear _p1 _p2 _p3 _n6 _n24 _odd0 _f22 _f28
        omega
      · clear _p1 _p2 _p3 _p5 _n24 _odd0 e0_8 _f22 _f28
        omega
      · clear _p1 _p2 _p3 _p5 _n6 _odd0 _f22 _f28
        omega
      · clear _p1 _p3 _p5 _n6 _n24 _odd0 _f22 _f28
        omega
      · clear _p1 _p3 _p5 _n6 _n24 _odd0 e0_8 _f22 _f28
        omega

def AnyBad5 (a b c d e : Int) : Prop :=
  ((1) * a + (-1) * b + (-1) * c + (-1) * d) = 0 ∨ ((1) * a + (-1) * b + (-1) * c + (1) * d) = 0 ∨ ((1) * a + (-1) * b + (1) * c + (-1) * d) = 0 ∨ ((1) * a + (-1) * b + (1) * c + (1) * d) = 0 ∨ ((1) * a + (1) * b + (-1) * c + (-1) * d) = 0 ∨ ((1) * a + (1) * b + (-1) * c + (1) * d) = 0 ∨ ((1) * a + (1) * b + (1) * c + (-1) * d) = 0 ∨ ((1) * a + (1) * b + (1) * c + (1) * d) = 0 ∨ ((1) * a + (-1) * b + (-1) * c + (-1) * e) = 0 ∨ ((1) * a + (-1) * b + (-1) * c + (1) * e) = 0 ∨ ((1) * a + (-1) * b + (1) * c + (-1) * e) = 0 ∨ ((1) * a + (-1) * b + (1) * c + (1) * e) = 0 ∨ ((1) * a + (1) * b + (-1) * c + (-1) * e) = 0 ∨ ((1) * a + (1) * b + (-1) * c + (1) * e) = 0 ∨ ((1) * a + (1) * b + (1) * c + (-1) * e) = 0 ∨ ((1) * a + (1) * b + (1) * c + (1) * e) = 0 ∨ ((1) * a + (-1) * b + (-1) * d + (-1) * e) = 0 ∨ ((1) * a + (-1) * b + (-1) * d + (1) * e) = 0 ∨ ((1) * a + (-1) * b + (1) * d + (-1) * e) = 0 ∨ ((1) * a + (-1) * b + (1) * d + (1) * e) = 0 ∨ ((1) * a + (1) * b + (-1) * d + (-1) * e) = 0 ∨ ((1) * a + (1) * b + (-1) * d + (1) * e) = 0 ∨ ((1) * a + (1) * b + (1) * d + (-1) * e) = 0 ∨ ((1) * a + (1) * b + (1) * d + (1) * e) = 0 ∨ ((1) * a + (-1) * c + (-1) * d + (-1) * e) = 0 ∨ ((1) * a + (-1) * c + (-1) * d + (1) * e) = 0 ∨ ((1) * a + (-1) * c + (1) * d + (-1) * e) = 0 ∨ ((1) * a + (-1) * c + (1) * d + (1) * e) = 0 ∨ ((1) * a + (1) * c + (-1) * d + (-1) * e) = 0 ∨ ((1) * a + (1) * c + (-1) * d + (1) * e) = 0 ∨ ((1) * a + (1) * c + (1) * d + (-1) * e) = 0 ∨ ((1) * a + (1) * c + (1) * d + (1) * e) = 0 ∨ ((1) * b + (-1) * c + (-1) * d + (-1) * e) = 0 ∨ ((1) * b + (-1) * c + (-1) * d + (1) * e) = 0 ∨ ((1) * b + (-1) * c + (1) * d + (-1) * e) = 0 ∨ ((1) * b + (-1) * c + (1) * d + (1) * e) = 0 ∨ ((1) * b + (1) * c + (-1) * d + (-1) * e) = 0 ∨ ((1) * b + (1) * c + (-1) * d + (1) * e) = 0 ∨ ((1) * b + (1) * c + (1) * d + (-1) * e) = 0 ∨ ((1) * b + (1) * c + (1) * d + (1) * e) = 0

theorem any5fix_0_0 (_a _b _c _d _e : Int) (_hpa:0<_a) (_hpb:0<_b) (_hpc:0<_c) (_hpd:0<_d) (_hpe:0<_e) (_hoa:_a%2=1) (_hob:_b%2=1) (_hoc:_c%2=1) (_hod:_d%2=1) (_hoe:_e%2=1) (_hne : _a≠_b ∧ _a≠_c ∧ _a≠_d ∧ _a≠_e ∧ _b≠_c ∧ _b≠_d ∧ _b≠_e ∧ _c≠_d ∧ _c≠_e ∧ _d≠_e) (_hbad : ¬AnyBad5 _a _b _c _d _e) (_k3 _k4 _k5 : Int) (_ht3 : (_k3=-1 ∨ _k3=0 ∨ _k3=1)) (_ht4 : (_k4=-1 ∨ _k4=0 ∨ _k4=1)) (_ht5 : (_k5=-1 ∨ _k5=0 ∨ _k5=1))
    (_hs : (-1) * _a + (-1) * _b + _k3*_c + _k4*_d + _k5*_e=0) : (-1:Int)=0 ∧ (-1:Int)=0 ∧ _k3=0 ∧ _k4=0 ∧ _k5=0 := by
  rcases _ht3 with h3 | h3 | h3 <;> rcases _ht4 with h4 | h4 | h4 <;> rcases _ht5 with h5 | h5 | h5 <;>
    subst _k3 <;> subst _k4 <;> subst _k5 <;> simp only [Int.neg_mul, Int.one_mul, Int.zero_mul] at _hs
  · clear _hbad _hne _hpa _hpb _hpc _hpd _hpe
    omega
  · exfalso
    apply _hbad
    unfold AnyBad5
    clear _hbad _hne _hpa _hpb _hpc _hpd _hpe _hoa _hob _hoc _hod _hoe
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by omega))))))))
  · clear _hbad _hne _hpa _hpb _hpc _hpd _hpe
    omega
  · exfalso
    apply _hbad
    unfold AnyBad5
    clear _hbad _hne _hpa _hpb _hpc _hpd _hpe _hoa _hob _hoc _hod _hoe
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by omega))))))))))))))))
  · clear _hbad _hne _hpa _hpb _hpc _hpd _hpe
    omega
  · exfalso
    apply _hbad
    unfold AnyBad5
    clear _hbad _hne _hpa _hpb _hpc _hpd _hpe _hoa _hob _hoc _hod _hoe
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by omega)))))))))))))))
  · clear _hbad _hne _hpa _hpb _hpc _hpd _hpe
    omega
  · exfalso
    apply _hbad
    unfold AnyBad5
    clear _hbad _hne _hpa _hpb _hpc _hpd _hpe _hoa _hob _hoc _hod _hoe
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by omega)))))))
  · clear _hbad _hne _hpa _hpb _hpc _hpd _hpe
    omega
  · exfalso
    apply _hbad
    unfold AnyBad5
    clear _hbad _hne _hpa _hpb _hpc _hpd _hpe _hoa _hob _hoc _hod _hoe
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by omega))))))))))))))))))))))))
  · clear _hbad _hne _hpa _hpb _hpc _hpd _hpe
    omega
  · exfalso
    apply _hbad
    unfold AnyBad5
    clear _hbad _hne _hpa _hpb _hpc _hpd _hpe _hoa _hob _hoc _hod _hoe
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by omega)))))))))))))))))))))))
  · clear _hbad _hne _hpa _hpb _hpc _hpd _hpe
    omega
  · clear _hbad _hne _hoa _hob _hoc _hod _hoe
    omega
  · clear _hbad _hne _hpa _hpb _hpc _hpd _hpe
    omega
  · exfalso
    apply _hbad
    unfold AnyBad5
    clear _hbad _hne _hpa _hpb _hpc _hpd _hpe _hoa _hob _hoc _hod _hoe
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by omega))))))))))))))))))))))
  · clear _hbad _hne _hpa _hpb _hpc _hpd _hpe
    omega
  · exfalso
    apply _hbad
    unfold AnyBad5
    clear _hbad _hne _hpa _hpb _hpc _hpd _hpe _hoa _hob _hoc _hod _hoe
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by omega)))))))))))))))))))))
  · clear _hbad _hne _hpa _hpb _hpc _hpd _hpe
    omega
  · exfalso
    apply _hbad
    unfold AnyBad5
    clear _hbad _hne _hpa _hpb _hpc _hpd _hpe _hoa _hob _hoc _hod _hoe
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by omega))))))
  · clear _hbad _hne _hpa _hpb _hpc _hpd _hpe
    omega
  · exfalso
    apply _hbad
    unfold AnyBad5
    clear _hbad _hne _hpa _hpb _hpc _hpd _hpe _hoa _hob _hoc _hod _hoe
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by omega))))))))))))))
  · clear _hbad _hne _hpa _hpb _hpc _hpd _hpe
    omega
  · exfalso
    apply _hbad
    unfold AnyBad5
    clear _hbad _hne _hpa _hpb _hpc _hpd _hpe _hoa _hob _hoc _hod _hoe
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by omega)))))))))))))
  · clear _hbad _hne _hpa _hpb _hpc _hpd _hpe
    omega
  · exfalso
    apply _hbad
    unfold AnyBad5
    clear _hbad _hne _hpa _hpb _hpc _hpd _hpe _hoa _hob _hoc _hod _hoe
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by omega)))))
  · clear _hbad _hne _hpa _hpb _hpc _hpd _hpe
    omega

theorem any5fix_0_1 (_a _b _c _d _e : Int) (_hpa:0<_a) (_hpb:0<_b) (_hpc:0<_c) (_hpd:0<_d) (_hpe:0<_e) (_hoa:_a%2=1) (_hob:_b%2=1) (_hoc:_c%2=1) (_hod:_d%2=1) (_hoe:_e%2=1) (_hne : _a≠_b ∧ _a≠_c ∧ _a≠_d ∧ _a≠_e ∧ _b≠_c ∧ _b≠_d ∧ _b≠_e ∧ _c≠_d ∧ _c≠_e ∧ _d≠_e) (_hbad : ¬AnyBad5 _a _b _c _d _e) (_k3 _k4 _k5 : Int) (_ht3 : (_k3=-1 ∨ _k3=0 ∨ _k3=1)) (_ht4 : (_k4=-1 ∨ _k4=0 ∨ _k4=1)) (_ht5 : (_k5=-1 ∨ _k5=0 ∨ _k5=1))
    (_hs : (-1) * _a + _k3*_c + _k4*_d + _k5*_e=0) : (-1:Int)=0 ∧ (0:Int)=0 ∧ _k3=0 ∧ _k4=0 ∧ _k5=0 := by
  rcases _ht3 with h3 | h3 | h3 <;> rcases _ht4 with h4 | h4 | h4 <;> rcases _ht5 with h5 | h5 | h5 <;>
    subst _k3 <;> subst _k4 <;> subst _k5 <;> simp only [Int.neg_mul, Int.one_mul, Int.zero_mul] at _hs
  · exfalso
    apply _hbad
    unfold AnyBad5
    clear _hbad _hne _hpa _hpb _hpc _hpd _hpe _hoa _hob _hoc _hod _hoe
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by omega))))))))))))))))))))))))))))))))
  · clear _hbad _hne _hpa _hpb _hpc _hpd _hpe
    omega
  · exfalso
    apply _hbad
    unfold AnyBad5
    clear _hbad _hne _hpa _hpb _hpc _hpd _hpe _hoa _hob _hoc _hod _hoe
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by omega)))))))))))))))))))))))))))))))
  · clear _hbad _hne _hpa _hpb _hpc _hpd _hpe
    omega
  · clear _hbad _hne _hoa _hob _hoc _hod _hoe
    omega
  · clear _hbad _hne _hpa _hpb _hpc _hpd _hpe
    omega
  · exfalso
    apply _hbad
    unfold AnyBad5
    clear _hbad _hne _hpa _hpb _hpc _hpd _hpe _hoa _hob _hoc _hod _hoe
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by omega))))))))))))))))))))))))))))))
  · clear _hbad _hne _hpa _hpb _hpc _hpd _hpe
    omega
  · exfalso
    apply _hbad
    unfold AnyBad5
    clear _hbad _hne _hpa _hpb _hpc _hpd _hpe _hoa _hob _hoc _hod _hoe
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by omega)))))))))))))))))))))))))))))
  · clear _hbad _hne _hpa _hpb _hpc _hpd _hpe
    omega
  · clear _hbad _hne _hoa _hob _hoc _hod _hoe
    omega
  · clear _hbad _hne _hpa _hpb _hpc _hpd _hpe
    omega
  · clear _hbad _hne _hoa _hob _hoc _hod _hoe
    omega
  · clear _hbad _hne _hpa _hpb _hpc _hpd _hpe
    omega
  · have hn : _a≠_e := _hne.2.2.2.1
    clear _hbad _hne _hpa _hpb _hpc _hpd _hpe _hoa _hob _hoc _hod _hoe
    omega
  · clear _hbad _hne _hpa _hpb _hpc _hpd _hpe
    omega
  · have hn : _a≠_d := _hne.2.2.1
    clear _hbad _hne _hpa _hpb _hpc _hpd _hpe _hoa _hob _hoc _hod _hoe
    omega
  · clear _hbad _hne _hpa _hpb _hpc _hpd _hpe
    omega
  · exfalso
    apply _hbad
    unfold AnyBad5
    clear _hbad _hne _hpa _hpb _hpc _hpd _hpe _hoa _hob _hoc _hod _hoe
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by omega))))))))))))))))))))))))))))
  · clear _hbad _hne _hpa _hpb _hpc _hpd _hpe
    omega
  · exfalso
    apply _hbad
    unfold AnyBad5
    clear _hbad _hne _hpa _hpb _hpc _hpd _hpe _hoa _hob _hoc _hod _hoe
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by omega)))))))))))))))))))))))))))
  · clear _hbad _hne _hpa _hpb _hpc _hpd _hpe
    omega
  · have hn : _a≠_c := _hne.2.1
    clear _hbad _hne _hpa _hpb _hpc _hpd _hpe _hoa _hob _hoc _hod _hoe
    omega
  · clear _hbad _hne _hpa _hpb _hpc _hpd _hpe
    omega
  · exfalso
    apply _hbad
    unfold AnyBad5
    clear _hbad _hne _hpa _hpb _hpc _hpd _hpe _hoa _hob _hoc _hod _hoe
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by omega))))))))))))))))))))))))))
  · clear _hbad _hne _hpa _hpb _hpc _hpd _hpe
    omega
  · exfalso
    apply _hbad
    unfold AnyBad5
    clear _hbad _hne _hpa _hpb _hpc _hpd _hpe _hoa _hob _hoc _hod _hoe
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by omega)))))))))))))))))))))))))

theorem any5fix_0_2 (_a _b _c _d _e : Int) (_hpa:0<_a) (_hpb:0<_b) (_hpc:0<_c) (_hpd:0<_d) (_hpe:0<_e) (_hoa:_a%2=1) (_hob:_b%2=1) (_hoc:_c%2=1) (_hod:_d%2=1) (_hoe:_e%2=1) (_hne : _a≠_b ∧ _a≠_c ∧ _a≠_d ∧ _a≠_e ∧ _b≠_c ∧ _b≠_d ∧ _b≠_e ∧ _c≠_d ∧ _c≠_e ∧ _d≠_e) (_hbad : ¬AnyBad5 _a _b _c _d _e) (_k3 _k4 _k5 : Int) (_ht3 : (_k3=-1 ∨ _k3=0 ∨ _k3=1)) (_ht4 : (_k4=-1 ∨ _k4=0 ∨ _k4=1)) (_ht5 : (_k5=-1 ∨ _k5=0 ∨ _k5=1))
    (_hs : (-1) * _a + (1) * _b + _k3*_c + _k4*_d + _k5*_e=0) : (-1:Int)=0 ∧ (1:Int)=0 ∧ _k3=0 ∧ _k4=0 ∧ _k5=0 := by
  rcases _ht3 with h3 | h3 | h3 <;> rcases _ht4 with h4 | h4 | h4 <;> rcases _ht5 with h5 | h5 | h5 <;>
    subst _k3 <;> subst _k4 <;> subst _k5 <;> simp only [Int.neg_mul, Int.one_mul, Int.zero_mul] at _hs
  · clear _hbad _hne _hpa _hpb _hpc _hpd _hpe
    omega
  · exfalso
    apply _hbad
    unfold AnyBad5
    clear _hbad _hne _hpa _hpb _hpc _hpd _hpe _hoa _hob _hoc _hod _hoe
    exact Or.inr (Or.inr (Or.inr (Or.inl (by omega))))
  · clear _hbad _hne _hpa _hpb _hpc _hpd _hpe
    omega
  · exfalso
    apply _hbad
    unfold AnyBad5
    clear _hbad _hne _hpa _hpb _hpc _hpd _hpe _hoa _hob _hoc _hod _hoe
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by omega))))))))))))
  · clear _hbad _hne _hpa _hpb _hpc _hpd _hpe
    omega
  · exfalso
    apply _hbad
    unfold AnyBad5
    clear _hbad _hne _hpa _hpb _hpc _hpd _hpe _hoa _hob _hoc _hod _hoe
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by omega)))))))))))
  · clear _hbad _hne _hpa _hpb _hpc _hpd _hpe
    omega
  · exfalso
    apply _hbad
    unfold AnyBad5
    clear _hbad _hne _hpa _hpb _hpc _hpd _hpe _hoa _hob _hoc _hod _hoe
    exact Or.inr (Or.inr (Or.inl (by omega)))
  · clear _hbad _hne _hpa _hpb _hpc _hpd _hpe
    omega
  · exfalso
    apply _hbad
    unfold AnyBad5
    clear _hbad _hne _hpa _hpb _hpc _hpd _hpe _hoa _hob _hoc _hod _hoe
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by omega))))))))))))))))))))
  · clear _hbad _hne _hpa _hpb _hpc _hpd _hpe
    omega
  · exfalso
    apply _hbad
    unfold AnyBad5
    clear _hbad _hne _hpa _hpb _hpc _hpd _hpe _hoa _hob _hoc _hod _hoe
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by omega)))))))))))))))))))
  · clear _hbad _hne _hpa _hpb _hpc _hpd _hpe
    omega
  · have hn : _a≠_b := _hne.1
    clear _hbad _hne _hpa _hpb _hpc _hpd _hpe _hoa _hob _hoc _hod _hoe
    omega
  · clear _hbad _hne _hpa _hpb _hpc _hpd _hpe
    omega
  · exfalso
    apply _hbad
    unfold AnyBad5
    clear _hbad _hne _hpa _hpb _hpc _hpd _hpe _hoa _hob _hoc _hod _hoe
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by omega))))))))))))))))))
  · clear _hbad _hne _hpa _hpb _hpc _hpd _hpe
    omega
  · exfalso
    apply _hbad
    unfold AnyBad5
    clear _hbad _hne _hpa _hpb _hpc _hpd _hpe _hoa _hob _hoc _hod _hoe
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by omega)))))))))))))))))
  · clear _hbad _hne _hpa _hpb _hpc _hpd _hpe
    omega
  · exfalso
    apply _hbad
    unfold AnyBad5
    clear _hbad _hne _hpa _hpb _hpc _hpd _hpe _hoa _hob _hoc _hod _hoe
    exact Or.inr (Or.inl (by omega))
  · clear _hbad _hne _hpa _hpb _hpc _hpd _hpe
    omega
  · exfalso
    apply _hbad
    unfold AnyBad5
    clear _hbad _hne _hpa _hpb _hpc _hpd _hpe _hoa _hob _hoc _hod _hoe
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by omega))))))))))
  · clear _hbad _hne _hpa _hpb _hpc _hpd _hpe
    omega
  · exfalso
    apply _hbad
    unfold AnyBad5
    clear _hbad _hne _hpa _hpb _hpc _hpd _hpe _hoa _hob _hoc _hod _hoe
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by omega)))))))))
  · clear _hbad _hne _hpa _hpb _hpc _hpd _hpe
    omega
  · exfalso
    apply _hbad
    unfold AnyBad5
    clear _hbad _hne _hpa _hpb _hpc _hpd _hpe _hoa _hob _hoc _hod _hoe
    exact Or.inl (by omega)
  · clear _hbad _hne _hpa _hpb _hpc _hpd _hpe
    omega

theorem any5fix_1_0 (_a _b _c _d _e : Int) (_hpa:0<_a) (_hpb:0<_b) (_hpc:0<_c) (_hpd:0<_d) (_hpe:0<_e) (_hoa:_a%2=1) (_hob:_b%2=1) (_hoc:_c%2=1) (_hod:_d%2=1) (_hoe:_e%2=1) (_hne : _a≠_b ∧ _a≠_c ∧ _a≠_d ∧ _a≠_e ∧ _b≠_c ∧ _b≠_d ∧ _b≠_e ∧ _c≠_d ∧ _c≠_e ∧ _d≠_e) (_hbad : ¬AnyBad5 _a _b _c _d _e) (_k3 _k4 _k5 : Int) (_ht3 : (_k3=-1 ∨ _k3=0 ∨ _k3=1)) (_ht4 : (_k4=-1 ∨ _k4=0 ∨ _k4=1)) (_ht5 : (_k5=-1 ∨ _k5=0 ∨ _k5=1))
    (_hs : (-1) * _b + _k3*_c + _k4*_d + _k5*_e=0) : (0:Int)=0 ∧ (-1:Int)=0 ∧ _k3=0 ∧ _k4=0 ∧ _k5=0 := by
  rcases _ht3 with h3 | h3 | h3 <;> rcases _ht4 with h4 | h4 | h4 <;> rcases _ht5 with h5 | h5 | h5 <;>
    subst _k3 <;> subst _k4 <;> subst _k5 <;> simp only [Int.neg_mul, Int.one_mul, Int.zero_mul] at _hs
  · exfalso
    apply _hbad
    unfold AnyBad5
    clear _hbad _hne _hpa _hpb _hpc _hpd _hpe _hoa _hob _hoc _hod _hoe
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ((by omega))))))))))))))))))))))))))))))))))))))))
  · clear _hbad _hne _hpa _hpb _hpc _hpd _hpe
    omega
  · exfalso
    apply _hbad
    unfold AnyBad5
    clear _hbad _hne _hpa _hpb _hpc _hpd _hpe _hoa _hob _hoc _hod _hoe
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by omega)))))))))))))))))))))))))))))))))))))))
  · clear _hbad _hne _hpa _hpb _hpc _hpd _hpe
    omega
  · clear _hbad _hne _hoa _hob _hoc _hod _hoe
    omega
  · clear _hbad _hne _hpa _hpb _hpc _hpd _hpe
    omega
  · exfalso
    apply _hbad
    unfold AnyBad5
    clear _hbad _hne _hpa _hpb _hpc _hpd _hpe _hoa _hob _hoc _hod _hoe
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by omega))))))))))))))))))))))))))))))))))))))
  · clear _hbad _hne _hpa _hpb _hpc _hpd _hpe
    omega
  · exfalso
    apply _hbad
    unfold AnyBad5
    clear _hbad _hne _hpa _hpb _hpc _hpd _hpe _hoa _hob _hoc _hod _hoe
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by omega)))))))))))))))))))))))))))))))))))))
  · clear _hbad _hne _hpa _hpb _hpc _hpd _hpe
    omega
  · clear _hbad _hne _hoa _hob _hoc _hod _hoe
    omega
  · clear _hbad _hne _hpa _hpb _hpc _hpd _hpe
    omega
  · clear _hbad _hne _hoa _hob _hoc _hod _hoe
    omega
  · clear _hbad _hne _hpa _hpb _hpc _hpd _hpe
    omega
  · have hn : _b≠_e := _hne.2.2.2.2.2.2.1
    clear _hbad _hne _hpa _hpb _hpc _hpd _hpe _hoa _hob _hoc _hod _hoe
    omega
  · clear _hbad _hne _hpa _hpb _hpc _hpd _hpe
    omega
  · have hn : _b≠_d := _hne.2.2.2.2.2.1
    clear _hbad _hne _hpa _hpb _hpc _hpd _hpe _hoa _hob _hoc _hod _hoe
    omega
  · clear _hbad _hne _hpa _hpb _hpc _hpd _hpe
    omega
  · exfalso
    apply _hbad
    unfold AnyBad5
    clear _hbad _hne _hpa _hpb _hpc _hpd _hpe _hoa _hob _hoc _hod _hoe
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by omega))))))))))))))))))))))))))))))))))))
  · clear _hbad _hne _hpa _hpb _hpc _hpd _hpe
    omega
  · exfalso
    apply _hbad
    unfold AnyBad5
    clear _hbad _hne _hpa _hpb _hpc _hpd _hpe _hoa _hob _hoc _hod _hoe
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by omega)))))))))))))))))))))))))))))))))))
  · clear _hbad _hne _hpa _hpb _hpc _hpd _hpe
    omega
  · have hn : _b≠_c := _hne.2.2.2.2.1
    clear _hbad _hne _hpa _hpb _hpc _hpd _hpe _hoa _hob _hoc _hod _hoe
    omega
  · clear _hbad _hne _hpa _hpb _hpc _hpd _hpe
    omega
  · exfalso
    apply _hbad
    unfold AnyBad5
    clear _hbad _hne _hpa _hpb _hpc _hpd _hpe _hoa _hob _hoc _hod _hoe
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by omega))))))))))))))))))))))))))))))))))
  · clear _hbad _hne _hpa _hpb _hpc _hpd _hpe
    omega
  · exfalso
    apply _hbad
    unfold AnyBad5
    clear _hbad _hne _hpa _hpb _hpc _hpd _hpe _hoa _hob _hoc _hod _hoe
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by omega)))))))))))))))))))))))))))))))))

theorem any5fix_1_1 (_a _b _c _d _e : Int) (_hpa:0<_a) (_hpb:0<_b) (_hpc:0<_c) (_hpd:0<_d) (_hpe:0<_e) (_hoa:_a%2=1) (_hob:_b%2=1) (_hoc:_c%2=1) (_hod:_d%2=1) (_hoe:_e%2=1) (_hne : _a≠_b ∧ _a≠_c ∧ _a≠_d ∧ _a≠_e ∧ _b≠_c ∧ _b≠_d ∧ _b≠_e ∧ _c≠_d ∧ _c≠_e ∧ _d≠_e) (_hbad : ¬AnyBad5 _a _b _c _d _e) (_k3 _k4 _k5 : Int) (_ht3 : (_k3=-1 ∨ _k3=0 ∨ _k3=1)) (_ht4 : (_k4=-1 ∨ _k4=0 ∨ _k4=1)) (_ht5 : (_k5=-1 ∨ _k5=0 ∨ _k5=1))
    (_hs : _k3*_c + _k4*_d + _k5*_e=0) : (0:Int)=0 ∧ (0:Int)=0 ∧ _k3=0 ∧ _k4=0 ∧ _k5=0 := by
  rcases _ht3 with h3 | h3 | h3 <;> rcases _ht4 with h4 | h4 | h4 <;> rcases _ht5 with h5 | h5 | h5 <;>
    subst _k3 <;> subst _k4 <;> subst _k5 <;> simp only [Int.neg_mul, Int.one_mul, Int.zero_mul] at _hs
  · clear _hbad _hne _hpa _hpb _hpc _hpd _hpe
    omega
  · clear _hbad _hne _hoa _hob _hoc _hod _hoe
    omega
  · clear _hbad _hne _hpa _hpb _hpc _hpd _hpe
    omega
  · clear _hbad _hne _hoa _hob _hoc _hod _hoe
    omega
  · clear _hbad _hne _hpa _hpb _hpc _hpd _hpe
    omega
  · have hn : _c≠_e := _hne.2.2.2.2.2.2.2.2.1
    clear _hbad _hne _hpa _hpb _hpc _hpd _hpe _hoa _hob _hoc _hod _hoe
    omega
  · clear _hbad _hne _hpa _hpb _hpc _hpd _hpe
    omega
  · have hn : _c≠_d := _hne.2.2.2.2.2.2.2.1
    clear _hbad _hne _hpa _hpb _hpc _hpd _hpe _hoa _hob _hoc _hod _hoe
    omega
  · clear _hbad _hne _hpa _hpb _hpc _hpd _hpe
    omega
  · clear _hbad _hne _hoa _hob _hoc _hod _hoe
    omega
  · clear _hbad _hne _hpa _hpb _hpc _hpd _hpe
    omega
  · have hn : _d≠_e := _hne.2.2.2.2.2.2.2.2.2
    clear _hbad _hne _hpa _hpb _hpc _hpd _hpe _hoa _hob _hoc _hod _hoe
    omega
  · clear _hbad _hne _hpa _hpb _hpc _hpd _hpe
    omega
  · exact ⟨rfl,rfl,rfl,rfl,rfl⟩
  · clear _hbad _hne _hpa _hpb _hpc _hpd _hpe
    omega
  · have hn : _d≠_e := _hne.2.2.2.2.2.2.2.2.2
    clear _hbad _hne _hpa _hpb _hpc _hpd _hpe _hoa _hob _hoc _hod _hoe
    omega
  · clear _hbad _hne _hpa _hpb _hpc _hpd _hpe
    omega
  · clear _hbad _hne _hoa _hob _hoc _hod _hoe
    omega
  · clear _hbad _hne _hpa _hpb _hpc _hpd _hpe
    omega
  · have hn : _c≠_d := _hne.2.2.2.2.2.2.2.1
    clear _hbad _hne _hpa _hpb _hpc _hpd _hpe _hoa _hob _hoc _hod _hoe
    omega
  · clear _hbad _hne _hpa _hpb _hpc _hpd _hpe
    omega
  · have hn : _c≠_e := _hne.2.2.2.2.2.2.2.2.1
    clear _hbad _hne _hpa _hpb _hpc _hpd _hpe _hoa _hob _hoc _hod _hoe
    omega
  · clear _hbad _hne _hpa _hpb _hpc _hpd _hpe
    omega
  · clear _hbad _hne _hoa _hob _hoc _hod _hoe
    omega
  · clear _hbad _hne _hpa _hpb _hpc _hpd _hpe
    omega
  · clear _hbad _hne _hoa _hob _hoc _hod _hoe
    omega
  · clear _hbad _hne _hpa _hpb _hpc _hpd _hpe
    omega

theorem any5fix_1_2 (_a _b _c _d _e : Int) (_hpa:0<_a) (_hpb:0<_b) (_hpc:0<_c) (_hpd:0<_d) (_hpe:0<_e) (_hoa:_a%2=1) (_hob:_b%2=1) (_hoc:_c%2=1) (_hod:_d%2=1) (_hoe:_e%2=1) (_hne : _a≠_b ∧ _a≠_c ∧ _a≠_d ∧ _a≠_e ∧ _b≠_c ∧ _b≠_d ∧ _b≠_e ∧ _c≠_d ∧ _c≠_e ∧ _d≠_e) (_hbad : ¬AnyBad5 _a _b _c _d _e) (_k3 _k4 _k5 : Int) (_ht3 : (_k3=-1 ∨ _k3=0 ∨ _k3=1)) (_ht4 : (_k4=-1 ∨ _k4=0 ∨ _k4=1)) (_ht5 : (_k5=-1 ∨ _k5=0 ∨ _k5=1))
    (_hs : (1) * _b + _k3*_c + _k4*_d + _k5*_e=0) : (0:Int)=0 ∧ (1:Int)=0 ∧ _k3=0 ∧ _k4=0 ∧ _k5=0 := by
  rcases _ht3 with h3 | h3 | h3 <;> rcases _ht4 with h4 | h4 | h4 <;> rcases _ht5 with h5 | h5 | h5 <;>
    subst _k3 <;> subst _k4 <;> subst _k5 <;> simp only [Int.neg_mul, Int.one_mul, Int.zero_mul] at _hs
  · exfalso
    apply _hbad
    unfold AnyBad5
    clear _hbad _hne _hpa _hpb _hpc _hpd _hpe _hoa _hob _hoc _hod _hoe
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by omega)))))))))))))))))))))))))))))))))
  · clear _hbad _hne _hpa _hpb _hpc _hpd _hpe
    omega
  · exfalso
    apply _hbad
    unfold AnyBad5
    clear _hbad _hne _hpa _hpb _hpc _hpd _hpe _hoa _hob _hoc _hod _hoe
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by omega))))))))))))))))))))))))))))))))))
  · clear _hbad _hne _hpa _hpb _hpc _hpd _hpe
    omega
  · have hn : _b≠_c := _hne.2.2.2.2.1
    clear _hbad _hne _hpa _hpb _hpc _hpd _hpe _hoa _hob _hoc _hod _hoe
    omega
  · clear _hbad _hne _hpa _hpb _hpc _hpd _hpe
    omega
  · exfalso
    apply _hbad
    unfold AnyBad5
    clear _hbad _hne _hpa _hpb _hpc _hpd _hpe _hoa _hob _hoc _hod _hoe
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by omega)))))))))))))))))))))))))))))))))))
  · clear _hbad _hne _hpa _hpb _hpc _hpd _hpe
    omega
  · exfalso
    apply _hbad
    unfold AnyBad5
    clear _hbad _hne _hpa _hpb _hpc _hpd _hpe _hoa _hob _hoc _hod _hoe
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by omega))))))))))))))))))))))))))))))))))))
  · clear _hbad _hne _hpa _hpb _hpc _hpd _hpe
    omega
  · have hn : _b≠_d := _hne.2.2.2.2.2.1
    clear _hbad _hne _hpa _hpb _hpc _hpd _hpe _hoa _hob _hoc _hod _hoe
    omega
  · clear _hbad _hne _hpa _hpb _hpc _hpd _hpe
    omega
  · have hn : _b≠_e := _hne.2.2.2.2.2.2.1
    clear _hbad _hne _hpa _hpb _hpc _hpd _hpe _hoa _hob _hoc _hod _hoe
    omega
  · clear _hbad _hne _hpa _hpb _hpc _hpd _hpe
    omega
  · clear _hbad _hne _hoa _hob _hoc _hod _hoe
    omega
  · clear _hbad _hne _hpa _hpb _hpc _hpd _hpe
    omega
  · clear _hbad _hne _hoa _hob _hoc _hod _hoe
    omega
  · clear _hbad _hne _hpa _hpb _hpc _hpd _hpe
    omega
  · exfalso
    apply _hbad
    unfold AnyBad5
    clear _hbad _hne _hpa _hpb _hpc _hpd _hpe _hoa _hob _hoc _hod _hoe
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by omega)))))))))))))))))))))))))))))))))))))
  · clear _hbad _hne _hpa _hpb _hpc _hpd _hpe
    omega
  · exfalso
    apply _hbad
    unfold AnyBad5
    clear _hbad _hne _hpa _hpb _hpc _hpd _hpe _hoa _hob _hoc _hod _hoe
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by omega))))))))))))))))))))))))))))))))))))))
  · clear _hbad _hne _hpa _hpb _hpc _hpd _hpe
    omega
  · clear _hbad _hne _hoa _hob _hoc _hod _hoe
    omega
  · clear _hbad _hne _hpa _hpb _hpc _hpd _hpe
    omega
  · exfalso
    apply _hbad
    unfold AnyBad5
    clear _hbad _hne _hpa _hpb _hpc _hpd _hpe _hoa _hob _hoc _hod _hoe
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by omega)))))))))))))))))))))))))))))))))))))))
  · clear _hbad _hne _hpa _hpb _hpc _hpd _hpe
    omega
  · exfalso
    apply _hbad
    unfold AnyBad5
    clear _hbad _hne _hpa _hpb _hpc _hpd _hpe _hoa _hob _hoc _hod _hoe
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ((by omega))))))))))))))))))))))))))))))))))))))))

theorem any5fix_2_0 (_a _b _c _d _e : Int) (_hpa:0<_a) (_hpb:0<_b) (_hpc:0<_c) (_hpd:0<_d) (_hpe:0<_e) (_hoa:_a%2=1) (_hob:_b%2=1) (_hoc:_c%2=1) (_hod:_d%2=1) (_hoe:_e%2=1) (_hne : _a≠_b ∧ _a≠_c ∧ _a≠_d ∧ _a≠_e ∧ _b≠_c ∧ _b≠_d ∧ _b≠_e ∧ _c≠_d ∧ _c≠_e ∧ _d≠_e) (_hbad : ¬AnyBad5 _a _b _c _d _e) (_k3 _k4 _k5 : Int) (_ht3 : (_k3=-1 ∨ _k3=0 ∨ _k3=1)) (_ht4 : (_k4=-1 ∨ _k4=0 ∨ _k4=1)) (_ht5 : (_k5=-1 ∨ _k5=0 ∨ _k5=1))
    (_hs : (1) * _a + (-1) * _b + _k3*_c + _k4*_d + _k5*_e=0) : (1:Int)=0 ∧ (-1:Int)=0 ∧ _k3=0 ∧ _k4=0 ∧ _k5=0 := by
  rcases _ht3 with h3 | h3 | h3 <;> rcases _ht4 with h4 | h4 | h4 <;> rcases _ht5 with h5 | h5 | h5 <;>
    subst _k3 <;> subst _k4 <;> subst _k5 <;> simp only [Int.neg_mul, Int.one_mul, Int.zero_mul] at _hs
  · clear _hbad _hne _hpa _hpb _hpc _hpd _hpe
    omega
  · exfalso
    apply _hbad
    unfold AnyBad5
    clear _hbad _hne _hpa _hpb _hpc _hpd _hpe _hoa _hob _hoc _hod _hoe
    exact Or.inl (by omega)
  · clear _hbad _hne _hpa _hpb _hpc _hpd _hpe
    omega
  · exfalso
    apply _hbad
    unfold AnyBad5
    clear _hbad _hne _hpa _hpb _hpc _hpd _hpe _hoa _hob _hoc _hod _hoe
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by omega)))))))))
  · clear _hbad _hne _hpa _hpb _hpc _hpd _hpe
    omega
  · exfalso
    apply _hbad
    unfold AnyBad5
    clear _hbad _hne _hpa _hpb _hpc _hpd _hpe _hoa _hob _hoc _hod _hoe
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by omega))))))))))
  · clear _hbad _hne _hpa _hpb _hpc _hpd _hpe
    omega
  · exfalso
    apply _hbad
    unfold AnyBad5
    clear _hbad _hne _hpa _hpb _hpc _hpd _hpe _hoa _hob _hoc _hod _hoe
    exact Or.inr (Or.inl (by omega))
  · clear _hbad _hne _hpa _hpb _hpc _hpd _hpe
    omega
  · exfalso
    apply _hbad
    unfold AnyBad5
    clear _hbad _hne _hpa _hpb _hpc _hpd _hpe _hoa _hob _hoc _hod _hoe
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by omega)))))))))))))))))
  · clear _hbad _hne _hpa _hpb _hpc _hpd _hpe
    omega
  · exfalso
    apply _hbad
    unfold AnyBad5
    clear _hbad _hne _hpa _hpb _hpc _hpd _hpe _hoa _hob _hoc _hod _hoe
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by omega))))))))))))))))))
  · clear _hbad _hne _hpa _hpb _hpc _hpd _hpe
    omega
  · have hn : _a≠_b := _hne.1
    clear _hbad _hne _hpa _hpb _hpc _hpd _hpe _hoa _hob _hoc _hod _hoe
    omega
  · clear _hbad _hne _hpa _hpb _hpc _hpd _hpe
    omega
  · exfalso
    apply _hbad
    unfold AnyBad5
    clear _hbad _hne _hpa _hpb _hpc _hpd _hpe _hoa _hob _hoc _hod _hoe
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by omega)))))))))))))))))))
  · clear _hbad _hne _hpa _hpb _hpc _hpd _hpe
    omega
  · exfalso
    apply _hbad
    unfold AnyBad5
    clear _hbad _hne _hpa _hpb _hpc _hpd _hpe _hoa _hob _hoc _hod _hoe
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by omega))))))))))))))))))))
  · clear _hbad _hne _hpa _hpb _hpc _hpd _hpe
    omega
  · exfalso
    apply _hbad
    unfold AnyBad5
    clear _hbad _hne _hpa _hpb _hpc _hpd _hpe _hoa _hob _hoc _hod _hoe
    exact Or.inr (Or.inr (Or.inl (by omega)))
  · clear _hbad _hne _hpa _hpb _hpc _hpd _hpe
    omega
  · exfalso
    apply _hbad
    unfold AnyBad5
    clear _hbad _hne _hpa _hpb _hpc _hpd _hpe _hoa _hob _hoc _hod _hoe
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by omega)))))))))))
  · clear _hbad _hne _hpa _hpb _hpc _hpd _hpe
    omega
  · exfalso
    apply _hbad
    unfold AnyBad5
    clear _hbad _hne _hpa _hpb _hpc _hpd _hpe _hoa _hob _hoc _hod _hoe
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by omega))))))))))))
  · clear _hbad _hne _hpa _hpb _hpc _hpd _hpe
    omega
  · exfalso
    apply _hbad
    unfold AnyBad5
    clear _hbad _hne _hpa _hpb _hpc _hpd _hpe _hoa _hob _hoc _hod _hoe
    exact Or.inr (Or.inr (Or.inr (Or.inl (by omega))))
  · clear _hbad _hne _hpa _hpb _hpc _hpd _hpe
    omega

theorem any5fix_2_1 (_a _b _c _d _e : Int) (_hpa:0<_a) (_hpb:0<_b) (_hpc:0<_c) (_hpd:0<_d) (_hpe:0<_e) (_hoa:_a%2=1) (_hob:_b%2=1) (_hoc:_c%2=1) (_hod:_d%2=1) (_hoe:_e%2=1) (_hne : _a≠_b ∧ _a≠_c ∧ _a≠_d ∧ _a≠_e ∧ _b≠_c ∧ _b≠_d ∧ _b≠_e ∧ _c≠_d ∧ _c≠_e ∧ _d≠_e) (_hbad : ¬AnyBad5 _a _b _c _d _e) (_k3 _k4 _k5 : Int) (_ht3 : (_k3=-1 ∨ _k3=0 ∨ _k3=1)) (_ht4 : (_k4=-1 ∨ _k4=0 ∨ _k4=1)) (_ht5 : (_k5=-1 ∨ _k5=0 ∨ _k5=1))
    (_hs : (1) * _a + _k3*_c + _k4*_d + _k5*_e=0) : (1:Int)=0 ∧ (0:Int)=0 ∧ _k3=0 ∧ _k4=0 ∧ _k5=0 := by
  rcases _ht3 with h3 | h3 | h3 <;> rcases _ht4 with h4 | h4 | h4 <;> rcases _ht5 with h5 | h5 | h5 <;>
    subst _k3 <;> subst _k4 <;> subst _k5 <;> simp only [Int.neg_mul, Int.one_mul, Int.zero_mul] at _hs
  · exfalso
    apply _hbad
    unfold AnyBad5
    clear _hbad _hne _hpa _hpb _hpc _hpd _hpe _hoa _hob _hoc _hod _hoe
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by omega)))))))))))))))))))))))))
  · clear _hbad _hne _hpa _hpb _hpc _hpd _hpe
    omega
  · exfalso
    apply _hbad
    unfold AnyBad5
    clear _hbad _hne _hpa _hpb _hpc _hpd _hpe _hoa _hob _hoc _hod _hoe
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by omega))))))))))))))))))))))))))
  · clear _hbad _hne _hpa _hpb _hpc _hpd _hpe
    omega
  · have hn : _a≠_c := _hne.2.1
    clear _hbad _hne _hpa _hpb _hpc _hpd _hpe _hoa _hob _hoc _hod _hoe
    omega
  · clear _hbad _hne _hpa _hpb _hpc _hpd _hpe
    omega
  · exfalso
    apply _hbad
    unfold AnyBad5
    clear _hbad _hne _hpa _hpb _hpc _hpd _hpe _hoa _hob _hoc _hod _hoe
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by omega)))))))))))))))))))))))))))
  · clear _hbad _hne _hpa _hpb _hpc _hpd _hpe
    omega
  · exfalso
    apply _hbad
    unfold AnyBad5
    clear _hbad _hne _hpa _hpb _hpc _hpd _hpe _hoa _hob _hoc _hod _hoe
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by omega))))))))))))))))))))))))))))
  · clear _hbad _hne _hpa _hpb _hpc _hpd _hpe
    omega
  · have hn : _a≠_d := _hne.2.2.1
    clear _hbad _hne _hpa _hpb _hpc _hpd _hpe _hoa _hob _hoc _hod _hoe
    omega
  · clear _hbad _hne _hpa _hpb _hpc _hpd _hpe
    omega
  · have hn : _a≠_e := _hne.2.2.2.1
    clear _hbad _hne _hpa _hpb _hpc _hpd _hpe _hoa _hob _hoc _hod _hoe
    omega
  · clear _hbad _hne _hpa _hpb _hpc _hpd _hpe
    omega
  · clear _hbad _hne _hoa _hob _hoc _hod _hoe
    omega
  · clear _hbad _hne _hpa _hpb _hpc _hpd _hpe
    omega
  · clear _hbad _hne _hoa _hob _hoc _hod _hoe
    omega
  · clear _hbad _hne _hpa _hpb _hpc _hpd _hpe
    omega
  · exfalso
    apply _hbad
    unfold AnyBad5
    clear _hbad _hne _hpa _hpb _hpc _hpd _hpe _hoa _hob _hoc _hod _hoe
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by omega)))))))))))))))))))))))))))))
  · clear _hbad _hne _hpa _hpb _hpc _hpd _hpe
    omega
  · exfalso
    apply _hbad
    unfold AnyBad5
    clear _hbad _hne _hpa _hpb _hpc _hpd _hpe _hoa _hob _hoc _hod _hoe
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by omega))))))))))))))))))))))))))))))
  · clear _hbad _hne _hpa _hpb _hpc _hpd _hpe
    omega
  · clear _hbad _hne _hoa _hob _hoc _hod _hoe
    omega
  · clear _hbad _hne _hpa _hpb _hpc _hpd _hpe
    omega
  · exfalso
    apply _hbad
    unfold AnyBad5
    clear _hbad _hne _hpa _hpb _hpc _hpd _hpe _hoa _hob _hoc _hod _hoe
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by omega)))))))))))))))))))))))))))))))
  · clear _hbad _hne _hpa _hpb _hpc _hpd _hpe
    omega
  · exfalso
    apply _hbad
    unfold AnyBad5
    clear _hbad _hne _hpa _hpb _hpc _hpd _hpe _hoa _hob _hoc _hod _hoe
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by omega))))))))))))))))))))))))))))))))

theorem any5fix_2_2 (_a _b _c _d _e : Int) (_hpa:0<_a) (_hpb:0<_b) (_hpc:0<_c) (_hpd:0<_d) (_hpe:0<_e) (_hoa:_a%2=1) (_hob:_b%2=1) (_hoc:_c%2=1) (_hod:_d%2=1) (_hoe:_e%2=1) (_hne : _a≠_b ∧ _a≠_c ∧ _a≠_d ∧ _a≠_e ∧ _b≠_c ∧ _b≠_d ∧ _b≠_e ∧ _c≠_d ∧ _c≠_e ∧ _d≠_e) (_hbad : ¬AnyBad5 _a _b _c _d _e) (_k3 _k4 _k5 : Int) (_ht3 : (_k3=-1 ∨ _k3=0 ∨ _k3=1)) (_ht4 : (_k4=-1 ∨ _k4=0 ∨ _k4=1)) (_ht5 : (_k5=-1 ∨ _k5=0 ∨ _k5=1))
    (_hs : (1) * _a + (1) * _b + _k3*_c + _k4*_d + _k5*_e=0) : (1:Int)=0 ∧ (1:Int)=0 ∧ _k3=0 ∧ _k4=0 ∧ _k5=0 := by
  rcases _ht3 with h3 | h3 | h3 <;> rcases _ht4 with h4 | h4 | h4 <;> rcases _ht5 with h5 | h5 | h5 <;>
    subst _k3 <;> subst _k4 <;> subst _k5 <;> simp only [Int.neg_mul, Int.one_mul, Int.zero_mul] at _hs
  · clear _hbad _hne _hpa _hpb _hpc _hpd _hpe
    omega
  · exfalso
    apply _hbad
    unfold AnyBad5
    clear _hbad _hne _hpa _hpb _hpc _hpd _hpe _hoa _hob _hoc _hod _hoe
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by omega)))))
  · clear _hbad _hne _hpa _hpb _hpc _hpd _hpe
    omega
  · exfalso
    apply _hbad
    unfold AnyBad5
    clear _hbad _hne _hpa _hpb _hpc _hpd _hpe _hoa _hob _hoc _hod _hoe
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by omega)))))))))))))
  · clear _hbad _hne _hpa _hpb _hpc _hpd _hpe
    omega
  · exfalso
    apply _hbad
    unfold AnyBad5
    clear _hbad _hne _hpa _hpb _hpc _hpd _hpe _hoa _hob _hoc _hod _hoe
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by omega))))))))))))))
  · clear _hbad _hne _hpa _hpb _hpc _hpd _hpe
    omega
  · exfalso
    apply _hbad
    unfold AnyBad5
    clear _hbad _hne _hpa _hpb _hpc _hpd _hpe _hoa _hob _hoc _hod _hoe
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by omega))))))
  · clear _hbad _hne _hpa _hpb _hpc _hpd _hpe
    omega
  · exfalso
    apply _hbad
    unfold AnyBad5
    clear _hbad _hne _hpa _hpb _hpc _hpd _hpe _hoa _hob _hoc _hod _hoe
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by omega)))))))))))))))))))))
  · clear _hbad _hne _hpa _hpb _hpc _hpd _hpe
    omega
  · exfalso
    apply _hbad
    unfold AnyBad5
    clear _hbad _hne _hpa _hpb _hpc _hpd _hpe _hoa _hob _hoc _hod _hoe
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by omega))))))))))))))))))))))
  · clear _hbad _hne _hpa _hpb _hpc _hpd _hpe
    omega
  · clear _hbad _hne _hoa _hob _hoc _hod _hoe
    omega
  · clear _hbad _hne _hpa _hpb _hpc _hpd _hpe
    omega
  · exfalso
    apply _hbad
    unfold AnyBad5
    clear _hbad _hne _hpa _hpb _hpc _hpd _hpe _hoa _hob _hoc _hod _hoe
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by omega)))))))))))))))))))))))
  · clear _hbad _hne _hpa _hpb _hpc _hpd _hpe
    omega
  · exfalso
    apply _hbad
    unfold AnyBad5
    clear _hbad _hne _hpa _hpb _hpc _hpd _hpe _hoa _hob _hoc _hod _hoe
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by omega))))))))))))))))))))))))
  · clear _hbad _hne _hpa _hpb _hpc _hpd _hpe
    omega
  · exfalso
    apply _hbad
    unfold AnyBad5
    clear _hbad _hne _hpa _hpb _hpc _hpd _hpe _hoa _hob _hoc _hod _hoe
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by omega)))))))
  · clear _hbad _hne _hpa _hpb _hpc _hpd _hpe
    omega
  · exfalso
    apply _hbad
    unfold AnyBad5
    clear _hbad _hne _hpa _hpb _hpc _hpd _hpe _hoa _hob _hoc _hod _hoe
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by omega)))))))))))))))
  · clear _hbad _hne _hpa _hpb _hpc _hpd _hpe
    omega
  · exfalso
    apply _hbad
    unfold AnyBad5
    clear _hbad _hne _hpa _hpb _hpc _hpd _hpe _hoa _hob _hoc _hod _hoe
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by omega))))))))))))))))
  · clear _hbad _hne _hpa _hpb _hpc _hpd _hpe
    omega
  · exfalso
    apply _hbad
    unfold AnyBad5
    clear _hbad _hne _hpa _hpb _hpc _hpd _hpe _hoa _hob _hoc _hod _hoe
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by omega))))))))
  · clear _hbad _hne _hpa _hpb _hpc _hpd _hpe
    omega

theorem any_bad5_of_not_diss (_a _b _c _d _e : Int) (_hpa:0<_a) (_hpb:0<_b) (_hpc:0<_c) (_hpd:0<_d) (_hpe:0<_e) (_hoa:_a%2=1) (_hob:_b%2=1) (_hoc:_c%2=1) (_hod:_d%2=1) (_hoe:_e%2=1) (_hne : _a≠_b ∧ _a≠_c ∧ _a≠_d ∧ _a≠_e ∧ _b≠_c ∧ _b≠_d ∧ _b≠_e ∧ _c≠_d ∧ _c≠_e ∧ _d≠_e) (_h : ¬Diss5 _a _b _c _d _e) : AnyBad5 _a _b _c _d _e := by
  by_cases hb : AnyBad5 _a _b _c _d _e
  · exact hb
  · exfalso
    apply _h
    intro k1 k2 k3 k4 k5 ht1 ht2 ht3 ht4 ht5 hs
    rcases ht1 with h1|h1|h1 <;> rcases ht2 with h2|h2|h2 <;> subst k1 <;> subst k2
    · exact any5fix_0_0 _a _b _c _d _e _hpa _hpb _hpc _hpd _hpe _hoa _hob _hoc _hod _hoe _hne hb k3 k4 k5 ht3 ht4 ht5 (by omega)
    · exact any5fix_0_1 _a _b _c _d _e _hpa _hpb _hpc _hpd _hpe _hoa _hob _hoc _hod _hoe _hne hb k3 k4 k5 ht3 ht4 ht5 (by omega)
    · exact any5fix_0_2 _a _b _c _d _e _hpa _hpb _hpc _hpd _hpe _hoa _hob _hoc _hod _hoe _hne hb k3 k4 k5 ht3 ht4 ht5 (by omega)
    · exact any5fix_1_0 _a _b _c _d _e _hpa _hpb _hpc _hpd _hpe _hoa _hob _hoc _hod _hoe _hne hb k3 k4 k5 ht3 ht4 ht5 (by omega)
    · exact any5fix_1_1 _a _b _c _d _e _hpa _hpb _hpc _hpd _hpe _hoa _hob _hoc _hod _hoe _hne hb k3 k4 k5 ht3 ht4 ht5 (by omega)
    · exact any5fix_1_2 _a _b _c _d _e _hpa _hpb _hpc _hpd _hpe _hoa _hob _hoc _hod _hoe _hne hb k3 k4 k5 ht3 ht4 ht5 (by omega)
    · exact any5fix_2_0 _a _b _c _d _e _hpa _hpb _hpc _hpd _hpe _hoa _hob _hoc _hod _hoe _hne hb k3 k4 k5 ht3 ht4 ht5 (by omega)
    · exact any5fix_2_1 _a _b _c _d _e _hpa _hpb _hpc _hpd _hpe _hoa _hob _hoc _hod _hoe _hne hb k3 k4 k5 ht3 ht4 ht5 (by omega)
    · exact any5fix_2_2 _a _b _c _d _e _hpa _hpb _hpc _hpd _hpe _hoa _hob _hoc _hod _hoe _hne hb k3 k4 k5 ht3 ht4 ht5 (by omega)


theorem sorted_bad5_of_any (_a _b _c _d _e : Int) (_ha:0<_a) (_hab:_a<_b) (_hbc:_b<_c) (_hcd:_c<_d) (_hde:_d<_e) (_h:AnyBad5 _a _b _c _d _e) : Bad5 _a _b _c _d _e := by
  unfold AnyBad5 at _h
  unfold Bad5
  rcases _h with hh | hh | hh | hh | hh | hh | hh | hh | hh | hh | hh | hh | hh | hh | hh | hh | hh | hh | hh | hh | hh | hh | hh | hh | hh | hh | hh | hh | hh | hh | hh | hh | hh | hh | hh | hh | hh | hh | hh | hh
  · exfalso; omega
  · exact Or.inl (by unfold Bad4; omega)
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exact Or.inl (by unfold Bad4; omega)
  · exfalso; omega
  · exfalso; omega
  · exact Or.inr (Or.inl (by unfold Bad4; omega))
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exact Or.inr (Or.inl (by unfold Bad4; omega))
  · exfalso; omega
  · exfalso; omega
  · exact Or.inr (Or.inr (Or.inl (by unfold Bad4; omega)))
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exact Or.inr (Or.inr (Or.inl (by unfold Bad4; omega)))
  · exfalso; omega
  · exfalso; omega
  · exact Or.inr (Or.inr (Or.inr (Or.inl (by unfold Bad4; omega))))
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exact Or.inr (Or.inr (Or.inr (Or.inl (by unfold Bad4; omega))))
  · exfalso; omega
  · exfalso; omega
  · exact Or.inr (Or.inr (Or.inr (Or.inr ((by unfold Bad4; omega)))))
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exact Or.inr (Or.inr (Or.inr (Or.inr ((by unfold Bad4; omega)))))
  · exfalso; omega

theorem wrap_e5_m1m1m1m1 (_a _b _c _d _x _y _z _w : Int) (_ha:0<_a) (_hab:_a<_b) (_hbc:_b<_c) (_hcd:_c<_d)
    (_hoa:_a%2=1) (_hob:_b%2=1) (_hoc:_c%2=1) (_hod:_d%2=1)
    (_hpos : 0<_x ∧ _x<_a ∧ 0<_y ∧ _y<_a ∧ 0<_z ∧ _z<_a ∧ 0<_w ∧ _w<_b)
    (_hne : _a≠_b ∧ _a≠_c ∧ _a≠_d ∧ _a≠_x ∧ _a≠_y ∧ _a≠_z ∧ _a≠_w ∧ _b≠_c ∧ _b≠_d ∧ _b≠_x ∧ _b≠_y ∧ _b≠_z ∧ _b≠_w ∧ _c≠_d ∧ _c≠_x ∧ _c≠_y ∧ _c≠_z ∧ _c≠_w ∧ _d≠_x ∧ _d≠_y ∧ _d≠_z ∧ _d≠_w ∧ _x≠_y ∧ _x≠_z ∧ _x≠_w ∧ _y≠_z ∧ _y≠_w ∧ _z≠_w)
    (_hbad : ¬Bad4 _a _b _c _d)
    (_hall : ∀ u v r s t : Int, u∈[_a,_b,_c,_d,_x,_y,_z,_w] → v∈[_a,_b,_c,_d,_x,_y,_z,_w] → r∈[_a,_b,_c,_d,_x,_y,_z,_w] → s∈[_a,_b,_c,_d,_x,_y,_z,_w] → t∈[_a,_b,_c,_d,_x,_y,_z,_w] → ¬Diss5 u v r s t)
    (_hx : _x = (-1) * _a + (-1) * _b + (1) * _c) (_hy : _y = (-1) * _a + (-1) * _b + (1) * _d) (_hz : _z = (-1) * _a + (-1) * _c + (1) * _d) (_hw : _w = (-1) * _b + (-1) * _c + (1) * _d) : False := by
  unfold Bad4 at _hbad
  refine e5_m1m1m1m1 _a _b _c _d (by omega) (by omega) (by omega) (by omega)

theorem wrap_e5_m1m1m11 (_a _b _c _d _x _y _z _w : Int) (_ha:0<_a) (_hab:_a<_b) (_hbc:_b<_c) (_hcd:_c<_d)
    (_hoa:_a%2=1) (_hob:_b%2=1) (_hoc:_c%2=1) (_hod:_d%2=1)
    (_hpos : 0<_x ∧ _x<_a ∧ 0<_y ∧ _y<_a ∧ 0<_z ∧ _z<_a ∧ 0<_w ∧ _w<_b)
    (_hne : _a≠_b ∧ _a≠_c ∧ _a≠_d ∧ _a≠_x ∧ _a≠_y ∧ _a≠_z ∧ _a≠_w ∧ _b≠_c ∧ _b≠_d ∧ _b≠_x ∧ _b≠_y ∧ _b≠_z ∧ _b≠_w ∧ _c≠_d ∧ _c≠_x ∧ _c≠_y ∧ _c≠_z ∧ _c≠_w ∧ _d≠_x ∧ _d≠_y ∧ _d≠_z ∧ _d≠_w ∧ _x≠_y ∧ _x≠_z ∧ _x≠_w ∧ _y≠_z ∧ _y≠_w ∧ _z≠_w)
    (_hbad : ¬Bad4 _a _b _c _d)
    (_hall : ∀ u v r s t : Int, u∈[_a,_b,_c,_d,_x,_y,_z,_w] → v∈[_a,_b,_c,_d,_x,_y,_z,_w] → r∈[_a,_b,_c,_d,_x,_y,_z,_w] → s∈[_a,_b,_c,_d,_x,_y,_z,_w] → t∈[_a,_b,_c,_d,_x,_y,_z,_w] → ¬Diss5 u v r s t)
    (_hx : _x = (-1) * _a + (-1) * _b + (1) * _c) (_hy : _y = (-1) * _a + (-1) * _b + (1) * _d) (_hz : _z = (-1) * _a + (-1) * _c + (1) * _d) (_hw : _w = (1) * _b + (1) * _c + (-1) * _d) : False := by
  unfold Bad4 at _hbad
  refine e5_m1m1m11 _a _b _c _d (by omega) (by omega) (by omega)

theorem wrap_e5_m1m11m1 (_a _b _c _d _x _y _z _w : Int) (_ha:0<_a) (_hab:_a<_b) (_hbc:_b<_c) (_hcd:_c<_d)
    (_hoa:_a%2=1) (_hob:_b%2=1) (_hoc:_c%2=1) (_hod:_d%2=1)
    (_hpos : 0<_x ∧ _x<_a ∧ 0<_y ∧ _y<_a ∧ 0<_z ∧ _z<_a ∧ 0<_w ∧ _w<_b)
    (_hne : _a≠_b ∧ _a≠_c ∧ _a≠_d ∧ _a≠_x ∧ _a≠_y ∧ _a≠_z ∧ _a≠_w ∧ _b≠_c ∧ _b≠_d ∧ _b≠_x ∧ _b≠_y ∧ _b≠_z ∧ _b≠_w ∧ _c≠_d ∧ _c≠_x ∧ _c≠_y ∧ _c≠_z ∧ _c≠_w ∧ _d≠_x ∧ _d≠_y ∧ _d≠_z ∧ _d≠_w ∧ _x≠_y ∧ _x≠_z ∧ _x≠_w ∧ _y≠_z ∧ _y≠_w ∧ _z≠_w)
    (_hbad : ¬Bad4 _a _b _c _d)
    (_hall : ∀ u v r s t : Int, u∈[_a,_b,_c,_d,_x,_y,_z,_w] → v∈[_a,_b,_c,_d,_x,_y,_z,_w] → r∈[_a,_b,_c,_d,_x,_y,_z,_w] → s∈[_a,_b,_c,_d,_x,_y,_z,_w] → t∈[_a,_b,_c,_d,_x,_y,_z,_w] → ¬Diss5 u v r s t)
    (_hx : _x = (-1) * _a + (-1) * _b + (1) * _c) (_hy : _y = (-1) * _a + (-1) * _b + (1) * _d) (_hz : _z = (1) * _a + (1) * _c + (-1) * _d) (_hw : _w = (-1) * _b + (-1) * _c + (1) * _d) : False := by
  unfold Bad4 at _hbad
  refine e5_m1m11m1 _a _b _c _d (by omega) (by omega) (by omega)

theorem wrap_e5_m1m111 (_a _b _c _d _x _y _z _w : Int) (_ha:0<_a) (_hab:_a<_b) (_hbc:_b<_c) (_hcd:_c<_d)
    (_hoa:_a%2=1) (_hob:_b%2=1) (_hoc:_c%2=1) (_hod:_d%2=1)
    (_hpos : 0<_x ∧ _x<_a ∧ 0<_y ∧ _y<_a ∧ 0<_z ∧ _z<_a ∧ 0<_w ∧ _w<_b)
    (_hne : _a≠_b ∧ _a≠_c ∧ _a≠_d ∧ _a≠_x ∧ _a≠_y ∧ _a≠_z ∧ _a≠_w ∧ _b≠_c ∧ _b≠_d ∧ _b≠_x ∧ _b≠_y ∧ _b≠_z ∧ _b≠_w ∧ _c≠_d ∧ _c≠_x ∧ _c≠_y ∧ _c≠_z ∧ _c≠_w ∧ _d≠_x ∧ _d≠_y ∧ _d≠_z ∧ _d≠_w ∧ _x≠_y ∧ _x≠_z ∧ _x≠_w ∧ _y≠_z ∧ _y≠_w ∧ _z≠_w)
    (_hbad : ¬Bad4 _a _b _c _d)
    (_hall : ∀ u v r s t : Int, u∈[_a,_b,_c,_d,_x,_y,_z,_w] → v∈[_a,_b,_c,_d,_x,_y,_z,_w] → r∈[_a,_b,_c,_d,_x,_y,_z,_w] → s∈[_a,_b,_c,_d,_x,_y,_z,_w] → t∈[_a,_b,_c,_d,_x,_y,_z,_w] → ¬Diss5 u v r s t)
    (_hx : _x = (-1) * _a + (-1) * _b + (1) * _c) (_hy : _y = (-1) * _a + (-1) * _b + (1) * _d) (_hz : _z = (1) * _a + (1) * _c + (-1) * _d) (_hw : _w = (1) * _b + (1) * _c + (-1) * _d) : False := by
  unfold Bad4 at _hbad
  refine e5_m1m111 _a _b _c _d (by omega) ?_ ?_
  · have hh := any_bad5_of_not_diss _b _c _d _x _z (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (_hall _b _c _d _x _z (by simp) (by simp) (by simp) (by simp) (by simp))
    unfold AnyBad5 at hh
    rcases hh with hh | hh | hh | hh | hh | hh | hh | hh | hh | hh | hh | hh | hh | hh | hh | hh | hh | hh | hh | hh | hh | hh | hh | hh | hh | hh | hh | hh | hh | hh | hh | hh | hh | hh | hh | hh | hh | hh | hh | hh
    · exfalso
      omega
    · exfalso
      omega
    · exfalso
      omega
    · exfalso
      omega
    · exfalso
      omega
    · exfalso
      omega
    · exfalso
      omega
    · exfalso
      omega
    · exfalso
      omega
    · exfalso
      omega
    · exfalso
      omega
    · exfalso
      omega
    · exfalso
      omega
    · exfalso
      omega
    · exfalso
      omega
    · exfalso
      omega
    · exfalso
      omega
    · exfalso
      omega
    · exfalso
      omega
    · exfalso
      omega
    · exfalso
      omega
    · exfalso
      omega
    · exfalso
      omega
    · exfalso
      omega
    · exfalso
      omega
    · exfalso
      omega
    · exfalso
      omega
    · exfalso
      omega
    · exfalso
      omega
    · exfalso
      omega
    · exfalso
      omega
    · exfalso
      omega
    · exfalso
      omega
    · exfalso
      omega
    · exfalso
      omega
    · exact (by omega)
    · exfalso
      omega
    · exfalso
      omega
    · exfalso
      omega
    · exfalso
      omega
  · have hh := any_bad5_of_not_diss _b _d _x _y _z (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (_hall _b _d _x _y _z (by simp) (by simp) (by simp) (by simp) (by simp))
    unfold AnyBad5 at hh
    rcases hh with hh | hh | hh | hh | hh | hh | hh | hh | hh | hh | hh | hh | hh | hh | hh | hh | hh | hh | hh | hh | hh | hh | hh | hh | hh | hh | hh | hh | hh | hh | hh | hh | hh | hh | hh | hh | hh | hh | hh | hh
    · exfalso
      omega
    · exfalso
      omega
    · exfalso
      omega
    · exfalso
      omega
    · exfalso
      omega
    · exfalso
      omega
    · exfalso
      omega
    · exfalso
      omega
    · exfalso
      omega
    · exfalso
      omega
    · exfalso
      omega
    · exfalso
      omega
    · exfalso
      omega
    · exfalso
      omega
    · exfalso
      omega
    · exfalso
      omega
    · exfalso
      omega
    · exfalso
      omega
    · exfalso
      omega
    · exfalso
      omega
    · exfalso
      omega
    · exfalso
      omega
    · exfalso
      omega
    · exfalso
      omega
    · exact (by omega)
    · exfalso
      omega
    · exfalso
      omega
    · exfalso
      omega
    · exfalso
      omega
    · exfalso
      omega
    · exfalso
      omega
    · exfalso
      omega
    · exfalso
      omega
    · exfalso
      omega
    · exfalso
      omega
    · exfalso
      omega
    · exfalso
      omega
    · exfalso
      omega
    · exfalso
      omega
    · exfalso
      omega

theorem wrap_e5_m11m1m1 (_a _b _c _d _x _y _z _w : Int) (_ha:0<_a) (_hab:_a<_b) (_hbc:_b<_c) (_hcd:_c<_d)
    (_hoa:_a%2=1) (_hob:_b%2=1) (_hoc:_c%2=1) (_hod:_d%2=1)
    (_hpos : 0<_x ∧ _x<_a ∧ 0<_y ∧ _y<_a ∧ 0<_z ∧ _z<_a ∧ 0<_w ∧ _w<_b)
    (_hne : _a≠_b ∧ _a≠_c ∧ _a≠_d ∧ _a≠_x ∧ _a≠_y ∧ _a≠_z ∧ _a≠_w ∧ _b≠_c ∧ _b≠_d ∧ _b≠_x ∧ _b≠_y ∧ _b≠_z ∧ _b≠_w ∧ _c≠_d ∧ _c≠_x ∧ _c≠_y ∧ _c≠_z ∧ _c≠_w ∧ _d≠_x ∧ _d≠_y ∧ _d≠_z ∧ _d≠_w ∧ _x≠_y ∧ _x≠_z ∧ _x≠_w ∧ _y≠_z ∧ _y≠_w ∧ _z≠_w)
    (_hbad : ¬Bad4 _a _b _c _d)
    (_hall : ∀ u v r s t : Int, u∈[_a,_b,_c,_d,_x,_y,_z,_w] → v∈[_a,_b,_c,_d,_x,_y,_z,_w] → r∈[_a,_b,_c,_d,_x,_y,_z,_w] → s∈[_a,_b,_c,_d,_x,_y,_z,_w] → t∈[_a,_b,_c,_d,_x,_y,_z,_w] → ¬Diss5 u v r s t)
    (_hx : _x = (-1) * _a + (-1) * _b + (1) * _c) (_hy : _y = (1) * _a + (1) * _b + (-1) * _d) (_hz : _z = (-1) * _a + (-1) * _c + (1) * _d) (_hw : _w = (-1) * _b + (-1) * _c + (1) * _d) : False := by
  unfold Bad4 at _hbad
  refine e5_m11m1m1 _a _b _c _d (by omega) (by omega) (by omega)

theorem wrap_e5_m11m11 (_a _b _c _d _x _y _z _w : Int) (_ha:0<_a) (_hab:_a<_b) (_hbc:_b<_c) (_hcd:_c<_d)
    (_hoa:_a%2=1) (_hob:_b%2=1) (_hoc:_c%2=1) (_hod:_d%2=1)
    (_hpos : 0<_x ∧ _x<_a ∧ 0<_y ∧ _y<_a ∧ 0<_z ∧ _z<_a ∧ 0<_w ∧ _w<_b)
    (_hne : _a≠_b ∧ _a≠_c ∧ _a≠_d ∧ _a≠_x ∧ _a≠_y ∧ _a≠_z ∧ _a≠_w ∧ _b≠_c ∧ _b≠_d ∧ _b≠_x ∧ _b≠_y ∧ _b≠_z ∧ _b≠_w ∧ _c≠_d ∧ _c≠_x ∧ _c≠_y ∧ _c≠_z ∧ _c≠_w ∧ _d≠_x ∧ _d≠_y ∧ _d≠_z ∧ _d≠_w ∧ _x≠_y ∧ _x≠_z ∧ _x≠_w ∧ _y≠_z ∧ _y≠_w ∧ _z≠_w)
    (_hbad : ¬Bad4 _a _b _c _d)
    (_hall : ∀ u v r s t : Int, u∈[_a,_b,_c,_d,_x,_y,_z,_w] → v∈[_a,_b,_c,_d,_x,_y,_z,_w] → r∈[_a,_b,_c,_d,_x,_y,_z,_w] → s∈[_a,_b,_c,_d,_x,_y,_z,_w] → t∈[_a,_b,_c,_d,_x,_y,_z,_w] → ¬Diss5 u v r s t)
    (_hx : _x = (-1) * _a + (-1) * _b + (1) * _c) (_hy : _y = (1) * _a + (1) * _b + (-1) * _d) (_hz : _z = (-1) * _a + (-1) * _c + (1) * _d) (_hw : _w = (1) * _b + (1) * _c + (-1) * _d) : False := by
  unfold Bad4 at _hbad
  refine e5_m11m11 _a _b _c _d (by omega) (by omega) (by omega)

theorem wrap_e5_m111m1 (_a _b _c _d _x _y _z _w : Int) (_ha:0<_a) (_hab:_a<_b) (_hbc:_b<_c) (_hcd:_c<_d)
    (_hoa:_a%2=1) (_hob:_b%2=1) (_hoc:_c%2=1) (_hod:_d%2=1)
    (_hpos : 0<_x ∧ _x<_a ∧ 0<_y ∧ _y<_a ∧ 0<_z ∧ _z<_a ∧ 0<_w ∧ _w<_b)
    (_hne : _a≠_b ∧ _a≠_c ∧ _a≠_d ∧ _a≠_x ∧ _a≠_y ∧ _a≠_z ∧ _a≠_w ∧ _b≠_c ∧ _b≠_d ∧ _b≠_x ∧ _b≠_y ∧ _b≠_z ∧ _b≠_w ∧ _c≠_d ∧ _c≠_x ∧ _c≠_y ∧ _c≠_z ∧ _c≠_w ∧ _d≠_x ∧ _d≠_y ∧ _d≠_z ∧ _d≠_w ∧ _x≠_y ∧ _x≠_z ∧ _x≠_w ∧ _y≠_z ∧ _y≠_w ∧ _z≠_w)
    (_hbad : ¬Bad4 _a _b _c _d)
    (_hall : ∀ u v r s t : Int, u∈[_a,_b,_c,_d,_x,_y,_z,_w] → v∈[_a,_b,_c,_d,_x,_y,_z,_w] → r∈[_a,_b,_c,_d,_x,_y,_z,_w] → s∈[_a,_b,_c,_d,_x,_y,_z,_w] → t∈[_a,_b,_c,_d,_x,_y,_z,_w] → ¬Diss5 u v r s t)
    (_hx : _x = (-1) * _a + (-1) * _b + (1) * _c) (_hy : _y = (1) * _a + (1) * _b + (-1) * _d) (_hz : _z = (1) * _a + (1) * _c + (-1) * _d) (_hw : _w = (-1) * _b + (-1) * _c + (1) * _d) : False := by
  unfold Bad4 at _hbad
  refine e5_m111m1 _a _b _c _d (by omega) (by omega) (by omega)

theorem wrap_e5_m1111 (_a _b _c _d _x _y _z _w : Int) (_ha:0<_a) (_hab:_a<_b) (_hbc:_b<_c) (_hcd:_c<_d)
    (_hoa:_a%2=1) (_hob:_b%2=1) (_hoc:_c%2=1) (_hod:_d%2=1)
    (_hpos : 0<_x ∧ _x<_a ∧ 0<_y ∧ _y<_a ∧ 0<_z ∧ _z<_a ∧ 0<_w ∧ _w<_b)
    (_hne : _a≠_b ∧ _a≠_c ∧ _a≠_d ∧ _a≠_x ∧ _a≠_y ∧ _a≠_z ∧ _a≠_w ∧ _b≠_c ∧ _b≠_d ∧ _b≠_x ∧ _b≠_y ∧ _b≠_z ∧ _b≠_w ∧ _c≠_d ∧ _c≠_x ∧ _c≠_y ∧ _c≠_z ∧ _c≠_w ∧ _d≠_x ∧ _d≠_y ∧ _d≠_z ∧ _d≠_w ∧ _x≠_y ∧ _x≠_z ∧ _x≠_w ∧ _y≠_z ∧ _y≠_w ∧ _z≠_w)
    (_hbad : ¬Bad4 _a _b _c _d)
    (_hall : ∀ u v r s t : Int, u∈[_a,_b,_c,_d,_x,_y,_z,_w] → v∈[_a,_b,_c,_d,_x,_y,_z,_w] → r∈[_a,_b,_c,_d,_x,_y,_z,_w] → s∈[_a,_b,_c,_d,_x,_y,_z,_w] → t∈[_a,_b,_c,_d,_x,_y,_z,_w] → ¬Diss5 u v r s t)
    (_hx : _x = (-1) * _a + (-1) * _b + (1) * _c) (_hy : _y = (1) * _a + (1) * _b + (-1) * _d) (_hz : _z = (1) * _a + (1) * _c + (-1) * _d) (_hw : _w = (1) * _b + (1) * _c + (-1) * _d) : False := by
  unfold Bad4 at _hbad
  refine e5_m1111 _a _b _c _d (by omega) (by omega) (by omega)

theorem wrap_e5_1m1m1m1 (_a _b _c _d _x _y _z _w : Int) (_ha:0<_a) (_hab:_a<_b) (_hbc:_b<_c) (_hcd:_c<_d)
    (_hoa:_a%2=1) (_hob:_b%2=1) (_hoc:_c%2=1) (_hod:_d%2=1)
    (_hpos : 0<_x ∧ _x<_a ∧ 0<_y ∧ _y<_a ∧ 0<_z ∧ _z<_a ∧ 0<_w ∧ _w<_b)
    (_hne : _a≠_b ∧ _a≠_c ∧ _a≠_d ∧ _a≠_x ∧ _a≠_y ∧ _a≠_z ∧ _a≠_w ∧ _b≠_c ∧ _b≠_d ∧ _b≠_x ∧ _b≠_y ∧ _b≠_z ∧ _b≠_w ∧ _c≠_d ∧ _c≠_x ∧ _c≠_y ∧ _c≠_z ∧ _c≠_w ∧ _d≠_x ∧ _d≠_y ∧ _d≠_z ∧ _d≠_w ∧ _x≠_y ∧ _x≠_z ∧ _x≠_w ∧ _y≠_z ∧ _y≠_w ∧ _z≠_w)
    (_hbad : ¬Bad4 _a _b _c _d)
    (_hall : ∀ u v r s t : Int, u∈[_a,_b,_c,_d,_x,_y,_z,_w] → v∈[_a,_b,_c,_d,_x,_y,_z,_w] → r∈[_a,_b,_c,_d,_x,_y,_z,_w] → s∈[_a,_b,_c,_d,_x,_y,_z,_w] → t∈[_a,_b,_c,_d,_x,_y,_z,_w] → ¬Diss5 u v r s t)
    (_hx : _x = (1) * _a + (1) * _b + (-1) * _c) (_hy : _y = (-1) * _a + (-1) * _b + (1) * _d) (_hz : _z = (-1) * _a + (-1) * _c + (1) * _d) (_hw : _w = (-1) * _b + (-1) * _c + (1) * _d) : False := by
  unfold Bad4 at _hbad
  refine e5_1m1m1m1 _a _b _c _d ?_
  · have hh := any_bad5_of_not_diss _a _b _d _x _w (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (_hall _a _b _d _x _w (by simp) (by simp) (by simp) (by simp) (by simp))
    unfold AnyBad5 at hh
    rcases hh with hh | hh | hh | hh | hh | hh | hh | hh | hh | hh | hh | hh | hh | hh | hh | hh | hh | hh | hh | hh | hh | hh | hh | hh | hh | hh | hh | hh | hh | hh | hh | hh | hh | hh | hh | hh | hh | hh | hh | hh
    · exfalso
      omega
    · exfalso
      omega
    · exfalso
      omega
    · exfalso
      omega
    · exfalso
      omega
    · exfalso
      omega
    · exfalso
      omega
    · exfalso
      omega
    · exfalso
      omega
    · exfalso
      omega
    · exfalso
      omega
    · exfalso
      omega
    · exfalso
      omega
    · exfalso
      omega
    · exfalso
      omega
    · exfalso
      omega
    · exfalso
      omega
    · exfalso
      omega
    · exfalso
      omega
    · exfalso
      omega
    · exfalso
      omega
    · exfalso
      omega
    · exfalso
      omega
    · exfalso
      omega
    · exfalso
      omega
    · exfalso
      omega
    · exfalso
      omega
    · exfalso
      omega
    · exfalso
      omega
    · exfalso
      omega
    · exfalso
      omega
    · exfalso
      omega
    · exfalso
      omega
    · exfalso
      omega
    · exfalso
      omega
    · exfalso
      omega
    · exfalso
      omega
    · exfalso
      omega
    · exfalso
      omega
    · exfalso
      omega

theorem wrap_e5_1m1m11 (_a _b _c _d _x _y _z _w : Int) (_ha:0<_a) (_hab:_a<_b) (_hbc:_b<_c) (_hcd:_c<_d)
    (_hoa:_a%2=1) (_hob:_b%2=1) (_hoc:_c%2=1) (_hod:_d%2=1)
    (_hpos : 0<_x ∧ _x<_a ∧ 0<_y ∧ _y<_a ∧ 0<_z ∧ _z<_a ∧ 0<_w ∧ _w<_b)
    (_hne : _a≠_b ∧ _a≠_c ∧ _a≠_d ∧ _a≠_x ∧ _a≠_y ∧ _a≠_z ∧ _a≠_w ∧ _b≠_c ∧ _b≠_d ∧ _b≠_x ∧ _b≠_y ∧ _b≠_z ∧ _b≠_w ∧ _c≠_d ∧ _c≠_x ∧ _c≠_y ∧ _c≠_z ∧ _c≠_w ∧ _d≠_x ∧ _d≠_y ∧ _d≠_z ∧ _d≠_w ∧ _x≠_y ∧ _x≠_z ∧ _x≠_w ∧ _y≠_z ∧ _y≠_w ∧ _z≠_w)
    (_hbad : ¬Bad4 _a _b _c _d)
    (_hall : ∀ u v r s t : Int, u∈[_a,_b,_c,_d,_x,_y,_z,_w] → v∈[_a,_b,_c,_d,_x,_y,_z,_w] → r∈[_a,_b,_c,_d,_x,_y,_z,_w] → s∈[_a,_b,_c,_d,_x,_y,_z,_w] → t∈[_a,_b,_c,_d,_x,_y,_z,_w] → ¬Diss5 u v r s t)
    (_hx : _x = (1) * _a + (1) * _b + (-1) * _c) (_hy : _y = (-1) * _a + (-1) * _b + (1) * _d) (_hz : _z = (-1) * _a + (-1) * _c + (1) * _d) (_hw : _w = (1) * _b + (1) * _c + (-1) * _d) : False := by
  unfold Bad4 at _hbad
  refine e5_1m1m11 _a _b _c _d ?_
  · have hh := any_bad5_of_not_diss _b _d _x _y _z (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (_hall _b _d _x _y _z (by simp) (by simp) (by simp) (by simp) (by simp))
    unfold AnyBad5 at hh
    rcases hh with hh | hh | hh | hh | hh | hh | hh | hh | hh | hh | hh | hh | hh | hh | hh | hh | hh | hh | hh | hh | hh | hh | hh | hh | hh | hh | hh | hh | hh | hh | hh | hh | hh | hh | hh | hh | hh | hh | hh | hh
    · exfalso
      omega
    · exfalso
      omega
    · exfalso
      omega
    · exfalso
      omega
    · exfalso
      omega
    · exfalso
      omega
    · exfalso
      omega
    · exfalso
      omega
    · exfalso
      omega
    · exfalso
      omega
    · exfalso
      omega
    · exfalso
      omega
    · exfalso
      omega
    · exfalso
      omega
    · exfalso
      omega
    · exfalso
      omega
    · exfalso
      omega
    · exfalso
      omega
    · exfalso
      omega
    · exfalso
      omega
    · exfalso
      omega
    · exfalso
      omega
    · exfalso
      omega
    · exfalso
      omega
    · exfalso
      omega
    · exfalso
      omega
    · exfalso
      omega
    · exfalso
      omega
    · exfalso
      omega
    · exfalso
      omega
    · exfalso
      omega
    · exfalso
      omega
    · exfalso
      omega
    · exfalso
      omega
    · exfalso
      omega
    · exfalso
      omega
    · exfalso
      omega
    · exfalso
      omega
    · exfalso
      omega
    · exfalso
      omega

theorem wrap_e5_1m11m1 (_a _b _c _d _x _y _z _w : Int) (_ha:0<_a) (_hab:_a<_b) (_hbc:_b<_c) (_hcd:_c<_d)
    (_hoa:_a%2=1) (_hob:_b%2=1) (_hoc:_c%2=1) (_hod:_d%2=1)
    (_hpos : 0<_x ∧ _x<_a ∧ 0<_y ∧ _y<_a ∧ 0<_z ∧ _z<_a ∧ 0<_w ∧ _w<_b)
    (_hne : _a≠_b ∧ _a≠_c ∧ _a≠_d ∧ _a≠_x ∧ _a≠_y ∧ _a≠_z ∧ _a≠_w ∧ _b≠_c ∧ _b≠_d ∧ _b≠_x ∧ _b≠_y ∧ _b≠_z ∧ _b≠_w ∧ _c≠_d ∧ _c≠_x ∧ _c≠_y ∧ _c≠_z ∧ _c≠_w ∧ _d≠_x ∧ _d≠_y ∧ _d≠_z ∧ _d≠_w ∧ _x≠_y ∧ _x≠_z ∧ _x≠_w ∧ _y≠_z ∧ _y≠_w ∧ _z≠_w)
    (_hbad : ¬Bad4 _a _b _c _d)
    (_hall : ∀ u v r s t : Int, u∈[_a,_b,_c,_d,_x,_y,_z,_w] → v∈[_a,_b,_c,_d,_x,_y,_z,_w] → r∈[_a,_b,_c,_d,_x,_y,_z,_w] → s∈[_a,_b,_c,_d,_x,_y,_z,_w] → t∈[_a,_b,_c,_d,_x,_y,_z,_w] → ¬Diss5 u v r s t)
    (_hx : _x = (1) * _a + (1) * _b + (-1) * _c) (_hy : _y = (-1) * _a + (-1) * _b + (1) * _d) (_hz : _z = (1) * _a + (1) * _c + (-1) * _d) (_hw : _w = (-1) * _b + (-1) * _c + (1) * _d) : False := by
  unfold Bad4 at _hbad
  refine e5_1m11m1 _a _b _c _d (by omega) (by omega) (by omega)

theorem wrap_e5_1m111 (_a _b _c _d _x _y _z _w : Int) (_ha:0<_a) (_hab:_a<_b) (_hbc:_b<_c) (_hcd:_c<_d)
    (_hoa:_a%2=1) (_hob:_b%2=1) (_hoc:_c%2=1) (_hod:_d%2=1)
    (_hpos : 0<_x ∧ _x<_a ∧ 0<_y ∧ _y<_a ∧ 0<_z ∧ _z<_a ∧ 0<_w ∧ _w<_b)
    (_hne : _a≠_b ∧ _a≠_c ∧ _a≠_d ∧ _a≠_x ∧ _a≠_y ∧ _a≠_z ∧ _a≠_w ∧ _b≠_c ∧ _b≠_d ∧ _b≠_x ∧ _b≠_y ∧ _b≠_z ∧ _b≠_w ∧ _c≠_d ∧ _c≠_x ∧ _c≠_y ∧ _c≠_z ∧ _c≠_w ∧ _d≠_x ∧ _d≠_y ∧ _d≠_z ∧ _d≠_w ∧ _x≠_y ∧ _x≠_z ∧ _x≠_w ∧ _y≠_z ∧ _y≠_w ∧ _z≠_w)
    (_hbad : ¬Bad4 _a _b _c _d)
    (_hall : ∀ u v r s t : Int, u∈[_a,_b,_c,_d,_x,_y,_z,_w] → v∈[_a,_b,_c,_d,_x,_y,_z,_w] → r∈[_a,_b,_c,_d,_x,_y,_z,_w] → s∈[_a,_b,_c,_d,_x,_y,_z,_w] → t∈[_a,_b,_c,_d,_x,_y,_z,_w] → ¬Diss5 u v r s t)
    (_hx : _x = (1) * _a + (1) * _b + (-1) * _c) (_hy : _y = (-1) * _a + (-1) * _b + (1) * _d) (_hz : _z = (1) * _a + (1) * _c + (-1) * _d) (_hw : _w = (1) * _b + (1) * _c + (-1) * _d) : False := by
  unfold Bad4 at _hbad
  refine e5_1m111 _a _b _c _d ?_
  · have hh := any_bad5_of_not_diss _b _d _x _y _z (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (_hall _b _d _x _y _z (by simp) (by simp) (by simp) (by simp) (by simp))
    unfold AnyBad5 at hh
    rcases hh with hh | hh | hh | hh | hh | hh | hh | hh | hh | hh | hh | hh | hh | hh | hh | hh | hh | hh | hh | hh | hh | hh | hh | hh | hh | hh | hh | hh | hh | hh | hh | hh | hh | hh | hh | hh | hh | hh | hh | hh
    · exfalso
      omega
    · exfalso
      omega
    · exfalso
      omega
    · exfalso
      omega
    · exfalso
      omega
    · exfalso
      omega
    · exfalso
      omega
    · exfalso
      omega
    · exfalso
      omega
    · exfalso
      omega
    · exfalso
      omega
    · exfalso
      omega
    · exfalso
      omega
    · exfalso
      omega
    · exfalso
      omega
    · exfalso
      omega
    · exfalso
      omega
    · exfalso
      omega
    · exfalso
      omega
    · exfalso
      omega
    · exfalso
      omega
    · exfalso
      omega
    · exfalso
      omega
    · exfalso
      omega
    · exfalso
      omega
    · exfalso
      omega
    · exfalso
      omega
    · exfalso
      omega
    · exfalso
      omega
    · exfalso
      omega
    · exfalso
      omega
    · exfalso
      omega
    · exfalso
      omega
    · exfalso
      omega
    · exfalso
      omega
    · exfalso
      omega
    · exfalso
      omega
    · exfalso
      omega
    · exfalso
      omega
    · exfalso
      omega

theorem wrap_e5_11m1m1 (_a _b _c _d _x _y _z _w : Int) (_ha:0<_a) (_hab:_a<_b) (_hbc:_b<_c) (_hcd:_c<_d)
    (_hoa:_a%2=1) (_hob:_b%2=1) (_hoc:_c%2=1) (_hod:_d%2=1)
    (_hpos : 0<_x ∧ _x<_a ∧ 0<_y ∧ _y<_a ∧ 0<_z ∧ _z<_a ∧ 0<_w ∧ _w<_b)
    (_hne : _a≠_b ∧ _a≠_c ∧ _a≠_d ∧ _a≠_x ∧ _a≠_y ∧ _a≠_z ∧ _a≠_w ∧ _b≠_c ∧ _b≠_d ∧ _b≠_x ∧ _b≠_y ∧ _b≠_z ∧ _b≠_w ∧ _c≠_d ∧ _c≠_x ∧ _c≠_y ∧ _c≠_z ∧ _c≠_w ∧ _d≠_x ∧ _d≠_y ∧ _d≠_z ∧ _d≠_w ∧ _x≠_y ∧ _x≠_z ∧ _x≠_w ∧ _y≠_z ∧ _y≠_w ∧ _z≠_w)
    (_hbad : ¬Bad4 _a _b _c _d)
    (_hall : ∀ u v r s t : Int, u∈[_a,_b,_c,_d,_x,_y,_z,_w] → v∈[_a,_b,_c,_d,_x,_y,_z,_w] → r∈[_a,_b,_c,_d,_x,_y,_z,_w] → s∈[_a,_b,_c,_d,_x,_y,_z,_w] → t∈[_a,_b,_c,_d,_x,_y,_z,_w] → ¬Diss5 u v r s t)
    (_hx : _x = (1) * _a + (1) * _b + (-1) * _c) (_hy : _y = (1) * _a + (1) * _b + (-1) * _d) (_hz : _z = (-1) * _a + (-1) * _c + (1) * _d) (_hw : _w = (-1) * _b + (-1) * _c + (1) * _d) : False := by
  unfold Bad4 at _hbad
  refine e5_11m1m1 _a _b _c _d (by omega) (by omega) (by omega)

theorem wrap_e5_11m11 (_a _b _c _d _x _y _z _w : Int) (_ha:0<_a) (_hab:_a<_b) (_hbc:_b<_c) (_hcd:_c<_d)
    (_hoa:_a%2=1) (_hob:_b%2=1) (_hoc:_c%2=1) (_hod:_d%2=1)
    (_hpos : 0<_x ∧ _x<_a ∧ 0<_y ∧ _y<_a ∧ 0<_z ∧ _z<_a ∧ 0<_w ∧ _w<_b)
    (_hne : _a≠_b ∧ _a≠_c ∧ _a≠_d ∧ _a≠_x ∧ _a≠_y ∧ _a≠_z ∧ _a≠_w ∧ _b≠_c ∧ _b≠_d ∧ _b≠_x ∧ _b≠_y ∧ _b≠_z ∧ _b≠_w ∧ _c≠_d ∧ _c≠_x ∧ _c≠_y ∧ _c≠_z ∧ _c≠_w ∧ _d≠_x ∧ _d≠_y ∧ _d≠_z ∧ _d≠_w ∧ _x≠_y ∧ _x≠_z ∧ _x≠_w ∧ _y≠_z ∧ _y≠_w ∧ _z≠_w)
    (_hbad : ¬Bad4 _a _b _c _d)
    (_hall : ∀ u v r s t : Int, u∈[_a,_b,_c,_d,_x,_y,_z,_w] → v∈[_a,_b,_c,_d,_x,_y,_z,_w] → r∈[_a,_b,_c,_d,_x,_y,_z,_w] → s∈[_a,_b,_c,_d,_x,_y,_z,_w] → t∈[_a,_b,_c,_d,_x,_y,_z,_w] → ¬Diss5 u v r s t)
    (_hx : _x = (1) * _a + (1) * _b + (-1) * _c) (_hy : _y = (1) * _a + (1) * _b + (-1) * _d) (_hz : _z = (-1) * _a + (-1) * _c + (1) * _d) (_hw : _w = (1) * _b + (1) * _c + (-1) * _d) : False := by
  unfold Bad4 at _hbad
  refine e5_11m11 _a _b _c _d (by omega) (by omega) (by omega)

theorem wrap_e5_111m1 (_a _b _c _d _x _y _z _w : Int) (_ha:0<_a) (_hab:_a<_b) (_hbc:_b<_c) (_hcd:_c<_d)
    (_hoa:_a%2=1) (_hob:_b%2=1) (_hoc:_c%2=1) (_hod:_d%2=1)
    (_hpos : 0<_x ∧ _x<_a ∧ 0<_y ∧ _y<_a ∧ 0<_z ∧ _z<_a ∧ 0<_w ∧ _w<_b)
    (_hne : _a≠_b ∧ _a≠_c ∧ _a≠_d ∧ _a≠_x ∧ _a≠_y ∧ _a≠_z ∧ _a≠_w ∧ _b≠_c ∧ _b≠_d ∧ _b≠_x ∧ _b≠_y ∧ _b≠_z ∧ _b≠_w ∧ _c≠_d ∧ _c≠_x ∧ _c≠_y ∧ _c≠_z ∧ _c≠_w ∧ _d≠_x ∧ _d≠_y ∧ _d≠_z ∧ _d≠_w ∧ _x≠_y ∧ _x≠_z ∧ _x≠_w ∧ _y≠_z ∧ _y≠_w ∧ _z≠_w)
    (_hbad : ¬Bad4 _a _b _c _d)
    (_hall : ∀ u v r s t : Int, u∈[_a,_b,_c,_d,_x,_y,_z,_w] → v∈[_a,_b,_c,_d,_x,_y,_z,_w] → r∈[_a,_b,_c,_d,_x,_y,_z,_w] → s∈[_a,_b,_c,_d,_x,_y,_z,_w] → t∈[_a,_b,_c,_d,_x,_y,_z,_w] → ¬Diss5 u v r s t)
    (_hx : _x = (1) * _a + (1) * _b + (-1) * _c) (_hy : _y = (1) * _a + (1) * _b + (-1) * _d) (_hz : _z = (1) * _a + (1) * _c + (-1) * _d) (_hw : _w = (-1) * _b + (-1) * _c + (1) * _d) : False := by
  unfold Bad4 at _hbad
  refine e5_111m1 _a _b _c _d (by omega) (by omega) (by omega) (by omega)

theorem wrap_e5_1111 (_a _b _c _d _x _y _z _w : Int) (_ha:0<_a) (_hab:_a<_b) (_hbc:_b<_c) (_hcd:_c<_d)
    (_hoa:_a%2=1) (_hob:_b%2=1) (_hoc:_c%2=1) (_hod:_d%2=1)
    (_hpos : 0<_x ∧ _x<_a ∧ 0<_y ∧ _y<_a ∧ 0<_z ∧ _z<_a ∧ 0<_w ∧ _w<_b)
    (_hne : _a≠_b ∧ _a≠_c ∧ _a≠_d ∧ _a≠_x ∧ _a≠_y ∧ _a≠_z ∧ _a≠_w ∧ _b≠_c ∧ _b≠_d ∧ _b≠_x ∧ _b≠_y ∧ _b≠_z ∧ _b≠_w ∧ _c≠_d ∧ _c≠_x ∧ _c≠_y ∧ _c≠_z ∧ _c≠_w ∧ _d≠_x ∧ _d≠_y ∧ _d≠_z ∧ _d≠_w ∧ _x≠_y ∧ _x≠_z ∧ _x≠_w ∧ _y≠_z ∧ _y≠_w ∧ _z≠_w)
    (_hbad : ¬Bad4 _a _b _c _d)
    (_hall : ∀ u v r s t : Int, u∈[_a,_b,_c,_d,_x,_y,_z,_w] → v∈[_a,_b,_c,_d,_x,_y,_z,_w] → r∈[_a,_b,_c,_d,_x,_y,_z,_w] → s∈[_a,_b,_c,_d,_x,_y,_z,_w] → t∈[_a,_b,_c,_d,_x,_y,_z,_w] → ¬Diss5 u v r s t)
    (_hx : _x = (1) * _a + (1) * _b + (-1) * _c) (_hy : _y = (1) * _a + (1) * _b + (-1) * _d) (_hz : _z = (1) * _a + (1) * _c + (-1) * _d) (_hw : _w = (1) * _b + (1) * _c + (-1) * _d) : False := by
  unfold Bad4 at _hbad
  refine e5_1111 _a _b _c _d (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) ?_ ?_ ?_ ?_ ?_
  · have hh := any_bad5_of_not_diss _a _b _d _x _z (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (_hall _a _b _d _x _z (by simp) (by simp) (by simp) (by simp) (by simp))
    unfold AnyBad5 at hh
    rcases hh with hh | hh | hh | hh | hh | hh | hh | hh | hh | hh | hh | hh | hh | hh | hh | hh | hh | hh | hh | hh | hh | hh | hh | hh | hh | hh | hh | hh | hh | hh | hh | hh | hh | hh | hh | hh | hh | hh | hh | hh
    · exfalso
      omega
    · exfalso
      omega
    · exfalso
      omega
    · exfalso
      omega
    · exfalso
      omega
    · exfalso
      omega
    · exfalso
      omega
    · exfalso
      omega
    · exfalso
      omega
    · exfalso
      omega
    · exfalso
      omega
    · exfalso
      omega
    · exfalso
      omega
    · exfalso
      omega
    · exfalso
      omega
    · exfalso
      omega
    · exfalso
      omega
    · exact (Or.inl (by omega))
    · exfalso
      omega
    · exact (Or.inr (Or.inl (by omega)))
    · exfalso
      omega
    · exfalso
      omega
    · exfalso
      omega
    · exfalso
      omega
    · exfalso
      omega
    · exfalso
      omega
    · exfalso
      omega
    · exact (Or.inr (Or.inr (by omega)))
    · exfalso
      omega
    · exfalso
      omega
    · exfalso
      omega
    · exfalso
      omega
    · exfalso
      omega
    · exfalso
      omega
    · exfalso
      omega
    · exfalso
      omega
    · exfalso
      omega
    · exfalso
      omega
    · exfalso
      omega
    · exfalso
      omega
  · have hh := any_bad5_of_not_diss _a _c _d _x _w (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (_hall _a _c _d _x _w (by simp) (by simp) (by simp) (by simp) (by simp))
    unfold AnyBad5 at hh
    rcases hh with hh | hh | hh | hh | hh | hh | hh | hh | hh | hh | hh | hh | hh | hh | hh | hh | hh | hh | hh | hh | hh | hh | hh | hh | hh | hh | hh | hh | hh | hh | hh | hh | hh | hh | hh | hh | hh | hh | hh | hh
    · exfalso
      omega
    · exfalso
      omega
    · exfalso
      omega
    · exfalso
      omega
    · exfalso
      omega
    · exfalso
      omega
    · exfalso
      omega
    · exfalso
      omega
    · exfalso
      omega
    · exfalso
      omega
    · exact (Or.inl (by omega))
    · exfalso
      omega
    · exfalso
      omega
    · exfalso
      omega
    · exfalso
      omega
    · exfalso
      omega
    · exfalso
      omega
    · exfalso
      omega
    · exact (Or.inr (Or.inr (by omega)))
    · exfalso
      omega
    · exfalso
      omega
    · exfalso
      omega
    · exfalso
      omega
    · exfalso
      omega
    · exfalso
      omega
    · exfalso
      omega
    · exfalso
      omega
    · exfalso
      omega
    · exfalso
      omega
    · exfalso
      omega
    · exfalso
      omega
    · exfalso
      omega
    · exfalso
      omega
    · exact (Or.inr (Or.inl (by omega)))
    · exfalso
      omega
    · exfalso
      omega
    · exfalso
      omega
    · exfalso
      omega
    · exfalso
      omega
    · exfalso
      omega
  · have hh := any_bad5_of_not_diss _a _c _x _z _w (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (_hall _a _c _x _z _w (by simp) (by simp) (by simp) (by simp) (by simp))
    unfold AnyBad5 at hh
    rcases hh with hh | hh | hh | hh | hh | hh | hh | hh | hh | hh | hh | hh | hh | hh | hh | hh | hh | hh | hh | hh | hh | hh | hh | hh | hh | hh | hh | hh | hh | hh | hh | hh | hh | hh | hh | hh | hh | hh | hh | hh
    · exfalso
      omega
    · exfalso
      omega
    · exact (Or.inr (Or.inr (Or.inl (by omega))))
    · exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (by omega))))))
    · exfalso
      omega
    · exfalso
      omega
    · exfalso
      omega
    · exfalso
      omega
    · exfalso
      omega
    · exfalso
      omega
    · exact (Or.inr (Or.inr (Or.inr (Or.inl (by omega)))))
    · exfalso
      omega
    · exfalso
      omega
    · exfalso
      omega
    · exfalso
      omega
    · exfalso
      omega
    · exfalso
      omega
    · exfalso
      omega
    · exfalso
      omega
    · exfalso
      omega
    · exfalso
      omega
    · exfalso
      omega
    · exfalso
      omega
    · exfalso
      omega
    · exfalso
      omega
    · exfalso
      omega
    · exact (Or.inl (by omega))
    · exfalso
      omega
    · exact (Or.inr (Or.inl (by omega)))
    · exfalso
      omega
    · exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by omega))))))
    · exfalso
      omega
    · exfalso
      omega
    · exfalso
      omega
    · exfalso
      omega
    · exfalso
      omega
    · exfalso
      omega
    · exfalso
      omega
    · exfalso
      omega
    · exfalso
      omega
  · have hh := any_bad5_of_not_diss _b _c _d _x _z (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (_hall _b _c _d _x _z (by simp) (by simp) (by simp) (by simp) (by simp))
    unfold AnyBad5 at hh
    rcases hh with hh | hh | hh | hh | hh | hh | hh | hh | hh | hh | hh | hh | hh | hh | hh | hh | hh | hh | hh | hh | hh | hh | hh | hh | hh | hh | hh | hh | hh | hh | hh | hh | hh | hh | hh | hh | hh | hh | hh | hh
    · exfalso
      omega
    · exfalso
      omega
    · exfalso
      omega
    · exfalso
      omega
    · exfalso
      omega
    · exfalso
      omega
    · exfalso
      omega
    · exfalso
      omega
    · exfalso
      omega
    · exfalso
      omega
    · exfalso
      omega
    · exfalso
      omega
    · exfalso
      omega
    · exfalso
      omega
    · exfalso
      omega
    · exfalso
      omega
    · exfalso
      omega
    · exfalso
      omega
    · exact (Or.inr (by omega))
    · exfalso
      omega
    · exfalso
      omega
    · exfalso
      omega
    · exfalso
      omega
    · exfalso
      omega
    · exfalso
      omega
    · exfalso
      omega
    · exfalso
      omega
    · exfalso
      omega
    · exfalso
      omega
    · exfalso
      omega
    · exfalso
      omega
    · exfalso
      omega
    · exfalso
      omega
    · exact (Or.inl (by omega))
    · exfalso
      omega
    · exfalso
      omega
    · exfalso
      omega
    · exfalso
      omega
    · exfalso
      omega
    · exfalso
      omega
  · have hh := any_bad5_of_not_diss _c _x _y _z _w (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (_hall _c _x _y _z _w (by simp) (by simp) (by simp) (by simp) (by simp))
    unfold AnyBad5 at hh
    rcases hh with hh | hh | hh | hh | hh | hh | hh | hh | hh | hh | hh | hh | hh | hh | hh | hh | hh | hh | hh | hh | hh | hh | hh | hh | hh | hh | hh | hh | hh | hh | hh | hh | hh | hh | hh | hh | hh | hh | hh | hh
    · exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (by omega))))))
    · exfalso
      omega
    · exfalso
      omega
    · exfalso
      omega
    · exfalso
      omega
    · exfalso
      omega
    · exfalso
      omega
    · exfalso
      omega
    · exact (Or.inr (Or.inr (Or.inr (Or.inl (by omega)))))
    · exfalso
      omega
    · exfalso
      omega
    · exfalso
      omega
    · exfalso
      omega
    · exfalso
      omega
    · exfalso
      omega
    · exfalso
      omega
    · exfalso
      omega
    · exfalso
      omega
    · exfalso
      omega
    · exfalso
      omega
    · exfalso
      omega
    · exfalso
      omega
    · exfalso
      omega
    · exfalso
      omega
    · exact (Or.inr (Or.inr (Or.inl (by omega))))
    · exfalso
      omega
    · exfalso
      omega
    · exfalso
      omega
    · exfalso
      omega
    · exfalso
      omega
    · exfalso
      omega
    · exfalso
      omega
    · exact (Or.inr (Or.inl (by omega)))
    · exfalso
      omega
    · exfalso
      omega
    · exfalso
      omega
    · exact (Or.inl (by omega))
    · exfalso
      omega
    · exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by omega))))))
    · exfalso
      omega
theorem envelope8_impossible (_a _b _c _d _x _y _z _w : Int) (_ha:0<_a) (_hab:_a<_b) (_hbc:_b<_c) (_hcd:_c<_d)
    (_hoa:_a%2=1) (_hob:_b%2=1) (_hoc:_c%2=1) (_hod:_d%2=1)
    (_hpos : 0<_x ∧ _x<_a ∧ 0<_y ∧ _y<_a ∧ 0<_z ∧ _z<_a ∧ 0<_w ∧ _w<_b)
    (_hne : _a≠_b ∧ _a≠_c ∧ _a≠_d ∧ _a≠_x ∧ _a≠_y ∧ _a≠_z ∧ _a≠_w ∧ _b≠_c ∧ _b≠_d ∧ _b≠_x ∧ _b≠_y ∧ _b≠_z ∧ _b≠_w ∧ _c≠_d ∧ _c≠_x ∧ _c≠_y ∧ _c≠_z ∧ _c≠_w ∧ _d≠_x ∧ _d≠_y ∧ _d≠_z ∧ _d≠_w ∧ _x≠_y ∧ _x≠_z ∧ _x≠_w ∧ _y≠_z ∧ _y≠_w ∧ _z≠_w)
    (_hbad : ¬Bad4 _a _b _c _d)
    (_hall : ∀ u v r s t : Int, u∈[_a,_b,_c,_d,_x,_y,_z,_w] → v∈[_a,_b,_c,_d,_x,_y,_z,_w] → r∈[_a,_b,_c,_d,_x,_y,_z,_w] → s∈[_a,_b,_c,_d,_x,_y,_z,_w] → t∈[_a,_b,_c,_d,_x,_y,_z,_w] → ¬Diss5 u v r s t)
    (_hx : _x=cand _a _b _c) (_hy : _y=cand _a _b _d) (_hz : _z=cand _a _c _d) (_hw : _w=cand _b _c _d) : False := by
  by_cases h0 : _a+_b≤_c
  ·
    by_cases h1 : _a+_b≤_d
    ·
      by_cases h2 : _a+_c≤_d
      ·
        by_cases h3 : _b+_c≤_d
        ·
          exact wrap_e5_m1m1m1m1 _a _b _c _d _x _y _z _w _ha _hab _hbc _hcd _hoa _hob _hoc _hod _hpos _hne _hbad _hall (by simp [cand,h0] at _hx; omega) (by simp [cand,h1] at _hy; omega) (by simp [cand,h2] at _hz; omega) (by simp [cand,h3] at _hw; omega)
        ·
          exact wrap_e5_m1m1m11 _a _b _c _d _x _y _z _w _ha _hab _hbc _hcd _hoa _hob _hoc _hod _hpos _hne _hbad _hall (by simp [cand,h0] at _hx; omega) (by simp [cand,h1] at _hy; omega) (by simp [cand,h2] at _hz; omega) (by simp [cand,h3] at _hw; omega)
      ·
        by_cases h3 : _b+_c≤_d
        ·
          exact wrap_e5_m1m11m1 _a _b _c _d _x _y _z _w _ha _hab _hbc _hcd _hoa _hob _hoc _hod _hpos _hne _hbad _hall (by simp [cand,h0] at _hx; omega) (by simp [cand,h1] at _hy; omega) (by simp [cand,h2] at _hz; omega) (by simp [cand,h3] at _hw; omega)
        ·
          exact wrap_e5_m1m111 _a _b _c _d _x _y _z _w _ha _hab _hbc _hcd _hoa _hob _hoc _hod _hpos _hne _hbad _hall (by simp [cand,h0] at _hx; omega) (by simp [cand,h1] at _hy; omega) (by simp [cand,h2] at _hz; omega) (by simp [cand,h3] at _hw; omega)
    ·
      by_cases h2 : _a+_c≤_d
      ·
        by_cases h3 : _b+_c≤_d
        ·
          exact wrap_e5_m11m1m1 _a _b _c _d _x _y _z _w _ha _hab _hbc _hcd _hoa _hob _hoc _hod _hpos _hne _hbad _hall (by simp [cand,h0] at _hx; omega) (by simp [cand,h1] at _hy; omega) (by simp [cand,h2] at _hz; omega) (by simp [cand,h3] at _hw; omega)
        ·
          exact wrap_e5_m11m11 _a _b _c _d _x _y _z _w _ha _hab _hbc _hcd _hoa _hob _hoc _hod _hpos _hne _hbad _hall (by simp [cand,h0] at _hx; omega) (by simp [cand,h1] at _hy; omega) (by simp [cand,h2] at _hz; omega) (by simp [cand,h3] at _hw; omega)
      ·
        by_cases h3 : _b+_c≤_d
        ·
          exact wrap_e5_m111m1 _a _b _c _d _x _y _z _w _ha _hab _hbc _hcd _hoa _hob _hoc _hod _hpos _hne _hbad _hall (by simp [cand,h0] at _hx; omega) (by simp [cand,h1] at _hy; omega) (by simp [cand,h2] at _hz; omega) (by simp [cand,h3] at _hw; omega)
        ·
          exact wrap_e5_m1111 _a _b _c _d _x _y _z _w _ha _hab _hbc _hcd _hoa _hob _hoc _hod _hpos _hne _hbad _hall (by simp [cand,h0] at _hx; omega) (by simp [cand,h1] at _hy; omega) (by simp [cand,h2] at _hz; omega) (by simp [cand,h3] at _hw; omega)
  ·
    by_cases h1 : _a+_b≤_d
    ·
      by_cases h2 : _a+_c≤_d
      ·
        by_cases h3 : _b+_c≤_d
        ·
          exact wrap_e5_1m1m1m1 _a _b _c _d _x _y _z _w _ha _hab _hbc _hcd _hoa _hob _hoc _hod _hpos _hne _hbad _hall (by simp [cand,h0] at _hx; omega) (by simp [cand,h1] at _hy; omega) (by simp [cand,h2] at _hz; omega) (by simp [cand,h3] at _hw; omega)
        ·
          exact wrap_e5_1m1m11 _a _b _c _d _x _y _z _w _ha _hab _hbc _hcd _hoa _hob _hoc _hod _hpos _hne _hbad _hall (by simp [cand,h0] at _hx; omega) (by simp [cand,h1] at _hy; omega) (by simp [cand,h2] at _hz; omega) (by simp [cand,h3] at _hw; omega)
      ·
        by_cases h3 : _b+_c≤_d
        ·
          exact wrap_e5_1m11m1 _a _b _c _d _x _y _z _w _ha _hab _hbc _hcd _hoa _hob _hoc _hod _hpos _hne _hbad _hall (by simp [cand,h0] at _hx; omega) (by simp [cand,h1] at _hy; omega) (by simp [cand,h2] at _hz; omega) (by simp [cand,h3] at _hw; omega)
        ·
          exact wrap_e5_1m111 _a _b _c _d _x _y _z _w _ha _hab _hbc _hcd _hoa _hob _hoc _hod _hpos _hne _hbad _hall (by simp [cand,h0] at _hx; omega) (by simp [cand,h1] at _hy; omega) (by simp [cand,h2] at _hz; omega) (by simp [cand,h3] at _hw; omega)
    ·
      by_cases h2 : _a+_c≤_d
      ·
        by_cases h3 : _b+_c≤_d
        ·
          exact wrap_e5_11m1m1 _a _b _c _d _x _y _z _w _ha _hab _hbc _hcd _hoa _hob _hoc _hod _hpos _hne _hbad _hall (by simp [cand,h0] at _hx; omega) (by simp [cand,h1] at _hy; omega) (by simp [cand,h2] at _hz; omega) (by simp [cand,h3] at _hw; omega)
        ·
          exact wrap_e5_11m11 _a _b _c _d _x _y _z _w _ha _hab _hbc _hcd _hoa _hob _hoc _hod _hpos _hne _hbad _hall (by simp [cand,h0] at _hx; omega) (by simp [cand,h1] at _hy; omega) (by simp [cand,h2] at _hz; omega) (by simp [cand,h3] at _hw; omega)
      ·
        by_cases h3 : _b+_c≤_d
        ·
          exact wrap_e5_111m1 _a _b _c _d _x _y _z _w _ha _hab _hbc _hcd _hoa _hob _hoc _hod _hpos _hne _hbad _hall (by simp [cand,h0] at _hx; omega) (by simp [cand,h1] at _hy; omega) (by simp [cand,h2] at _hz; omega) (by simp [cand,h3] at _hw; omega)
        ·
          exact wrap_e5_1111 _a _b _c _d _x _y _z _w _ha _hab _hbc _hcd _hoa _hob _hoc _hod _hpos _hne _hbad _hall (by simp [cand,h0] at _hx; omega) (by simp [cand,h1] at _hy; omega) (by simp [cand,h2] at _hz; omega) (by simp [cand,h3] at _hw; omega)

theorem four_cover (t1 t2 t3 t4 C1 C2 C3 C4 : Int)
    (_h12 : t1<t2) (_h23:t2<t3) (_h34:t3<t4)
    (_h1 : t1=C1 ∨ t1=C2 ∨ t1=C3 ∨ t1=C4)
    (_h2 : t2=C1 ∨ t2=C2 ∨ t2=C3 ∨ t2=C4)
    (_h3 : t3=C1 ∨ t3=C2 ∨ t3=C3 ∨ t3=C4)
    (_h4 : t4=C1 ∨ t4=C2 ∨ t4=C3 ∨ t4=C4)
    : (C1=t1 ∨ C1=t2 ∨ C1=t3 ∨ C1=t4) ∧ (C2=t1 ∨ C2=t2 ∨ C2=t3 ∨ C2=t4) ∧ (C3=t1 ∨ C3=t2 ∨ C3=t3 ∨ C3=t4) ∧ (C4=t1 ∨ C4=t2 ∨ C4=t3 ∨ C4=t4) ∧ C1≠C2 ∧ C1≠C3 ∧ C1≠C4 ∧ C2≠C3 ∧ C2≠C4 ∧ C3≠C4 := by
  rcases _h1 with h|h|h|h <;> rcases _h2 with h'|h'|h'|h' <;> omega

theorem odd8_arith_bad4 (_x1 _x2 _x3 _x4 _a _b _c _d : Int) (_hp:0<_x1) (_h1:_x1<_x2) (_h2:_x2<_x3) (_h3:_x3<_x4) (_h4:_x4<_a) (_h5:_a<_b) (_h6:_b<_c) (_h7:_c<_d) (_hox1:_x1%2=1) (_hox2:_x2%2=1) (_hox3:_x3%2=1) (_hox4:_x4%2=1) (_hoa:_a%2=1) (_hob:_b%2=1) (_hoc:_c%2=1) (_hod:_d%2=1) (_hall : ∀ p q r s t : Int, p∈[_x1,_x2,_x3,_x4,_a,_b,_c,_d] → q∈[_x1,_x2,_x3,_x4,_a,_b,_c,_d] → r∈[_x1,_x2,_x3,_x4,_a,_b,_c,_d] → s∈[_x1,_x2,_x3,_x4,_a,_b,_c,_d] → t∈[_x1,_x2,_x3,_x4,_a,_b,_c,_d] → ¬Diss5 p q r s t) (hB : Bad4 _a _b _c _d) : False := by
  have bad : ∀ p q r s t : Int, p∈[_x1,_x2,_x3,_x4,_a,_b,_c,_d] → q∈[_x1,_x2,_x3,_x4,_a,_b,_c,_d] → r∈[_x1,_x2,_x3,_x4,_a,_b,_c,_d] → s∈[_x1,_x2,_x3,_x4,_a,_b,_c,_d] → t∈[_x1,_x2,_x3,_x4,_a,_b,_c,_d] → p<q → q<r → r<s → s<t → Bad5 p q r s t := by
    intro p q r s t mp mq mr ms mt hpq hqr hrs hst
    have hp' : 0<p := by have hmp := mp; simp at hmp; omega
    have hq' : 0<q := Int.lt_trans hp' hpq
    have hr' : 0<r := Int.lt_trans hq' hqr
    have hs' : 0<s := Int.lt_trans hr' hrs
    have ht' : 0<t := Int.lt_trans hs' hst
    have ho' : ∀ x : Int, x∈[_x1,_x2,_x3,_x4,_a,_b,_c,_d] → x%2=1 := by intro x hx; simp at hx; omega
    exact sorted_bad5_of_any p q r s t hp' hpq hqr hrs hst
      (any_bad5_of_not_diss p q r s t hp' hq' hr' hs' ht' (ho' p mp) (ho' q mq) (ho' r mr) (ho' s ms) (ho' t mt) (by omega) (_hall p q r s t mp mq mr ms mt))
  have hNB : ¬Bad4 _x4 _b _c _d := by unfold Bad4 at hB ⊢; omega
  have hP : 0<_x4 := by omega
  let C1 := cand _x4 _b _c
  let C2 := cand _x4 _b _d
  let C3 := cand _x4 _c _d
  let C4 := cand _b _c _d
  have r4 : _a=C4 := cand_of_bad4 _a _b _c _d (by omega) hB
  have r1 : _x1=C1 ∨ _x1=C2 ∨ _x1=C3 ∨ _x1=C4 := repr_of_bad5 _x1 _x4 _b _c _d (by omega) (bad _x1 _x4 _b _c _d (by simp) (by simp) (by simp) (by simp) (by simp) (by omega) (by omega) (by omega) (by omega)) hNB
  have r2 : _x2=C1 ∨ _x2=C2 ∨ _x2=C3 ∨ _x2=C4 := repr_of_bad5 _x2 _x4 _b _c _d (by omega) (bad _x2 _x4 _b _c _d (by simp) (by simp) (by simp) (by simp) (by simp) (by omega) (by omega) (by omega) (by omega)) hNB
  have r3 : _x3=C1 ∨ _x3=C2 ∨ _x3=C3 ∨ _x3=C4 := repr_of_bad5 _x3 _x4 _b _c _d (by omega) (bad _x3 _x4 _b _c _d (by simp) (by simp) (by simp) (by simp) (by simp) (by omega) (by omega) (by omega) (by omega)) hNB
  obtain ⟨m1,m2,m3,m4,hne⟩ := four_cover _x1 _x2 _x3 _a C1 C2 C3 C4 (by omega) (by omega) (by omega) r1 r2 r3 (Or.inr (Or.inr (Or.inr r4)))
  have hpC : 0<C1 ∧ C1<_x4 ∧ 0<C2 ∧ C2<_x4 ∧ 0<C3 ∧ C3<_x4 ∧ 0<C4 ∧ C4<_b := by omega
  have hnC : _x4≠_b ∧ _x4≠_c ∧ _x4≠_d ∧ _x4≠C1 ∧ _x4≠C2 ∧ _x4≠C3 ∧ _x4≠C4 ∧ _b≠_c ∧ _b≠_d ∧ _b≠C1 ∧ _b≠C2 ∧ _b≠C3 ∧ _b≠C4 ∧ _c≠_d ∧ _c≠C1 ∧ _c≠C2 ∧ _c≠C3 ∧ _c≠C4 ∧ _d≠C1 ∧ _d≠C2 ∧ _d≠C3 ∧ _d≠C4 ∧ C1≠C2 ∧ C1≠C3 ∧ C1≠C4 ∧ C2≠C3 ∧ C2≠C4 ∧ C3≠C4 := by omega
  have hm : ∀ x : Int, x∈[_x4,_b,_c,_d,C1,C2,C3,C4] → x∈[_x1,_x2,_x3,_x4,_a,_b,_c,_d] := by
    intro x hx
    simp at hx
    rcases hx with h|h|h|h|h|h|h|h
    · rw [h]; simp
    · rw [h]; simp
    · rw [h]; simp
    · rw [h]; simp
    · rcases m1 with m|m|m|m <;> rw [h,m] <;> simp
    · rcases m2 with m|m|m|m <;> rw [h,m] <;> simp
    · rcases m3 with m|m|m|m <;> rw [h,m] <;> simp
    · rcases m4 with m|m|m|m <;> rw [h,m] <;> simp
  exact envelope8_impossible _x4 _b _c _d C1 C2 C3 C4 hP (Int.lt_trans _h4 _h5) _h6 _h7 _hox4 _hob _hoc _hod hpC hnC hNB (fun p q r s t mp mq mr ms mt => _hall p q r s t (hm p mp) (hm q mq) (hm r mr) (hm s ms) (hm t mt)) rfl rfl rfl rfl

theorem odd8_arith_good4 (_x1 _x2 _x3 _x4 _a _b _c _d : Int) (_hp:0<_x1) (_h1:_x1<_x2) (_h2:_x2<_x3) (_h3:_x3<_x4) (_h4:_x4<_a) (_h5:_a<_b) (_h6:_b<_c) (_h7:_c<_d) (_hox1:_x1%2=1) (_hox2:_x2%2=1) (_hox3:_x3%2=1) (_hox4:_x4%2=1) (_hoa:_a%2=1) (_hob:_b%2=1) (_hoc:_c%2=1) (_hod:_d%2=1) (_hall : ∀ p q r s t : Int, p∈[_x1,_x2,_x3,_x4,_a,_b,_c,_d] → q∈[_x1,_x2,_x3,_x4,_a,_b,_c,_d] → r∈[_x1,_x2,_x3,_x4,_a,_b,_c,_d] → s∈[_x1,_x2,_x3,_x4,_a,_b,_c,_d] → t∈[_x1,_x2,_x3,_x4,_a,_b,_c,_d] → ¬Diss5 p q r s t) (hB : ¬Bad4 _a _b _c _d) : False := by
  have bad : ∀ p q r s t : Int, p∈[_x1,_x2,_x3,_x4,_a,_b,_c,_d] → q∈[_x1,_x2,_x3,_x4,_a,_b,_c,_d] → r∈[_x1,_x2,_x3,_x4,_a,_b,_c,_d] → s∈[_x1,_x2,_x3,_x4,_a,_b,_c,_d] → t∈[_x1,_x2,_x3,_x4,_a,_b,_c,_d] → p<q → q<r → r<s → s<t → Bad5 p q r s t := by
    intro p q r s t mp mq mr ms mt hpq hqr hrs hst
    have hp' : 0<p := by have hmp := mp; simp at hmp; omega
    have hq' : 0<q := Int.lt_trans hp' hpq
    have hr' : 0<r := Int.lt_trans hq' hqr
    have hs' : 0<s := Int.lt_trans hr' hrs
    have ht' : 0<t := Int.lt_trans hs' hst
    have ho' : ∀ x : Int, x∈[_x1,_x2,_x3,_x4,_a,_b,_c,_d] → x%2=1 := by intro x hx; simp at hx; omega
    exact sorted_bad5_of_any p q r s t hp' hpq hqr hrs hst
      (any_bad5_of_not_diss p q r s t hp' hq' hr' hs' ht' (ho' p mp) (ho' q mq) (ho' r mr) (ho' s ms) (ho' t mt) (by omega) (_hall p q r s t mp mq mr ms mt))
  have hNB : ¬Bad4 _a _b _c _d := by exact hB
  have hP : 0<_a := by omega
  let C1 := cand _a _b _c
  let C2 := cand _a _b _d
  let C3 := cand _a _c _d
  let C4 := cand _b _c _d
  have r1 : _x1=C1 ∨ _x1=C2 ∨ _x1=C3 ∨ _x1=C4 := repr_of_bad5 _x1 _a _b _c _d (by omega) (bad _x1 _a _b _c _d (by simp) (by simp) (by simp) (by simp) (by simp) (by omega) (by omega) (by omega) (by omega)) hNB
  have r2 : _x2=C1 ∨ _x2=C2 ∨ _x2=C3 ∨ _x2=C4 := repr_of_bad5 _x2 _a _b _c _d (by omega) (bad _x2 _a _b _c _d (by simp) (by simp) (by simp) (by simp) (by simp) (by omega) (by omega) (by omega) (by omega)) hNB
  have r3 : _x3=C1 ∨ _x3=C2 ∨ _x3=C3 ∨ _x3=C4 := repr_of_bad5 _x3 _a _b _c _d (by omega) (bad _x3 _a _b _c _d (by simp) (by simp) (by simp) (by simp) (by simp) (by omega) (by omega) (by omega) (by omega)) hNB
  have r4 : _x4=C1 ∨ _x4=C2 ∨ _x4=C3 ∨ _x4=C4 := repr_of_bad5 _x4 _a _b _c _d (by omega) (bad _x4 _a _b _c _d (by simp) (by simp) (by simp) (by simp) (by simp) (by omega) (by omega) (by omega) (by omega)) hNB
  obtain ⟨m1,m2,m3,m4,hne⟩ := four_cover _x1 _x2 _x3 _x4 C1 C2 C3 C4 (by omega) (by omega) (by omega) r1 r2 r3 r4
  have hpC : 0<C1 ∧ C1<_a ∧ 0<C2 ∧ C2<_a ∧ 0<C3 ∧ C3<_a ∧ 0<C4 ∧ C4<_b := by omega
  have hnC : _a≠_b ∧ _a≠_c ∧ _a≠_d ∧ _a≠C1 ∧ _a≠C2 ∧ _a≠C3 ∧ _a≠C4 ∧ _b≠_c ∧ _b≠_d ∧ _b≠C1 ∧ _b≠C2 ∧ _b≠C3 ∧ _b≠C4 ∧ _c≠_d ∧ _c≠C1 ∧ _c≠C2 ∧ _c≠C3 ∧ _c≠C4 ∧ _d≠C1 ∧ _d≠C2 ∧ _d≠C3 ∧ _d≠C4 ∧ C1≠C2 ∧ C1≠C3 ∧ C1≠C4 ∧ C2≠C3 ∧ C2≠C4 ∧ C3≠C4 := by omega
  have hm : ∀ x : Int, x∈[_a,_b,_c,_d,C1,C2,C3,C4] → x∈[_x1,_x2,_x3,_x4,_a,_b,_c,_d] := by
    intro x hx
    simp at hx
    rcases hx with h|h|h|h|h|h|h|h
    · rw [h]; simp
    · rw [h]; simp
    · rw [h]; simp
    · rw [h]; simp
    · rcases m1 with m|m|m|m <;> rw [h,m] <;> simp
    · rcases m2 with m|m|m|m <;> rw [h,m] <;> simp
    · rcases m3 with m|m|m|m <;> rw [h,m] <;> simp
    · rcases m4 with m|m|m|m <;> rw [h,m] <;> simp
  exact envelope8_impossible _a _b _c _d C1 C2 C3 C4 hP _h5 _h6 _h7 _hoa _hob _hoc _hod hpC hnC hNB (fun p q r s t mp mq mr ms mt => _hall p q r s t (hm p mp) (hm q mq) (hm r mr) (hm s ms) (hm t mt)) rfl rfl rfl rfl


theorem odd8_arith (_x1 _x2 _x3 _x4 _a _b _c _d : Int) (_hp:0<_x1) (_h1:_x1<_x2) (_h2:_x2<_x3) (_h3:_x3<_x4) (_h4:_x4<_a) (_h5:_a<_b) (_h6:_b<_c) (_h7:_c<_d) (_hox1:_x1%2=1) (_hox2:_x2%2=1) (_hox3:_x3%2=1) (_hox4:_x4%2=1) (_hoa:_a%2=1) (_hob:_b%2=1) (_hoc:_c%2=1) (_hod:_d%2=1) (_hall : ∀ p q r s t : Int, p∈[_x1,_x2,_x3,_x4,_a,_b,_c,_d] → q∈[_x1,_x2,_x3,_x4,_a,_b,_c,_d] → r∈[_x1,_x2,_x3,_x4,_a,_b,_c,_d] → s∈[_x1,_x2,_x3,_x4,_a,_b,_c,_d] → t∈[_x1,_x2,_x3,_x4,_a,_b,_c,_d] → ¬Diss5 p q r s t) : False := by
  by_cases hB : Bad4 _a _b _c _d
  · exact odd8_arith_bad4 _x1 _x2 _x3 _x4 _a _b _c _d _hp _h1 _h2 _h3 _h4 _h5 _h6 _h7 _hox1 _hox2 _hox3 _hox4 _hoa _hob _hoc _hod _hall hB
  · exact odd8_arith_good4 _x1 _x2 _x3 _x4 _a _b _c _d _hp _h1 _h2 _h3 _h4 _h5 _h6 _h7 _hox1 _hox2 _hox3 _hox4 _hoa _hob _hoc _hod _hall hB

theorem odd8_has5 (_x1 _x2 _x3 _x4 _a _b _c _d : Int) (_hp:0<_x1) (_h1:_x1<_x2) (_h2:_x2<_x3) (_h3:_x3<_x4) (_h4:_x4<_a) (_h5:_a<_b) (_h6:_b<_c) (_h7:_c<_d) (_hox1:_x1%2=1) (_hox2:_x2%2=1) (_hox3:_x3%2=1) (_hox4:_x4%2=1) (_hoa:_a%2=1) (_hob:_b%2=1) (_hoc:_c%2=1) (_hod:_d%2=1) : HasDiss5 [_x1,_x2,_x3,_x4,_a,_b,_c,_d] := by
  by_cases h : HasDiss5 [_x1,_x2,_x3,_x4,_a,_b,_c,_d]
  · exact h
  · exfalso
    exact odd8_arith _x1 _x2 _x3 _x4 _a _b _c _d _hp _h1 _h2 _h3 _h4 _h5 _h6 _h7 _hox1 _hox2 _hox3 _hox4 _hoa _hob _hoc _hod (fun p q r s t mp mq mr ms mt hd => h ⟨p,q,r,s,t,mp,mq,mr,ms,mt,hd⟩)

theorem positive_odd8_dissociated5 (xs : List Int) (hs : xs.Pairwise (fun x y => x<y)) (hp : ∀ x∈xs, 0<x) (ho : ∀ x∈xs, x%2=1) (hn : 8≤xs.length) :
    ∃ a b c d e : Int, a∈xs ∧ b∈xs ∧ c∈xs ∧ d∈xs ∧ e∈xs ∧
      (∀ k1 k2 k3 k4 k5 : Int, (k1=-1 ∨ k1=0 ∨ k1=1) → (k2=-1 ∨ k2=0 ∨ k2=1) → (k3=-1 ∨ k3=0 ∨ k3=1) → (k4=-1 ∨ k4=0 ∨ k4=1) → (k5=-1 ∨ k5=0 ∨ k5=1) → k1*a+k2*b+k3*c+k4*d+k5*e=0 → k1=0 ∧ k2=0 ∧ k3=0 ∧ k4=0 ∧ k5=0) := by
  cases xs with
  | nil => simp at hn
  | cons z1 rest =>
    cases rest with
    | nil => simp at hn
    | cons z2 rest =>
      cases rest with
      | nil => simp at hn
      | cons z3 rest =>
        cases rest with
        | nil => simp at hn
        | cons z4 rest =>
          cases rest with
          | nil => simp at hn
          | cons z5 rest =>
            cases rest with
            | nil => simp at hn
            | cons z6 rest =>
              cases rest with
              | nil => simp at hn
              | cons z7 rest =>
                cases rest with
                | nil => simp at hn
                | cons z8 rest =>
                  have hlt1 : z1<z2 := (List.pairwise_cons.mp hs).1 _ (by simp)
                  have hs1 := (List.pairwise_cons.mp hs).2
                  have hlt2 : z2<z3 := (List.pairwise_cons.mp hs1).1 _ (by simp)
                  have hs2 := (List.pairwise_cons.mp hs1).2
                  have hlt3 : z3<z4 := (List.pairwise_cons.mp hs2).1 _ (by simp)
                  have hs3 := (List.pairwise_cons.mp hs2).2
                  have hlt4 : z4<z5 := (List.pairwise_cons.mp hs3).1 _ (by simp)
                  have hs4 := (List.pairwise_cons.mp hs3).2
                  have hlt5 : z5<z6 := (List.pairwise_cons.mp hs4).1 _ (by simp)
                  have hs5 := (List.pairwise_cons.mp hs4).2
                  have hlt6 : z6<z7 := (List.pairwise_cons.mp hs5).1 _ (by simp)
                  have hs6 := (List.pairwise_cons.mp hs5).2
                  have hlt7 : z7<z8 := (List.pairwise_cons.mp hs6).1 _ (by simp)
                  have hs7 := (List.pairwise_cons.mp hs6).2
                  rcases odd8_has5 z1 z2 z3 z4 z5 z6 z7 z8 (hp _ (by simp)) hlt1 hlt2 hlt3 hlt4 hlt5 hlt6 hlt7  (ho _ (by simp)) (ho _ (by simp)) (ho _ (by simp)) (ho _ (by simp)) (ho _ (by simp)) (ho _ (by simp)) (ho _ (by simp)) (ho _ (by simp)) with ⟨p,q,r,s,t,mp,mq,mr,ms,mt,hd⟩
                  exact ⟨p,q,r,s,t,List.mem_append_left rest mp,List.mem_append_left rest mq,List.mem_append_left rest mr,List.mem_append_left rest ms,List.mem_append_left rest mt,hd⟩

end E963Integer


theorem list_upper_bound (f : ℝ → ℝ) (xs : List ℝ) :
    ∃ C : ℝ, 0≤C ∧ ∀ x∈xs, f x≤C := by
  induction xs with
  | nil => exact ⟨0, le_rfl, by simp⟩
  | cons a xs ih =>
    obtain ⟨C,hC,h⟩ := ih
    refine ⟨max C (f a), le_trans hC (le_max_left _ _), ?_⟩
    intro x hx
    rcases List.mem_cons.mp hx with hx | hx
    · subst x
      exact le_max_right _ _
    · exact le_trans (h x hx) (le_max_left _ _)

theorem list_positive_margin (xs : List ℝ) (hp : ∀ x∈xs, 0<x) :
    ∃ m : ℝ, 0<m ∧ ∀ x∈xs, m≤x := by
  induction xs with
  | nil => exact ⟨1, by norm_num, by simp⟩
  | cons a xs ih =>
    have ha := hp a (by simp)
    obtain ⟨m,hm,h⟩ := ih (fun x hx => hp x (by simp [hx]))
    refine ⟨min m a, lt_min hm ha, ?_⟩
    intro x hx
    rcases List.mem_cons.mp hx with hx | hx
    · subst x
      exact min_le_right _ _
    · exact le_trans (min_le_left _ _) (h x hx)

theorem positive_rational_linear_map (xs : List ℝ) (hp : ∀ x∈xs, 0<x) :
    ∃ f : ℝ →ₗ[ℚ] ℚ, ∀ x∈xs, 0<f x := by
  classical
  let b := Module.Basis.ofVectorSpace ℚ ℝ
  let Cx : ℝ → ℝ := fun x => (b.repr x).support.sum (fun i => |((b.repr x i : ℚ) : ℝ)|)
  obtain ⟨C,hC,hCx⟩ := list_upper_bound Cx xs
  obtain ⟨m,hm,hmin⟩ := list_positive_margin xs hp
  let δ := m/(C+1)
  have hδ : 0<δ := div_pos hm (by linarith)
  have hδeq : δ*(C+1)=m := by
    dsimp [δ]
    exact div_mul_cancel₀ m (by linarith)
  have hδC : C*δ < m := by nlinarith
  have hrat : ∀ i : Module.Basis.ofVectorSpaceIndex ℚ ℝ,
      ∃ q : ℚ, b i-δ < (q:ℝ) ∧ (q:ℝ)< b i+δ := by
    intro i
    exact exists_rat_btwn (by linarith)
  let q : Module.Basis.ofVectorSpaceIndex ℚ ℝ → ℚ := fun i => Classical.choose (hrat i)
  have hq : ∀ i, |(q i : ℝ)-b i| ≤ δ := by
    intro i
    have hi := Classical.choose_spec (hrat i)
    change b i-δ < (q i:ℝ) ∧ (q i:ℝ)<b i+δ at hi
    exact abs_le.mpr ⟨by linarith [hi.1], by linarith [hi.2]⟩
  let f : ℝ →ₗ[ℚ] ℚ := b.constr ℚ q
  refine ⟨f, ?_⟩
  intro x hx
  have hmap : (f x : ℝ) = (b.repr x).support.sum
      (fun i => ((b.repr x i : ℚ) : ℝ) * (q i : ℝ)) := by
    dsimp [f]
    rw [Module.Basis.constr_apply]
    simp [Finsupp.sum, Rat.smul_def]
  have hxsum : x = (b.repr x).support.sum
      (fun i => ((b.repr x i : ℚ) : ℝ) * b i) := by
    have hr := b.linearCombination_repr x
    simpa [Finsupp.linearCombination_apply, Finsupp.sum, Rat.smul_def] using hr.symm
  have hdif : (f x : ℝ)-x = (b.repr x).support.sum
      (fun i => ((b.repr x i : ℚ) : ℝ)*((q i : ℝ)-b i)) := by
    calc
      (f x : ℝ)-x = (b.repr x).support.sum (fun i => ((b.repr x i : ℚ) : ℝ) * (q i : ℝ)) -
          (b.repr x).support.sum (fun i => ((b.repr x i : ℚ) : ℝ) * b i) :=
        congrArg₂ (fun a c : ℝ => a-c) hmap hxsum
      _ = _ := by simp [Finset.sum_sub_distrib, mul_sub]
  have habs : |(f x : ℝ)-x| ≤ C*δ := by
    rw [hdif]
    calc
      |(b.repr x).support.sum (fun i => ((b.repr x i : ℚ) : ℝ)*((q i : ℝ)-b i))| ≤
          (b.repr x).support.sum (fun i => |((b.repr x i : ℚ) : ℝ)*((q i : ℝ)-b i)|) :=
        Finset.abs_sum_le_sum_abs _ _
      _ ≤ (b.repr x).support.sum (fun i => |((b.repr x i : ℚ) : ℝ)| * δ) := by
        apply Finset.sum_le_sum
        intro i hi
        rw [abs_mul]
        exact mul_le_mul_of_nonneg_left (hq i) (abs_nonneg _)
      _ = Cx x * δ := by simp [Cx, Finset.sum_mul]
      _ ≤ C * δ := mul_le_mul_of_nonneg_right (hCx x hx) hδ.le
  have hh := (abs_lt.mp (lt_of_le_of_lt habs hδC)).1
  have hxm := hmin x hx
  have hfpos : 0 < (f x : ℝ) := by linarith
  exact_mod_cast hfpos


theorem clear_finite_denominators (xs : List ℚ) :
    ∃ D : Nat, 0<D ∧ ∀ q ∈ xs, ∃ z : Int, (z:ℚ) = (D:ℚ)*q := by
  induction xs with
  | nil => exact ⟨1, by decide, by simp⟩
  | cons a xs ih =>
    obtain ⟨D,hD,h⟩ := ih
    refine ⟨D*a.den, Nat.mul_pos hD a.pos, ?_⟩
    intro q hq
    rcases List.mem_cons.mp hq with hq | hq
    · subst q
      refine ⟨(D:Int)*a.num, ?_⟩
      push_cast
      rw [mul_assoc, Rat.den_mul_eq_num]
    · obtain ⟨z,hz⟩ := h q hq
      refine ⟨(a.den:Int)*z,?_⟩
      push_cast
      rw [hz]
      ring

theorem map_strict_pairwise (xs : List ℝ) (g : ℝ → Int)
    (hs : xs.Pairwise (fun x y => x<y))
    (hm : ∀ x∈xs, ∀ y∈xs, x<y → g x<g y) :
    (xs.map g).Pairwise (fun x y => x<y) := by
  induction xs with
  | nil => simp
  | cons a xs ih =>
    have hh := List.pairwise_cons.mp hs
    simp only [List.map_cons, List.pairwise_cons]
    refine ⟨?_, ih hh.2 (fun x hx y hy hxy => hm x (by simp [hx]) y (by simp [hy]) hxy)⟩
    intro z hz
    obtain ⟨y,hy,rfl⟩ := List.mem_map.mp hz
    exact hm a (by simp) y (by simp [hy]) (hh.1 y hy)

theorem positive14_real_dissociated5 (hodd8 : E963Integer.Odd8Hyp) (xs : List ℝ)
    (hs : xs.Pairwise (fun x y => x<y)) (hp : ∀ x∈xs, 0<x)
    (hn : 14≤xs.length) :
    ∃ a b c d e : ℝ, a∈xs ∧ b∈xs ∧ c∈xs ∧ d∈xs ∧ e∈xs ∧
      (∀ k1 k2 k3 k4 k5 : Int, (k1=-1 ∨ k1=0 ∨ k1=1) →
        (k2=-1 ∨ k2=0 ∨ k2=1) → (k3=-1 ∨ k3=0 ∨ k3=1) →
        (k4=-1 ∨ k4=0 ∨ k4=1) → (k5=-1 ∨ k5=0 ∨ k5=1) →
        (k1:ℝ)*a+(k2:ℝ)*b+(k3:ℝ)*c+(k4:ℝ)*d+(k5:ℝ)*e=0 →
        k1=0 ∧ k2=0 ∧ k3=0 ∧ k4=0 ∧ k5=0) := by
  classical
  let diffs := (xs.flatMap (fun x => xs.map (fun y => y-x))).filter (fun z => decide (0<z))
  have hpos : ∀ z∈xs++diffs, 0<z := by
    intro z hz
    rcases List.mem_append.mp hz with hz | hz
    · exact hp z hz
    · exact of_decide_eq_true (List.mem_filter.mp hz).2
  obtain ⟨f,hf⟩ := positive_rational_linear_map (xs++diffs) hpos
  have hfpos : ∀ x∈xs, 0<f x := by
    intro x hx
    exact hf x (List.mem_append_left _ hx)
  have hfmono : ∀ x∈xs, ∀ y∈xs, x<y → f x<f y := by
    intro x hx y hy hxy
    have hmem : y-x∈xs.flatMap (fun x => xs.map (fun y => y-x)) :=
      List.mem_flatMap.mpr ⟨x,hx,List.mem_map.mpr ⟨y,hy,rfl⟩⟩
    have hmem2 : y-x∈diffs :=
      List.mem_filter.mpr ⟨hmem,decide_eq_true (sub_pos.mpr hxy)⟩
    have hlt := hf (y-x) (List.mem_append_right _ hmem2)
    have he : 0 < f y - f x := by simpa only [map_sub] using hlt
    exact sub_pos.mp he
  obtain ⟨D,hD,hden⟩ := clear_finite_denominators (xs.map f)
  have hDq : 0<(D:ℚ) := by exact_mod_cast hD
  have hex : ∀ x∈xs, ∃ z:Int, (z:ℚ) = (D:ℚ)*f x := by
    intro x hx
    exact hden (f x) (List.mem_map.mpr ⟨x,hx,rfl⟩)
  let g : ℝ → Int := fun x => if hx:x∈xs then Classical.choose (hex x hx) else 0
  have hg : ∀ x∈xs, (g x:ℚ) = (D:ℚ)*f x := by
    intro x hx
    simp only [g,dif_pos hx]
    exact Classical.choose_spec (hex x hx)
  have hgp : ∀ x∈xs, 0<g x := by
    intro x hx
    have hh : 0<(g x:ℚ) := by rw [hg x hx]; exact mul_pos hDq (hfpos x hx)
    exact_mod_cast hh
  have hgm : ∀ x∈xs, ∀ y∈xs, x<y → g x<g y := by
    intro x hx y hy hxy
    have hh : (g x:ℚ) < (g y:ℚ) := by
      rw [hg x hx,hg y hy]
      exact mul_lt_mul_of_pos_left (hfmono x hx y hy hxy) hDq
    exact_mod_cast hh
  have hsg := map_strict_pairwise xs g hs hgm
  have hpg : ∀ z∈xs.map g, 0<z := by
    intro z hz
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hz
    exact hgp x hx
  obtain ⟨A,B,C,E,F,mA,mB,mC,mE,mF,hd⟩ :=
    E963Integer.positive14_dissociated5 hodd8 (xs.map g) hsg hpg (by simpa using hn)
  obtain ⟨a,ma,ha⟩ := List.mem_map.mp mA
  obtain ⟨b,mb,hb⟩ := List.mem_map.mp mB
  obtain ⟨c,mc,hc⟩ := List.mem_map.mp mC
  obtain ⟨d,md,hdd⟩ := List.mem_map.mp mE
  obtain ⟨e,me,he⟩ := List.mem_map.mp mF
  refine ⟨a,b,c,d,e,ma,mb,mc,md,me,?_⟩
  intro k1 k2 k3 k4 k5 ht1 ht2 ht3 ht4 ht5 hz
  have hsmul : (k1:ℚ) • a + (k2:ℚ) • b + (k3:ℚ) • c + (k4:ℚ) • d + (k5:ℚ) • e = 0 := by
    simpa only [Rat.smul_def,Rat.cast_intCast] using hz
  have hmap := congrArg f hsmul
  have hq : (k1:ℚ)*f a+(k2:ℚ)*f b+(k3:ℚ)*f c+(k4:ℚ)*f d+(k5:ℚ)*f e=0 := by
    simp only [map_add,map_smul,map_zero] at hmap
    simpa only [Rat.smul_def,Rat.cast_id] using hmap
  have hzi : k1*g a+k2*g b+k3*g c+k4*g d+k5*g e=0 := by
    have hcast : ((k1*g a+k2*g b+k3*g c+k4*g d+k5*g e : Int):ℚ)=0 := by
      push_cast
      rw [hg a ma,hg b mb,hg c mc,hg d md,hg e me]
      calc
        (k1:ℚ)*((D:ℚ)*f a)+(k2:ℚ)*((D:ℚ)*f b)+(k3:ℚ)*((D:ℚ)*f c)+(k4:ℚ)*((D:ℚ)*f d)+(k5:ℚ)*((D:ℚ)*f e) =
          (D:ℚ)*((k1:ℚ)*f a+(k2:ℚ)*f b+(k3:ℚ)*f c+(k4:ℚ)*f d+(k5:ℚ)*f e) := by ring
        _ = 0 := by rw [hq,mul_zero]
    exact_mod_cast hcast
  rw [ha,hb,hc,hdd,he] at hzi
  exact hd k1 k2 k3 k4 k5 ht1 ht2 ht3 ht4 ht5 hzi


def RealDiss5 (a b c d e : ℝ) : Prop :=
    ∀ k1 k2 k3 k4 k5 : Int, (k1=-1 ∨ k1=0 ∨ k1=1) →
        (k2=-1 ∨ k2=0 ∨ k2=1) → (k3=-1 ∨ k3=0 ∨ k3=1) →
        (k4=-1 ∨ k4=0 ∨ k4=1) → (k5=-1 ∨ k5=0 ∨ k5=1) →
        (k1:ℝ)*a+(k2:ℝ)*b+(k3:ℝ)*c+(k4:ℝ)*d+(k5:ℝ)*e=0 →
        k1=0 ∧ k2=0 ∧ k3=0 ∧ k4=0 ∧ k5=0

theorem abs_lift_diss5 (a b c d e : ℝ) (hd : RealDiss5 (|a|) (|b|) (|c|) (|d|) (|e|)) :
    RealDiss5 a b c d e := by
  classical
  let flip (x : ℝ) (k : Int) : Int := if 0≤x then k else -k
  have ht : ∀ x:ℝ, ∀ k:Int, (k=-1 ∨ k=0 ∨ k=1) → (flip x k=-1 ∨ flip x k=0 ∨ flip x k=1) := by
    intro x k hk
    unfold flip
    split <;> omega
  have hz : ∀ x:ℝ, ∀ k:Int, flip x k=0 → k=0 := by
    intro x k h
    unfold flip at h
    split at h <;> omega
  have hm : ∀ x:ℝ, ∀ k:Int, (flip x k : ℝ)*|x|=(k:ℝ)*x := by
    intro x k
    by_cases hx : 0≤x
    · simp [flip,hx,abs_of_nonneg hx]
    · have hxn : x≤0 := le_of_lt (lt_of_not_ge hx)
      simp [flip,hx,abs_of_nonpos hxn]
  intro k1 k2 k3 k4 k5 h1 h2 h3 h4 h5 hsum
  have hsum' : (flip a k1:ℝ)*|a|+(flip b k2:ℝ)*|b|+(flip c k3:ℝ)*|c|+
      (flip d k4:ℝ)*|d|+(flip e k5:ℝ)*|e|=0 := by simpa only [hm] using hsum
  have h := hd (flip a k1) (flip b k2) (flip c k3) (flip d k4) (flip e k5)
    (ht a k1 h1) (ht b k2 h2) (ht c k3 h3) (ht d k4 h4) (ht e k5 h5) hsum'
  exact ⟨hz a k1 h.1,hz b k2 h.2.1,hz c k3 h.2.2.1,hz d k4 h.2.2.2.1,hz e k5 h.2.2.2.2⟩

theorem real28_ternary (hodd8 : E963Integer.Odd8Hyp) (A : Finset ℝ) (hA : 28≤A.card) :
    ∃ a b c d e : ℝ, a∈A ∧ b∈A ∧ c∈A ∧ d∈A ∧ e∈A ∧ RealDiss5 a b c d e := by
  classical
  let P : Finset ℝ := (A.erase 0).image abs
  have hp : ∀ x∈P, 0<x := by
    intro x hx
    obtain ⟨y,hy,rfl⟩ := Finset.mem_image.mp hx
    exact abs_pos.mpr (Finset.mem_erase.mp hy).1
  have hsub : A ⊆ insert 0 (P ∪ P.image (fun x:ℝ => -x)) := by
    intro x hx
    by_cases hzero : x=0
    · subst x
      simp
    · have habs : |x|∈P := Finset.mem_image.mpr ⟨x,Finset.mem_erase.mpr ⟨hzero,hx⟩,rfl⟩
      apply Finset.mem_insert.mpr
      right
      apply Finset.mem_union.mpr
      by_cases hx0 : 0≤x
      · exact Or.inl (by simpa [abs_of_nonneg hx0] using habs)
      · right
        exact Finset.mem_image.mpr ⟨|x|,habs,by simp [abs_of_nonpos (le_of_lt (lt_of_not_ge hx0))]⟩
  have h1 := Finset.card_le_card hsub
  have h2 := Finset.card_insert_le (0:ℝ) (P ∪ P.image (fun x:ℝ => -x))
  have h3 := Finset.card_union_le P (P.image (fun x:ℝ => -x))
  have h4 : (P.image (fun x:ℝ => -x)).card≤P.card := Finset.card_image_le
  have hP : 14≤P.card := by omega
  let L := P.sort (fun x y : ℝ => x≤y)
  have hLsort : L.Pairwise (fun x y => x<y) := List.sortedLT_iff_pairwise.mp (Finset.sortedLT_sort P)
  have hLpos : ∀ x∈L, 0<x := by
    intro x hx
    exact hp x (by simpa [L] using hx)
  have hLlen : 14≤L.length := by simpa [L] using hP
  obtain ⟨a,b,c,d,e,ma,mb,mc,md,me,hd⟩ := positive14_real_dissociated5 hodd8 L hLsort hLpos hLlen
  obtain ⟨ya,ma',eqa⟩ := Finset.mem_image.mp (show a∈P from by simpa [L] using ma)
  obtain ⟨yb,mb',eqb⟩ := Finset.mem_image.mp (show b∈P from by simpa [L] using mb)
  obtain ⟨yc,mc',eqc⟩ := Finset.mem_image.mp (show c∈P from by simpa [L] using mc)
  obtain ⟨yd,md',eqd⟩ := Finset.mem_image.mp (show d∈P from by simpa [L] using md)
  obtain ⟨ye,me',eqe⟩ := Finset.mem_image.mp (show e∈P from by simpa [L] using me)
  refine ⟨ya,yb,yc,yd,ye,(Finset.mem_erase.mp ma').2,(Finset.mem_erase.mp mb').2,(Finset.mem_erase.mp mc').2,(Finset.mem_erase.mp md').2,(Finset.mem_erase.mp me').2,?_⟩
  apply abs_lift_diss5
  rw [eqa,eqb,eqc,eqd,eqe]
  exact hd

theorem real28_distinct_subset_sums_conditional (hodd8 : ∀ xs : List Int, xs.Pairwise (fun x y => x<y) → (∀ x∈xs, 0<x) → (∀ x∈xs, x%2=1) → 8≤xs.length → ∃ a b c d e : Int, a∈xs ∧ b∈xs ∧ c∈xs ∧ d∈xs ∧ e∈xs ∧
      (∀ k1 k2 k3 k4 k5 : Int, (k1=-1 ∨ k1=0 ∨ k1=1) → (k2=-1 ∨ k2=0 ∨ k2=1) → (k3=-1 ∨ k3=0 ∨ k3=1) → (k4=-1 ∨ k4=0 ∨ k4=1) → (k5=-1 ∨ k5=0 ∨ k5=1) → k1*a+k2*b+k3*c+k4*d+k5*e=0 → k1=0 ∧ k2=0 ∧ k3=0 ∧ k4=0 ∧ k5=0)) (A : Finset ℝ) (hA : 28≤A.card) :
    ∃ B : Finset ℝ, B ⊆ A ∧ B.card=5 ∧
      ∀ U V : Finset ℝ, U⊆B → V⊆B → U.sum id = V.sum id → U=V := by
  classical
  obtain ⟨a,b,c,d,e,ma,mb,mc,md,me,hd⟩ := real28_ternary hodd8 A hA
  have hab : a≠b := by
    intro h
    have hh := hd 1 (-1) 0 0 0 (by decide) (by decide) (by decide) (by decide) (by decide) (by rw [h]; ring)
    omega
  have hac : a≠c := by
    intro h
    have hh := hd 1 0 (-1) 0 0 (by decide) (by decide) (by decide) (by decide) (by decide) (by rw [h]; ring)
    omega
  have had : a≠d := by
    intro h
    have hh := hd 1 0 0 (-1) 0 (by decide) (by decide) (by decide) (by decide) (by decide) (by rw [h]; ring)
    omega
  have hae : a≠e := by
    intro h
    have hh := hd 1 0 0 0 (-1) (by decide) (by decide) (by decide) (by decide) (by decide) (by rw [h]; ring)
    omega
  have hbc : b≠c := by
    intro h
    have hh := hd 0 1 (-1) 0 0 (by decide) (by decide) (by decide) (by decide) (by decide) (by rw [h]; ring)
    omega
  have hbd : b≠d := by
    intro h
    have hh := hd 0 1 0 (-1) 0 (by decide) (by decide) (by decide) (by decide) (by decide) (by rw [h]; ring)
    omega
  have hbe : b≠e := by
    intro h
    have hh := hd 0 1 0 0 (-1) (by decide) (by decide) (by decide) (by decide) (by decide) (by rw [h]; ring)
    omega
  have hcd : c≠d := by
    intro h
    have hh := hd 0 0 1 (-1) 0 (by decide) (by decide) (by decide) (by decide) (by decide) (by rw [h]; ring)
    omega
  have hce : c≠e := by
    intro h
    have hh := hd 0 0 1 0 (-1) (by decide) (by decide) (by decide) (by decide) (by decide) (by rw [h]; ring)
    omega
  have hde : d≠e := by
    intro h
    have hh := hd 0 0 0 1 (-1) (by decide) (by decide) (by decide) (by decide) (by decide) (by rw [h]; ring)
    omega
  let B : Finset ℝ := {a,b,c,d,e}
  have hBsub : B⊆A := by
    intro x hx
    simp [B] at hx
    rcases hx with h | h | h | h | h <;> subst x <;> assumption
  have hBcard : B.card=5 := by simp [B,hab,hac,had,hae,hbc,hbd,hbe,hcd,hce,hde]
  refine ⟨B,hBsub,hBcard,?_⟩
  intro U V hU hV hsum
  have sum_expand : ∀ W : Finset ℝ, W⊆B →
      W.sum id = (if a∈W then a else 0)+(if b∈W then b else 0)+(if c∈W then c else 0)+(if d∈W then d else 0)+(if e∈W then e else 0) := by
    intro W hW
    have heq : W.sum id = B.sum (fun x => if x∈W then x else 0) := by
      calc
        W.sum id = W.sum (fun x => if x∈W then x else 0) := by
          apply Finset.sum_congr rfl
          intro x hx
          simp [hx]
        _ = B.sum (fun x => if x∈W then x else 0) := by
          apply Finset.sum_subset hW
          intro x hx hnot
          simp [hnot]
    rw [heq]
    change ({a,b,c,d,e}:Finset ℝ).sum (fun x => if x∈W then x else 0) = _
    rw [Finset.sum_insert (show a∉({b,c,d,e}:Finset ℝ) by simp [hab,hac,had,hae])]
    rw [Finset.sum_insert (show b∉({c,d,e}:Finset ℝ) by simp [hbc,hbd,hbe])]
    rw [Finset.sum_insert (show c∉({d,e}:Finset ℝ) by simp [hcd,hce])]
    rw [Finset.sum_insert (show d∉({e}:Finset ℝ) by simp [hde])]
    simp only [Finset.sum_singleton,add_assoc]
  let coef (x:ℝ) : Int := (if x∈U then 1 else 0)-(if x∈V then 1 else 0)
  have htern : ∀ x, coef x=-1 ∨ coef x=0 ∨ coef x=1 := by
    intro x
    by_cases hu:x∈U <;> by_cases hv:x∈V <;> simp [coef,hu,hv]
  have hcoef : ∀ x:ℝ, (coef x:ℝ)*x = (if x∈U then x else 0)-(if x∈V then x else 0) := by
    intro x
    by_cases hu:x∈U <;> by_cases hv:x∈V <;> simp [coef,hu,hv] <;> ring
  have hzero : (coef a:ℝ)*a+(coef b:ℝ)*b+(coef c:ℝ)*c+(coef d:ℝ)*d+(coef e:ℝ)*e=0 := by
    simp only [hcoef]
    linarith [sum_expand U hU,sum_expand V hV]
  have hh := hd (coef a) (coef b) (coef c) (coef d) (coef e) (htern a) (htern b) (htern c) (htern d) (htern e) hzero
  have same : ∀ x:ℝ, coef x=0 → (x∈U ↔ x∈V) := by
    intro x hx
    by_cases hu:x∈U <;> by_cases hv:x∈V <;> simp [coef,hu,hv] at hx ⊢
  apply Finset.ext
  intro x
  by_cases hx:x∈B
  · have h : x=a ∨ x=b ∨ x=c ∨ x=d ∨ x=e := by simpa [B] using hx
    rcases h with h | h | h | h | h <;> subst x
    · exact same a hh.1
    · exact same b hh.2.1
    · exact same c hh.2.2.1
    · exact same d hh.2.2.2.1
    · exact same e hh.2.2.2.2
  · have hu : x∉U := fun h => hx (hU h)
    have hv : x∉V := fun h => hx (hV h)
    simp [hu,hv]


theorem real28_distinct_subset_sums (A : Finset ℝ) (hA : 28≤A.card) : ∃ B : Finset ℝ, B ⊆ A ∧ B.card=5 ∧ ∀ U V : Finset ℝ, U⊆B → V⊆B → U.sum id = V.sum id → U=V := by
  exact real28_distinct_subset_sums_conditional E963Integer.positive_odd8_dissociated5 A hA

theorem positive14_distinct_subset_sums (A : Finset ℝ) (hp : ∀ x∈A, 0<x) (hA : 14≤A.card) :
    ∃ B : Finset ℝ, B ⊆ A ∧ B.card=5 ∧
      ∀ U V : Finset ℝ, U⊆B → V⊆B → U.sum id = V.sum id → U=V := by
  classical
  let L := A.sort (fun x y : ℝ => x≤y)
  have hLsort : L.Pairwise (fun x y => x<y) := List.sortedLT_iff_pairwise.mp (Finset.sortedLT_sort A)
  have hLpos : ∀ x∈L, 0<x := by
    intro x hx
    exact hp x (by simpa [L] using hx)
  have hLlen : 14≤L.length := by simpa [L] using hA
  obtain ⟨a,b,c,d,e,ma',mb',mc',md',me',hd⟩ := positive14_real_dissociated5 E963Integer.positive_odd8_dissociated5 L hLsort hLpos hLlen
  have ma : a∈A := by simpa [L] using ma'
  have mb : b∈A := by simpa [L] using mb'
  have mc : c∈A := by simpa [L] using mc'
  have md : d∈A := by simpa [L] using md'
  have me : e∈A := by simpa [L] using me'
  have hab : a≠b := by
    intro h
    have hh := hd 1 (-1) 0 0 0 (by decide) (by decide) (by decide) (by decide) (by decide) (by rw [h]; ring)
    omega
  have hac : a≠c := by
    intro h
    have hh := hd 1 0 (-1) 0 0 (by decide) (by decide) (by decide) (by decide) (by decide) (by rw [h]; ring)
    omega
  have had : a≠d := by
    intro h
    have hh := hd 1 0 0 (-1) 0 (by decide) (by decide) (by decide) (by decide) (by decide) (by rw [h]; ring)
    omega
  have hae : a≠e := by
    intro h
    have hh := hd 1 0 0 0 (-1) (by decide) (by decide) (by decide) (by decide) (by decide) (by rw [h]; ring)
    omega
  have hbc : b≠c := by
    intro h
    have hh := hd 0 1 (-1) 0 0 (by decide) (by decide) (by decide) (by decide) (by decide) (by rw [h]; ring)
    omega
  have hbd : b≠d := by
    intro h
    have hh := hd 0 1 0 (-1) 0 (by decide) (by decide) (by decide) (by decide) (by decide) (by rw [h]; ring)
    omega
  have hbe : b≠e := by
    intro h
    have hh := hd 0 1 0 0 (-1) (by decide) (by decide) (by decide) (by decide) (by decide) (by rw [h]; ring)
    omega
  have hcd : c≠d := by
    intro h
    have hh := hd 0 0 1 (-1) 0 (by decide) (by decide) (by decide) (by decide) (by decide) (by rw [h]; ring)
    omega
  have hce : c≠e := by
    intro h
    have hh := hd 0 0 1 0 (-1) (by decide) (by decide) (by decide) (by decide) (by decide) (by rw [h]; ring)
    omega
  have hde : d≠e := by
    intro h
    have hh := hd 0 0 0 1 (-1) (by decide) (by decide) (by decide) (by decide) (by decide) (by rw [h]; ring)
    omega
  let B : Finset ℝ := {a,b,c,d,e}
  have hBsub : B⊆A := by
    intro x hx
    simp [B] at hx
    rcases hx with h | h | h | h | h <;> subst x <;> assumption
  have hBcard : B.card=5 := by simp [B,hab,hac,had,hae,hbc,hbd,hbe,hcd,hce,hde]
  refine ⟨B,hBsub,hBcard,?_⟩
  intro U V hU hV hsum
  have sum_expand : ∀ W : Finset ℝ, W⊆B →
      W.sum id = (if a∈W then a else 0)+(if b∈W then b else 0)+(if c∈W then c else 0)+(if d∈W then d else 0)+(if e∈W then e else 0) := by
    intro W hW
    have heq : W.sum id = B.sum (fun x => if x∈W then x else 0) := by
      calc
        W.sum id = W.sum (fun x => if x∈W then x else 0) := by
          apply Finset.sum_congr rfl
          intro x hx
          simp [hx]
        _ = B.sum (fun x => if x∈W then x else 0) := by
          apply Finset.sum_subset hW
          intro x hx hnot
          simp [hnot]
    rw [heq]
    change ({a,b,c,d,e}:Finset ℝ).sum (fun x => if x∈W then x else 0) = _
    rw [Finset.sum_insert (show a∉({b,c,d,e}:Finset ℝ) by simp [hab,hac,had,hae])]
    rw [Finset.sum_insert (show b∉({c,d,e}:Finset ℝ) by simp [hbc,hbd,hbe])]
    rw [Finset.sum_insert (show c∉({d,e}:Finset ℝ) by simp [hcd,hce])]
    rw [Finset.sum_insert (show d∉({e}:Finset ℝ) by simp [hde])]
    simp only [Finset.sum_singleton,add_assoc]
  let coef (x:ℝ) : Int := (if x∈U then 1 else 0)-(if x∈V then 1 else 0)
  have htern : ∀ x, coef x=-1 ∨ coef x=0 ∨ coef x=1 := by
    intro x
    by_cases hu:x∈U <;> by_cases hv:x∈V <;> simp [coef,hu,hv]
  have hcoef : ∀ x:ℝ, (coef x:ℝ)*x = (if x∈U then x else 0)-(if x∈V then x else 0) := by
    intro x
    by_cases hu:x∈U <;> by_cases hv:x∈V <;> simp [coef,hu,hv] <;> ring
  have hzero : (coef a:ℝ)*a+(coef b:ℝ)*b+(coef c:ℝ)*c+(coef d:ℝ)*d+(coef e:ℝ)*e=0 := by
    simp only [hcoef]
    linarith [sum_expand U hU,sum_expand V hV]
  have hh := hd (coef a) (coef b) (coef c) (coef d) (coef e) (htern a) (htern b) (htern c) (htern d) (htern e) hzero
  have same : ∀ x:ℝ, coef x=0 → (x∈U ↔ x∈V) := by
    intro x hx
    by_cases hu:x∈U <;> by_cases hv:x∈V <;> simp [coef,hu,hv] at hx ⊢
  apply Finset.ext
  intro x
  by_cases hx:x∈B
  · have h : x=a ∨ x=b ∨ x=c ∨ x=d ∨ x=e := by simpa [B] using hx
    rcases h with h | h | h | h | h <;> subst x
    · exact same a hh.1
    · exact same b hh.2.1
    · exact same c hh.2.2.1
    · exact same d hh.2.2.2.1
    · exact same e hh.2.2.2.2
  · have hu : x∉U := fun h => hx (hU h)
    have hv : x∉V := fun h => hx (hV h)
    simp [hu,hv]


namespace E963Sharpness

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

end
end E963Sharpness

theorem exact28_threshold : (∀ A : Finset ℝ, (∀ x∈A, 0<x) → 14≤A.card → ∃ B : Finset ℝ, B⊆A ∧ B.card=5 ∧ ∀ U V : Finset ℝ, U⊆B → V⊆B → U.sum id = V.sum id → U=V) ∧ (∀ A : Finset ℝ, 28≤A.card → ∃ B : Finset ℝ, B⊆A ∧ B.card=5 ∧ ∀ U V : Finset ℝ, U⊆B → V⊆B → U.sum id = V.sum id → U=V) ∧ (∃ A : Finset ℝ, A.card=27 ∧ ∀ B : Finset ℝ, B⊆A → B.card=5 → ¬ (∀ U V : Finset ℝ, U⊆B → V⊆B → U.sum id=V.sum id → U=V)) := by
  exact ⟨positive14_distinct_subset_sums, real28_distinct_subset_sums, E963Sharpness.real27_sharpness⟩
