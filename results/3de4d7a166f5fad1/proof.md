import Mathlib.RingTheory.Coprime.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Finset.Card
import Mathlib.Data.Int.Basic
import Mathlib.Tactic.Ring
import Std
import Mathlib.Tactic.Linarith
import Mathlib.Data.Finset.Sort
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Algebra.Algebra.Rat
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.Algebra.Ring.Rat
import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Tactic.NormNum

theorem affine_eight_ordered_five_tests (x0 x1 x2 x3 x4 x5 x6 x7 : ℤ)
    (h0 : x0 < x1) (h1 : x1 < x2) (h2 : x2 < x3) (h3 : x3 < x4) (h4 : x4 < x5) (h5 : x5 < x6) (h6 : x6 < x7) :
    ¬ (
      (x0+x3 = x1+x2 ∨ x0+x7 = x1+x2 ∨ x0+x7 = x1+x3 ∨ x0+x7 = x2+x3 ∨ x1+x7 = x2+x3) ∧
      (x0+x4 = x1+x2 ∨ x0+x7 = x1+x2 ∨ x0+x7 = x1+x4 ∨ x0+x7 = x2+x4 ∨ x1+x7 = x2+x4) ∧
      (x0+x6 = x2+x5 ∨ x0+x7 = x2+x5 ∨ x0+x7 = x2+x6 ∨ x0+x7 = x5+x6 ∨ x2+x7 = x5+x6) ∧
      (x0+x6 = x3+x5 ∨ x0+x7 = x3+x5 ∨ x0+x7 = x3+x6 ∨ x0+x7 = x5+x6 ∨ x3+x7 = x5+x6) ∧
      (x1+x5 = x2+x3 ∨ x1+x7 = x2+x3 ∨ x1+x7 = x2+x5 ∨ x1+x7 = x3+x5 ∨ x2+x7 = x3+x5)
    ) := by
  intro h
  rcases h with ⟨c3, c6, c29, c33, c39⟩
  rcases c3 with e0_0 | e0_1 | e0_2 | e0_3 | e0_4
  · rcases c6 with e1_0 | e1_1 | e1_2 | e1_3 | e1_4
    · linarith only [h0, h1, h2, h3, h4, h5, h6, e0_0, e1_0]
    · linarith only [h0, h1, h2, h3, h4, h5, h6, e0_0, e1_1]
    · rcases c29 with e2_0 | e2_1 | e2_2 | e2_3 | e2_4
      · linarith only [h0, h1, h2, h3, h4, h5, h6, e0_0, e1_2, e2_0]
      · linarith only [h0, h1, h2, h3, h4, h5, h6, e0_0, e1_2, e2_1]
      · linarith only [h0, h1, h2, h3, h4, h5, h6, e0_0, e1_2, e2_2]
      · linarith only [h0, h1, h2, h3, h4, h5, h6, e0_0, e1_2, e2_3]
      · linarith only [h0, h1, h2, h3, h4, h5, h6, e0_0, e1_2, e2_4]
    · rcases c29 with e2_0 | e2_1 | e2_2 | e2_3 | e2_4
      · linarith only [h0, h1, h2, h3, h4, h5, h6, e0_0, e1_3, e2_0]
      · linarith only [h0, h1, h2, h3, h4, h5, h6, e0_0, e1_3, e2_1]
      · linarith only [h0, h1, h2, h3, h4, h5, h6, e0_0, e1_3, e2_2]
      · linarith only [h0, h1, h2, h3, h4, h5, h6, e0_0, e1_3, e2_3]
      · rcases c33 with e3_0 | e3_1 | e3_2 | e3_3 | e3_4
        · linarith only [h0, h1, h2, h3, h4, h5, h6, e0_0, e1_3, e2_4, e3_0]
        · linarith only [h0, h1, h2, h3, h4, h5, h6, e0_0, e1_3, e2_4, e3_1]
        · linarith only [h0, h1, h2, h3, h4, h5, h6, e0_0, e1_3, e2_4, e3_2]
        · linarith only [h0, h1, h2, h3, h4, h5, h6, e0_0, e1_3, e2_4, e3_3]
        · linarith only [h0, h1, h2, h3, h4, h5, h6, e0_0, e1_3, e2_4, e3_4]
    · rcases c29 with e2_0 | e2_1 | e2_2 | e2_3 | e2_4
      · linarith only [h0, h1, h2, h3, h4, h5, h6, e0_0, e1_4, e2_0]
      · linarith only [h0, h1, h2, h3, h4, h5, h6, e0_0, e1_4, e2_1]
      · linarith only [h0, h1, h2, h3, h4, h5, h6, e0_0, e1_4, e2_2]
      · linarith only [h0, h1, h2, h3, h4, h5, h6, e0_0, e1_4, e2_3]
      · rcases c33 with e3_0 | e3_1 | e3_2 | e3_3 | e3_4
        · linarith only [h0, h1, h2, h3, h4, h5, h6, e0_0, e1_4, e2_4, e3_0]
        · linarith only [h0, h1, h2, h3, h4, h5, h6, e0_0, e1_4, e2_4, e3_1]
        · linarith only [h0, h1, h2, h3, h4, h5, h6, e0_0, e1_4, e2_4, e3_2]
        · linarith only [h0, h1, h2, h3, h4, h5, h6, e0_0, e1_4, e2_4, e3_3]
        · linarith only [h0, h1, h2, h3, h4, h5, h6, e0_0, e1_4, e2_4, e3_4]
  · rcases c29 with e1_0 | e1_1 | e1_2 | e1_3 | e1_4
    · linarith only [h0, h1, h2, h3, h4, h5, h6, e0_1, e1_0]
    · linarith only [h0, h1, h2, h3, h4, h5, h6, e0_1, e1_1]
    · linarith only [h0, h1, h2, h3, h4, h5, h6, e0_1, e1_2]
    · linarith only [h0, h1, h2, h3, h4, h5, h6, e0_1, e1_3]
    · rcases c33 with e2_0 | e2_1 | e2_2 | e2_3 | e2_4
      · rcases c39 with e3_0 | e3_1 | e3_2 | e3_3 | e3_4
        · linarith only [h0, h1, h2, h3, h4, h5, h6, e0_1, e1_4, e2_0, e3_0]
        · linarith only [h0, h1, h2, h3, h4, h5, h6, e0_1, e1_4, e2_0, e3_1]
        · linarith only [h0, h1, h2, h3, h4, h5, h6, e0_1, e1_4, e2_0, e3_2]
        · linarith only [h0, h1, h2, h3, h4, h5, h6, e0_1, e1_4, e2_0, e3_3]
        · linarith only [h0, h1, h2, h3, h4, h5, h6, e0_1, e1_4, e2_0, e3_4]
      · rcases c39 with e3_0 | e3_1 | e3_2 | e3_3 | e3_4
        · linarith only [h0, h1, h2, h3, h4, h5, h6, e0_1, e1_4, e2_1, e3_0]
        · linarith only [h0, h1, h2, h3, h4, h5, h6, e0_1, e1_4, e2_1, e3_1]
        · linarith only [h0, h1, h2, h3, h4, h5, h6, e0_1, e1_4, e2_1, e3_2]
        · linarith only [h0, h1, h2, h3, h4, h5, h6, e0_1, e1_4, e2_1, e3_3]
        · linarith only [h0, h1, h2, h3, h4, h5, h6, e0_1, e1_4, e2_1, e3_4]
      · rcases c39 with e3_0 | e3_1 | e3_2 | e3_3 | e3_4
        · linarith only [h0, h1, h2, h3, h4, h5, h6, e0_1, e1_4, e2_2, e3_0]
        · linarith only [h0, h1, h2, h3, h4, h5, h6, e0_1, e1_4, e2_2, e3_1]
        · linarith only [h0, h1, h2, h3, h4, h5, h6, e0_1, e1_4, e2_2, e3_2]
        · linarith only [h0, h1, h2, h3, h4, h5, h6, e0_1, e1_4, e2_2, e3_3]
        · linarith only [h0, h1, h2, h3, h4, h5, h6, e0_1, e1_4, e2_2, e3_4]
      · linarith only [h0, h1, h2, h3, h4, h5, h6, e0_1, e1_4, e2_3]
      · linarith only [h0, h1, h2, h3, h4, h5, h6, e0_1, e1_4, e2_4]
  · rcases c29 with e1_0 | e1_1 | e1_2 | e1_3 | e1_4
    · linarith only [h0, h1, h2, h3, h4, h5, h6, e0_2, e1_0]
    · linarith only [h0, h1, h2, h3, h4, h5, h6, e0_2, e1_1]
    · linarith only [h0, h1, h2, h3, h4, h5, h6, e0_2, e1_2]
    · linarith only [h0, h1, h2, h3, h4, h5, h6, e0_2, e1_3]
    · rcases c33 with e2_0 | e2_1 | e2_2 | e2_3 | e2_4
      · linarith only [h0, h1, h2, h3, h4, h5, h6, e0_2, e1_4, e2_0]
      · linarith only [h0, h1, h2, h3, h4, h5, h6, e0_2, e1_4, e2_1]
      · linarith only [h0, h1, h2, h3, h4, h5, h6, e0_2, e1_4, e2_2]
      · linarith only [h0, h1, h2, h3, h4, h5, h6, e0_2, e1_4, e2_3]
      · linarith only [h0, h1, h2, h3, h4, h5, h6, e0_2, e1_4, e2_4]
  · rcases c29 with e1_0 | e1_1 | e1_2 | e1_3 | e1_4
    · linarith only [h0, h1, h2, h3, h4, h5, h6, e0_3, e1_0]
    · linarith only [h0, h1, h2, h3, h4, h5, h6, e0_3, e1_1]
    · linarith only [h0, h1, h2, h3, h4, h5, h6, e0_3, e1_2]
    · linarith only [h0, h1, h2, h3, h4, h5, h6, e0_3, e1_3]
    · rcases c33 with e2_0 | e2_1 | e2_2 | e2_3 | e2_4
      · linarith only [h0, h1, h2, h3, h4, h5, h6, e0_3, e1_4, e2_0]
      · linarith only [h0, h1, h2, h3, h4, h5, h6, e0_3, e1_4, e2_1]
      · linarith only [h0, h1, h2, h3, h4, h5, h6, e0_3, e1_4, e2_2]
      · linarith only [h0, h1, h2, h3, h4, h5, h6, e0_3, e1_4, e2_3]
      · linarith only [h0, h1, h2, h3, h4, h5, h6, e0_3, e1_4, e2_4]
  · rcases c29 with e1_0 | e1_1 | e1_2 | e1_3 | e1_4
    · linarith only [h0, h1, h2, h3, h4, h5, h6, e0_4, e1_0]
    · linarith only [h0, h1, h2, h3, h4, h5, h6, e0_4, e1_1]
    · linarith only [h0, h1, h2, h3, h4, h5, h6, e0_4, e1_2]
    · linarith only [h0, h1, h2, h3, h4, h5, h6, e0_4, e1_3]
    · rcases c33 with e2_0 | e2_1 | e2_2 | e2_3 | e2_4
      · linarith only [h0, h1, h2, h3, h4, h5, h6, e0_4, e1_4, e2_0]
      · linarith only [h0, h1, h2, h3, h4, h5, h6, e0_4, e1_4, e2_1]
      · linarith only [h0, h1, h2, h3, h4, h5, h6, e0_4, e1_4, e2_2]
      · linarith only [h0, h1, h2, h3, h4, h5, h6, e0_4, e1_4, e2_3]
      · linarith only [h0, h1, h2, h3, h4, h5, h6, e0_4, e1_4, e2_4]

theorem five_sorted_affine_free (a b c d e : ℤ)
    (hab : a < b) (hbc : b < c) (hcd : c < d) (hde : d < e)
    (hq0 : a+d ≠ b+c)
    (hq1 : a+e ≠ b+c)
    (hq2 : a+e ≠ b+d)
    (hq3 : a+e ≠ c+d)
    (hq4 : b+e ≠ c+d) :
    ∀ w : ℤ → ℤ, (∀ x ∈ ({a,b,c,d,e} : Finset ℤ), w x = -1 ∨ w x = 0 ∨ w x = 1) →
      (∑ x ∈ ({a,b,c,d,e} : Finset ℤ), w x) = 0 →
      (∑ x ∈ ({a,b,c,d,e} : Finset ℤ), w x*x) = 0 →
      ∀ x ∈ ({a,b,c,d,e} : Finset ℤ), w x = 0 := by
  classical
  intro w hw hcard hsum x hx
  have hn01 : a ≠ b := by intro h; linarith only [hab,hbc,hcd,hde,h]
  have hn02 : a ≠ c := by intro h; linarith only [hab,hbc,hcd,hde,h]
  have hn03 : a ≠ d := by intro h; linarith only [hab,hbc,hcd,hde,h]
  have hn04 : a ≠ e := by intro h; linarith only [hab,hbc,hcd,hde,h]
  have hm0 : a ∉ ({b,c,d,e} : Finset ℤ) := by simp [hn01, hn02, hn03, hn04]
  have hn12 : b ≠ c := by intro h; linarith only [hab,hbc,hcd,hde,h]
  have hn13 : b ≠ d := by intro h; linarith only [hab,hbc,hcd,hde,h]
  have hn14 : b ≠ e := by intro h; linarith only [hab,hbc,hcd,hde,h]
  have hm1 : b ∉ ({c,d,e} : Finset ℤ) := by simp [hn12, hn13, hn14]
  have hn23 : c ≠ d := by intro h; linarith only [hab,hbc,hcd,hde,h]
  have hn24 : c ≠ e := by intro h; linarith only [hab,hbc,hcd,hde,h]
  have hm2 : c ∉ ({d,e} : Finset ℤ) := by simp [hn23, hn24]
  have hn34 : d ≠ e := by intro h; linarith only [hab,hbc,hcd,hde,h]
  have hm3 : d ∉ ({e} : Finset ℤ) := by simp [hn34]
  rw [Finset.sum_insert hm0,Finset.sum_insert hm1,Finset.sum_insert hm2,Finset.sum_insert hm3,Finset.sum_singleton] at hcard hsum
  have hw0 := hw a (by simp)
  have hw1 := hw b (by simp)
  have hw2 := hw c (by simp)
  have hw3 := hw d (by simp)
  have hw4 := hw e (by simp)
  have hz : w a = 0 ∧ w b = 0 ∧ w c = 0 ∧ w d = 0 ∧ w e = 0 := by
    rcases hw0 with he0 | he0 | he0
    · rcases hw1 with he1 | he1 | he1
      · rcases hw2 with he2 | he2 | he2
        · rcases hw3 with he3 | he3 | he3
          · rcases hw4 with he4 | he4 | he4
            · norm_num [he0,he1,he2,he3,he4] at hcard
            · norm_num [he0,he1,he2,he3,he4] at hcard
            · norm_num [he0,he1,he2,he3,he4] at hcard
          · rcases hw4 with he4 | he4 | he4
            · norm_num [he0,he1,he2,he3,he4] at hcard
            · norm_num [he0,he1,he2,he3,he4] at hcard
            · norm_num [he0,he1,he2,he3,he4] at hcard
          · rcases hw4 with he4 | he4 | he4
            · norm_num [he0,he1,he2,he3,he4] at hcard
            · norm_num [he0,he1,he2,he3,he4] at hcard
            · norm_num [he0,he1,he2,he3,he4] at hcard
        · rcases hw3 with he3 | he3 | he3
          · rcases hw4 with he4 | he4 | he4
            · norm_num [he0,he1,he2,he3,he4] at hcard
            · norm_num [he0,he1,he2,he3,he4] at hcard
            · norm_num [he0,he1,he2,he3,he4] at hcard
          · rcases hw4 with he4 | he4 | he4
            · norm_num [he0,he1,he2,he3,he4] at hcard
            · norm_num [he0,he1,he2,he3,he4] at hcard
            · norm_num [he0,he1,he2,he3,he4] at hcard
          · rcases hw4 with he4 | he4 | he4
            · norm_num [he0,he1,he2,he3,he4] at hcard
            · norm_num [he0,he1,he2,he3,he4] at hcard
            · exfalso
              simp only [he0,he1,he2,he3,he4,neg_one_mul,zero_mul,one_mul] at hsum
              linarith only [hsum,hab,hbc,hcd,hde]
        · rcases hw3 with he3 | he3 | he3
          · rcases hw4 with he4 | he4 | he4
            · norm_num [he0,he1,he2,he3,he4] at hcard
            · norm_num [he0,he1,he2,he3,he4] at hcard
            · norm_num [he0,he1,he2,he3,he4] at hcard
          · rcases hw4 with he4 | he4 | he4
            · norm_num [he0,he1,he2,he3,he4] at hcard
            · norm_num [he0,he1,he2,he3,he4] at hcard
            · exfalso
              simp only [he0,he1,he2,he3,he4,neg_one_mul,zero_mul,one_mul] at hsum
              linarith only [hsum,hab,hbc,hcd,hde]
          · rcases hw4 with he4 | he4 | he4
            · norm_num [he0,he1,he2,he3,he4] at hcard
            · exfalso
              simp only [he0,he1,he2,he3,he4,neg_one_mul,zero_mul,one_mul] at hsum
              linarith only [hsum,hab,hbc,hcd,hde]
            · norm_num [he0,he1,he2,he3,he4] at hcard
      · rcases hw2 with he2 | he2 | he2
        · rcases hw3 with he3 | he3 | he3
          · rcases hw4 with he4 | he4 | he4
            · norm_num [he0,he1,he2,he3,he4] at hcard
            · norm_num [he0,he1,he2,he3,he4] at hcard
            · norm_num [he0,he1,he2,he3,he4] at hcard
          · rcases hw4 with he4 | he4 | he4
            · norm_num [he0,he1,he2,he3,he4] at hcard
            · norm_num [he0,he1,he2,he3,he4] at hcard
            · norm_num [he0,he1,he2,he3,he4] at hcard
          · rcases hw4 with he4 | he4 | he4
            · norm_num [he0,he1,he2,he3,he4] at hcard
            · norm_num [he0,he1,he2,he3,he4] at hcard
            · exfalso
              simp only [he0,he1,he2,he3,he4,neg_one_mul,zero_mul,one_mul] at hsum
              linarith only [hsum,hab,hbc,hcd,hde]
        · rcases hw3 with he3 | he3 | he3
          · rcases hw4 with he4 | he4 | he4
            · norm_num [he0,he1,he2,he3,he4] at hcard
            · norm_num [he0,he1,he2,he3,he4] at hcard
            · norm_num [he0,he1,he2,he3,he4] at hcard
          · rcases hw4 with he4 | he4 | he4
            · norm_num [he0,he1,he2,he3,he4] at hcard
            · norm_num [he0,he1,he2,he3,he4] at hcard
            · exfalso
              simp only [he0,he1,he2,he3,he4,neg_one_mul,zero_mul,one_mul] at hsum
              linarith only [hsum,hab,hbc,hcd,hde]
          · rcases hw4 with he4 | he4 | he4
            · norm_num [he0,he1,he2,he3,he4] at hcard
            · exfalso
              simp only [he0,he1,he2,he3,he4,neg_one_mul,zero_mul,one_mul] at hsum
              linarith only [hsum,hab,hbc,hcd,hde]
            · norm_num [he0,he1,he2,he3,he4] at hcard
        · rcases hw3 with he3 | he3 | he3
          · rcases hw4 with he4 | he4 | he4
            · norm_num [he0,he1,he2,he3,he4] at hcard
            · norm_num [he0,he1,he2,he3,he4] at hcard
            · exfalso
              simp only [he0,he1,he2,he3,he4,neg_one_mul,zero_mul,one_mul] at hsum
              linarith only [hsum,hab,hbc,hcd,hde]
          · rcases hw4 with he4 | he4 | he4
            · norm_num [he0,he1,he2,he3,he4] at hcard
            · exfalso
              simp only [he0,he1,he2,he3,he4,neg_one_mul,zero_mul,one_mul] at hsum
              linarith only [hsum,hab,hbc,hcd,hde]
            · norm_num [he0,he1,he2,he3,he4] at hcard
          · rcases hw4 with he4 | he4 | he4
            · exfalso
              simp only [he0,he1,he2,he3,he4,neg_one_mul,zero_mul,one_mul] at hsum
              apply hq3
              linarith only [hsum]
            · norm_num [he0,he1,he2,he3,he4] at hcard
            · norm_num [he0,he1,he2,he3,he4] at hcard
      · rcases hw2 with he2 | he2 | he2
        · rcases hw3 with he3 | he3 | he3
          · rcases hw4 with he4 | he4 | he4
            · norm_num [he0,he1,he2,he3,he4] at hcard
            · norm_num [he0,he1,he2,he3,he4] at hcard
            · norm_num [he0,he1,he2,he3,he4] at hcard
          · rcases hw4 with he4 | he4 | he4
            · norm_num [he0,he1,he2,he3,he4] at hcard
            · norm_num [he0,he1,he2,he3,he4] at hcard
            · exfalso
              simp only [he0,he1,he2,he3,he4,neg_one_mul,zero_mul,one_mul] at hsum
              linarith only [hsum,hab,hbc,hcd,hde]
          · rcases hw4 with he4 | he4 | he4
            · norm_num [he0,he1,he2,he3,he4] at hcard
            · exfalso
              simp only [he0,he1,he2,he3,he4,neg_one_mul,zero_mul,one_mul] at hsum
              linarith only [hsum,hab,hbc,hcd,hde]
            · norm_num [he0,he1,he2,he3,he4] at hcard
        · rcases hw3 with he3 | he3 | he3
          · rcases hw4 with he4 | he4 | he4
            · norm_num [he0,he1,he2,he3,he4] at hcard
            · norm_num [he0,he1,he2,he3,he4] at hcard
            · exfalso
              simp only [he0,he1,he2,he3,he4,neg_one_mul,zero_mul,one_mul] at hsum
              linarith only [hsum,hab,hbc,hcd,hde]
          · rcases hw4 with he4 | he4 | he4
            · norm_num [he0,he1,he2,he3,he4] at hcard
            · exfalso
              simp only [he0,he1,he2,he3,he4,neg_one_mul,zero_mul,one_mul] at hsum
              linarith only [hsum,hab,hbc,hcd,hde]
            · norm_num [he0,he1,he2,he3,he4] at hcard
          · rcases hw4 with he4 | he4 | he4
            · exfalso
              simp only [he0,he1,he2,he3,he4,neg_one_mul,zero_mul,one_mul] at hsum
              apply hq2
              linarith only [hsum]
            · norm_num [he0,he1,he2,he3,he4] at hcard
            · norm_num [he0,he1,he2,he3,he4] at hcard
        · rcases hw3 with he3 | he3 | he3
          · rcases hw4 with he4 | he4 | he4
            · norm_num [he0,he1,he2,he3,he4] at hcard
            · exfalso
              simp only [he0,he1,he2,he3,he4,neg_one_mul,zero_mul,one_mul] at hsum
              apply hq0
              linarith only [hsum]
            · norm_num [he0,he1,he2,he3,he4] at hcard
          · rcases hw4 with he4 | he4 | he4
            · exfalso
              simp only [he0,he1,he2,he3,he4,neg_one_mul,zero_mul,one_mul] at hsum
              apply hq1
              linarith only [hsum]
            · norm_num [he0,he1,he2,he3,he4] at hcard
            · norm_num [he0,he1,he2,he3,he4] at hcard
          · rcases hw4 with he4 | he4 | he4
            · norm_num [he0,he1,he2,he3,he4] at hcard
            · norm_num [he0,he1,he2,he3,he4] at hcard
            · norm_num [he0,he1,he2,he3,he4] at hcard
    · rcases hw1 with he1 | he1 | he1
      · rcases hw2 with he2 | he2 | he2
        · rcases hw3 with he3 | he3 | he3
          · rcases hw4 with he4 | he4 | he4
            · norm_num [he0,he1,he2,he3,he4] at hcard
            · norm_num [he0,he1,he2,he3,he4] at hcard
            · norm_num [he0,he1,he2,he3,he4] at hcard
          · rcases hw4 with he4 | he4 | he4
            · norm_num [he0,he1,he2,he3,he4] at hcard
            · norm_num [he0,he1,he2,he3,he4] at hcard
            · norm_num [he0,he1,he2,he3,he4] at hcard
          · rcases hw4 with he4 | he4 | he4
            · norm_num [he0,he1,he2,he3,he4] at hcard
            · norm_num [he0,he1,he2,he3,he4] at hcard
            · exfalso
              simp only [he0,he1,he2,he3,he4,neg_one_mul,zero_mul,one_mul] at hsum
              linarith only [hsum,hab,hbc,hcd,hde]
        · rcases hw3 with he3 | he3 | he3
          · rcases hw4 with he4 | he4 | he4
            · norm_num [he0,he1,he2,he3,he4] at hcard
            · norm_num [he0,he1,he2,he3,he4] at hcard
            · norm_num [he0,he1,he2,he3,he4] at hcard
          · rcases hw4 with he4 | he4 | he4
            · norm_num [he0,he1,he2,he3,he4] at hcard
            · norm_num [he0,he1,he2,he3,he4] at hcard
            · exfalso
              simp only [he0,he1,he2,he3,he4,neg_one_mul,zero_mul,one_mul] at hsum
              linarith only [hsum,hab,hbc,hcd,hde]
          · rcases hw4 with he4 | he4 | he4
            · norm_num [he0,he1,he2,he3,he4] at hcard
            · exfalso
              simp only [he0,he1,he2,he3,he4,neg_one_mul,zero_mul,one_mul] at hsum
              linarith only [hsum,hab,hbc,hcd,hde]
            · norm_num [he0,he1,he2,he3,he4] at hcard
        · rcases hw3 with he3 | he3 | he3
          · rcases hw4 with he4 | he4 | he4
            · norm_num [he0,he1,he2,he3,he4] at hcard
            · norm_num [he0,he1,he2,he3,he4] at hcard
            · exfalso
              simp only [he0,he1,he2,he3,he4,neg_one_mul,zero_mul,one_mul] at hsum
              linarith only [hsum,hab,hbc,hcd,hde]
          · rcases hw4 with he4 | he4 | he4
            · norm_num [he0,he1,he2,he3,he4] at hcard
            · exfalso
              simp only [he0,he1,he2,he3,he4,neg_one_mul,zero_mul,one_mul] at hsum
              linarith only [hsum,hab,hbc,hcd,hde]
            · norm_num [he0,he1,he2,he3,he4] at hcard
          · rcases hw4 with he4 | he4 | he4
            · exfalso
              simp only [he0,he1,he2,he3,he4,neg_one_mul,zero_mul,one_mul] at hsum
              apply hq4
              linarith only [hsum]
            · norm_num [he0,he1,he2,he3,he4] at hcard
            · norm_num [he0,he1,he2,he3,he4] at hcard
      · rcases hw2 with he2 | he2 | he2
        · rcases hw3 with he3 | he3 | he3
          · rcases hw4 with he4 | he4 | he4
            · norm_num [he0,he1,he2,he3,he4] at hcard
            · norm_num [he0,he1,he2,he3,he4] at hcard
            · norm_num [he0,he1,he2,he3,he4] at hcard
          · rcases hw4 with he4 | he4 | he4
            · norm_num [he0,he1,he2,he3,he4] at hcard
            · norm_num [he0,he1,he2,he3,he4] at hcard
            · exfalso
              simp only [he0,he1,he2,he3,he4,neg_one_mul,zero_mul,one_mul] at hsum
              linarith only [hsum,hab,hbc,hcd,hde]
          · rcases hw4 with he4 | he4 | he4
            · norm_num [he0,he1,he2,he3,he4] at hcard
            · exfalso
              simp only [he0,he1,he2,he3,he4,neg_one_mul,zero_mul,one_mul] at hsum
              linarith only [hsum,hab,hbc,hcd,hde]
            · norm_num [he0,he1,he2,he3,he4] at hcard
        · rcases hw3 with he3 | he3 | he3
          · rcases hw4 with he4 | he4 | he4
            · norm_num [he0,he1,he2,he3,he4] at hcard
            · norm_num [he0,he1,he2,he3,he4] at hcard
            · exfalso
              simp only [he0,he1,he2,he3,he4,neg_one_mul,zero_mul,one_mul] at hsum
              linarith only [hsum,hab,hbc,hcd,hde]
          · rcases hw4 with he4 | he4 | he4
            · norm_num [he0,he1,he2,he3,he4] at hcard
            · exact ⟨he0, he1, he2, he3, he4⟩
            · norm_num [he0,he1,he2,he3,he4] at hcard
          · rcases hw4 with he4 | he4 | he4
            · exfalso
              simp only [he0,he1,he2,he3,he4,neg_one_mul,zero_mul,one_mul] at hsum
              linarith only [hsum,hab,hbc,hcd,hde]
            · norm_num [he0,he1,he2,he3,he4] at hcard
            · norm_num [he0,he1,he2,he3,he4] at hcard
        · rcases hw3 with he3 | he3 | he3
          · rcases hw4 with he4 | he4 | he4
            · norm_num [he0,he1,he2,he3,he4] at hcard
            · exfalso
              simp only [he0,he1,he2,he3,he4,neg_one_mul,zero_mul,one_mul] at hsum
              linarith only [hsum,hab,hbc,hcd,hde]
            · norm_num [he0,he1,he2,he3,he4] at hcard
          · rcases hw4 with he4 | he4 | he4
            · exfalso
              simp only [he0,he1,he2,he3,he4,neg_one_mul,zero_mul,one_mul] at hsum
              linarith only [hsum,hab,hbc,hcd,hde]
            · norm_num [he0,he1,he2,he3,he4] at hcard
            · norm_num [he0,he1,he2,he3,he4] at hcard
          · rcases hw4 with he4 | he4 | he4
            · norm_num [he0,he1,he2,he3,he4] at hcard
            · norm_num [he0,he1,he2,he3,he4] at hcard
            · norm_num [he0,he1,he2,he3,he4] at hcard
      · rcases hw2 with he2 | he2 | he2
        · rcases hw3 with he3 | he3 | he3
          · rcases hw4 with he4 | he4 | he4
            · norm_num [he0,he1,he2,he3,he4] at hcard
            · norm_num [he0,he1,he2,he3,he4] at hcard
            · exfalso
              simp only [he0,he1,he2,he3,he4,neg_one_mul,zero_mul,one_mul] at hsum
              apply hq4
              linarith only [hsum]
          · rcases hw4 with he4 | he4 | he4
            · norm_num [he0,he1,he2,he3,he4] at hcard
            · exfalso
              simp only [he0,he1,he2,he3,he4,neg_one_mul,zero_mul,one_mul] at hsum
              linarith only [hsum,hab,hbc,hcd,hde]
            · norm_num [he0,he1,he2,he3,he4] at hcard
          · rcases hw4 with he4 | he4 | he4
            · exfalso
              simp only [he0,he1,he2,he3,he4,neg_one_mul,zero_mul,one_mul] at hsum
              linarith only [hsum,hab,hbc,hcd,hde]
            · norm_num [he0,he1,he2,he3,he4] at hcard
            · norm_num [he0,he1,he2,he3,he4] at hcard
        · rcases hw3 with he3 | he3 | he3
          · rcases hw4 with he4 | he4 | he4
            · norm_num [he0,he1,he2,he3,he4] at hcard
            · exfalso
              simp only [he0,he1,he2,he3,he4,neg_one_mul,zero_mul,one_mul] at hsum
              linarith only [hsum,hab,hbc,hcd,hde]
            · norm_num [he0,he1,he2,he3,he4] at hcard
          · rcases hw4 with he4 | he4 | he4
            · exfalso
              simp only [he0,he1,he2,he3,he4,neg_one_mul,zero_mul,one_mul] at hsum
              linarith only [hsum,hab,hbc,hcd,hde]
            · norm_num [he0,he1,he2,he3,he4] at hcard
            · norm_num [he0,he1,he2,he3,he4] at hcard
          · rcases hw4 with he4 | he4 | he4
            · norm_num [he0,he1,he2,he3,he4] at hcard
            · norm_num [he0,he1,he2,he3,he4] at hcard
            · norm_num [he0,he1,he2,he3,he4] at hcard
        · rcases hw3 with he3 | he3 | he3
          · rcases hw4 with he4 | he4 | he4
            · exfalso
              simp only [he0,he1,he2,he3,he4,neg_one_mul,zero_mul,one_mul] at hsum
              linarith only [hsum,hab,hbc,hcd,hde]
            · norm_num [he0,he1,he2,he3,he4] at hcard
            · norm_num [he0,he1,he2,he3,he4] at hcard
          · rcases hw4 with he4 | he4 | he4
            · norm_num [he0,he1,he2,he3,he4] at hcard
            · norm_num [he0,he1,he2,he3,he4] at hcard
            · norm_num [he0,he1,he2,he3,he4] at hcard
          · rcases hw4 with he4 | he4 | he4
            · norm_num [he0,he1,he2,he3,he4] at hcard
            · norm_num [he0,he1,he2,he3,he4] at hcard
            · norm_num [he0,he1,he2,he3,he4] at hcard
    · rcases hw1 with he1 | he1 | he1
      · rcases hw2 with he2 | he2 | he2
        · rcases hw3 with he3 | he3 | he3
          · rcases hw4 with he4 | he4 | he4
            · norm_num [he0,he1,he2,he3,he4] at hcard
            · norm_num [he0,he1,he2,he3,he4] at hcard
            · norm_num [he0,he1,he2,he3,he4] at hcard
          · rcases hw4 with he4 | he4 | he4
            · norm_num [he0,he1,he2,he3,he4] at hcard
            · norm_num [he0,he1,he2,he3,he4] at hcard
            · exfalso
              simp only [he0,he1,he2,he3,he4,neg_one_mul,zero_mul,one_mul] at hsum
              apply hq1
              linarith only [hsum]
          · rcases hw4 with he4 | he4 | he4
            · norm_num [he0,he1,he2,he3,he4] at hcard
            · exfalso
              simp only [he0,he1,he2,he3,he4,neg_one_mul,zero_mul,one_mul] at hsum
              apply hq0
              linarith only [hsum]
            · norm_num [he0,he1,he2,he3,he4] at hcard
        · rcases hw3 with he3 | he3 | he3
          · rcases hw4 with he4 | he4 | he4
            · norm_num [he0,he1,he2,he3,he4] at hcard
            · norm_num [he0,he1,he2,he3,he4] at hcard
            · exfalso
              simp only [he0,he1,he2,he3,he4,neg_one_mul,zero_mul,one_mul] at hsum
              apply hq2
              linarith only [hsum]
          · rcases hw4 with he4 | he4 | he4
            · norm_num [he0,he1,he2,he3,he4] at hcard
            · exfalso
              simp only [he0,he1,he2,he3,he4,neg_one_mul,zero_mul,one_mul] at hsum
              linarith only [hsum,hab,hbc,hcd,hde]
            · norm_num [he0,he1,he2,he3,he4] at hcard
          · rcases hw4 with he4 | he4 | he4
            · exfalso
              simp only [he0,he1,he2,he3,he4,neg_one_mul,zero_mul,one_mul] at hsum
              linarith only [hsum,hab,hbc,hcd,hde]
            · norm_num [he0,he1,he2,he3,he4] at hcard
            · norm_num [he0,he1,he2,he3,he4] at hcard
        · rcases hw3 with he3 | he3 | he3
          · rcases hw4 with he4 | he4 | he4
            · norm_num [he0,he1,he2,he3,he4] at hcard
            · exfalso
              simp only [he0,he1,he2,he3,he4,neg_one_mul,zero_mul,one_mul] at hsum
              linarith only [hsum,hab,hbc,hcd,hde]
            · norm_num [he0,he1,he2,he3,he4] at hcard
          · rcases hw4 with he4 | he4 | he4
            · exfalso
              simp only [he0,he1,he2,he3,he4,neg_one_mul,zero_mul,one_mul] at hsum
              linarith only [hsum,hab,hbc,hcd,hde]
            · norm_num [he0,he1,he2,he3,he4] at hcard
            · norm_num [he0,he1,he2,he3,he4] at hcard
          · rcases hw4 with he4 | he4 | he4
            · norm_num [he0,he1,he2,he3,he4] at hcard
            · norm_num [he0,he1,he2,he3,he4] at hcard
            · norm_num [he0,he1,he2,he3,he4] at hcard
      · rcases hw2 with he2 | he2 | he2
        · rcases hw3 with he3 | he3 | he3
          · rcases hw4 with he4 | he4 | he4
            · norm_num [he0,he1,he2,he3,he4] at hcard
            · norm_num [he0,he1,he2,he3,he4] at hcard
            · exfalso
              simp only [he0,he1,he2,he3,he4,neg_one_mul,zero_mul,one_mul] at hsum
              apply hq3
              linarith only [hsum]
          · rcases hw4 with he4 | he4 | he4
            · norm_num [he0,he1,he2,he3,he4] at hcard
            · exfalso
              simp only [he0,he1,he2,he3,he4,neg_one_mul,zero_mul,one_mul] at hsum
              linarith only [hsum,hab,hbc,hcd,hde]
            · norm_num [he0,he1,he2,he3,he4] at hcard
          · rcases hw4 with he4 | he4 | he4
            · exfalso
              simp only [he0,he1,he2,he3,he4,neg_one_mul,zero_mul,one_mul] at hsum
              linarith only [hsum,hab,hbc,hcd,hde]
            · norm_num [he0,he1,he2,he3,he4] at hcard
            · norm_num [he0,he1,he2,he3,he4] at hcard
        · rcases hw3 with he3 | he3 | he3
          · rcases hw4 with he4 | he4 | he4
            · norm_num [he0,he1,he2,he3,he4] at hcard
            · exfalso
              simp only [he0,he1,he2,he3,he4,neg_one_mul,zero_mul,one_mul] at hsum
              linarith only [hsum,hab,hbc,hcd,hde]
            · norm_num [he0,he1,he2,he3,he4] at hcard
          · rcases hw4 with he4 | he4 | he4
            · exfalso
              simp only [he0,he1,he2,he3,he4,neg_one_mul,zero_mul,one_mul] at hsum
              linarith only [hsum,hab,hbc,hcd,hde]
            · norm_num [he0,he1,he2,he3,he4] at hcard
            · norm_num [he0,he1,he2,he3,he4] at hcard
          · rcases hw4 with he4 | he4 | he4
            · norm_num [he0,he1,he2,he3,he4] at hcard
            · norm_num [he0,he1,he2,he3,he4] at hcard
            · norm_num [he0,he1,he2,he3,he4] at hcard
        · rcases hw3 with he3 | he3 | he3
          · rcases hw4 with he4 | he4 | he4
            · exfalso
              simp only [he0,he1,he2,he3,he4,neg_one_mul,zero_mul,one_mul] at hsum
              linarith only [hsum,hab,hbc,hcd,hde]
            · norm_num [he0,he1,he2,he3,he4] at hcard
            · norm_num [he0,he1,he2,he3,he4] at hcard
          · rcases hw4 with he4 | he4 | he4
            · norm_num [he0,he1,he2,he3,he4] at hcard
            · norm_num [he0,he1,he2,he3,he4] at hcard
            · norm_num [he0,he1,he2,he3,he4] at hcard
          · rcases hw4 with he4 | he4 | he4
            · norm_num [he0,he1,he2,he3,he4] at hcard
            · norm_num [he0,he1,he2,he3,he4] at hcard
            · norm_num [he0,he1,he2,he3,he4] at hcard
      · rcases hw2 with he2 | he2 | he2
        · rcases hw3 with he3 | he3 | he3
          · rcases hw4 with he4 | he4 | he4
            · norm_num [he0,he1,he2,he3,he4] at hcard
            · exfalso
              simp only [he0,he1,he2,he3,he4,neg_one_mul,zero_mul,one_mul] at hsum
              linarith only [hsum,hab,hbc,hcd,hde]
            · norm_num [he0,he1,he2,he3,he4] at hcard
          · rcases hw4 with he4 | he4 | he4
            · exfalso
              simp only [he0,he1,he2,he3,he4,neg_one_mul,zero_mul,one_mul] at hsum
              linarith only [hsum,hab,hbc,hcd,hde]
            · norm_num [he0,he1,he2,he3,he4] at hcard
            · norm_num [he0,he1,he2,he3,he4] at hcard
          · rcases hw4 with he4 | he4 | he4
            · norm_num [he0,he1,he2,he3,he4] at hcard
            · norm_num [he0,he1,he2,he3,he4] at hcard
            · norm_num [he0,he1,he2,he3,he4] at hcard
        · rcases hw3 with he3 | he3 | he3
          · rcases hw4 with he4 | he4 | he4
            · exfalso
              simp only [he0,he1,he2,he3,he4,neg_one_mul,zero_mul,one_mul] at hsum
              linarith only [hsum,hab,hbc,hcd,hde]
            · norm_num [he0,he1,he2,he3,he4] at hcard
            · norm_num [he0,he1,he2,he3,he4] at hcard
          · rcases hw4 with he4 | he4 | he4
            · norm_num [he0,he1,he2,he3,he4] at hcard
            · norm_num [he0,he1,he2,he3,he4] at hcard
            · norm_num [he0,he1,he2,he3,he4] at hcard
          · rcases hw4 with he4 | he4 | he4
            · norm_num [he0,he1,he2,he3,he4] at hcard
            · norm_num [he0,he1,he2,he3,he4] at hcard
            · norm_num [he0,he1,he2,he3,he4] at hcard
        · rcases hw3 with he3 | he3 | he3
          · rcases hw4 with he4 | he4 | he4
            · norm_num [he0,he1,he2,he3,he4] at hcard
            · norm_num [he0,he1,he2,he3,he4] at hcard
            · norm_num [he0,he1,he2,he3,he4] at hcard
          · rcases hw4 with he4 | he4 | he4
            · norm_num [he0,he1,he2,he3,he4] at hcard
            · norm_num [he0,he1,he2,he3,he4] at hcard
            · norm_num [he0,he1,he2,he3,he4] at hcard
          · rcases hw4 with he4 | he4 | he4
            · norm_num [he0,he1,he2,he3,he4] at hcard
            · norm_num [he0,he1,he2,he3,he4] at hcard
            · norm_num [he0,he1,he2,he3,he4] at hcard
  rcases hz with ⟨ha,hb,hc,hd,he⟩
  simp only [Finset.mem_insert, Finset.mem_singleton] at hx
  rcases hx with h|h|h|h|h <;> subst x <;> assumption

theorem affine_eight_int (P : Finset ℤ) (hP : 8 ≤ P.card) :
    ∃ S : Finset ℤ, S ⊆ P ∧ S.card = 5 ∧
      ∀ w : ℤ → ℤ, (∀ x ∈ S, w x = -1 ∨ w x = 0 ∨ w x = 1) →
        (∑ x ∈ S, w x) = 0 → (∑ x ∈ S, w x*x) = 0 → ∀ x ∈ S, w x = 0 := by
  classical
  by_contra h
  have hNo : ∀ a b c d e : ℤ, a∈P → b∈P → c∈P → d∈P → e∈P →
      a<b → b<c → c<d → d<e →
      a+d = b+c ∨ a+e = b+c ∨ a+e = b+d ∨ a+e = c+d ∨ b+e = c+d := by
    intro a b c d e ha hb hc hd he hab hbc hcd hde
    by_contra hn
    push_neg at hn
    rcases hn with ⟨q0,q1,q2,q3,q4⟩
    have hsub : ({a,b,c,d,e}:Finset ℤ) ⊆ P := by
      intro z hz
      simp only [Finset.mem_insert,Finset.mem_singleton] at hz
      rcases hz with rfl|rfl|rfl|rfl|rfl <;> assumption
    have hn01 : a ≠ b := by intro hbad; linarith only [hab,hbc,hcd,hde,hbad]
    have hn02 : a ≠ c := by intro hbad; linarith only [hab,hbc,hcd,hde,hbad]
    have hn03 : a ≠ d := by intro hbad; linarith only [hab,hbc,hcd,hde,hbad]
    have hn04 : a ≠ e := by intro hbad; linarith only [hab,hbc,hcd,hde,hbad]
    have hm0 : a ∉ ({b,c,d,e} : Finset ℤ) := by simp [hn01, hn02, hn03, hn04]
    have hn12 : b ≠ c := by intro hbad; linarith only [hab,hbc,hcd,hde,hbad]
    have hn13 : b ≠ d := by intro hbad; linarith only [hab,hbc,hcd,hde,hbad]
    have hn14 : b ≠ e := by intro hbad; linarith only [hab,hbc,hcd,hde,hbad]
    have hm1 : b ∉ ({c,d,e} : Finset ℤ) := by simp [hn12, hn13, hn14]
    have hn23 : c ≠ d := by intro hbad; linarith only [hab,hbc,hcd,hde,hbad]
    have hn24 : c ≠ e := by intro hbad; linarith only [hab,hbc,hcd,hde,hbad]
    have hm2 : c ∉ ({d,e} : Finset ℤ) := by simp [hn23, hn24]
    have hn34 : d ≠ e := by intro hbad; linarith only [hab,hbc,hcd,hde,hbad]
    have hm3 : d ∉ ({e} : Finset ℤ) := by simp [hn34]
    have hcard : ({a,b,c,d,e}:Finset ℤ).card = 5 := by
      rw [Finset.card_insert_of_notMem hm0,Finset.card_insert_of_notMem hm1,
        Finset.card_insert_of_notMem hm2,Finset.card_insert_of_notMem hm3]
      simp
    exact h ⟨{a,b,c,d,e},hsub,hcard,five_sorted_affine_free a b c d e hab hbc hcd hde q0 q1 q2 q3 q4⟩
  obtain ⟨U,hUP,hUc⟩ := Finset.exists_subset_card_eq hP
  let f := U.orderEmbOfFin hUc
  have hm : ∀ i : Fin 8, f i ∈ P := fun i => hUP (Finset.orderEmbOfFin_mem U hUc i)
  have hl : ∀ i j : Fin 8, i < j → f i < f j := fun i j hij => f.strictMono hij
  apply affine_eight_ordered_five_tests (f 0) (f 1) (f 2) (f 3) (f 4) (f 5) (f 6) (f 7)
    (hl 0 1 (by decide)) (hl 1 2 (by decide)) (hl 2 3 (by decide)) (hl 3 4 (by decide)) (hl 4 5 (by decide)) (hl 5 6 (by decide)) (hl 6 7 (by decide))
  exact ⟨
    hNo (f 0) (f 1) (f 2) (f 3) (f 7) (hm 0) (hm 1) (hm 2) (hm 3) (hm 7) (hl 0 1 (by decide)) (hl 1 2 (by decide)) (hl 2 3 (by decide)) (hl 3 7 (by decide)),
    hNo (f 0) (f 1) (f 2) (f 4) (f 7) (hm 0) (hm 1) (hm 2) (hm 4) (hm 7) (hl 0 1 (by decide)) (hl 1 2 (by decide)) (hl 2 4 (by decide)) (hl 4 7 (by decide)),
    hNo (f 0) (f 2) (f 5) (f 6) (f 7) (hm 0) (hm 2) (hm 5) (hm 6) (hm 7) (hl 0 2 (by decide)) (hl 2 5 (by decide)) (hl 5 6 (by decide)) (hl 6 7 (by decide)),
    hNo (f 0) (f 3) (f 5) (f 6) (f 7) (hm 0) (hm 3) (hm 5) (hm 6) (hm 7) (hl 0 3 (by decide)) (hl 3 5 (by decide)) (hl 5 6 (by decide)) (hl 6 7 (by decide)),
    hNo (f 1) (f 2) (f 3) (f 5) (f 7) (hm 1) (hm 2) (hm 3) (hm 5) (hm 7) (hl 1 2 (by decide)) (hl 2 3 (by decide)) (hl 3 5 (by decide)) (hl 5 7 (by decide))⟩

def AffineFree (S : Finset ℤ) : Prop :=
  ∀ w : ℤ → ℤ, (∀ x ∈ S, w x = -1 ∨ w x = 0 ∨ w x = 1) →
    (∑ x ∈ S, w x) = 0 →
    (∑ x ∈ S, w x * x) = 0 →
    ∀ x ∈ S, w x = 0

theorem affine_free_double_translate (S : Finset ℤ) (p : ℤ) (hS : AffineFree S) :
    AffineFree (S.image (fun x : ℤ => 2*x+p)) := by
  classical
  have hi : Function.Injective (fun x : ℤ => 2*x+p) := by
    intro x y h
    dsimp at h
    omega
  intro w hw hcard hsum z hz
  rw [Finset.sum_image hi.injOn] at hcard hsum
  let v : ℤ → ℤ := fun x => w (2*x+p)
  have hv : ∀ x ∈ S, v x = -1 ∨ v x = 0 ∨ v x = 1 := by
    intro x hx
    exact hw (2*x+p) (Finset.mem_image_of_mem _ hx)
  have hc : (∑ x ∈ S, v x) = 0 := hcard
  have he : (∑ x ∈ S, w (2*x+p)*(2*x+p)) =
      2*(∑ x ∈ S, v x*x) + p*(∑ x ∈ S, v x) := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro x hx
    dsimp [v]
    ring
  have hs : (∑ x ∈ S, v x*x) = 0 := by rw [hc, mul_zero, add_zero] at he; omega
  obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hz
  exact hS v hv hc hs x hx

theorem affine_free_parity_extension (S : Finset ℤ) (z p : ℤ)
    (hS : AffineFree S) (hp : ∀ x ∈ S, x % 2 = p) (hz : z % 2 ≠ p) :
    AffineFree (insert z S) := by
  classical
  have hnot : z ∉ S := fun h => hz (hp z h)
  intro w hw hcard hsum x hx
  rw [Finset.sum_insert hnot] at hcard hsum
  have he : (∑ y ∈ S, w y*y) =
      2*(∑ y ∈ S, w y*(y/2)) + p*(∑ y ∈ S, w y) := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro y hy
    have hy0 := hp y hy
    have hy1 : y = 2*(y/2)+p := by omega
    calc w y*y = w y*(2*(y/2)+p) := congrArg (fun a => w y*a) hy1
         _ = _ := by ring
  have hwz : w z = 0 := by
    by_cases hne : S.Nonempty
    · obtain ⟨y,hy⟩ := hne
      have hypar := hp y hy
      have hp0 : 0 ≤ p := by omega
      have hp2 : p < 2 := by omega
      have hw0 := hw z (Finset.mem_insert_self _ _)
      have hpc : p*(∑ y ∈ S, w y) = -(p*w z) := by
        have hc : (∑ y ∈ S, w y) = -w z := by omega
        rw [hc, mul_neg]
      rw [he,hpc] at hsum
      rcases hw0 with h | h | h
      · rw [h,neg_one_mul,mul_neg,mul_one,neg_neg] at hsum
        exfalso
        apply hz
        omega
      · exact h
      · rw [h,one_mul,mul_one] at hsum
        exfalso
        apply hz
        omega
    · have he : S = ∅ := Finset.not_nonempty_iff_eq_empty.mp hne
      simpa [he] using hcard
  have hc : (∑ y ∈ S, w y) = 0 := by omega
  have hs : (∑ y ∈ S, w y*y) = 0 := by simpa [hwz] using hsum
  rcases Finset.mem_insert.mp hx with rfl | hx
  · exact hwz
  · exact hS w (fun y hy => hw y (Finset.mem_insert_of_mem hy)) hc hs x hx



theorem exists_affine_free_sharp8 (P : Finset ℤ) (t : ℕ)
    (hp : ∀ x ∈ P, 0 ≤ x) (hc : 7*2^t < P.card) :
    ∃ S : Finset ℤ, S ⊆ P ∧ S.card = t+5 ∧ AffineFree S := by
  classical
  have go : ∀ N : ℕ, ∀ P : Finset ℤ, ∀ t : ℕ,
      (∀ x ∈ P, 0 ≤ x) → (∀ x ∈ P, x ≤ (N : ℤ)) →
      7*2^t < P.card →
      ∃ S : Finset ℤ, S ⊆ P ∧ S.card = t+5 ∧ AffineFree S := by
    clear P t hp hc
    intro N
    induction N using Nat.strong_induction_on with
    | ind N ih =>
      intro P t hp hb hc
      cases t with
      | zero =>
        obtain ⟨U,hU,hUc,hUf⟩ := affine_eight_int P (by simp at hc; omega)
        exact ⟨U,hU,by omega,hUf⟩
      | succ t =>
        have hpow : 7*2^(t+1) = 2*(7*2^t) := by rw [pow_succ]; omega
        have hcard : 2*(7*2^t) < P.card := by simpa [Nat.succ_eq_add_one, hpow] using hc
        have hP2 : 2 ≤ P.card := by
          have h2 : 0 < (2:ℕ)^t := pow_pos (by decide) _
          omega
        have hN : 0 < N := by
          by_contra h
          have hzero : N=0 := by omega
          have hsub : P ⊆ ({0} : Finset ℤ) := by
            intro x hx
            have h0 := hp x hx
            have h1 := hb x hx
            have he : x=0 := by omega
            simp [he]
          have hh := Finset.card_le_card hsub
          simp at hh
          omega
        have hhalf : N/2 < N := by omega
        let E := P.filter (fun x => x % 2 = 0)
        let O := P.filter (fun x => x % 2 = 1)
        have hE : E ⊆ P := Finset.filter_subset _ _
        have hO : O ⊆ P := Finset.filter_subset _ _
        have hdis : Disjoint E O := by
          apply Finset.disjoint_left.mpr
          intro x hxe hxo
          have he := (Finset.mem_filter.mp hxe).2
          have ho := (Finset.mem_filter.mp hxo).2
          omega
        have hun : E ∪ O = P := by
          ext x
          constructor
          · intro hx
            rcases Finset.mem_union.mp hx with h | h
            · exact hE h
            · exact hO h
          · intro hx
            apply Finset.mem_union.mpr
            by_cases h : x % 2 = 0
            · left; exact Finset.mem_filter.mpr ⟨hx,h⟩
            · right; exact Finset.mem_filter.mpr ⟨hx,by omega⟩
        have hpartition : E.card + O.card = P.card := by
          rw [← Finset.card_union_of_disjoint hdis,hun]
        have pull : ∀ (C : Finset ℤ) (p : ℤ) (s : ℕ),
            C ⊆ P → (∀ x ∈ C, x % 2 = p) → 7*2^s < C.card →
            ∃ U : Finset ℤ, U ⊆ C ∧ U.card = s+5 ∧ AffineFree U := by
          intro C p s hCP hpC hcC
          let Q := C.image (fun x : ℤ => x/2)
          have hi : Set.InjOn (fun x : ℤ => x/2) ↑C := by
            intro x hx y hy heq
            have h1 := hpC x hx
            have h2 := hpC y hy
            change x/2=y/2 at heq
            omega
          have hQcard : 7*2^s < Q.card := by
            change 7*2^s < (C.image (fun x : ℤ => x/2)).card
            rw [Finset.card_image_of_injOn hi]
            exact hcC
          have hQpos : ∀ y ∈ Q, 0 ≤ y := by
            intro y hy
            obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hy
            have hh := hp x (hCP hx)
            omega
          have hQbound : ∀ y ∈ Q, y ≤ ((N/2 : ℕ) : ℤ) := by
            intro y hy
            obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hy
            have hh := hb x (hCP hx)
            omega
          obtain ⟨V,hV,hVc,hVf⟩ := ih (N/2) hhalf Q s hQpos hQbound hQcard
          let U := V.image (fun y : ℤ => 2*y+p)
          have hm : Function.Injective (fun y : ℤ => 2*y+p) := by
            intro x y hh
            dsimp at hh
            omega
          refine ⟨U,?_,?_,affine_free_double_translate V p hVf⟩
          · intro x hx
            obtain ⟨y,hy,rfl⟩ := Finset.mem_image.mp hx
            obtain ⟨z,hz,heq⟩ := Finset.mem_image.mp (hV hy)
            have hpz := hpC z hz
            have he : 2*y+p=z := by omega
            rwa [he]
          · change (V.image (fun y : ℤ => 2*y+p)).card = s+5
            rw [Finset.card_image_of_injective V hm]
            exact hVc
        by_cases hEO : O.card ≤ E.card
        · have hEcard : 7*2^t < E.card := by omega
          by_cases hne : O.Nonempty
          · obtain ⟨z,hz⟩ := hne
            have hzOdd := (Finset.mem_filter.mp hz).2
            obtain ⟨U,hU,hUc,hUf⟩ := pull E 0 t hE (fun x hx => (Finset.mem_filter.mp hx).2) hEcard
            have hpar : ∀ x ∈ U, x%2=0 := fun x hx => (Finset.mem_filter.mp (hU hx)).2
            have hnot : z ∉ U := by intro hzU; have hh := hpar z hzU; omega
            refine ⟨insert z U,?_,?_,affine_free_parity_extension U z 0 hUf hpar (by omega)⟩
            · intro x hx
              rcases Finset.mem_insert.mp hx with h | h
              · rw [h]; exact hO hz
              · exact hE (hU h)
            · rw [Finset.card_insert_of_notMem hnot,hUc]
          · have heq : E = P := by
              have hOempty : O = ∅ := Finset.not_nonempty_iff_eq_empty.mp hne
              simpa [hOempty] using hun
            have hEc : 7*2^(t+1) < E.card := by rw [heq,hpow]; exact hcard
            obtain ⟨U,hU,hUc,hUf⟩ := pull E 0 (t+1) hE (fun x hx => (Finset.mem_filter.mp hx).2) hEc
            exact ⟨U,hU.trans hE,by omega,hUf⟩
        · have hOcard : 7*2^t < O.card := by omega
          by_cases hne : E.Nonempty
          · obtain ⟨z,hz⟩ := hne
            have hzEven := (Finset.mem_filter.mp hz).2
            obtain ⟨U,hU,hUc,hUf⟩ := pull O 1 t hO (fun x hx => (Finset.mem_filter.mp hx).2) hOcard
            have hpar : ∀ x ∈ U, x%2=1 := fun x hx => (Finset.mem_filter.mp (hU hx)).2
            have hnot : z ∉ U := by intro hzU; have hh := hpar z hzU; omega
            refine ⟨insert z U,?_,?_,affine_free_parity_extension U z 1 hUf hpar (by omega)⟩
            · intro x hx
              rcases Finset.mem_insert.mp hx with h | h
              · rw [h]; exact hE hz
              · exact hO (hU h)
            · rw [Finset.card_insert_of_notMem hnot,hUc]
          · have heq : O = P := by
              have hEempty : E = ∅ := Finset.not_nonempty_iff_eq_empty.mp hne
              simpa [hEempty] using hun
            have hOc : 7*2^(t+1) < O.card := by rw [heq,hpow]; exact hcard
            obtain ⟨U,hU,hUc,hUf⟩ := pull O 1 (t+1) hO (fun x hx => (Finset.mem_filter.mp hx).2) hOc
            exact ⟨U,hU.trans hO,by omega,hUf⟩
  let N := ∑ x ∈ P, x.natAbs
  apply go N P t hp
  · intro x hx
    have hle : x.natAbs ≤ N := Finset.single_le_sum (fun y hy => Nat.zero_le y.natAbs) hx
    have hh := hp x hx
    omega
  · exact hc


theorem affine_eight_propagation (P : Finset ℤ) (t : ℕ)
    (hp : ∀ x ∈ P, 0 ≤ x) (hc : 7*2^t < P.card) :
    ∃ S : Finset ℤ, S ⊆ P ∧ S.card = t+5 ∧
      ∀ w : ℤ → ℤ, (∀ x ∈ S, w x = -1 ∨ w x = 0 ∨ w x = 1) →
        (∑ x ∈ S, w x) = 0 → (∑ x ∈ S, w x*x) = 0 → ∀ x ∈ S, w x = 0 := exists_affine_free_sharp8 P t hp hc

private theorem residue_sum_repr (S : Finset ℤ) (a q : ℤ)
    (h : ∀ x ∈ S, q ∣ x-a) :
    S.sum id = q * (∑ x ∈ S, (x-a)/q) + a*(S.card : ℤ) := by
  calc
    S.sum id = ∑ x ∈ S, (q*((x-a)/q)+a) := by
      apply Finset.sum_congr rfl
      intro x hx
      have hd := Int.ediv_mul_cancel (h x hx)
      dsimp
      rw [mul_comm q, hd]
      omega
    _ = _ := by
      rw [Finset.sum_add_distrib, Finset.mul_sum]
      simp [nsmul_eq_mul, mul_comm]

private theorem residue_short_no_larger (A B : Finset ℤ) (a q m M : ℤ) (t : ℕ)
    (hq : 0 < q) (hm : 0 < m) (hcop : IsCoprime a q)
    (hratio : 0 < ((t:ℤ)-q)/2 → ((t:ℤ)-q)/2*M ≤ (((t:ℤ)-q)/2+q)*m)
    (hA : ∀ x ∈ A, m ≤ x ∧ x ≤ M ∧ q ∣ x-a)
    (hB : ∀ x ∈ B, m ≤ x ∧ x ≤ M ∧ q ∣ x-a)
    (hc : A.card+B.card ≤ t) (hs : A.sum id = B.sum id)
    (hlt : B.card < A.card) : False := by
  classical
  have ha := residue_sum_repr A a q (fun x hx => (hA x hx).2.2)
  have hb := residue_sum_repr B a q (fun x hx => (hB x hx).2.2)
  let D : ℤ := (A.card:ℤ)-(B.card:ℤ)
  let E : ℤ := (∑ x ∈ B, (x-a)/q) - (∑ x ∈ A, (x-a)/q)
  have he : a*D = q*E := by
    dsimp [D,E]
    nlinarith only [ha,hb,hs] 
  obtain ⟨u,v,hbez⟩ := hcop
  have hd : q ∣ D := by
    refine ⟨u*E+v*D, ?_⟩
    calc
      D = (u*a+v*q)*D := by rw [hbez, one_mul]
      _ = u*(a*D)+v*q*D := by ring
      _ = q*(u*E+v*D) := by rw [he]; ring
  obtain ⟨k,hk⟩ := hd
  have hD : 0 < D := by dsimp [D]; omega
  have hk1 : 1 ≤ k := by
    by_contra hn
    have hk0 : k ≤ 0 := by omega
    have hbad := mul_nonpos_of_nonneg_of_nonpos hq.le hk0
    omega
  have hg : q ≤ D := by
    have h := mul_le_mul_of_nonneg_left hk1 hq.le
    rw [mul_one,←hk] at h
    exact h
  have hgap : (B.card:ℤ)+q ≤ (A.card:ℤ) := by dsimp [D] at hg; omega
  have hlower : (A.card:ℤ)*m ≤ A.sum id := by
    calc
      (A.card:ℤ)*m = ∑ _x ∈ A, m := by simp [nsmul_eq_mul]
      _ ≤ A.sum id := Finset.sum_le_sum (fun x hx => (hA x hx).1)
  have hu : B.sum id ≤ (B.card:ℤ)*M := by
    calc
      B.sum id ≤ ∑ _x ∈ B, M := Finset.sum_le_sum (fun x hx => (hB x hx).2.1)
      _ = _ := by simp [nsmul_eq_mul]
  have hBpos : 0 < (B.card:ℤ) := by
    by_contra hn
    have hz : (B.card:ℤ)=0 := by omega
    have hAp : 0 < (A.card:ℤ) := by omega
    have hmul := mul_pos hAp hm
    rw [hz,zero_mul] at hu
    omega
  let L : ℤ := ((t:ℤ)-q)/2
  have hsmall : (B.card:ℤ) ≤ L := by dsimp [L]; omega
  have hL : 0 < L := by omega
  have hbig : 2 ≤ A.card := by omega
  have hgt : ∃ x ∈ A, m < x := by
    by_contra h
    push_neg at h
    have hsub : A ⊆ ({m} : Finset ℤ) := by
      intro x hx
      have hx1 := (hA x hx).1
      have hx2 := h x hx
      have he : x = m := by omega
      simp [he]
    have hh := Finset.card_le_card hsub
    simp at hh
    omega
  have hl : (A.card : ℤ)*m < A.sum id := by
    calc
      (A.card : ℤ)*m = ∑ _x ∈ A, m := by simp [nsmul_eq_mul]
      _ < A.sum id := Finset.sum_lt_sum (fun x hx => (hA x hx).1) hgt
  have hr : L*M ≤ (L+q)*m := hratio hL
  have hmul := mul_le_mul_of_nonneg_left hr hBpos.le
  have hqm := mul_nonneg hq.le hm.le
  have hqm2 := mul_le_mul_of_nonneg_right hsmall hqm
  have hscaled : L*((B.card:ℤ)*M) ≤ L*(((B.card:ℤ)+q)*m) := by
    nlinarith only [hmul,hqm2]
  have hbound : (B.card:ℤ)*M ≤ ((B.card:ℤ)+q)*m := by
    by_contra hn
    push_neg at hn
    have hbad := mul_lt_mul_of_pos_left hn hL
    omega
  have hmul2 := mul_le_mul_of_nonneg_right hgap hm.le
  omega

theorem residue_short_equal_sum_balanced (A B : Finset ℤ) (a q m M : ℤ) (t : ℕ)
    (hq : 0 < q) (hm : 0 < m) (hcop : IsCoprime a q)
    (hratio : 0 < ((t:ℤ)-q)/2 → ((t:ℤ)-q)/2*M ≤ (((t:ℤ)-q)/2+q)*m)
    (hA : ∀ x ∈ A, m ≤ x ∧ x ≤ M ∧ q ∣ x-a)
    (hB : ∀ x ∈ B, m ≤ x ∧ x ≤ M ∧ q ∣ x-a)
    (hc : A.card+B.card ≤ t) (hs : A.sum id = B.sum id) : A.card=B.card := by
  rcases lt_trichotomy A.card B.card with h | h | h
  · exact False.elim (residue_short_no_larger B A a q m M t hq hm hcop hratio hB hA (by omega) hs.symm h)
  · exact h
  · exact False.elim (residue_short_no_larger A B a q m M t hq hm hcop hratio hA hB hc hs h)

private theorem affine_residue_ternary_free (S : Finset ℤ) (a q m M : ℤ) (t : ℕ)
    (hq : 0<q) (hm : 0<m) (hcop : IsCoprime a q)
    (hratio : 0 < ((t:ℤ)-q)/2 → ((t:ℤ)-q)/2*M ≤ (((t:ℤ)-q)/2+q)*m)
    (hp : ∀ x ∈ S, m ≤ x ∧ x ≤ M ∧ q ∣ x-a)
    (hc : S.card ≤ t) (hf : AffineFree S) :
    ∀ w : ℤ → ℤ, (∀ x ∈ S, w x = -1 ∨ w x = 0 ∨ w x = 1) →
      (∑ x ∈ S, w x*x) = 0 → ∀ x ∈ S, w x = 0 := by
  classical
  intro w hw hsum
  let A := S.filter (fun x => w x=1)
  let B := S.filter (fun x => w x= -1)
  have hA : A ⊆ S := Finset.filter_subset _ _
  have hB : B ⊆ S := Finset.filter_subset _ _
  have hd : Disjoint A B := by
    apply Finset.disjoint_left.mpr
    intro x hxA hxB
    have h1 := (Finset.mem_filter.mp hxA).2
    have h2 := (Finset.mem_filter.mp hxB).2
    omega
  have hu : A ∪ B ⊆ S := Finset.union_subset hA hB
  have hcard : A.card+B.card ≤ t := by
    have h := (Finset.card_le_card hu).trans hc
    rw [Finset.card_union_of_disjoint hd] at h
    exact h
  have hsumAB : (∑ x ∈ S, w x*x) = A.sum id - B.sum id := by
    change _ = (∑ x ∈ S.filter (fun x => w x=1), x) -
      (∑ x ∈ S.filter (fun x => w x= -1), x)
    rw [Finset.sum_filter,Finset.sum_filter,← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro x hx
    rcases hw x hx with h | h | h <;> simp [h]
  have hEq : A.sum id = B.sum id := by omega
  have hC := residue_short_equal_sum_balanced A B a q m M t hq hm hcop hratio (fun x hx => hp x (hA hx))
    (fun x hx => hp x (hB hx)) hcard hEq
  have hcoeff : (∑ x ∈ S, w x) = (A.card : ℤ) - (B.card : ℤ) := by
    calc
      (∑ x ∈ S, w x) = (∑ _x ∈ A, (1 : ℤ)) -
          (∑ _x ∈ B, (1 : ℤ)) := by
        change _ = (∑ x ∈ S.filter (fun x => w x=1), (1:ℤ)) -
          (∑ x ∈ S.filter (fun x => w x= -1), (1:ℤ))
        rw [Finset.sum_filter,Finset.sum_filter,← Finset.sum_sub_distrib]
        apply Finset.sum_congr rfl
        intro x hx
        rcases hw x hx with h | h | h <;> simp [h]
      _ = _ := by simp
  exact hf w hw (by omega) hsum

theorem residue_interval_dissociated_sharp8 (P : Finset ℤ) (a q m M : ℤ) (t : ℕ)
    (ht : 5 ≤ t) (hq : 0 < q) (hm : 0 < m) (hcop : IsCoprime a q)
    (hratio : 0 < ((t:ℤ)-q)/2 → ((t:ℤ)-q)/2*M ≤ (((t:ℤ)-q)/2+q)*m)
    (hp : ∀ x ∈ P, m ≤ x ∧ x ≤ M ∧ q ∣ x-a)
    (hc : 7*2^(t-5) < P.card) :
    ∃ S : Finset ℤ, S ⊆ P ∧ S.card = t ∧
      ∀ A B : Finset ℤ, A ⊆ S → B ⊆ S → A.sum id = B.sum id → A = B := by
  classical
  have hpos : ∀ x ∈ P, 0≤x := fun x hx => le_trans hm.le (hp x hx).1
  obtain ⟨S,hS,hSc,hSf⟩ := exists_affine_free_sharp8 P (t-5) hpos hc
  have hfree := affine_residue_ternary_free S a q m M t hq hm hcop hratio (fun x hx => hp x (hS hx)) (by omega) hSf
  refine ⟨S,hS,by omega,?_⟩
  intro A B hA hB hsum
  let w : ℤ → ℤ := fun x => (if x∈A then 1 else 0) - (if x∈B then 1 else 0)
  have hw : ∀ x ∈ S, w x = -1 ∨ w x = 0 ∨ w x = 1 := by
    intro x hx
    dsimp [w]
    split_ifs <;> omega
  have hfilterA : S.filter (fun x => x∈A) = A := by
    ext x
    simp only [Finset.mem_filter]
    constructor
    · exact fun h => h.2
    · exact fun h => ⟨hA h,h⟩
  have hfilterB : S.filter (fun x => x∈B) = B := by
    ext x
    simp only [Finset.mem_filter]
    constructor
    · exact fun h => h.2
    · exact fun h => ⟨hB h,h⟩
  have hsumw : (∑ x ∈ S, w x*x) = 0 := by
    calc
      (∑ x ∈ S, w x*x) = (∑ x ∈ S, if x∈A then x else 0) -
          (∑ x ∈ S, if x∈B then x else 0) := by
        rw [← Finset.sum_sub_distrib]
        apply Finset.sum_congr rfl
        intro x hx
        dsimp [w]
        split_ifs <;> simp
      _ = A.sum id - B.sum id := by
        rw [← Finset.sum_filter,← Finset.sum_filter,hfilterA,hfilterB]
        rfl
      _ = 0 := by omega
  have hz := hfree w hw hsumw
  ext x
  constructor
  · intro hx
    have hh := hz x (hA hx)
    by_contra hb
    simp [w,hx,hb] at hh
  · intro hx
    have hh := hz x (hB hx)
    by_contra ha
    simp [w,hx,ha] at hh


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

theorem positive_integer_linear_model (xs : List ℝ) (hp : ∀ x∈xs, 0<x) :
    ∃ f : ℝ →ₗ[ℚ] ℚ, ∃ D : Nat, 0 < D ∧ ∃ g : ℝ → Int,
      (∀ x∈xs, 0 < g x) ∧
      (∀ x∈xs, ∀ y∈xs, x < y → g x < g y) ∧
      (∀ x∈xs, (g x : ℚ) = (D : ℚ) * f x) := by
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
  exact ⟨f,D,hD,g,hgp,hgm,hg⟩

theorem real_interval_dissociated_sharp8 (P : Finset ℝ) (m M : ℝ) (t : ℕ)
    (ht : 5 ≤ t) (hm : 0 < m)
    (hratio : 0 < ((t:ℤ)-1)/2 → ((((t:ℤ)-1)/2:ℤ):ℝ)*M ≤ ((((t:ℤ)-1)/2+1:ℤ):ℝ)*m)
    (hp : ∀ x ∈ P, m ≤ x ∧ x ≤ M) (hc : 7*2^(t-5) < P.card) :
    ∃ S : Finset ℝ, S ⊆ P ∧ S.card = t ∧
      ∀ A B : Finset ℝ, A ⊆ S → B ⊆ S → A.sum id = B.sum id → A = B := by
  classical
  let L : ℤ := ((t:ℤ)-1)/2
  have hL : 0 ≤ L := by dsimp [L]; omega
  have hr : 0 < L → (L:ℝ)*M ≤ ((L+1:ℤ):ℝ)*m := hratio
  have hPne : P.Nonempty := Finset.card_pos.mp (lt_of_le_of_lt (Nat.zero_le _) hc)
  obtain ⟨x,hx⟩ := hPne
  have hmM : m ≤ M := ((hp x hx).1.trans (hp x hx).2)
  have hM : 0 < M := hm.trans_le hmM
  let d : ℝ := (L+1) • m - L • M
  have hd : 0 ≤ d := by
    dsimp [d]
    simp only [zsmul_eq_mul]
    by_cases hh : 0 < L
    · exact sub_nonneg.mpr (hr hh)
    · have hz : L = 0 := by omega
      simpa [hz] using hm.le
  let xs := m :: M :: P.toList ++ (if 0 < d then [d] else [])
  have hxm : m ∈ xs := by simp [xs]
  have hxM : M ∈ xs := by simp [xs]
  have hxP : ∀ x ∈ P, x ∈ xs := by intro x hx; simp [xs,hx]
  have hxpos : ∀ z ∈ xs, 0 < z := by
    intro z hz
    change z ∈ m :: M :: P.toList ++ (if 0 < d then [d] else []) at hz
    rcases List.mem_cons.mp hz with h | h
    · rwa [h]
    rcases List.mem_cons.mp h with h | h
    · rwa [h]
    rcases List.mem_append.mp h with h | h
    · exact hm.trans_le (hp z (Finset.mem_toList.mp h)).1
    · by_cases hh : 0 < d
      · have he : z=d := by simpa [hh] using h
        rwa [he]
      · simp [hh] at h
  obtain ⟨f,D,hD,g,hgp,hgm,hg⟩ := positive_integer_linear_model xs hxpos
  have hgm0 : 0 < g m := hgp m hxm
  have hmapbounds : ∀ x ∈ P, g m ≤ g x ∧ g x ≤ g M := by
    intro x hx
    constructor
    · rcases lt_or_eq_of_le (hp x hx).1 with h | h
      · exact (hgm m hxm x (hxP x hx) h).le
      · rw [h]
    · rcases lt_or_eq_of_le (hp x hx).2 with h | h
      · exact (hgm x (hxP x hx) M hxM h).le
      · rw [h]
  have hfnonneg : 0 ≤ f d := by
    by_cases hh : 0 < d
    · have hmem : d ∈ xs := by simp [xs,hh]
      have h1 := hgp d hmem
      have h1q : 0 < (g d : ℚ) := by exact_mod_cast h1
      have hDq : 0 < (D:ℚ) := by exact_mod_cast hD
      rw [hg d hmem] at h1q
      by_contra h
      push_neg at h
      exact (not_lt_of_ge (mul_nonpos_of_nonneg_of_nonpos hDq.le h.le)) h1q
    · have he : d=0 := by linarith
      simp [he]
  have he : f d = ((L+1:ℤ):ℚ)*f m - (L:ℚ)*f M := by
    change f ((L+1) • m - L • M) = _
    rw [map_sub,map_zsmul,map_zsmul]
    simp only [zsmul_eq_mul]
  have hscaled : 0 ≤ ((L+1:ℤ):ℚ)*(g m:ℚ) - (L:ℚ)*(g M:ℚ) := by
    rw [hg m hxm,hg M hxM]
    have hDq : 0 ≤ (D:ℚ) := by positivity
    have hh := mul_nonneg hDq hfnonneg
    rw [he] at hh
    nlinarith only [hh]
  have hratioZ : 0 < ((t:ℤ)-1)/2 → ((t:ℤ)-1)/2 * g M ≤ (((t:ℤ)-1)/2+1)*g m := by
    intro _
    have hh : (L:ℚ)*(g M:ℚ) ≤ ((L+1:ℤ):ℚ)*(g m:ℚ) := sub_nonneg.mp hscaled
    have hz : L*g M ≤ (L+1)*g m := by exact_mod_cast hh
    exact hz
  have hi : Set.InjOn g ↑P := by
    intro x hx y hy heq
    rcases lt_trichotomy x y with h | h | h
    · exact False.elim ((ne_of_lt (hgm x (hxP x hx) y (hxP y hy) h)) heq)
    · exact h
    · exact False.elim ((ne_of_lt (hgm y (hxP y hy) x (hxP x hx) h)) heq.symm)
  let X := P.image g
  have hX : 7*2^(t-5) < X.card := by
    change 7*2^(t-5) < (P.image g).card
    rw [Finset.card_image_of_injOn hi]
    exact hc
  have hbp : ∀ z∈X, g m ≤ z ∧ z ≤ g M ∧ (1:ℤ) ∣ z-0 := by
    intro z hz
    obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hz
    exact ⟨(hmapbounds x hx).1,(hmapbounds x hx).2,one_dvd _⟩
  have hcop : IsCoprime (0:ℤ) 1 := ⟨0,1,by simp⟩
  obtain ⟨T,hTX,hTc,hTf⟩ := residue_interval_dissociated_sharp8 X 0 1 (g m) (g M) t ht (by decide) hgm0 hcop hratioZ hbp hX
  let S := P.filter (fun x => g x ∈ T)
  have hSP : S ⊆ P := Finset.filter_subset _ _
  have hST : ∀ x ∈ S, g x ∈ T := fun _ h => (Finset.mem_filter.mp h).2
  have hSI : Set.InjOn g ↑S := fun x hx y hy h => hi (hSP hx) (hSP hy) h
  have hIm : S.image g = T := by
    ext z
    constructor
    · intro hz
      obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hz
      exact hST x hx
    · intro hz
      obtain ⟨x,hx,he⟩ := Finset.mem_image.mp (hTX hz)
      exact Finset.mem_image.mpr ⟨x,Finset.mem_filter.mpr ⟨hx,by rwa [he]⟩,he⟩
  have hcard : S.card = T.card := by rw [← hIm,Finset.card_image_of_injOn hSI]
  refine ⟨S,hSP,hcard.trans hTc,?_⟩
  intro A B hA hB hs
  have hAi : Set.InjOn g ↑A := fun x hx y hy h => hSI (hA hx) (hA hy) h
  have hBi : Set.InjOn g ↑B := fun x hx y hy h => hSI (hB hx) (hB hy) h
  have hAin : A.image g ⊆ T := by intro z hz; obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hz; exact hST x (hA hx)
  have hBin : B.image g ⊆ T := by intro z hz; obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hz; exact hST x (hB hx)
  have hsumg : ∀ C : Finset ℝ, C⊆S → (((C.image g).sum id:ℤ):ℚ) = (D:ℚ)*f (C.sum id) := by
    intro C hC
    have hCi : Set.InjOn g ↑C := fun x hx y hy h => hSI (hC hx) (hC hy) h
    rw [Finset.sum_image hCi]
    push_cast
    rw [map_sum,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro x hx
    exact hg x (hxP x (hSP (hC hx)))
  have heq : (A.image g).sum id = (B.image g).sum id := by
    have h1 := hsumg A hA
    have h2 := hsumg B hB
    rw [hs] at h1
    exact_mod_cast h1.trans h2.symm
  have heqIm := hTf (A.image g) (B.image g) hAin hBin heq
  ext x
  constructor
  · intro hx
    have hh : g x ∈ B.image g := by rw [← heqIm]; exact Finset.mem_image_of_mem _ hx
    obtain ⟨y,hy,he⟩ := Finset.mem_image.mp hh
    have hexy := hSI (hB hy) (hA hx) he
    rwa [hexy] at hy
  · intro hx
    have hh : g x ∈ A.image g := by rw [heqIm]; exact Finset.mem_image_of_mem _ hx
    obtain ⟨y,hy,he⟩ := Finset.mem_image.mp hh
    have hexy := hSI (hA hy) (hB hx) he
    rwa [hexy] at hy
