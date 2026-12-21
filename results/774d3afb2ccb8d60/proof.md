import Mathlib.Data.Int.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Data.Finset.Sort
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.NormNum
import Mathlib.RingTheory.Coprime.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.Ring
import Std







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

private theorem pad_extreme_gap (P : Finset ℤ) (L q : ℕ)
    (hsize : 2*L+q ≤ P.card)
    (hgap : ∀ A B : Finset ℤ, A ⊆ P → B ⊆ P →
      A.card = L+q → B.card = L → B.sum id < A.sum id) :
    ∀ k : ℕ, ∀ A B : Finset ℤ, A ⊆ P → B ⊆ P →
      A.card = B.card+q → B.card+k = L → B.sum id < A.sum id := by
  classical
  intro k
  induction k with
  | zero =>
    intro A B ha hb hc hd
    apply hgap A B ha hb <;> omega
  | succ k ih =>
    intro A B ha hb hc hd
    have hu : (A ∪ B).card ≤ A.card+B.card := Finset.card_union_le A B
    have hs : (A ∪ B).card < P.card := by omega
    have hnot : ¬ P ⊆ A ∪ B := fun h => (not_le_of_gt hs) (Finset.card_le_card h)
    obtain ⟨x,hx,hxn⟩ := Finset.not_subset.mp hnot
    have hxa : x ∉ A := fun h => hxn (Finset.mem_union.mpr (Or.inl h))
    have hxb : x ∉ B := fun h => hxn (Finset.mem_union.mpr (Or.inr h))
    have hia : insert x A ⊆ P := Finset.insert_subset_iff.mpr ⟨hx,ha⟩
    have hib : insert x B ⊆ P := Finset.insert_subset_iff.mpr ⟨hx,hb⟩
    have hh := ih (insert x A) (insert x B) hia hib
      (by rw [Finset.card_insert_of_notMem hxa,Finset.card_insert_of_notMem hxb]; omega)
      (by rw [Finset.card_insert_of_notMem hxb]; omega)
    rw [Finset.sum_insert hxa, Finset.sum_insert hxb] at hh
    change (∑ y ∈ B, id y) < (∑ y ∈ A, id y)
    omega

private theorem residue_extreme_no_larger (P A B : Finset ℤ) (a : ℤ) (q L t : ℕ)
    (hq : 0 < q) (hcop : IsCoprime a (q:ℤ))
    (hp : ∀ x ∈ P, 0 < x ∧ (q:ℤ) ∣ x-a)
    (hsize : 2*L+q ≤ P.card) (htL : t ≤ 2*L+q+1)
    (hgap0 : ∀ A B : Finset ℤ, A ⊆ P → B ⊆ P →
      A.card = L+q → B.card = L → B.sum id < A.sum id)
    (hA : A ⊆ P) (hB : B ⊆ P)
    (hc : A.card+B.card ≤ t) (hs : A.sum id = B.sum id)
    (hlt : B.card < A.card) : False := by
  classical
  have ha := residue_sum_repr A a (q:ℤ) (fun x hx => (hp x (hA hx)).2)
  have hb := residue_sum_repr B a (q:ℤ) (fun x hx => (hp x (hB hx)).2)
  let D : ℤ := (A.card:ℤ)-(B.card:ℤ)
  let E : ℤ := (∑ x ∈ B, (x-a)/(q:ℤ)) - (∑ x ∈ A, (x-a)/(q:ℤ))
  have he : a*D = (q:ℤ)*E := by
    dsimp [D,E]
    nlinarith only [ha,hb,hs] 
  obtain ⟨u,v,hbez⟩ := hcop
  have hd : (q:ℤ) ∣ D := by
    refine ⟨u*E+v*D, ?_⟩
    calc
      D = (u*a+v*(q:ℤ))*D := by rw [hbez, one_mul]
      _ = u*(a*D)+v*(q:ℤ)*D := by ring
      _ = (q:ℤ)*(u*E+v*D) := by rw [he]; ring
  obtain ⟨k,hk⟩ := hd
  have hD : 0 < D := by dsimp [D]; omega
  have hk1 : 1 ≤ k := by
    by_contra hn
    have hk0 : k ≤ 0 := by omega
    have hbad := mul_nonpos_of_nonneg_of_nonpos (show (0:ℤ) ≤ q by omega) hk0
    omega
  have hg : (q:ℤ) ≤ D := by
    have h := mul_le_mul_of_nonneg_left hk1 (show (0:ℤ) ≤ q by omega)
    rw [mul_one,←hk] at h
    exact h
  have hgap : (B.card:ℤ)+ (q:ℤ) ≤ (A.card:ℤ) := by dsimp [D] at hg; omega
  have hsmall : B.card ≤ L := by omega
  have htrim : B.card+q ≤ A.card := by omega
  obtain ⟨C,hC,hCc⟩ := Finset.exists_subset_card_eq htrim
  have hsumC : C.sum id ≤ A.sum id := by
    apply Finset.sum_le_sum_of_subset_of_nonneg hC
    intro x hx _
    exact (hp x (hA hx)).1.le
  have hh := pad_extreme_gap P L q hsize hgap0 (L-B.card) C B (hC.trans hA) hB hCc (by omega)
  omega

private theorem affine_residue_extreme_free (P S : Finset ℤ) (a : ℤ) (q L t : ℕ)
    (hq : 0 < q) (hcop : IsCoprime a (q:ℤ))
    (hp : ∀ x ∈ P, 0 < x ∧ (q:ℤ) ∣ x-a)
    (hsize : 2*L+q ≤ P.card) (htL : t ≤ 2*L+q+1)
    (hgap0 : ∀ A B : Finset ℤ, A ⊆ P → B ⊆ P →
      A.card = L+q → B.card = L → B.sum id < A.sum id)
    (hSP : S ⊆ P)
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
  have hC : A.card = B.card := by
    rcases lt_trichotomy A.card B.card with h | h | h
    · exact False.elim (residue_extreme_no_larger P B A a q L t hq hcop hp hsize htL hgap0 (hB.trans hSP) (hA.trans hSP) (by omega) hEq.symm h)
    · exact h
    · exact False.elim (residue_extreme_no_larger P A B a q L t hq hcop hp hsize htL hgap0 (hA.trans hSP) (hB.trans hSP) hcard hEq h)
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

theorem residue_extreme_dissociated_sharp8 (P : Finset ℤ) (a : ℤ) (q L t : ℕ)
    (ht : 5 ≤ t) (hq : 0 < q) (hcop : IsCoprime a (q:ℤ))
    (hp : ∀ x ∈ P, 0 < x ∧ (q:ℤ) ∣ x-a)
    (hsize : 2*L+q ≤ P.card) (htL : t ≤ 2*L+q+1)
    (hgap0 : ∀ A B : Finset ℤ, A ⊆ P → B ⊆ P →
      A.card = L+q → B.card = L → B.sum id < A.sum id)
    (hc : 7*2^(t-5) < P.card) :
    ∃ S : Finset ℤ, S ⊆ P ∧ S.card = t ∧
      ∀ A B : Finset ℤ, A ⊆ S → B ⊆ S → A.sum id = B.sum id → A = B := by
  classical
  have hpos : ∀ x ∈ P, 0≤x := fun x hx => (hp x hx).1.le
  obtain ⟨S,hS,hSc,hSf⟩ := exists_affine_free_sharp8 P (t-5) hpos hc
  have hfree := affine_residue_extreme_free P S a q L t hq hcop hp hsize htL hgap0 hS (by omega) hSf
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


theorem odd37_extreme_interval_prune (E I O : Finset ℤ)
    (hO : O ⊆ E) (hI : I ⊆ E)
    (hEc : E.card ≤ I.card + 8) (hOc : 37 ≤ O.card)
    (hp : ∀ x ∈ E, 0 < x ∧ (2:ℤ) ∣ x-1)
    (hg : ∀ A B : Finset ℤ, A ⊆ I → B ⊆ I →
      A.card = 4 → B.card = 2 → B.sum id < A.sum id) :
    ∃ S : Finset ℤ, S ⊆ O ∧ S.card = 7 ∧
      ∀ A B : Finset ℤ, A ⊆ S → B ⊆ S → A.sum id = B.sum id → A = B := by
  classical
  let P := O ∩ I
  have hp29 : 29 ≤ P.card := by
    have hu := Finset.card_le_card (Finset.union_subset hO hI)
    have hc := Finset.card_union_add_card_inter O I
    change 29 ≤ (O ∩ I).card
    omega
  have hPE : P ⊆ E := (Finset.inter_subset_left : P ⊆ O).trans hO
  have hPI : P ⊆ I := Finset.inter_subset_right
  have hPO : P ⊆ O := Finset.inter_subset_left
  obtain ⟨S,hSP,hSc,hSf⟩ := residue_extreme_dissociated_sharp8 P 1 2 2 7
    (by decide) (by decide) (by exact isCoprime_one_left)
    (fun x hx => hp x (hPE hx)) (by omega) (by decide)
    (fun A B hA hB hAc hBc => hg A B (hA.trans hPI) (hB.trans hPI) (by omega) (by omega))
    (by norm_num; omega)
  exact ⟨S,hSP.trans hPO,hSc,hSf⟩
