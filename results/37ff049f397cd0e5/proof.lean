import Mathlib.Tactic.LinearCombination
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

def Ternary (k : Int) : Prop := (k = -1 ∨ k = 0 ∨ k = 1)
def Diss5 (a b c d e : Int) : Prop :=
  ∀ k1 k2 k3 k4 k5 : Int, Ternary k1 → Ternary k2 → Ternary k3 → Ternary k4 → Ternary k5 →
  k1*a+k2*b+k3*c+k4*d+k5*e=0 →
  k1=0 ∧ k2=0 ∧ k3=0 ∧ k4=0 ∧ k5=0

def AnyBad5 (a b c d e : Int) : Prop :=
  ((1) * a + (-1) * b + (-1) * c + (-1) * d) = 0 ∨ ((1) * a + (-1) * b + (-1) * c + (1) * d) = 0 ∨ ((1) * a + (-1) * b + (1) * c + (-1) * d) = 0 ∨ ((1) * a + (-1) * b + (1) * c + (1) * d) = 0 ∨ ((1) * a + (1) * b + (-1) * c + (-1) * d) = 0 ∨ ((1) * a + (1) * b + (-1) * c + (1) * d) = 0 ∨ ((1) * a + (1) * b + (1) * c + (-1) * d) = 0 ∨ ((1) * a + (1) * b + (1) * c + (1) * d) = 0 ∨ ((1) * a + (-1) * b + (-1) * c + (-1) * e) = 0 ∨ ((1) * a + (-1) * b + (-1) * c + (1) * e) = 0 ∨ ((1) * a + (-1) * b + (1) * c + (-1) * e) = 0 ∨ ((1) * a + (-1) * b + (1) * c + (1) * e) = 0 ∨ ((1) * a + (1) * b + (-1) * c + (-1) * e) = 0 ∨ ((1) * a + (1) * b + (-1) * c + (1) * e) = 0 ∨ ((1) * a + (1) * b + (1) * c + (-1) * e) = 0 ∨ ((1) * a + (1) * b + (1) * c + (1) * e) = 0 ∨ ((1) * a + (-1) * b + (-1) * d + (-1) * e) = 0 ∨ ((1) * a + (-1) * b + (-1) * d + (1) * e) = 0 ∨ ((1) * a + (-1) * b + (1) * d + (-1) * e) = 0 ∨ ((1) * a + (-1) * b + (1) * d + (1) * e) = 0 ∨ ((1) * a + (1) * b + (-1) * d + (-1) * e) = 0 ∨ ((1) * a + (1) * b + (-1) * d + (1) * e) = 0 ∨ ((1) * a + (1) * b + (1) * d + (-1) * e) = 0 ∨ ((1) * a + (1) * b + (1) * d + (1) * e) = 0 ∨ ((1) * a + (-1) * c + (-1) * d + (-1) * e) = 0 ∨ ((1) * a + (-1) * c + (-1) * d + (1) * e) = 0 ∨ ((1) * a + (-1) * c + (1) * d + (-1) * e) = 0 ∨ ((1) * a + (-1) * c + (1) * d + (1) * e) = 0 ∨ ((1) * a + (1) * c + (-1) * d + (-1) * e) = 0 ∨ ((1) * a + (1) * c + (-1) * d + (1) * e) = 0 ∨ ((1) * a + (1) * c + (1) * d + (-1) * e) = 0 ∨ ((1) * a + (1) * c + (1) * d + (1) * e) = 0 ∨ ((1) * b + (-1) * c + (-1) * d + (-1) * e) = 0 ∨ ((1) * b + (-1) * c + (-1) * d + (1) * e) = 0 ∨ ((1) * b + (-1) * c + (1) * d + (-1) * e) = 0 ∨ ((1) * b + (-1) * c + (1) * d + (1) * e) = 0 ∨ ((1) * b + (1) * c + (-1) * d + (-1) * e) = 0 ∨ ((1) * b + (1) * c + (-1) * d + (1) * e) = 0 ∨ ((1) * b + (1) * c + (1) * d + (-1) * e) = 0 ∨ ((1) * b + (1) * c + (1) * d + (1) * e) = 0


private theorem ternary_term_odd (x k : Int) (hx : x%2=1) (hk : Ternary k) (hn : k ≠ 0) : (k*x)%2=1 := by
  rcases hk with h|h|h
  · rw [h,Int.neg_mul,Int.one_mul]
    omega
  · contradiction
  · simpa [h] using hx

private theorem nonzero_two_terms (x y k l : Int) (hx : 0<x) (hy : 0<y) (hne : x≠y) (hk : Ternary k) (hl : Ternary l) (hnk : k≠0) (hnl : l≠0) (he : k*x+l*y=0) : False := by
  rcases hk with h|h|h <;> rcases hl with h'|h'|h' <;> rw [h,h'] at he <;> simp only [Int.neg_mul,Int.one_mul,Int.zero_mul] at he <;> omega

private theorem nonzero_four_terms (a b c d k l m n : Int) (hk : Ternary k) (hl : Ternary l) (hm : Ternary m) (hn : Ternary n)
    (hk0 : k≠0) (hl0 : l≠0) (hm0 : m≠0) (hn0 : n≠0)
    (he : k*a+l*b+m*c+n*d=0) :
    (1*a+(-1)*b+(-1)*c+(-1)*d)=0 ∨ (1*a+(-1)*b+(-1)*c+(1)*d)=0 ∨ (1*a+(-1)*b+(1)*c+(-1)*d)=0 ∨ (1*a+(-1)*b+(1)*c+(1)*d)=0 ∨ (1*a+(1)*b+(-1)*c+(-1)*d)=0 ∨ (1*a+(1)*b+(-1)*c+(1)*d)=0 ∨ (1*a+(1)*b+(1)*c+(-1)*d)=0 ∨ (1*a+(1)*b+(1)*c+(1)*d)=0 := by
  have hks : k=-1 ∨ k=1 := by
    rcases hk with h|h|h
    · exact Or.inl h
    · contradiction
    · exact Or.inr h
  have hls : l=-1 ∨ l=1 := by
    rcases hl with h|h|h
    · exact Or.inl h
    · contradiction
    · exact Or.inr h
  have hms : m=-1 ∨ m=1 := by
    rcases hm with h|h|h
    · exact Or.inl h
    · contradiction
    · exact Or.inr h
  have hns : n=-1 ∨ n=1 := by
    rcases hn with h|h|h
    · exact Or.inl h
    · contradiction
    · exact Or.inr h
  clear hk hl hm hn hk0 hl0 hm0 hn0
  rcases hks with h1|h1 <;> rcases hls with h2|h2 <;> rcases hms with h3|h3 <;> rcases hns with h4|h4 <;>
    rw [h1,h2,h3,h4] at he <;> simp only [Int.neg_mul,Int.one_mul] at he
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ((by omega))))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by omega)))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by omega))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by omega)))))
  · exact Or.inr (Or.inr (Or.inr (Or.inl (by omega))))
  · exact Or.inr (Or.inr (Or.inl (by omega)))
  · exact Or.inr (Or.inl (by omega))
  · exact Or.inl (by omega)
  · exact Or.inl (by omega)
  · exact Or.inr (Or.inl (by omega))
  · exact Or.inr (Or.inr (Or.inl (by omega)))
  · exact Or.inr (Or.inr (Or.inr (Or.inl (by omega))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by omega)))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by omega))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by omega)))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ((by omega))))))))

theorem any_bad5_of_not_diss (_a _b _c _d _e : Int) (_hpa:0<_a) (_hpb:0<_b) (_hpc:0<_c) (_hpd:0<_d) (_hpe:0<_e) (_hoa:_a%2=1) (_hob:_b%2=1) (_hoc:_c%2=1) (_hod:_d%2=1) (_hoe:_e%2=1) (_hne : _a≠_b ∧ _a≠_c ∧ _a≠_d ∧ _a≠_e ∧ _b≠_c ∧ _b≠_d ∧ _b≠_e ∧ _c≠_d ∧ _c≠_e ∧ _d≠_e) (_h : ¬Diss5 _a _b _c _d _e) : AnyBad5 _a _b _c _d _e := by
  by_cases hb : AnyBad5 _a _b _c _d _e
  · exact hb
  · exfalso
    apply _h
    intro k1 k2 k3 k4 k5 ht1 ht2 ht3 ht4 ht5 hs
    have hne := _hne
    obtain ⟨hneab,hneac,hnead,hneae,hnebc,hnebd,hnebe,hnecd,hnece,hnede⟩ := hne
    by_cases hz1 : k1 = 0
    ·
      by_cases hz2 : k2 = 0
      ·
        by_cases hz3 : k3 = 0
        ·
          by_cases hz4 : k4 = 0
          ·
            by_cases hz5 : k5 = 0
            ·
              exact ⟨hz1,hz2,hz3,hz4,hz5⟩
            ·
              exfalso
              have hp5 := ternary_term_odd _e k5 _hoe ht5 hz5
              simp only [hz1,hz2,hz3,hz4,Int.zero_mul,zero_add,add_zero] at hs
              clear ht1 ht2 ht3 ht4 ht5 hb
              omega
          ·
            by_cases hz5 : k5 = 0
            ·
              exfalso
              have hp4 := ternary_term_odd _d k4 _hod ht4 hz4
              simp only [hz1,hz2,hz3,hz5,Int.zero_mul,zero_add,add_zero] at hs
              clear ht1 ht2 ht3 ht4 ht5 hb
              omega
            ·
              exfalso
              simp only [hz1,hz2,hz3,Int.zero_mul,zero_add,add_zero] at hs
              exact nonzero_two_terms _d _e k4 k5 _hpd _hpe hnede ht4 ht5 hz4 hz5 hs
        ·
          by_cases hz4 : k4 = 0
          ·
            by_cases hz5 : k5 = 0
            ·
              exfalso
              have hp3 := ternary_term_odd _c k3 _hoc ht3 hz3
              simp only [hz1,hz2,hz4,hz5,Int.zero_mul,zero_add,add_zero] at hs
              clear ht1 ht2 ht3 ht4 ht5 hb
              omega
            ·
              exfalso
              simp only [hz1,hz2,hz4,Int.zero_mul,zero_add,add_zero] at hs
              exact nonzero_two_terms _c _e k3 k5 _hpc _hpe hnece ht3 ht5 hz3 hz5 hs
          ·
            by_cases hz5 : k5 = 0
            ·
              exfalso
              simp only [hz1,hz2,hz5,Int.zero_mul,zero_add,add_zero] at hs
              exact nonzero_two_terms _c _d k3 k4 _hpc _hpd hnecd ht3 ht4 hz3 hz4 hs
            ·
              exfalso
              have hp3 := ternary_term_odd _c k3 _hoc ht3 hz3
              have hp4 := ternary_term_odd _d k4 _hod ht4 hz4
              have hp5 := ternary_term_odd _e k5 _hoe ht5 hz5
              simp only [hz1,hz2,Int.zero_mul,zero_add,add_zero] at hs
              clear ht1 ht2 ht3 ht4 ht5 hb
              omega
      ·
        by_cases hz3 : k3 = 0
        ·
          by_cases hz4 : k4 = 0
          ·
            by_cases hz5 : k5 = 0
            ·
              exfalso
              have hp2 := ternary_term_odd _b k2 _hob ht2 hz2
              simp only [hz1,hz3,hz4,hz5,Int.zero_mul,zero_add,add_zero] at hs
              clear ht1 ht2 ht3 ht4 ht5 hb
              omega
            ·
              exfalso
              simp only [hz1,hz3,hz4,Int.zero_mul,zero_add,add_zero] at hs
              exact nonzero_two_terms _b _e k2 k5 _hpb _hpe hnebe ht2 ht5 hz2 hz5 hs
          ·
            by_cases hz5 : k5 = 0
            ·
              exfalso
              simp only [hz1,hz3,hz5,Int.zero_mul,zero_add,add_zero] at hs
              exact nonzero_two_terms _b _d k2 k4 _hpb _hpd hnebd ht2 ht4 hz2 hz4 hs
            ·
              exfalso
              have hp2 := ternary_term_odd _b k2 _hob ht2 hz2
              have hp4 := ternary_term_odd _d k4 _hod ht4 hz4
              have hp5 := ternary_term_odd _e k5 _hoe ht5 hz5
              simp only [hz1,hz3,Int.zero_mul,zero_add,add_zero] at hs
              clear ht1 ht2 ht3 ht4 ht5 hb
              omega
        ·
          by_cases hz4 : k4 = 0
          ·
            by_cases hz5 : k5 = 0
            ·
              exfalso
              simp only [hz1,hz4,hz5,Int.zero_mul,zero_add,add_zero] at hs
              exact nonzero_two_terms _b _c k2 k3 _hpb _hpc hnebc ht2 ht3 hz2 hz3 hs
            ·
              exfalso
              have hp2 := ternary_term_odd _b k2 _hob ht2 hz2
              have hp3 := ternary_term_odd _c k3 _hoc ht3 hz3
              have hp5 := ternary_term_odd _e k5 _hoe ht5 hz5
              simp only [hz1,hz4,Int.zero_mul,zero_add,add_zero] at hs
              clear ht1 ht2 ht3 ht4 ht5 hb
              omega
          ·
            by_cases hz5 : k5 = 0
            ·
              exfalso
              have hp2 := ternary_term_odd _b k2 _hob ht2 hz2
              have hp3 := ternary_term_odd _c k3 _hoc ht3 hz3
              have hp4 := ternary_term_odd _d k4 _hod ht4 hz4
              simp only [hz1,hz5,Int.zero_mul,zero_add,add_zero] at hs
              clear ht1 ht2 ht3 ht4 ht5 hb
              omega
            ·
              exfalso
              simp only [hz1,Int.zero_mul,zero_add,add_zero] at hs
              have hf := nonzero_four_terms _b _c _d _e k2 k3 k4 k5 ht2 ht3 ht4 ht5 hz2 hz3 hz4 hz5 hs
              apply hb
              unfold AnyBad5
              rcases hf with hf|hf|hf|hf|hf|hf|hf|hf
              · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hf))))))))))))))))))))))))))))))))
              · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hf)))))))))))))))))))))))))))))))))
              · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hf))))))))))))))))))))))))))))))))))
              · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hf)))))))))))))))))))))))))))))))))))
              · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hf))))))))))))))))))))))))))))))))))))
              · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hf)))))))))))))))))))))))))))))))))))))
              · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hf))))))))))))))))))))))))))))))))))))))
              · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (hf)))))))))))))))))))))))))))))))))))))))
    ·
      by_cases hz2 : k2 = 0
      ·
        by_cases hz3 : k3 = 0
        ·
          by_cases hz4 : k4 = 0
          ·
            by_cases hz5 : k5 = 0
            ·
              exfalso
              have hp1 := ternary_term_odd _a k1 _hoa ht1 hz1
              simp only [hz2,hz3,hz4,hz5,Int.zero_mul,zero_add,add_zero] at hs
              clear ht1 ht2 ht3 ht4 ht5 hb
              omega
            ·
              exfalso
              simp only [hz2,hz3,hz4,Int.zero_mul,zero_add,add_zero] at hs
              exact nonzero_two_terms _a _e k1 k5 _hpa _hpe hneae ht1 ht5 hz1 hz5 hs
          ·
            by_cases hz5 : k5 = 0
            ·
              exfalso
              simp only [hz2,hz3,hz5,Int.zero_mul,zero_add,add_zero] at hs
              exact nonzero_two_terms _a _d k1 k4 _hpa _hpd hnead ht1 ht4 hz1 hz4 hs
            ·
              exfalso
              have hp1 := ternary_term_odd _a k1 _hoa ht1 hz1
              have hp4 := ternary_term_odd _d k4 _hod ht4 hz4
              have hp5 := ternary_term_odd _e k5 _hoe ht5 hz5
              simp only [hz2,hz3,Int.zero_mul,zero_add,add_zero] at hs
              clear ht1 ht2 ht3 ht4 ht5 hb
              omega
        ·
          by_cases hz4 : k4 = 0
          ·
            by_cases hz5 : k5 = 0
            ·
              exfalso
              simp only [hz2,hz4,hz5,Int.zero_mul,zero_add,add_zero] at hs
              exact nonzero_two_terms _a _c k1 k3 _hpa _hpc hneac ht1 ht3 hz1 hz3 hs
            ·
              exfalso
              have hp1 := ternary_term_odd _a k1 _hoa ht1 hz1
              have hp3 := ternary_term_odd _c k3 _hoc ht3 hz3
              have hp5 := ternary_term_odd _e k5 _hoe ht5 hz5
              simp only [hz2,hz4,Int.zero_mul,zero_add,add_zero] at hs
              clear ht1 ht2 ht3 ht4 ht5 hb
              omega
          ·
            by_cases hz5 : k5 = 0
            ·
              exfalso
              have hp1 := ternary_term_odd _a k1 _hoa ht1 hz1
              have hp3 := ternary_term_odd _c k3 _hoc ht3 hz3
              have hp4 := ternary_term_odd _d k4 _hod ht4 hz4
              simp only [hz2,hz5,Int.zero_mul,zero_add,add_zero] at hs
              clear ht1 ht2 ht3 ht4 ht5 hb
              omega
            ·
              exfalso
              simp only [hz2,Int.zero_mul,zero_add,add_zero] at hs
              have hf := nonzero_four_terms _a _c _d _e k1 k3 k4 k5 ht1 ht3 ht4 ht5 hz1 hz3 hz4 hz5 hs
              apply hb
              unfold AnyBad5
              rcases hf with hf|hf|hf|hf|hf|hf|hf|hf
              · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hf))))))))))))))))))))))))
              · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hf)))))))))))))))))))))))))
              · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hf))))))))))))))))))))))))))
              · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hf)))))))))))))))))))))))))))
              · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hf))))))))))))))))))))))))))))
              · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hf)))))))))))))))))))))))))))))
              · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hf))))))))))))))))))))))))))))))
              · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hf)))))))))))))))))))))))))))))))
      ·
        by_cases hz3 : k3 = 0
        ·
          by_cases hz4 : k4 = 0
          ·
            by_cases hz5 : k5 = 0
            ·
              exfalso
              simp only [hz3,hz4,hz5,Int.zero_mul,zero_add,add_zero] at hs
              exact nonzero_two_terms _a _b k1 k2 _hpa _hpb hneab ht1 ht2 hz1 hz2 hs
            ·
              exfalso
              have hp1 := ternary_term_odd _a k1 _hoa ht1 hz1
              have hp2 := ternary_term_odd _b k2 _hob ht2 hz2
              have hp5 := ternary_term_odd _e k5 _hoe ht5 hz5
              simp only [hz3,hz4,Int.zero_mul,zero_add,add_zero] at hs
              clear ht1 ht2 ht3 ht4 ht5 hb
              omega
          ·
            by_cases hz5 : k5 = 0
            ·
              exfalso
              have hp1 := ternary_term_odd _a k1 _hoa ht1 hz1
              have hp2 := ternary_term_odd _b k2 _hob ht2 hz2
              have hp4 := ternary_term_odd _d k4 _hod ht4 hz4
              simp only [hz3,hz5,Int.zero_mul,zero_add,add_zero] at hs
              clear ht1 ht2 ht3 ht4 ht5 hb
              omega
            ·
              exfalso
              simp only [hz3,Int.zero_mul,zero_add,add_zero] at hs
              have hf := nonzero_four_terms _a _b _d _e k1 k2 k4 k5 ht1 ht2 ht4 ht5 hz1 hz2 hz4 hz5 hs
              apply hb
              unfold AnyBad5
              rcases hf with hf|hf|hf|hf|hf|hf|hf|hf
              · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hf))))))))))))))))
              · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hf)))))))))))))))))
              · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hf))))))))))))))))))
              · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hf)))))))))))))))))))
              · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hf))))))))))))))))))))
              · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hf)))))))))))))))))))))
              · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hf))))))))))))))))))))))
              · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hf)))))))))))))))))))))))
        ·
          by_cases hz4 : k4 = 0
          ·
            by_cases hz5 : k5 = 0
            ·
              exfalso
              have hp1 := ternary_term_odd _a k1 _hoa ht1 hz1
              have hp2 := ternary_term_odd _b k2 _hob ht2 hz2
              have hp3 := ternary_term_odd _c k3 _hoc ht3 hz3
              simp only [hz4,hz5,Int.zero_mul,zero_add,add_zero] at hs
              clear ht1 ht2 ht3 ht4 ht5 hb
              omega
            ·
              exfalso
              simp only [hz4,Int.zero_mul,zero_add,add_zero] at hs
              have hf := nonzero_four_terms _a _b _c _e k1 k2 k3 k5 ht1 ht2 ht3 ht5 hz1 hz2 hz3 hz5 hs
              apply hb
              unfold AnyBad5
              rcases hf with hf|hf|hf|hf|hf|hf|hf|hf
              · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hf))))))))
              · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hf)))))))))
              · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hf))))))))))
              · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hf)))))))))))
              · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hf))))))))))))
              · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hf)))))))))))))
              · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hf))))))))))))))
              · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hf)))))))))))))))
          ·
            by_cases hz5 : k5 = 0
            ·
              exfalso
              simp only [hz5,Int.zero_mul,zero_add,add_zero] at hs
              have hf := nonzero_four_terms _a _b _c _d k1 k2 k3 k4 ht1 ht2 ht3 ht4 hz1 hz2 hz3 hz4 hs
              apply hb
              unfold AnyBad5
              rcases hf with hf|hf|hf|hf|hf|hf|hf|hf
              · exact Or.inl hf
              · exact Or.inr (Or.inl hf)
              · exact Or.inr (Or.inr (Or.inl hf))
              · exact Or.inr (Or.inr (Or.inr (Or.inl hf)))
              · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hf))))
              · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hf)))))
              · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hf))))))
              · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hf)))))))
            ·
              exfalso
              have hp1 := ternary_term_odd _a k1 _hoa ht1 hz1
              have hp2 := ternary_term_odd _b k2 _hob ht2 hz2
              have hp3 := ternary_term_odd _c k3 _hoc ht3 hz3
              have hp4 := ternary_term_odd _d k4 _hod ht4 hz4
              have hp5 := ternary_term_odd _e k5 _hoe ht5 hz5
              clear ht1 ht2 ht3 ht4 ht5 hb
              omega


theorem any_bad5_support_compressed (_a _b _c _d _e : Int) (_hpa:0<_a) (_hpb:0<_b) (_hpc:0<_c) (_hpd:0<_d) (_hpe:0<_e) (_hoa:_a%2=1) (_hob:_b%2=1) (_hoc:_c%2=1) (_hod:_d%2=1) (_hoe:_e%2=1) (_hne : _a≠_b ∧ _a≠_c ∧ _a≠_d ∧ _a≠_e ∧ _b≠_c ∧ _b≠_d ∧ _b≠_e ∧ _c≠_d ∧ _c≠_e ∧ _d≠_e) (_h : ¬ (∀ k1 k2 k3 k4 k5 : Int, (k1 = -1 ∨ k1 = 0 ∨ k1 = 1) → (k2 = -1 ∨ k2 = 0 ∨ k2 = 1) → (k3 = -1 ∨ k3 = 0 ∨ k3 = 1) → (k4 = -1 ∨ k4 = 0 ∨ k4 = 1) → (k5 = -1 ∨ k5 = 0 ∨ k5 = 1) → k1*_a+k2*_b+k3*_c+k4*_d+k5*_e=0 → k1=0 ∧ k2=0 ∧ k3=0 ∧ k4=0 ∧ k5=0)) : ((1) * _a + (-1) * _b + (-1) * _c + (-1) * _d) = 0 ∨ ((1) * _a + (-1) * _b + (-1) * _c + (1) * _d) = 0 ∨ ((1) * _a + (-1) * _b + (1) * _c + (-1) * _d) = 0 ∨ ((1) * _a + (-1) * _b + (1) * _c + (1) * _d) = 0 ∨ ((1) * _a + (1) * _b + (-1) * _c + (-1) * _d) = 0 ∨ ((1) * _a + (1) * _b + (-1) * _c + (1) * _d) = 0 ∨ ((1) * _a + (1) * _b + (1) * _c + (-1) * _d) = 0 ∨ ((1) * _a + (1) * _b + (1) * _c + (1) * _d) = 0 ∨ ((1) * _a + (-1) * _b + (-1) * _c + (-1) * _e) = 0 ∨ ((1) * _a + (-1) * _b + (-1) * _c + (1) * _e) = 0 ∨ ((1) * _a + (-1) * _b + (1) * _c + (-1) * _e) = 0 ∨ ((1) * _a + (-1) * _b + (1) * _c + (1) * _e) = 0 ∨ ((1) * _a + (1) * _b + (-1) * _c + (-1) * _e) = 0 ∨ ((1) * _a + (1) * _b + (-1) * _c + (1) * _e) = 0 ∨ ((1) * _a + (1) * _b + (1) * _c + (-1) * _e) = 0 ∨ ((1) * _a + (1) * _b + (1) * _c + (1) * _e) = 0 ∨ ((1) * _a + (-1) * _b + (-1) * _d + (-1) * _e) = 0 ∨ ((1) * _a + (-1) * _b + (-1) * _d + (1) * _e) = 0 ∨ ((1) * _a + (-1) * _b + (1) * _d + (-1) * _e) = 0 ∨ ((1) * _a + (-1) * _b + (1) * _d + (1) * _e) = 0 ∨ ((1) * _a + (1) * _b + (-1) * _d + (-1) * _e) = 0 ∨ ((1) * _a + (1) * _b + (-1) * _d + (1) * _e) = 0 ∨ ((1) * _a + (1) * _b + (1) * _d + (-1) * _e) = 0 ∨ ((1) * _a + (1) * _b + (1) * _d + (1) * _e) = 0 ∨ ((1) * _a + (-1) * _c + (-1) * _d + (-1) * _e) = 0 ∨ ((1) * _a + (-1) * _c + (-1) * _d + (1) * _e) = 0 ∨ ((1) * _a + (-1) * _c + (1) * _d + (-1) * _e) = 0 ∨ ((1) * _a + (-1) * _c + (1) * _d + (1) * _e) = 0 ∨ ((1) * _a + (1) * _c + (-1) * _d + (-1) * _e) = 0 ∨ ((1) * _a + (1) * _c + (-1) * _d + (1) * _e) = 0 ∨ ((1) * _a + (1) * _c + (1) * _d + (-1) * _e) = 0 ∨ ((1) * _a + (1) * _c + (1) * _d + (1) * _e) = 0 ∨ ((1) * _b + (-1) * _c + (-1) * _d + (-1) * _e) = 0 ∨ ((1) * _b + (-1) * _c + (-1) * _d + (1) * _e) = 0 ∨ ((1) * _b + (-1) * _c + (1) * _d + (-1) * _e) = 0 ∨ ((1) * _b + (-1) * _c + (1) * _d + (1) * _e) = 0 ∨ ((1) * _b + (1) * _c + (-1) * _d + (-1) * _e) = 0 ∨ ((1) * _b + (1) * _c + (-1) * _d + (1) * _e) = 0 ∨ ((1) * _b + (1) * _c + (1) * _d + (-1) * _e) = 0 ∨ ((1) * _b + (1) * _c + (1) * _d + (1) * _e) = 0 := by
  exact any_bad5_of_not_diss _a _b _c _d _e _hpa _hpb _hpc _hpd _hpe _hoa _hob _hoc _hod _hoe _hne _h
