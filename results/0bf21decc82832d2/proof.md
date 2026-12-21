import Std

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

theorem five_in_four (x1 x2 x3 x4 x5 A B C D : Int)
    (h12 : x1 < x2) (h23 : x2 < x3) (h34 : x3 < x4) (h45 : x4 < x5)
    (h1 : x1=A ∨ x1=B ∨ x1=C ∨ x1=D)
    (h2 : x2=A ∨ x2=B ∨ x2=C ∨ x2=D)
    (h3 : x3=A ∨ x3=B ∨ x3=C ∨ x3=D)
    (h4 : x4=A ∨ x4=B ∨ x4=C ∨ x4=D)
    (h5 : x5=A ∨ x5=B ∨ x5=C ∨ x5=D) : False := by
  omega

theorem four_in_three (x1 x2 x3 x4 A B C : Int)
    (h12 : x1 < x2) (h23 : x2 < x3) (h34 : x3 < x4)
    (h1 : x1=A ∨ x1=B ∨ x1=C)
    (h2 : x2=A ∨ x2=B ∨ x2=C)
    (h3 : x3=A ∨ x3=B ∨ x3=C)
    (h4 : x4=A ∨ x4=B ∨ x4=C) : False := by
  omega

theorem no_all_bad5 (x1 x2 x3 x4 a u v w M : Int)
    (hp : 0 < x1) (h12 : x1 < x2) (h23 : x2 < x3) (h34 : x3 < x4)
    (h4a : x4 < a) (hau : a < u) (huv : u < v) (hvw : v < w) (hwM : w < M)
    (hall : ∀ p q r s t : Int,
      p ∈ [x1,x2,x3,x4,a,u,v,w,M] → q ∈ [x1,x2,x3,x4,a,u,v,w,M] →
      r ∈ [x1,x2,x3,x4,a,u,v,w,M] → s ∈ [x1,x2,x3,x4,a,u,v,w,M] →
      t ∈ [x1,x2,x3,x4,a,u,v,w,M] → p<q → q<r → r<s → s<t →
      Bad5 p q r s t) : False := by
  by_cases ht : Bad4 u v w M
  · have hnew : ¬ Bad4 a v w M := by
      unfold Bad4 at ht ⊢
      omega
    have hcu : u = cand v w M := cand_of_bad4 u v w M (by omega) ht
    have r1 := repr_of_bad5 x1 a v w M (by omega)
      (hall x1 a v w M (by simp) (by simp) (by simp) (by simp) (by simp) (by omega) (by omega) (by omega) (by omega)) hnew
    have s1 : x1=cand a v w ∨ x1=cand a v M ∨ x1=cand a w M := by omega
    have r2 := repr_of_bad5 x2 a v w M (by omega)
      (hall x2 a v w M (by simp) (by simp) (by simp) (by simp) (by simp) (by omega) (by omega) (by omega) (by omega)) hnew
    have s2 : x2=cand a v w ∨ x2=cand a v M ∨ x2=cand a w M := by omega
    have r3 := repr_of_bad5 x3 a v w M (by omega)
      (hall x3 a v w M (by simp) (by simp) (by simp) (by simp) (by simp) (by omega) (by omega) (by omega) (by omega)) hnew
    have s3 : x3=cand a v w ∨ x3=cand a v M ∨ x3=cand a w M := by omega
    have r4 := repr_of_bad5 x4 a v w M (by omega)
      (hall x4 a v w M (by simp) (by simp) (by simp) (by simp) (by simp) (by omega) (by omega) (by omega) (by omega)) hnew
    have s4 : x4=cand a v w ∨ x4=cand a v M ∨ x4=cand a w M := by omega
    exact four_in_three x1 x2 x3 x4 _ _ _ h12 h23 h34 s1 s2 s3 s4
  ·
    have r1 := repr_of_bad5 x1 u v w M (by omega)
      (hall x1 u v w M (by simp) (by simp) (by simp) (by simp) (by simp) (by omega) (by omega) (by omega) (by omega)) ht
    have r2 := repr_of_bad5 x2 u v w M (by omega)
      (hall x2 u v w M (by simp) (by simp) (by simp) (by simp) (by simp) (by omega) (by omega) (by omega) (by omega)) ht
    have r3 := repr_of_bad5 x3 u v w M (by omega)
      (hall x3 u v w M (by simp) (by simp) (by simp) (by simp) (by simp) (by omega) (by omega) (by omega) (by omega)) ht
    have r4 := repr_of_bad5 x4 u v w M (by omega)
      (hall x4 u v w M (by simp) (by simp) (by simp) (by simp) (by simp) (by omega) (by omega) (by omega) (by omega)) ht
    have r5 := repr_of_bad5 a u v w M (by omega)
      (hall a u v w M (by simp) (by simp) (by simp) (by simp) (by simp) (by omega) (by omega) (by omega) (by omega)) ht
    exact five_in_four x1 x2 x3 x4 a _ _ _ _ h12 h23 h34 h4a r1 r2 r3 r4 r5

def Ternary (k : Int) : Prop := (k = -1 ∨ k = 0 ∨ k = 1)
def Diss5 (a b c d e : Int) : Prop :=
  ∀ k1 k2 k3 k4 k5 : Int, Ternary k1 → Ternary k2 → Ternary k3 → Ternary k4 → Ternary k5 →
  k1*a+k2*b+k3*c+k4*d+k5*e=0 →
  k1=0 ∧ k2=0 ∧ k3=0 ∧ k4=0 ∧ k5=0

theorem fixed_0_0 (a b c d e : Int) (ha : 0<a) (hab : a<b) (hbc : b<c) (hcd : c<d) (hde : d<e)
    (hoa : a%2=1) (hob : b%2=1) (hoc : c%2=1) (hod : d%2=1) (hoe : e%2=1) (hn : ¬ Bad5 a b c d e)
    (k3 k4 k5 : Int) (ht3 : Ternary k3) (ht4 : Ternary k4) (ht5 : Ternary k5)
    (hs : (-1 : Int)*a+(-1 : Int)*b+k3*c+k4*d+k5*e=0) :
    (-1 : Int)=0 ∧ (-1 : Int)=0 ∧ k3=0 ∧ k4=0 ∧ k5=0 := by
  unfold Bad5 Bad4 at hn
  rcases ht3 with h3 | h3 | h3 <;> rcases ht4 with h4 | h4 | h4 <;> rcases ht5 with h5 | h5 | h5 <;>
    subst k3 <;> subst k4 <;> subst k5 <;>
    simp only [Int.neg_mul, Int.one_mul, Int.zero_mul] at hs <;> omega

theorem fixed_0_1 (a b c d e : Int) (ha : 0<a) (hab : a<b) (hbc : b<c) (hcd : c<d) (hde : d<e)
    (hoa : a%2=1) (hob : b%2=1) (hoc : c%2=1) (hod : d%2=1) (hoe : e%2=1) (hn : ¬ Bad5 a b c d e)
    (k3 k4 k5 : Int) (ht3 : Ternary k3) (ht4 : Ternary k4) (ht5 : Ternary k5)
    (hs : (-1 : Int)*a+(0 : Int)*b+k3*c+k4*d+k5*e=0) :
    (-1 : Int)=0 ∧ (0 : Int)=0 ∧ k3=0 ∧ k4=0 ∧ k5=0 := by
  unfold Bad5 Bad4 at hn
  rcases ht3 with h3 | h3 | h3 <;> rcases ht4 with h4 | h4 | h4 <;> rcases ht5 with h5 | h5 | h5 <;>
    subst k3 <;> subst k4 <;> subst k5 <;>
    simp only [Int.neg_mul, Int.one_mul, Int.zero_mul] at hs <;> omega

theorem fixed_0_2 (a b c d e : Int) (ha : 0<a) (hab : a<b) (hbc : b<c) (hcd : c<d) (hde : d<e)
    (hoa : a%2=1) (hob : b%2=1) (hoc : c%2=1) (hod : d%2=1) (hoe : e%2=1) (hn : ¬ Bad5 a b c d e)
    (k3 k4 k5 : Int) (ht3 : Ternary k3) (ht4 : Ternary k4) (ht5 : Ternary k5)
    (hs : (-1 : Int)*a+(1 : Int)*b+k3*c+k4*d+k5*e=0) :
    (-1 : Int)=0 ∧ (1 : Int)=0 ∧ k3=0 ∧ k4=0 ∧ k5=0 := by
  unfold Bad5 Bad4 at hn
  rcases ht3 with h3 | h3 | h3 <;> rcases ht4 with h4 | h4 | h4 <;> rcases ht5 with h5 | h5 | h5 <;>
    subst k3 <;> subst k4 <;> subst k5 <;>
    simp only [Int.neg_mul, Int.one_mul, Int.zero_mul] at hs <;> omega

theorem fixed_1_0 (a b c d e : Int) (ha : 0<a) (hab : a<b) (hbc : b<c) (hcd : c<d) (hde : d<e)
    (hoa : a%2=1) (hob : b%2=1) (hoc : c%2=1) (hod : d%2=1) (hoe : e%2=1) (hn : ¬ Bad5 a b c d e)
    (k3 k4 k5 : Int) (ht3 : Ternary k3) (ht4 : Ternary k4) (ht5 : Ternary k5)
    (hs : (0 : Int)*a+(-1 : Int)*b+k3*c+k4*d+k5*e=0) :
    (0 : Int)=0 ∧ (-1 : Int)=0 ∧ k3=0 ∧ k4=0 ∧ k5=0 := by
  unfold Bad5 Bad4 at hn
  rcases ht3 with h3 | h3 | h3 <;> rcases ht4 with h4 | h4 | h4 <;> rcases ht5 with h5 | h5 | h5 <;>
    subst k3 <;> subst k4 <;> subst k5 <;>
    simp only [Int.neg_mul, Int.one_mul, Int.zero_mul] at hs <;> omega

theorem fixed_1_1 (a b c d e : Int) (ha : 0<a) (hab : a<b) (hbc : b<c) (hcd : c<d) (hde : d<e)
    (hoa : a%2=1) (hob : b%2=1) (hoc : c%2=1) (hod : d%2=1) (hoe : e%2=1) (hn : ¬ Bad5 a b c d e)
    (k3 k4 k5 : Int) (ht3 : Ternary k3) (ht4 : Ternary k4) (ht5 : Ternary k5)
    (hs : (0 : Int)*a+(0 : Int)*b+k3*c+k4*d+k5*e=0) :
    (0 : Int)=0 ∧ (0 : Int)=0 ∧ k3=0 ∧ k4=0 ∧ k5=0 := by
  unfold Bad5 Bad4 at hn
  rcases ht3 with h3 | h3 | h3 <;> rcases ht4 with h4 | h4 | h4 <;> rcases ht5 with h5 | h5 | h5 <;>
    subst k3 <;> subst k4 <;> subst k5 <;>
    simp only [Int.neg_mul, Int.one_mul, Int.zero_mul] at hs <;> omega

theorem fixed_1_2 (a b c d e : Int) (ha : 0<a) (hab : a<b) (hbc : b<c) (hcd : c<d) (hde : d<e)
    (hoa : a%2=1) (hob : b%2=1) (hoc : c%2=1) (hod : d%2=1) (hoe : e%2=1) (hn : ¬ Bad5 a b c d e)
    (k3 k4 k5 : Int) (ht3 : Ternary k3) (ht4 : Ternary k4) (ht5 : Ternary k5)
    (hs : (0 : Int)*a+(1 : Int)*b+k3*c+k4*d+k5*e=0) :
    (0 : Int)=0 ∧ (1 : Int)=0 ∧ k3=0 ∧ k4=0 ∧ k5=0 := by
  unfold Bad5 Bad4 at hn
  rcases ht3 with h3 | h3 | h3 <;> rcases ht4 with h4 | h4 | h4 <;> rcases ht5 with h5 | h5 | h5 <;>
    subst k3 <;> subst k4 <;> subst k5 <;>
    simp only [Int.neg_mul, Int.one_mul, Int.zero_mul] at hs <;> omega

theorem fixed_2_0 (a b c d e : Int) (ha : 0<a) (hab : a<b) (hbc : b<c) (hcd : c<d) (hde : d<e)
    (hoa : a%2=1) (hob : b%2=1) (hoc : c%2=1) (hod : d%2=1) (hoe : e%2=1) (hn : ¬ Bad5 a b c d e)
    (k3 k4 k5 : Int) (ht3 : Ternary k3) (ht4 : Ternary k4) (ht5 : Ternary k5)
    (hs : (1 : Int)*a+(-1 : Int)*b+k3*c+k4*d+k5*e=0) :
    (1 : Int)=0 ∧ (-1 : Int)=0 ∧ k3=0 ∧ k4=0 ∧ k5=0 := by
  unfold Bad5 Bad4 at hn
  rcases ht3 with h3 | h3 | h3 <;> rcases ht4 with h4 | h4 | h4 <;> rcases ht5 with h5 | h5 | h5 <;>
    subst k3 <;> subst k4 <;> subst k5 <;>
    simp only [Int.neg_mul, Int.one_mul, Int.zero_mul] at hs <;> omega

theorem fixed_2_1 (a b c d e : Int) (ha : 0<a) (hab : a<b) (hbc : b<c) (hcd : c<d) (hde : d<e)
    (hoa : a%2=1) (hob : b%2=1) (hoc : c%2=1) (hod : d%2=1) (hoe : e%2=1) (hn : ¬ Bad5 a b c d e)
    (k3 k4 k5 : Int) (ht3 : Ternary k3) (ht4 : Ternary k4) (ht5 : Ternary k5)
    (hs : (1 : Int)*a+(0 : Int)*b+k3*c+k4*d+k5*e=0) :
    (1 : Int)=0 ∧ (0 : Int)=0 ∧ k3=0 ∧ k4=0 ∧ k5=0 := by
  unfold Bad5 Bad4 at hn
  rcases ht3 with h3 | h3 | h3 <;> rcases ht4 with h4 | h4 | h4 <;> rcases ht5 with h5 | h5 | h5 <;>
    subst k3 <;> subst k4 <;> subst k5 <;>
    simp only [Int.neg_mul, Int.one_mul, Int.zero_mul] at hs <;> omega

theorem fixed_2_2 (a b c d e : Int) (ha : 0<a) (hab : a<b) (hbc : b<c) (hcd : c<d) (hde : d<e)
    (hoa : a%2=1) (hob : b%2=1) (hoc : c%2=1) (hod : d%2=1) (hoe : e%2=1) (hn : ¬ Bad5 a b c d e)
    (k3 k4 k5 : Int) (ht3 : Ternary k3) (ht4 : Ternary k4) (ht5 : Ternary k5)
    (hs : (1 : Int)*a+(1 : Int)*b+k3*c+k4*d+k5*e=0) :
    (1 : Int)=0 ∧ (1 : Int)=0 ∧ k3=0 ∧ k4=0 ∧ k5=0 := by
  unfold Bad5 Bad4 at hn
  rcases ht3 with h3 | h3 | h3 <;> rcases ht4 with h4 | h4 | h4 <;> rcases ht5 with h5 | h5 | h5 <;>
    subst k3 <;> subst k4 <;> subst k5 <;>
    simp only [Int.neg_mul, Int.one_mul, Int.zero_mul] at hs <;> omega

theorem good_of_not_bad5 (a b c d e : Int) (ha : 0<a) (hab : a<b) (hbc : b<c) (hcd : c<d) (hde : d<e)
    (hoa : a%2=1) (hob : b%2=1) (hoc : c%2=1) (hod : d%2=1) (hoe : e%2=1) (hn : ¬ Bad5 a b c d e) : Diss5 a b c d e := by
  intro k1 k2 k3 k4 k5 ht1 ht2 ht3 ht4 ht5 hs
  rcases ht1 with h1 | h1 | h1 <;> rcases ht2 with h2 | h2 | h2 <;> subst k1 <;> subst k2
  · exact fixed_0_0 a b c d e ha hab hbc hcd hde hoa hob hoc hod hoe hn k3 k4 k5 ht3 ht4 ht5 hs
  · exact fixed_0_1 a b c d e ha hab hbc hcd hde hoa hob hoc hod hoe hn k3 k4 k5 ht3 ht4 ht5 hs
  · exact fixed_0_2 a b c d e ha hab hbc hcd hde hoa hob hoc hod hoe hn k3 k4 k5 ht3 ht4 ht5 hs
  · exact fixed_1_0 a b c d e ha hab hbc hcd hde hoa hob hoc hod hoe hn k3 k4 k5 ht3 ht4 ht5 hs
  · exact fixed_1_1 a b c d e ha hab hbc hcd hde hoa hob hoc hod hoe hn k3 k4 k5 ht3 ht4 ht5 hs
  · exact fixed_1_2 a b c d e ha hab hbc hcd hde hoa hob hoc hod hoe hn k3 k4 k5 ht3 ht4 ht5 hs
  · exact fixed_2_0 a b c d e ha hab hbc hcd hde hoa hob hoc hod hoe hn k3 k4 k5 ht3 ht4 ht5 hs
  · exact fixed_2_1 a b c d e ha hab hbc hcd hde hoa hob hoc hod hoe hn k3 k4 k5 ht3 ht4 ht5 hs
  · exact fixed_2_2 a b c d e ha hab hbc hcd hde hoa hob hoc hod hoe hn k3 k4 k5 ht3 ht4 ht5 hs

theorem odd9_dissociated5 (x1 x2 x3 x4 a u v w M : Int)
    (hp : 0 < x1) (h12 : x1 < x2) (h23 : x2 < x3) (h34 : x3 < x4)
    (h4a : x4 < a) (hau : a < u) (huv : u < v) (hvw : v < w) (hwM : w < M)
    (odd_x1 : x1%2=1) (odd_x2 : x2%2=1) (odd_x3 : x3%2=1) (odd_x4 : x4%2=1) (odd_a : a%2=1) (odd_u : u%2=1) (odd_v : v%2=1) (odd_w : w%2=1) (odd_M : M%2=1) :
    ∃ p q r s t : Int, p ∈ [x1,x2,x3,x4,a,u,v,w,M] ∧ q ∈ [x1,x2,x3,x4,a,u,v,w,M] ∧ r ∈ [x1,x2,x3,x4,a,u,v,w,M] ∧ s ∈ [x1,x2,x3,x4,a,u,v,w,M] ∧ t ∈ [x1,x2,x3,x4,a,u,v,w,M] ∧ p<q ∧ q<r ∧ r<s ∧ s<t ∧
      Diss5 p q r s t := by
  classical
  by_cases h : ∃ p q r s t : Int, p ∈ [x1,x2,x3,x4,a,u,v,w,M] ∧ q ∈ [x1,x2,x3,x4,a,u,v,w,M] ∧ r ∈ [x1,x2,x3,x4,a,u,v,w,M] ∧ s ∈ [x1,x2,x3,x4,a,u,v,w,M] ∧ t ∈ [x1,x2,x3,x4,a,u,v,w,M] ∧ p<q ∧ q<r ∧ r<s ∧ s<t ∧ Diss5 p q r s t
  · exact h
  · exfalso
    apply no_all_bad5 x1 x2 x3 x4 a u v w M hp h12 h23 h34 h4a hau huv hvw hwM
    intro p q r s t mp mq mr ms mt hpq hqr hrs hst
    by_cases hb : Bad5 p q r s t
    · exact hb
    · have hall : ∀ z ∈ [x1,x2,x3,x4,a,u,v,w,M], 0<z ∧ z%2=1 := by
        intro z hz
        simp at hz
        rcases hz with he | he | he | he | he | he | he | he | he <;> subst z <;> constructor <;> omega
      exact False.elim (h ⟨p,q,r,s,t,mp,mq,mr,ms,mt,hpq,hqr,hrs,hst,
        good_of_not_bad5 p q r s t (hall p mp).1 hpq hqr hrs hst
          (hall p mp).2 (hall q mq).2 (hall r mr).2 (hall s ms).2 (hall t mt).2 hb⟩)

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

theorem has2_mono {xs ys : List Int} (hsub : ∀ x ∈ xs, x∈ys) (h : HasDiss2 xs) : HasDiss2 ys := by
  rcases h with ⟨a,b,ma,mb,hd⟩
  exact ⟨a,b,hsub a ma,hsub b mb,hd⟩

theorem scale2 (a b : Int) (h : Diss2 a b) : Diss2 (2*a) (2*b) := by
  intro k1 k2 ht1 ht2 hs
  have e1 : k1*(2*a) = 2*(k1*a) := by ac_rfl
  have e2 : k2*(2*b) = 2*(k2*b) := by ac_rfl
  rw [e1,e2] at hs
  exact h k1 k2 ht1 ht2 (by omega)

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

theorem extract5_9 (xs : List Int) (hs : xs.Pairwise (fun x y => x<y))
    (hp : ∀ x∈xs, 0<x) (ho : ∀ x∈xs, x%2=1)
    (hn : 9≤xs.length) : HasDiss5 xs := by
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
                  cases rest with
                  | nil => simp at hn
                  | cons z9 rest =>
                    have hlt1 : z1 < z2 := (List.pairwise_cons.mp hs).1 _ (by simp)
                    have hs1 := (List.pairwise_cons.mp hs).2
                    have hlt2 : z2 < z3 := (List.pairwise_cons.mp hs1).1 _ (by simp)
                    have hs2 := (List.pairwise_cons.mp hs1).2
                    have hlt3 : z3 < z4 := (List.pairwise_cons.mp hs2).1 _ (by simp)
                    have hs3 := (List.pairwise_cons.mp hs2).2
                    have hlt4 : z4 < z5 := (List.pairwise_cons.mp hs3).1 _ (by simp)
                    have hs4 := (List.pairwise_cons.mp hs3).2
                    have hlt5 : z5 < z6 := (List.pairwise_cons.mp hs4).1 _ (by simp)
                    have hs5 := (List.pairwise_cons.mp hs4).2
                    have hlt6 : z6 < z7 := (List.pairwise_cons.mp hs5).1 _ (by simp)
                    have hs6 := (List.pairwise_cons.mp hs5).2
                    have hlt7 : z7 < z8 := (List.pairwise_cons.mp hs6).1 _ (by simp)
                    have hs7 := (List.pairwise_cons.mp hs6).2
                    have hlt8 : z8 < z9 := (List.pairwise_cons.mp hs7).1 _ (by simp)
                    have hs8 := (List.pairwise_cons.mp hs7).2
                    obtain ⟨p,q,r,s,t,mp,mq,mr,ms,mt,_,_,_,_,hd⟩ := odd9_dissociated5 z1 z2 z3 z4 z5 z6 z7 z8 z9 (hp _ (by simp)) hlt1 hlt2 hlt3 hlt4 hlt5 hlt6 hlt7 hlt8 (ho _ (by simp)) (ho _ (by simp)) (ho _ (by simp)) (ho _ (by simp)) (ho _ (by simp)) (ho _ (by simp)) (ho _ (by simp)) (ho _ (by simp)) (ho _ (by simp))
                    exact ⟨p,q,r,s,t,List.mem_append_left rest mp,List.mem_append_left rest mq,List.mem_append_left rest mr,List.mem_append_left rest ms,List.mem_append_left rest mt,hd⟩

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

theorem pos4_bounded (B : Nat) (xs : List Int) (hB : ∀ x∈xs, 0<x ∧ x≤(B : Nat))
    (hS : xs.Pairwise (fun x y => x<y)) (hn : 8≤xs.length) : HasDiss4 xs := by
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
      · have hEven : 4 ≤ (xs.filter (fun x => !oddB x)).length := by omega
        have hh := pos3_bounded (B+1) (xs.filter (fun x => !oddB x))
          (fun x hx => hB x (List.mem_filter.mp hx).1) (pairwise_filter xs _ hS) hEven
        rcases hh with ⟨a,b,c,ma,mb,mc,hd⟩
        cases ho : xs.filter oddB with
        | nil => exact False.elim (hnone ho)
        | cons o rest =>
          have hm : o∈xs.filter oddB := by rw [ho]; simp
          have hodd := oddB_true o (List.mem_filter.mp hm).2
          exact ⟨o,a,b,c,(List.mem_filter.mp hm).1,(List.mem_filter.mp ma).1,(List.mem_filter.mp mb).1,(List.mem_filter.mp mc).1,extend4 o a b c hodd (all_in_even xs a ma) (all_in_even xs b mb) (all_in_even xs c mc) hd⟩

theorem pos5_bounded (B : Nat) (xs : List Int) (hB : ∀ x∈xs, 0<x ∧ x≤(B : Nat))
    (hS : xs.Pairwise (fun x y => x<y)) (hn : 16≤xs.length) : HasDiss5 xs := by
  induction B generalizing xs with
  | zero => exact False.elim (impossible_zero_bound xs hB (by omega))
  | succ B ih =>
    have htotal := parity_count xs
    by_cases hmany : 9 ≤ (xs.filter oddB).length
    · apply has5_mono (fun x hx => (List.mem_filter.mp hx).1)
      exact extract5_9 (xs.filter oddB) (pairwise_filter xs oddB hS)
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
      · have hEven : 8 ≤ (xs.filter (fun x => !oddB x)).length := by omega
        have hh := pos4_bounded (B+1) (xs.filter (fun x => !oddB x))
          (fun x hx => hB x (List.mem_filter.mp hx).1) (pairwise_filter xs _ hS) hEven
        rcases hh with ⟨a,b,c,d,ma,mb,mc,md,hd⟩
        cases ho : xs.filter oddB with
        | nil => exact False.elim (hnone ho)
        | cons o rest =>
          have hm : o∈xs.filter oddB := by rw [ho]; simp
          have hodd := oddB_true o (List.mem_filter.mp hm).2
          exact ⟨o,a,b,c,d,(List.mem_filter.mp hm).1,(List.mem_filter.mp ma).1,(List.mem_filter.mp mb).1,(List.mem_filter.mp mc).1,(List.mem_filter.mp md).1,extend5 o a b c d hodd (all_in_even xs a ma) (all_in_even xs b mb) (all_in_even xs c mc) (all_in_even xs d md) hd⟩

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

theorem positive16_dissociated5 (xs : List Int)
    (hs : xs.Pairwise (fun x y => x<y)) (hp : ∀ x∈xs, 0<x)
    (hn : 16≤xs.length) : HasDiss5 xs := by
  obtain ⟨B,hB⟩ := finite_bound xs
  exact pos5_bounded B xs (fun x hx => ⟨hp x hx,hB x hx⟩) hs hn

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

theorem positive7_dissociated4 (xs : List Int)
    (hs : xs.Pairwise (fun x y => x<y)) (hp : ∀ x∈xs, 0<x)
    (hn : 7≤xs.length) :
    ∃ a b c d : Int, a∈xs ∧ b∈xs ∧ c∈xs ∧ d∈xs ∧
      (∀ k1 k2 k3 k4 : Int, (k1=-1 ∨ k1=0 ∨ k1=1) → (k2=-1 ∨ k2=0 ∨ k2=1) → (k3=-1 ∨ k3=0 ∨ k3=1) → (k4=-1 ∨ k4=0 ∨ k4=1) → k1*a+k2*b+k3*c+k4*d=0 → k1=0 ∧ k2=0 ∧ k3=0 ∧ k4=0) := by
  obtain ⟨B,hB⟩ := finite_bound xs
  exact pos4_sharp_bounded B xs (fun x hx => ⟨hp x hx,hB x hx⟩) hs hn
