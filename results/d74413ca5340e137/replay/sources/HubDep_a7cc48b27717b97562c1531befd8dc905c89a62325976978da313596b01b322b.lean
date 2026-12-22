import Std

def Bad4 (a b c d : Int) : Prop := d = a+b+c ∨ a+d=b+c
def Bad5 (a b c d e : Int) : Prop :=
  Bad4 a b c d ∨ Bad4 a b c e ∨ Bad4 a b d e ∨ Bad4 a c d e ∨ Bad4 b c d e

def cand (p q r : Int) : Int := if p+q ≤ r then r-p-q else p+q-r

theorem cand_of_bad4 (_x _p _q _r : Int) (_hx : 0 < _x) (_h : Bad4 _x _p _q _r) :
    _x = cand _p _q _r := by
  unfold Bad4 at _h
  unfold cand
  split <;> omega

theorem repr_of_bad5 (_x _a _b _c _d : Int) (_hx : 0 < _x) (_h : Bad5 _x _a _b _c _d)
    (_hn : ¬ Bad4 _a _b _c _d) :
    _x = cand _a _b _c ∨ _x = cand _a _b _d ∨ _x = cand _a _c _d ∨ _x = cand _b _c _d := by
  rcases _h with _h | _h | _h | _h | _h
  · exact Or.inl (cand_of_bad4 _x _a _b _c _hx _h)
  · exact Or.inr (Or.inl (cand_of_bad4 _x _a _b _d _hx _h))
  · exact Or.inr (Or.inr (Or.inl (cand_of_bad4 _x _a _c _d _hx _h)))
  · exact Or.inr (Or.inr (Or.inr (cand_of_bad4 _x _b _c _d _hx _h)))
  · exact False.elim (_hn _h)

def Ternary (k : Int) : Prop := (k = -1 ∨ k = 0 ∨ k = 1)
def Diss5 (a b c d e : Int) : Prop :=
  ∀ k1 k2 k3 k4 k5 : Int, Ternary k1 → Ternary k2 → Ternary k3 → Ternary k4 → Ternary k5 →
  k1*a+k2*b+k3*c+k4*d+k5*e=0 →
  k1=0 ∧ k2=0 ∧ k3=0 ∧ k4=0 ∧ k5=0

def HasDiss5 (xs : List Int) : Prop :=
  ∃ a b c d e : Int, a ∈ xs ∧ b ∈ xs ∧ c ∈ xs ∧ d ∈ xs ∧ e ∈ xs ∧ Diss5 a b c d e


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
  · clear _hbad
    omega
  · exfalso
    apply _hbad
    unfold AnyBad5
    clear _hbad
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by omega))))))))
  · clear _hbad
    omega
  · exfalso
    apply _hbad
    unfold AnyBad5
    clear _hbad
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by omega))))))))))))))))
  · clear _hbad
    omega
  · exfalso
    apply _hbad
    unfold AnyBad5
    clear _hbad
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by omega)))))))))))))))
  · clear _hbad
    omega
  · exfalso
    apply _hbad
    unfold AnyBad5
    clear _hbad
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by omega)))))))
  · clear _hbad
    omega
  · exfalso
    apply _hbad
    unfold AnyBad5
    clear _hbad
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by omega))))))))))))))))))))))))
  · clear _hbad
    omega
  · exfalso
    apply _hbad
    unfold AnyBad5
    clear _hbad
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by omega)))))))))))))))))))))))
  · clear _hbad
    omega
  · clear _hbad
    omega
  · clear _hbad
    omega
  · exfalso
    apply _hbad
    unfold AnyBad5
    clear _hbad
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by omega))))))))))))))))))))))
  · clear _hbad
    omega
  · exfalso
    apply _hbad
    unfold AnyBad5
    clear _hbad
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by omega)))))))))))))))))))))
  · clear _hbad
    omega
  · exfalso
    apply _hbad
    unfold AnyBad5
    clear _hbad
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by omega))))))
  · clear _hbad
    omega
  · exfalso
    apply _hbad
    unfold AnyBad5
    clear _hbad
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by omega))))))))))))))
  · clear _hbad
    omega
  · exfalso
    apply _hbad
    unfold AnyBad5
    clear _hbad
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by omega)))))))))))))
  · clear _hbad
    omega
  · exfalso
    apply _hbad
    unfold AnyBad5
    clear _hbad
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by omega)))))
  · clear _hbad
    omega

theorem any5fix_0_1 (_a _b _c _d _e : Int) (_hpa:0<_a) (_hpb:0<_b) (_hpc:0<_c) (_hpd:0<_d) (_hpe:0<_e) (_hoa:_a%2=1) (_hob:_b%2=1) (_hoc:_c%2=1) (_hod:_d%2=1) (_hoe:_e%2=1) (_hne : _a≠_b ∧ _a≠_c ∧ _a≠_d ∧ _a≠_e ∧ _b≠_c ∧ _b≠_d ∧ _b≠_e ∧ _c≠_d ∧ _c≠_e ∧ _d≠_e) (_hbad : ¬AnyBad5 _a _b _c _d _e) (_k3 _k4 _k5 : Int) (_ht3 : (_k3=-1 ∨ _k3=0 ∨ _k3=1)) (_ht4 : (_k4=-1 ∨ _k4=0 ∨ _k4=1)) (_ht5 : (_k5=-1 ∨ _k5=0 ∨ _k5=1))
    (_hs : (-1) * _a + _k3*_c + _k4*_d + _k5*_e=0) : (-1:Int)=0 ∧ (0:Int)=0 ∧ _k3=0 ∧ _k4=0 ∧ _k5=0 := by
  rcases _ht3 with h3 | h3 | h3 <;> rcases _ht4 with h4 | h4 | h4 <;> rcases _ht5 with h5 | h5 | h5 <;>
    subst _k3 <;> subst _k4 <;> subst _k5 <;> simp only [Int.neg_mul, Int.one_mul, Int.zero_mul] at _hs
  · exfalso
    apply _hbad
    unfold AnyBad5
    clear _hbad
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by omega))))))))))))))))))))))))))))))))
  · clear _hbad
    omega
  · exfalso
    apply _hbad
    unfold AnyBad5
    clear _hbad
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by omega)))))))))))))))))))))))))))))))
  · clear _hbad
    omega
  · clear _hbad
    omega
  · clear _hbad
    omega
  · exfalso
    apply _hbad
    unfold AnyBad5
    clear _hbad
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by omega))))))))))))))))))))))))))))))
  · clear _hbad
    omega
  · exfalso
    apply _hbad
    unfold AnyBad5
    clear _hbad
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by omega)))))))))))))))))))))))))))))
  · clear _hbad
    omega
  · clear _hbad
    omega
  · clear _hbad
    omega
  · clear _hbad
    omega
  · clear _hbad
    omega
  · clear _hbad
    omega
  · clear _hbad
    omega
  · clear _hbad
    omega
  · clear _hbad
    omega
  · exfalso
    apply _hbad
    unfold AnyBad5
    clear _hbad
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by omega))))))))))))))))))))))))))))
  · clear _hbad
    omega
  · exfalso
    apply _hbad
    unfold AnyBad5
    clear _hbad
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by omega)))))))))))))))))))))))))))
  · clear _hbad
    omega
  · clear _hbad
    omega
  · clear _hbad
    omega
  · exfalso
    apply _hbad
    unfold AnyBad5
    clear _hbad
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by omega))))))))))))))))))))))))))
  · clear _hbad
    omega
  · exfalso
    apply _hbad
    unfold AnyBad5
    clear _hbad
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by omega)))))))))))))))))))))))))

theorem any5fix_0_2 (_a _b _c _d _e : Int) (_hpa:0<_a) (_hpb:0<_b) (_hpc:0<_c) (_hpd:0<_d) (_hpe:0<_e) (_hoa:_a%2=1) (_hob:_b%2=1) (_hoc:_c%2=1) (_hod:_d%2=1) (_hoe:_e%2=1) (_hne : _a≠_b ∧ _a≠_c ∧ _a≠_d ∧ _a≠_e ∧ _b≠_c ∧ _b≠_d ∧ _b≠_e ∧ _c≠_d ∧ _c≠_e ∧ _d≠_e) (_hbad : ¬AnyBad5 _a _b _c _d _e) (_k3 _k4 _k5 : Int) (_ht3 : (_k3=-1 ∨ _k3=0 ∨ _k3=1)) (_ht4 : (_k4=-1 ∨ _k4=0 ∨ _k4=1)) (_ht5 : (_k5=-1 ∨ _k5=0 ∨ _k5=1))
    (_hs : (-1) * _a + (1) * _b + _k3*_c + _k4*_d + _k5*_e=0) : (-1:Int)=0 ∧ (1:Int)=0 ∧ _k3=0 ∧ _k4=0 ∧ _k5=0 := by
  rcases _ht3 with h3 | h3 | h3 <;> rcases _ht4 with h4 | h4 | h4 <;> rcases _ht5 with h5 | h5 | h5 <;>
    subst _k3 <;> subst _k4 <;> subst _k5 <;> simp only [Int.neg_mul, Int.one_mul, Int.zero_mul] at _hs
  · clear _hbad
    omega
  · exfalso
    apply _hbad
    unfold AnyBad5
    clear _hbad
    exact Or.inr (Or.inr (Or.inr (Or.inl (by omega))))
  · clear _hbad
    omega
  · exfalso
    apply _hbad
    unfold AnyBad5
    clear _hbad
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by omega))))))))))))
  · clear _hbad
    omega
  · exfalso
    apply _hbad
    unfold AnyBad5
    clear _hbad
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by omega)))))))))))
  · clear _hbad
    omega
  · exfalso
    apply _hbad
    unfold AnyBad5
    clear _hbad
    exact Or.inr (Or.inr (Or.inl (by omega)))
  · clear _hbad
    omega
  · exfalso
    apply _hbad
    unfold AnyBad5
    clear _hbad
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by omega))))))))))))))))))))
  · clear _hbad
    omega
  · exfalso
    apply _hbad
    unfold AnyBad5
    clear _hbad
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by omega)))))))))))))))))))
  · clear _hbad
    omega
  · clear _hbad
    omega
  · clear _hbad
    omega
  · exfalso
    apply _hbad
    unfold AnyBad5
    clear _hbad
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by omega))))))))))))))))))
  · clear _hbad
    omega
  · exfalso
    apply _hbad
    unfold AnyBad5
    clear _hbad
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by omega)))))))))))))))))
  · clear _hbad
    omega
  · exfalso
    apply _hbad
    unfold AnyBad5
    clear _hbad
    exact Or.inr (Or.inl (by omega))
  · clear _hbad
    omega
  · exfalso
    apply _hbad
    unfold AnyBad5
    clear _hbad
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by omega))))))))))
  · clear _hbad
    omega
  · exfalso
    apply _hbad
    unfold AnyBad5
    clear _hbad
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by omega)))))))))
  · clear _hbad
    omega
  · exfalso
    apply _hbad
    unfold AnyBad5
    clear _hbad
    exact Or.inl (by omega)
  · clear _hbad
    omega

theorem any5fix_1_0 (_a _b _c _d _e : Int) (_hpa:0<_a) (_hpb:0<_b) (_hpc:0<_c) (_hpd:0<_d) (_hpe:0<_e) (_hoa:_a%2=1) (_hob:_b%2=1) (_hoc:_c%2=1) (_hod:_d%2=1) (_hoe:_e%2=1) (_hne : _a≠_b ∧ _a≠_c ∧ _a≠_d ∧ _a≠_e ∧ _b≠_c ∧ _b≠_d ∧ _b≠_e ∧ _c≠_d ∧ _c≠_e ∧ _d≠_e) (_hbad : ¬AnyBad5 _a _b _c _d _e) (_k3 _k4 _k5 : Int) (_ht3 : (_k3=-1 ∨ _k3=0 ∨ _k3=1)) (_ht4 : (_k4=-1 ∨ _k4=0 ∨ _k4=1)) (_ht5 : (_k5=-1 ∨ _k5=0 ∨ _k5=1))
    (_hs : (-1) * _b + _k3*_c + _k4*_d + _k5*_e=0) : (0:Int)=0 ∧ (-1:Int)=0 ∧ _k3=0 ∧ _k4=0 ∧ _k5=0 := by
  rcases _ht3 with h3 | h3 | h3 <;> rcases _ht4 with h4 | h4 | h4 <;> rcases _ht5 with h5 | h5 | h5 <;>
    subst _k3 <;> subst _k4 <;> subst _k5 <;> simp only [Int.neg_mul, Int.one_mul, Int.zero_mul] at _hs
  · exfalso
    apply _hbad
    unfold AnyBad5
    clear _hbad
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ((by omega))))))))))))))))))))))))))))))))))))))))
  · clear _hbad
    omega
  · exfalso
    apply _hbad
    unfold AnyBad5
    clear _hbad
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by omega)))))))))))))))))))))))))))))))))))))))
  · clear _hbad
    omega
  · clear _hbad
    omega
  · clear _hbad
    omega
  · exfalso
    apply _hbad
    unfold AnyBad5
    clear _hbad
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by omega))))))))))))))))))))))))))))))))))))))
  · clear _hbad
    omega
  · exfalso
    apply _hbad
    unfold AnyBad5
    clear _hbad
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by omega)))))))))))))))))))))))))))))))))))))
  · clear _hbad
    omega
  · clear _hbad
    omega
  · clear _hbad
    omega
  · clear _hbad
    omega
  · clear _hbad
    omega
  · clear _hbad
    omega
  · clear _hbad
    omega
  · clear _hbad
    omega
  · clear _hbad
    omega
  · exfalso
    apply _hbad
    unfold AnyBad5
    clear _hbad
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by omega))))))))))))))))))))))))))))))))))))
  · clear _hbad
    omega
  · exfalso
    apply _hbad
    unfold AnyBad5
    clear _hbad
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by omega)))))))))))))))))))))))))))))))))))
  · clear _hbad
    omega
  · clear _hbad
    omega
  · clear _hbad
    omega
  · exfalso
    apply _hbad
    unfold AnyBad5
    clear _hbad
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by omega))))))))))))))))))))))))))))))))))
  · clear _hbad
    omega
  · exfalso
    apply _hbad
    unfold AnyBad5
    clear _hbad
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by omega)))))))))))))))))))))))))))))))))

theorem any5fix_1_1 (_a _b _c _d _e : Int) (_hpa:0<_a) (_hpb:0<_b) (_hpc:0<_c) (_hpd:0<_d) (_hpe:0<_e) (_hoa:_a%2=1) (_hob:_b%2=1) (_hoc:_c%2=1) (_hod:_d%2=1) (_hoe:_e%2=1) (_hne : _a≠_b ∧ _a≠_c ∧ _a≠_d ∧ _a≠_e ∧ _b≠_c ∧ _b≠_d ∧ _b≠_e ∧ _c≠_d ∧ _c≠_e ∧ _d≠_e) (_hbad : ¬AnyBad5 _a _b _c _d _e) (_k3 _k4 _k5 : Int) (_ht3 : (_k3=-1 ∨ _k3=0 ∨ _k3=1)) (_ht4 : (_k4=-1 ∨ _k4=0 ∨ _k4=1)) (_ht5 : (_k5=-1 ∨ _k5=0 ∨ _k5=1))
    (_hs : _k3*_c + _k4*_d + _k5*_e=0) : (0:Int)=0 ∧ (0:Int)=0 ∧ _k3=0 ∧ _k4=0 ∧ _k5=0 := by
  rcases _ht3 with h3 | h3 | h3 <;> rcases _ht4 with h4 | h4 | h4 <;> rcases _ht5 with h5 | h5 | h5 <;>
    subst _k3 <;> subst _k4 <;> subst _k5 <;> simp only [Int.neg_mul, Int.one_mul, Int.zero_mul] at _hs
  · clear _hbad
    omega
  · clear _hbad
    omega
  · clear _hbad
    omega
  · clear _hbad
    omega
  · clear _hbad
    omega
  · clear _hbad
    omega
  · clear _hbad
    omega
  · clear _hbad
    omega
  · clear _hbad
    omega
  · clear _hbad
    omega
  · clear _hbad
    omega
  · clear _hbad
    omega
  · clear _hbad
    omega
  · clear _hbad
    omega
  · clear _hbad
    omega
  · clear _hbad
    omega
  · clear _hbad
    omega
  · clear _hbad
    omega
  · clear _hbad
    omega
  · clear _hbad
    omega
  · clear _hbad
    omega
  · clear _hbad
    omega
  · clear _hbad
    omega
  · clear _hbad
    omega
  · clear _hbad
    omega
  · clear _hbad
    omega
  · clear _hbad
    omega

theorem any5fix_1_2 (_a _b _c _d _e : Int) (_hpa:0<_a) (_hpb:0<_b) (_hpc:0<_c) (_hpd:0<_d) (_hpe:0<_e) (_hoa:_a%2=1) (_hob:_b%2=1) (_hoc:_c%2=1) (_hod:_d%2=1) (_hoe:_e%2=1) (_hne : _a≠_b ∧ _a≠_c ∧ _a≠_d ∧ _a≠_e ∧ _b≠_c ∧ _b≠_d ∧ _b≠_e ∧ _c≠_d ∧ _c≠_e ∧ _d≠_e) (_hbad : ¬AnyBad5 _a _b _c _d _e) (_k3 _k4 _k5 : Int) (_ht3 : (_k3=-1 ∨ _k3=0 ∨ _k3=1)) (_ht4 : (_k4=-1 ∨ _k4=0 ∨ _k4=1)) (_ht5 : (_k5=-1 ∨ _k5=0 ∨ _k5=1))
    (_hs : (1) * _b + _k3*_c + _k4*_d + _k5*_e=0) : (0:Int)=0 ∧ (1:Int)=0 ∧ _k3=0 ∧ _k4=0 ∧ _k5=0 := by
  rcases _ht3 with h3 | h3 | h3 <;> rcases _ht4 with h4 | h4 | h4 <;> rcases _ht5 with h5 | h5 | h5 <;>
    subst _k3 <;> subst _k4 <;> subst _k5 <;> simp only [Int.neg_mul, Int.one_mul, Int.zero_mul] at _hs
  · exfalso
    apply _hbad
    unfold AnyBad5
    clear _hbad
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by omega)))))))))))))))))))))))))))))))))
  · clear _hbad
    omega
  · exfalso
    apply _hbad
    unfold AnyBad5
    clear _hbad
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by omega))))))))))))))))))))))))))))))))))
  · clear _hbad
    omega
  · clear _hbad
    omega
  · clear _hbad
    omega
  · exfalso
    apply _hbad
    unfold AnyBad5
    clear _hbad
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by omega)))))))))))))))))))))))))))))))))))
  · clear _hbad
    omega
  · exfalso
    apply _hbad
    unfold AnyBad5
    clear _hbad
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by omega))))))))))))))))))))))))))))))))))))
  · clear _hbad
    omega
  · clear _hbad
    omega
  · clear _hbad
    omega
  · clear _hbad
    omega
  · clear _hbad
    omega
  · clear _hbad
    omega
  · clear _hbad
    omega
  · clear _hbad
    omega
  · clear _hbad
    omega
  · exfalso
    apply _hbad
    unfold AnyBad5
    clear _hbad
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by omega)))))))))))))))))))))))))))))))))))))
  · clear _hbad
    omega
  · exfalso
    apply _hbad
    unfold AnyBad5
    clear _hbad
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by omega))))))))))))))))))))))))))))))))))))))
  · clear _hbad
    omega
  · clear _hbad
    omega
  · clear _hbad
    omega
  · exfalso
    apply _hbad
    unfold AnyBad5
    clear _hbad
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by omega)))))))))))))))))))))))))))))))))))))))
  · clear _hbad
    omega
  · exfalso
    apply _hbad
    unfold AnyBad5
    clear _hbad
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ((by omega))))))))))))))))))))))))))))))))))))))))

theorem any5fix_2_0 (_a _b _c _d _e : Int) (_hpa:0<_a) (_hpb:0<_b) (_hpc:0<_c) (_hpd:0<_d) (_hpe:0<_e) (_hoa:_a%2=1) (_hob:_b%2=1) (_hoc:_c%2=1) (_hod:_d%2=1) (_hoe:_e%2=1) (_hne : _a≠_b ∧ _a≠_c ∧ _a≠_d ∧ _a≠_e ∧ _b≠_c ∧ _b≠_d ∧ _b≠_e ∧ _c≠_d ∧ _c≠_e ∧ _d≠_e) (_hbad : ¬AnyBad5 _a _b _c _d _e) (_k3 _k4 _k5 : Int) (_ht3 : (_k3=-1 ∨ _k3=0 ∨ _k3=1)) (_ht4 : (_k4=-1 ∨ _k4=0 ∨ _k4=1)) (_ht5 : (_k5=-1 ∨ _k5=0 ∨ _k5=1))
    (_hs : (1) * _a + (-1) * _b + _k3*_c + _k4*_d + _k5*_e=0) : (1:Int)=0 ∧ (-1:Int)=0 ∧ _k3=0 ∧ _k4=0 ∧ _k5=0 := by
  rcases _ht3 with h3 | h3 | h3 <;> rcases _ht4 with h4 | h4 | h4 <;> rcases _ht5 with h5 | h5 | h5 <;>
    subst _k3 <;> subst _k4 <;> subst _k5 <;> simp only [Int.neg_mul, Int.one_mul, Int.zero_mul] at _hs
  · clear _hbad
    omega
  · exfalso
    apply _hbad
    unfold AnyBad5
    clear _hbad
    exact Or.inl (by omega)
  · clear _hbad
    omega
  · exfalso
    apply _hbad
    unfold AnyBad5
    clear _hbad
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by omega)))))))))
  · clear _hbad
    omega
  · exfalso
    apply _hbad
    unfold AnyBad5
    clear _hbad
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by omega))))))))))
  · clear _hbad
    omega
  · exfalso
    apply _hbad
    unfold AnyBad5
    clear _hbad
    exact Or.inr (Or.inl (by omega))
  · clear _hbad
    omega
  · exfalso
    apply _hbad
    unfold AnyBad5
    clear _hbad
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by omega)))))))))))))))))
  · clear _hbad
    omega
  · exfalso
    apply _hbad
    unfold AnyBad5
    clear _hbad
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by omega))))))))))))))))))
  · clear _hbad
    omega
  · clear _hbad
    omega
  · clear _hbad
    omega
  · exfalso
    apply _hbad
    unfold AnyBad5
    clear _hbad
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by omega)))))))))))))))))))
  · clear _hbad
    omega
  · exfalso
    apply _hbad
    unfold AnyBad5
    clear _hbad
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by omega))))))))))))))))))))
  · clear _hbad
    omega
  · exfalso
    apply _hbad
    unfold AnyBad5
    clear _hbad
    exact Or.inr (Or.inr (Or.inl (by omega)))
  · clear _hbad
    omega
  · exfalso
    apply _hbad
    unfold AnyBad5
    clear _hbad
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by omega)))))))))))
  · clear _hbad
    omega
  · exfalso
    apply _hbad
    unfold AnyBad5
    clear _hbad
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by omega))))))))))))
  · clear _hbad
    omega
  · exfalso
    apply _hbad
    unfold AnyBad5
    clear _hbad
    exact Or.inr (Or.inr (Or.inr (Or.inl (by omega))))
  · clear _hbad
    omega

theorem any5fix_2_1 (_a _b _c _d _e : Int) (_hpa:0<_a) (_hpb:0<_b) (_hpc:0<_c) (_hpd:0<_d) (_hpe:0<_e) (_hoa:_a%2=1) (_hob:_b%2=1) (_hoc:_c%2=1) (_hod:_d%2=1) (_hoe:_e%2=1) (_hne : _a≠_b ∧ _a≠_c ∧ _a≠_d ∧ _a≠_e ∧ _b≠_c ∧ _b≠_d ∧ _b≠_e ∧ _c≠_d ∧ _c≠_e ∧ _d≠_e) (_hbad : ¬AnyBad5 _a _b _c _d _e) (_k3 _k4 _k5 : Int) (_ht3 : (_k3=-1 ∨ _k3=0 ∨ _k3=1)) (_ht4 : (_k4=-1 ∨ _k4=0 ∨ _k4=1)) (_ht5 : (_k5=-1 ∨ _k5=0 ∨ _k5=1))
    (_hs : (1) * _a + _k3*_c + _k4*_d + _k5*_e=0) : (1:Int)=0 ∧ (0:Int)=0 ∧ _k3=0 ∧ _k4=0 ∧ _k5=0 := by
  rcases _ht3 with h3 | h3 | h3 <;> rcases _ht4 with h4 | h4 | h4 <;> rcases _ht5 with h5 | h5 | h5 <;>
    subst _k3 <;> subst _k4 <;> subst _k5 <;> simp only [Int.neg_mul, Int.one_mul, Int.zero_mul] at _hs
  · exfalso
    apply _hbad
    unfold AnyBad5
    clear _hbad
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by omega)))))))))))))))))))))))))
  · clear _hbad
    omega
  · exfalso
    apply _hbad
    unfold AnyBad5
    clear _hbad
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by omega))))))))))))))))))))))))))
  · clear _hbad
    omega
  · clear _hbad
    omega
  · clear _hbad
    omega
  · exfalso
    apply _hbad
    unfold AnyBad5
    clear _hbad
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by omega)))))))))))))))))))))))))))
  · clear _hbad
    omega
  · exfalso
    apply _hbad
    unfold AnyBad5
    clear _hbad
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by omega))))))))))))))))))))))))))))
  · clear _hbad
    omega
  · clear _hbad
    omega
  · clear _hbad
    omega
  · clear _hbad
    omega
  · clear _hbad
    omega
  · clear _hbad
    omega
  · clear _hbad
    omega
  · clear _hbad
    omega
  · clear _hbad
    omega
  · exfalso
    apply _hbad
    unfold AnyBad5
    clear _hbad
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by omega)))))))))))))))))))))))))))))
  · clear _hbad
    omega
  · exfalso
    apply _hbad
    unfold AnyBad5
    clear _hbad
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by omega))))))))))))))))))))))))))))))
  · clear _hbad
    omega
  · clear _hbad
    omega
  · clear _hbad
    omega
  · exfalso
    apply _hbad
    unfold AnyBad5
    clear _hbad
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by omega)))))))))))))))))))))))))))))))
  · clear _hbad
    omega
  · exfalso
    apply _hbad
    unfold AnyBad5
    clear _hbad
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by omega))))))))))))))))))))))))))))))))

theorem any5fix_2_2 (_a _b _c _d _e : Int) (_hpa:0<_a) (_hpb:0<_b) (_hpc:0<_c) (_hpd:0<_d) (_hpe:0<_e) (_hoa:_a%2=1) (_hob:_b%2=1) (_hoc:_c%2=1) (_hod:_d%2=1) (_hoe:_e%2=1) (_hne : _a≠_b ∧ _a≠_c ∧ _a≠_d ∧ _a≠_e ∧ _b≠_c ∧ _b≠_d ∧ _b≠_e ∧ _c≠_d ∧ _c≠_e ∧ _d≠_e) (_hbad : ¬AnyBad5 _a _b _c _d _e) (_k3 _k4 _k5 : Int) (_ht3 : (_k3=-1 ∨ _k3=0 ∨ _k3=1)) (_ht4 : (_k4=-1 ∨ _k4=0 ∨ _k4=1)) (_ht5 : (_k5=-1 ∨ _k5=0 ∨ _k5=1))
    (_hs : (1) * _a + (1) * _b + _k3*_c + _k4*_d + _k5*_e=0) : (1:Int)=0 ∧ (1:Int)=0 ∧ _k3=0 ∧ _k4=0 ∧ _k5=0 := by
  rcases _ht3 with h3 | h3 | h3 <;> rcases _ht4 with h4 | h4 | h4 <;> rcases _ht5 with h5 | h5 | h5 <;>
    subst _k3 <;> subst _k4 <;> subst _k5 <;> simp only [Int.neg_mul, Int.one_mul, Int.zero_mul] at _hs
  · clear _hbad
    omega
  · exfalso
    apply _hbad
    unfold AnyBad5
    clear _hbad
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by omega)))))
  · clear _hbad
    omega
  · exfalso
    apply _hbad
    unfold AnyBad5
    clear _hbad
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by omega)))))))))))))
  · clear _hbad
    omega
  · exfalso
    apply _hbad
    unfold AnyBad5
    clear _hbad
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by omega))))))))))))))
  · clear _hbad
    omega
  · exfalso
    apply _hbad
    unfold AnyBad5
    clear _hbad
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by omega))))))
  · clear _hbad
    omega
  · exfalso
    apply _hbad
    unfold AnyBad5
    clear _hbad
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by omega)))))))))))))))))))))
  · clear _hbad
    omega
  · exfalso
    apply _hbad
    unfold AnyBad5
    clear _hbad
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by omega))))))))))))))))))))))
  · clear _hbad
    omega
  · clear _hbad
    omega
  · clear _hbad
    omega
  · exfalso
    apply _hbad
    unfold AnyBad5
    clear _hbad
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by omega)))))))))))))))))))))))
  · clear _hbad
    omega
  · exfalso
    apply _hbad
    unfold AnyBad5
    clear _hbad
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by omega))))))))))))))))))))))))
  · clear _hbad
    omega
  · exfalso
    apply _hbad
    unfold AnyBad5
    clear _hbad
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by omega)))))))
  · clear _hbad
    omega
  · exfalso
    apply _hbad
    unfold AnyBad5
    clear _hbad
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by omega)))))))))))))))
  · clear _hbad
    omega
  · exfalso
    apply _hbad
    unfold AnyBad5
    clear _hbad
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by omega))))))))))))))))
  · clear _hbad
    omega
  · exfalso
    apply _hbad
    unfold AnyBad5
    clear _hbad
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by omega))))))))
  · clear _hbad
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
