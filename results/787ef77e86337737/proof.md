import Mathlib.Tactic
namespace GreedySaturationCone
def val (a b c d e f : ℤ) (i : Fin 56) : ℤ := ([-a-b+c,-a-b+d,-a-c+d,-b-c+d,-a-b+e,-a-c+e,-b-c+e,-a-d+e,-b-d+e,-c-d+e,-a-b-c-d+e,a-b-c-d+e,-a+b-c-d+e,a+b-c-d+e,-a-b+c-d+e,-a-b-c+d+e,-a-b+f,-a-c+f,-b-c+f,-a-d+f,-b-d+f,-c-d+f,-a-b-c-d+f,a-b-c-d+f,-a+b-c-d+f,a+b-c-d+f,-a-b+c-d+f,-a-b-c+d+f,-a-e+f,-b-e+f,-c-e+f,-a-b-c-e+f,a-b-c-e+f,-a+b-c-e+f,a+b-c-e+f,-a-b+c-e+f,-a-b-c+e+f,-d-e+f,-a-b-d-e+f,a-b-d-e+f,-a+b-d-e+f,a+b-d-e+f,-a-b+d-e+f,-a-b-d+e+f,-a-c-d-e+f,a-c-d-e+f,-a+c-d-e+f,a+c-d-e+f,-a-c+d-e+f,-a-c-d+e+f,-b-c-d-e+f,b-c-d-e+f,-b+c-d-e+f,b+c-d-e+f,-b-c+d-e+f,-b-c-d+e+f] : List ℤ)[i.val]?.getD 0
def least (a b c d e f : ℤ) (i : Fin 56) : ℤ := ([a,a,a,b,a,a,b,a,b,c,a,a,a,a,a,a,a,a,b,a,b,c,a,a,a,a,a,a,a,b,c,a,a,a,a,a,a,d,a,a,a,a,a,a,a,a,a,a,a,a,b,b,b,b,b,b] : List ℤ)[i.val]?.getD 0
def feasible (a b c d e f : ℤ) (i : Fin 56) : Prop :=
  |val a b c d e f i| < least a b c d e f i
def P : Finset (Fin 56) := Finset.univ \ {41,53,47,34,25,22,10,31,38,50,44,13}

theorem exact_cone (a b c d e f : ℤ)
    (ha : 0 < a) (hb : a < b) (hc : b < c) (hd : c < d) (he : d < e) (hf : e < f) :
    (∀ i ∈ GreedySaturationCone.P, GreedySaturationCone.feasible a b c d e f i) ↔
    b+c+d < 2*a+e ∧ c+d+e < 2*a+f ∧ e+f < 2*a+b+c := by
  constructor
  · intro h
    have h11 := h 11 (by decide +kernel)
    have h45 := h 45 (by decide +kernel)
    have h36 := h 36 (by decide +kernel)
    change |a-b-c-d+e| < a at h11
    change |a-c-d-e+f| < a at h45
    change |-a-b-c+e+f| < a at h36
    have H11 := abs_lt.mp h11
    have H45 := abs_lt.mp h45
    have H36 := abs_lt.mp h36
    exact ⟨by omega, by omega, by omega⟩
  · rintro ⟨h1,h2,h3⟩ i hi
    fin_cases i
    · change |-a-b+c| < a
      exact abs_lt.mpr ⟨by omega, by omega⟩
    · change |-a-b+d| < a
      exact abs_lt.mpr ⟨by omega, by omega⟩
    · change |-a-c+d| < a
      exact abs_lt.mpr ⟨by omega, by omega⟩
    · change |-b-c+d| < b
      exact abs_lt.mpr ⟨by omega, by omega⟩
    · change |-a-b+e| < a
      exact abs_lt.mpr ⟨by omega, by omega⟩
    · change |-a-c+e| < a
      exact abs_lt.mpr ⟨by omega, by omega⟩
    · change |-b-c+e| < b
      exact abs_lt.mpr ⟨by omega, by omega⟩
    · change |-a-d+e| < a
      exact abs_lt.mpr ⟨by omega, by omega⟩
    · change |-b-d+e| < b
      exact abs_lt.mpr ⟨by omega, by omega⟩
    · change |-c-d+e| < c
      exact abs_lt.mpr ⟨by omega, by omega⟩
    · exact False.elim ((show (10 : Fin 56) ∉ P by decide +kernel) hi)
    · change |a-b-c-d+e| < a
      exact abs_lt.mpr ⟨by omega, by omega⟩
    · change |-a+b-c-d+e| < a
      exact abs_lt.mpr ⟨by omega, by omega⟩
    · exact False.elim ((show (13 : Fin 56) ∉ P by decide +kernel) hi)
    · change |-a-b+c-d+e| < a
      exact abs_lt.mpr ⟨by omega, by omega⟩
    · change |-a-b-c+d+e| < a
      exact abs_lt.mpr ⟨by omega, by omega⟩
    · change |-a-b+f| < a
      exact abs_lt.mpr ⟨by omega, by omega⟩
    · change |-a-c+f| < a
      exact abs_lt.mpr ⟨by omega, by omega⟩
    · change |-b-c+f| < b
      exact abs_lt.mpr ⟨by omega, by omega⟩
    · change |-a-d+f| < a
      exact abs_lt.mpr ⟨by omega, by omega⟩
    · change |-b-d+f| < b
      exact abs_lt.mpr ⟨by omega, by omega⟩
    · change |-c-d+f| < c
      exact abs_lt.mpr ⟨by omega, by omega⟩
    · exact False.elim ((show (22 : Fin 56) ∉ P by decide +kernel) hi)
    · change |a-b-c-d+f| < a
      exact abs_lt.mpr ⟨by omega, by omega⟩
    · change |-a+b-c-d+f| < a
      exact abs_lt.mpr ⟨by omega, by omega⟩
    · exact False.elim ((show (25 : Fin 56) ∉ P by decide +kernel) hi)
    · change |-a-b+c-d+f| < a
      exact abs_lt.mpr ⟨by omega, by omega⟩
    · change |-a-b-c+d+f| < a
      exact abs_lt.mpr ⟨by omega, by omega⟩
    · change |-a-e+f| < a
      exact abs_lt.mpr ⟨by omega, by omega⟩
    · change |-b-e+f| < b
      exact abs_lt.mpr ⟨by omega, by omega⟩
    · change |-c-e+f| < c
      exact abs_lt.mpr ⟨by omega, by omega⟩
    · exact False.elim ((show (31 : Fin 56) ∉ P by decide +kernel) hi)
    · change |a-b-c-e+f| < a
      exact abs_lt.mpr ⟨by omega, by omega⟩
    · change |-a+b-c-e+f| < a
      exact abs_lt.mpr ⟨by omega, by omega⟩
    · exact False.elim ((show (34 : Fin 56) ∉ P by decide +kernel) hi)
    · change |-a-b+c-e+f| < a
      exact abs_lt.mpr ⟨by omega, by omega⟩
    · change |-a-b-c+e+f| < a
      exact abs_lt.mpr ⟨by omega, by omega⟩
    · change |-d-e+f| < d
      exact abs_lt.mpr ⟨by omega, by omega⟩
    · exact False.elim ((show (38 : Fin 56) ∉ P by decide +kernel) hi)
    · change |a-b-d-e+f| < a
      exact abs_lt.mpr ⟨by omega, by omega⟩
    · change |-a+b-d-e+f| < a
      exact abs_lt.mpr ⟨by omega, by omega⟩
    · exact False.elim ((show (41 : Fin 56) ∉ P by decide +kernel) hi)
    · change |-a-b+d-e+f| < a
      exact abs_lt.mpr ⟨by omega, by omega⟩
    · change |-a-b-d+e+f| < a
      exact abs_lt.mpr ⟨by omega, by omega⟩
    · exact False.elim ((show (44 : Fin 56) ∉ P by decide +kernel) hi)
    · change |a-c-d-e+f| < a
      exact abs_lt.mpr ⟨by omega, by omega⟩
    · change |-a+c-d-e+f| < a
      exact abs_lt.mpr ⟨by omega, by omega⟩
    · exact False.elim ((show (47 : Fin 56) ∉ P by decide +kernel) hi)
    · change |-a-c+d-e+f| < a
      exact abs_lt.mpr ⟨by omega, by omega⟩
    · change |-a-c-d+e+f| < a
      exact abs_lt.mpr ⟨by omega, by omega⟩
    · exact False.elim ((show (50 : Fin 56) ∉ P by decide +kernel) hi)
    · change |b-c-d-e+f| < b
      exact abs_lt.mpr ⟨by omega, by omega⟩
    · change |-b+c-d-e+f| < b
      exact abs_lt.mpr ⟨by omega, by omega⟩
    · exact False.elim ((show (53 : Fin 56) ∉ P by decide +kernel) hi)
    · change |-b-c+d-e+f| < b
      exact abs_lt.mpr ⟨by omega, by omega⟩
    · change |-b-c-d+e+f| < b
      exact abs_lt.mpr ⟨by omega, by omega⟩

end GreedySaturationCone
