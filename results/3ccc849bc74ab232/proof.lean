import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace DecagonC4

private theorem longest_opposite_angle (x y z t : ℝ)
    (hx : 0 < x) (hy : 0 < y) (ht : 0 ≤ t)
    (h1 : x ≤ z) (h2 : y ≤ z)
    (hlaw : z*z = x*x + y*y - 2*x*y*Real.cos t) :
    Real.pi/3 ≤ t := by
  have hnum : x*x + y*y - z*z ≤ x*y := by
    by_cases hxy : x ≤ y
    · have hA := mul_le_mul_of_nonneg_left hxy hx.le
      have hB : y*y ≤ z*z := mul_le_mul h2 h2 hy.le (le_trans hy.le h2)
      linarith
    · have hyx : y ≤ x := le_of_not_ge hxy
      have hA := mul_le_mul_of_nonneg_left hyx hy.le
      have hB : x*x ≤ z*z := mul_le_mul h1 h1 hx.le (le_trans hx.le h1)
      nlinarith only [hA,hB]
  have hc : Real.cos t ≤ 1/2 := by
    by_contra h
    have hpos : 0 < (x*y)*(2*Real.cos t-1) :=
      mul_pos (mul_pos hx hy) (by linarith)
    nlinarith only [hlaw,hnum,hpos]
  by_contra h
  have hlt : t < Real.pi/3 := lt_of_not_ge h
  have hp : Real.pi/3 ≤ Real.pi := by linarith [Real.pi_pos]
  have hcos := Real.cos_lt_cos_of_nonneg_of_le_pi ht hp hlt
  rw [Real.cos_pi_div_three] at hcos
  linarith

theorem three_longest_opposite_impossible (a b c d p q r u v w : ℝ)
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hd : 0 < d)
    (hu : 0 ≤ u) (hv : 0 ≤ v) (hw : 0 ≤ w)
    (hs : u+v+w < Real.pi)
    (hp : p*p = a*a + b*b - 2*a*b*Real.cos u)
    (hq : q*q = b*b + c*c - 2*b*c*Real.cos v)
    (hr : r*r = c*c + d*d - 2*c*d*Real.cos w) :
    ¬ ((a ≤ p ∧ b ≤ p) ∧ (b ≤ q ∧ c ≤ q) ∧ (c ≤ r ∧ d ≤ r)) := by
  rintro ⟨⟨hpa,hpb⟩,⟨hqb,hqc⟩,⟨hrc,hrd⟩⟩
  have hU := longest_opposite_angle a b p u ha hb hu hpa hpb hp
  have hV := longest_opposite_angle b c q v hb hc hv hqb hqc hq
  have hW := longest_opposite_angle c d r w hc hd hw hrc hrd hr
  linarith

end DecagonC4
