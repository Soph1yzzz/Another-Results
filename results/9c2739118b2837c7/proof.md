import Mathlib.Data.Real.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

theorem planar_strict_triangle_of_nonzero_det (x y u v : ℝ)
    (hdet : x*v-y*u ≠ 0) :
    Real.sqrt ((x+u)^2+(y+v)^2) <
      Real.sqrt (x^2+y^2)+Real.sqrt (u^2+v^2) := by
  let r := Real.sqrt (x^2+y^2)
  let s := Real.sqrt (u^2+v^2)
  let t := Real.sqrt ((x+u)^2+(y+v)^2)
  have hr0 : 0≤r := Real.sqrt_nonneg _
  have hs0 : 0≤s := Real.sqrt_nonneg _
  have ht0 : 0≤t := Real.sqrt_nonneg _
  have hr : r^2=x^2+y^2 := Real.sq_sqrt (by positivity)
  have hs : s^2=u^2+v^2 := Real.sq_sqrt (by positivity)
  have ht : t^2=(x+u)^2+(y+v)^2 := Real.sq_sqrt (by positivity)
  have hprod : (r*s)^2 = (x*u+y*v)^2+(x*v-y*u)^2 := by
    calc
      (r*s)^2 = r^2*s^2 := by ring
      _ = (x^2+y^2)*(u^2+v^2) := by rw [hr,hs]
      _ = (x*u+y*v)^2+(x*v-y*u)^2 := by ring
  have hdetpos : 0<(x*v-y*u)^2 := sq_pos_of_ne_zero hdet
  have hd : x*u+y*v < r*s := by
    by_contra! hn
    have hm := mul_le_mul hn hn (mul_nonneg hr0 hs0) (le_trans (mul_nonneg hr0 hs0) hn)
    nlinarith only [hm,hprod,hdetpos]
  change t < r+s
  by_contra! hn
  have hm := mul_le_mul hn hn (add_nonneg hr0 hs0) ht0
  nlinarith only [hm,hr,hs,ht,hd]
