import Mathlib.Data.Real.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

theorem strict_triangle_det_nonzero (a b c d : ℝ) (hdet : a*d ≠ b*c) :
  Real.sqrt ((a+c)^2+(b+d)^2) < Real.sqrt (a^2+b^2)+Real.sqrt (c^2+d^2) := by
  let u := Real.sqrt (a^2+b^2)
  let v := Real.sqrt (c^2+d^2)
  let w := Real.sqrt ((a+c)^2+(b+d)^2)
  have hu : 0 ≤ u := Real.sqrt_nonneg _
  have hv : 0 ≤ v := Real.sqrt_nonneg _
  have hw : 0 ≤ w := Real.sqrt_nonneg _
  have hu2 : u^2 = a^2+b^2 := Real.sq_sqrt (by positivity)
  have hv2 : v^2 = c^2+d^2 := Real.sq_sqrt (by positivity)
  have hw2 : w^2 = (a+c)^2+(b+d)^2 := Real.sq_sqrt (by positivity)
  have hd : 0 < (a*d-b*c)^2 := sq_pos_of_ne_zero (sub_ne_zero.mpr hdet)
  have hprod : (u*v)^2 = (a^2+b^2)*(c^2+d^2) := by rw [mul_pow,hu2,hv2]
  have hs : (a*c+b*d)^2 < (u*v)^2 := by
    rw [hprod]
    nlinarith only [hd]
  have huv : 0 ≤ u*v := mul_nonneg hu hv
  have hdot : a*c+b*d < u*v := by
    by_contra! hn
    have h1 : 0 ≤ a*c+b*d-u*v := sub_nonneg.mpr hn
    have h2 : 0 ≤ a*c+b*d+u*v := by linarith
    nlinarith only [mul_nonneg h1 h2,hs]
  change w < u+v
  have hsq : w^2 < (u+v)^2 := by nlinarith only [hu2,hv2,hw2,hdot]
  by_contra! hn
  have h1 : 0 ≤ w-(u+v) := sub_nonneg.mpr hn
  have h2 : 0 ≤ w+(u+v) := by linarith
  nlinarith only [mul_nonneg h1 h2,hsq]
