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


private theorem norm_scale_nonnegative (a b k : ℝ) (hk : 0 ≤ k) :
    Real.sqrt ((k*a)^2+(k*b)^2) = k*Real.sqrt (a^2+b^2) := by
  rw [show (k*a)^2+(k*b)^2 = k^2*(a^2+b^2) by ring,
    Real.sqrt_mul (sq_nonneg k), Real.sqrt_sq_eq_abs,abs_of_nonneg hk]

private theorem norm_neg (a b : ℝ) :
    Real.sqrt ((-a)^2+(-b)^2) = Real.sqrt (a^2+b^2) := by
  congr 1
  ring

theorem crossing_sum_from_opposite_rays (a b c d s t : ℝ)
    (hs : 0 < s) (ht : 0 < t) (hdet : a*d ≠ b*c) :
    Real.sqrt ((a-c)^2+(b-d)^2) + Real.sqrt ((-s*a+t*c)^2+(-s*b+t*d)^2) <
      (1+s)*Real.sqrt (a^2+b^2) + (1+t)*Real.sqrt (c^2+d^2) ∧
    Real.sqrt ((a+t*c)^2+(b+t*d)^2) + Real.sqrt ((c+s*a)^2+(d+s*b)^2) <
      (1+s)*Real.sqrt (a^2+b^2) + (1+t)*Real.sqrt (c^2+d^2) := by
  have hd1 : a*(-d) ≠ b*(-c) := by
    intro h
    apply hdet
    linarith
  have h1 := strict_triangle_det_nonzero a b (-c) (-d) hd1
  rw [norm_neg] at h1
  have hd2 : (-s*a)*(t*d) ≠ (-s*b)*(t*c) := by
    intro h
    have he : (-s*t)*(a*d-b*c)=0 := by nlinarith only [h]
    rcases mul_eq_zero.mp he with he | he
    · rcases mul_eq_zero.mp he with he | he <;> linarith
    · exact hdet (sub_eq_zero.mp he)
  have h2 := strict_triangle_det_nonzero (-s*a) (-s*b) (t*c) (t*d) hd2
  have hn : Real.sqrt ((-s*a)^2+(-s*b)^2) = s*Real.sqrt (a^2+b^2) := by
    rw [show -s*a = -(s*a) by ring,show -s*b = -(s*b) by ring,norm_neg,norm_scale_nonnegative a b s hs.le]
  rw [hn,norm_scale_nonnegative c d t ht.le] at h2
  have hd3 : a*(t*d) ≠ b*(t*c) := by
    intro h
    have he : t*(a*d-b*c)=0 := by nlinarith only [h]
    rcases mul_eq_zero.mp he with he | he
    · linarith
    · exact hdet (sub_eq_zero.mp he)
  have h3 := strict_triangle_det_nonzero a b (t*c) (t*d) hd3
  rw [norm_scale_nonnegative c d t ht.le] at h3
  have hd4 : c*(s*b) ≠ d*(s*a) := by
    intro h
    have he : s*(a*d-b*c)=0 := by nlinarith only [h]
    rcases mul_eq_zero.mp he with he | he
    · linarith
    · exact hdet (sub_eq_zero.mp he)
  have h4 := strict_triangle_det_nonzero c d (s*a) (s*b) hd4
  rw [norm_scale_nonnegative a b s hs.le] at h4
  constructor
  · rw [sub_eq_add_neg a c,sub_eq_add_neg b d]
    linarith only [h1,h2]
  · linarith only [h3,h4]
