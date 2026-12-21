import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

private theorem large_gap_cross_nonpos (u v s t : ℝ)
    (hu : u ≤ -(1/2 : ℝ)) (hs : s ≤ 1/2)
    (hv : 0 ≤ v) (ht : 0 ≤ t)
    (h1 : u^2+v^2=1) (h2 : s^2+t^2=1) :
    u*t+v*s ≤ 0 := by
  by_cases hs0 : 0 ≤ s
  · have hsu : s ≤ -u := by linarith
    have hsq : s^2 ≤ u^2 := by
      nlinarith only [mul_nonneg (sub_nonneg.mpr hsu) (show 0 ≤ -u+s by linarith)]
    have hvt : v ≤ t := by
      by_contra! h
      have hp := mul_pos (sub_pos.mpr h) (show 0<v+t by linarith)
      nlinarith only [hp,hsq,h1,h2]
    have ha := mul_le_mul_of_nonneg_right hsu ht
    have hb := mul_le_mul_of_nonneg_right hvt hs0
    linarith only [ha,hb]
  · have ha := mul_nonpos_of_nonpos_of_nonneg (show u≤0 by linarith) ht
    have hb := mul_nonpos_of_nonneg_of_nonpos hv (le_of_not_ge hs0)
    linarith only [ha,hb]

private theorem two_large_gaps (u v s t : ℝ)
    (hu : u ≤ 1/2) (hs : s ≤ 1/2)
    (hv : 0 ≤ v) (ht : 0 ≤ t)
    (h1 : u^2+v^2=1) (h2 : s^2+t^2=1)
    (hc : 0 < u*t+v*s) : u*s-v*t ≤ -(1/2 : ℝ) := by
  have hu0 : -(1/2 : ℝ)<u := by
    by_contra! hn
    have h := large_gap_cross_nonpos u v s t hn hs hv ht h1 h2
    linarith only [hc,h]
  have hs0 : -(1/2 : ℝ)<s := by
    by_contra! hn
    have h := large_gap_cross_nonpos s t u v hn hu ht hv h2 h1
    nlinarith only [hc,h]
  have hsu : u^2≤1/4 := by
    nlinarith only [mul_nonneg (show 0≤1/2-u by linarith) (show 0≤1/2+u by linarith)]
  have hss : s^2≤1/4 := by
    nlinarith only [mul_nonneg (show 0≤1/2-s by linarith) (show 0≤1/2+s by linarith)]
  have hprod : 3/4≤v*t := by
    rcases le_total v t with h|h
    · have hh := mul_le_mul_of_nonneg_left h hv
      nlinarith only [hh,hsu,h1]
    · have hh := mul_le_mul_of_nonneg_left h ht
      nlinarith only [hh,hss,h2]
  have hus : u*s≤1/4 := by
    by_cases h : 0≤s
    · have hh := mul_le_mul_of_nonneg_right hu h
      nlinarith only [hh,hs]
    · have hh := mul_le_mul_of_nonpos_right hu0.le (le_of_not_ge h)
      nlinarith only [hh,hs0]
  linarith only [hprod,hus]

def dot2 (a b : ℝ × ℝ) : ℝ := a.1*b.1+a.2*b.2
def det2 (a b : ℝ × ℝ) : ℝ := a.1*b.2-a.2*b.1

private theorem dot_det_unit (a b : ℝ × ℝ) (ha : dot2 a a=1) (hb : dot2 b b=1) :
    (dot2 a b)^2+(det2 a b)^2=1 := by
  calc
    _ = dot2 a a * dot2 b b := by unfold dot2 det2; ring
    _ = 1 := by rw [ha,hb]; norm_num

private theorem dot_comp (a b c : ℝ × ℝ) (hb : dot2 b b=1) :
    dot2 a c = dot2 a b*dot2 b c-det2 a b*det2 b c := by
  calc
    dot2 a c = dot2 a c*dot2 b b := by rw [hb,mul_one]
    _ = _ := by unfold dot2 det2; ring

private theorem det_comp (a b c : ℝ × ℝ) (hb : dot2 b b=1) :
    det2 a c = dot2 a b*det2 b c+det2 a b*dot2 b c := by
  calc
    det2 a c = det2 a c*dot2 b b := by rw [hb,mul_one]
    _ = _ := by unfold dot2 det2; ring

theorem unit_c4_coordinate (a b c d : ℝ × ℝ)
    (ha : dot2 a a=1) (hb : dot2 b b=1) (hc : dot2 c c=1) (hd : dot2 d d=1)
    (hab : 0<det2 a b) (hbc : 0<det2 b c) (hcd : 0<det2 c d)
    (hac : 0<det2 a c) (had : 0<det2 a d)
    (hab' : dot2 a b≤1/2) (hbc' : dot2 b c≤1/2) (hcd' : dot2 c d≤1/2) : False := by
  have h1 := dot_det_unit a b ha hb
  have h2 := dot_det_unit b c hb hc
  have h3 := dot_det_unit c d hc hd
  have h4 := dot_det_unit a c ha hc
  have h5 := det_comp a b c hb
  have h6 := dot_comp a b c hb
  have h7 := det_comp a c d hc
  have h8 : 0<dot2 a b*det2 b c+det2 a b*dot2 b c := by rwa [← h5]
  have h9 := two_large_gaps (dot2 a b) (det2 a b) (dot2 b c) (det2 b c) hab' hbc' hab.le hbc.le h1 h2 h8
  have h10 : dot2 a c≤ -(1/2 : ℝ) := by rwa [h6]
  have h11 := large_gap_cross_nonpos (dot2 a c) (det2 a c) (dot2 c d) (det2 c d) h10 hcd' hac.le hcd.le h4 h3
  linarith only [had,h7,h11]

theorem unit_c4_coordinate_explicit (a b c d : ℝ × ℝ)
    (ha : (a.1*a.1+a.2*a.2)=1) (hb : (b.1*b.1+b.2*b.2)=1) (hc : (c.1*c.1+c.2*c.2)=1) (hd : (d.1*d.1+d.2*d.2)=1)
    (hab : 0<(a.1*b.2-a.2*b.1)) (hbc : 0<(b.1*c.2-b.2*c.1)) (hcd : 0<(c.1*d.2-c.2*d.1))
    (hac : 0<(a.1*c.2-a.2*c.1)) (had : 0<(a.1*d.2-a.2*d.1))
    (hab' : (a.1*b.1+a.2*b.2)≤1/2) (hbc' : (b.1*c.1+b.2*c.2)≤1/2) (hcd' : (c.1*d.1+c.2*d.2)≤1/2) : False := by
  exact unit_c4_coordinate a b c d ha hb hc hd hab hbc hcd hac had hab' hbc' hcd'
