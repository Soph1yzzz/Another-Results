import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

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

noncomputable def len2 (a : ℝ × ℝ) : ℝ := Real.sqrt (dot2 a a)
noncomputable def dir2 (a : ℝ × ℝ) : ℝ × ℝ := (a.1/len2 a,a.2/len2 a)
def distSq2 (a b : ℝ × ℝ) : ℝ := (a.1-b.1)^2+(a.2-b.2)^2

private theorem len2_pos (a b : ℝ × ℝ) (h : 0<det2 a b) : 0<len2 a ∧ 0<len2 b := by
  have ha : 0<dot2 a a := by
    unfold dot2
    by_contra! hn
    have h1sq : a.1*a.1=0 := by nlinarith only [hn,sq_nonneg a.1,sq_nonneg a.2]
    have h1 : a.1=0 := (mul_eq_zero.mp h1sq).elim id id
    have h2sq : a.2*a.2=0 := by nlinarith only [hn,sq_nonneg a.1,sq_nonneg a.2]
    have h2 : a.2=0 := (mul_eq_zero.mp h2sq).elim id id
    unfold det2 at h
    rw [h1,h2] at h
    simp at h
  have hb : 0<dot2 b b := by
    unfold dot2
    by_contra! hn
    have h1sq : b.1*b.1=0 := by nlinarith only [hn,sq_nonneg b.1,sq_nonneg b.2]
    have h1 : b.1=0 := (mul_eq_zero.mp h1sq).elim id id
    have h2sq : b.2*b.2=0 := by nlinarith only [hn,sq_nonneg b.1,sq_nonneg b.2]
    have h2 : b.2=0 := (mul_eq_zero.mp h2sq).elim id id
    unfold det2 at h
    rw [h1,h2] at h
    simp at h
  exact ⟨Real.sqrt_pos.2 ha,Real.sqrt_pos.2 hb⟩

private theorem len2_sq (a : ℝ × ℝ) : len2 a ^ 2=dot2 a a := by
  apply Real.sq_sqrt
  unfold dot2
  nlinarith only [sq_nonneg a.1,sq_nonneg a.2]

private theorem dir2_unit (a : ℝ × ℝ) (ha : 0<len2 a) : dot2 (dir2 a) (dir2 a)=1 := by
  have hs := len2_sq a
  unfold dot2 at hs
  unfold dot2 dir2
  field_simp [ne_of_gt ha]
  nlinarith only [hs]

private theorem dir2_det (a b : ℝ × ℝ) (ha : 0<len2 a) (hb : 0<len2 b)
    (h : 0<det2 a b) : 0<det2 (dir2 a) (dir2 b) := by
  have he : det2 (dir2 a) (dir2 b)=det2 a b/(len2 a*len2 b) := by
    unfold det2 dir2
    field_simp [ne_of_gt ha,ne_of_gt hb] <;> ring
  rw [he]
  exact div_pos h (mul_pos ha hb)

private theorem dir2_dot_le_half (a b : ℝ × ℝ) (ha : 0<len2 a) (hb : 0<len2 b)
    (h1 : dot2 a a≤distSq2 a b) (h2 : dot2 b b≤distSq2 a b) :
    dot2 (dir2 a) (dir2 b)≤1/2 := by
  have hs := len2_sq a
  have ht := len2_sq b
  have he : distSq2 a b=dot2 a a+dot2 b b-2*dot2 a b := by unfold distSq2 dot2; ring
  have hA : 2*dot2 a b≤(len2 a)^2 := by linarith only [h2,he,hs]
  have hB : 2*dot2 a b≤(len2 b)^2 := by linarith only [h1,he,ht]
  have hC : 2*dot2 a b≤len2 a*len2 b := by
    rcases le_total (len2 a) (len2 b) with h|h
    · have hD := mul_le_mul_of_nonneg_left h ha.le
      nlinarith only [hA,hD]
    · have hD := mul_le_mul_of_nonneg_left h hb.le
      nlinarith only [hB,hD]
  have hf : dot2 (dir2 a) (dir2 b)=dot2 a b/(len2 a*len2 b) := by
    unfold dot2 dir2
    field_simp [ne_of_gt ha,ne_of_gt hb] <;> ring
  rw [hf,div_le_iff₀ (mul_pos ha hb)]
  linarith only [hC]

theorem c4_coordinate_distance (a b c d : ℝ × ℝ)
    (hab : 0<det2 a b) (hbc : 0<det2 b c) (hcd : 0<det2 c d)
    (hac : 0<det2 a c) (had : 0<det2 a d)
    (hab1 : dot2 a a≤distSq2 a b) (hab2 : dot2 b b≤distSq2 a b)
    (hbc1 : dot2 b b≤distSq2 b c) (hbc2 : dot2 c c≤distSq2 b c)
    (hcd1 : dot2 c c≤distSq2 c d) (hcd2 : dot2 d d≤distSq2 c d) : False := by
  obtain ⟨ha,hb⟩ := len2_pos a b hab
  obtain ⟨hc,hd⟩ := len2_pos c d hcd
  exact unit_c4_coordinate (dir2 a) (dir2 b) (dir2 c) (dir2 d)
    (dir2_unit a ha) (dir2_unit b hb) (dir2_unit c hc) (dir2_unit d hd)
    (dir2_det a b ha hb hab) (dir2_det b c hb hc hbc)
    (dir2_det c d hc hd hcd) (dir2_det a c ha hc hac) (dir2_det a d ha hd had)
    (dir2_dot_le_half a b ha hb hab1 hab2) (dir2_dot_le_half b c hb hc hbc1 hbc2)
    (dir2_dot_le_half c d hc hd hcd1 hcd2)

theorem c4_coordinate_distance_explicit (a b c d : ℝ × ℝ)
    (hab : 0<(a.1*b.2-a.2*b.1)) (hbc : 0<(b.1*c.2-b.2*c.1)) (hcd : 0<(c.1*d.2-c.2*d.1))
    (hac : 0<(a.1*c.2-a.2*c.1)) (had : 0<(a.1*d.2-a.2*d.1))
    (hab1 : (a.1*a.1+a.2*a.2)≤((a.1-b.1)^2+(a.2-b.2)^2)) (hab2 : (b.1*b.1+b.2*b.2)≤((a.1-b.1)^2+(a.2-b.2)^2))
    (hbc1 : (b.1*b.1+b.2*b.2)≤((b.1-c.1)^2+(b.2-c.2)^2)) (hbc2 : (c.1*c.1+c.2*c.2)≤((b.1-c.1)^2+(b.2-c.2)^2))
    (hcd1 : (c.1*c.1+c.2*c.2)≤((c.1-d.1)^2+(c.2-d.2)^2)) (hcd2 : (d.1*d.1+d.2*d.2)≤((c.1-d.1)^2+(c.2-d.2)^2)) : False := by
  exact c4_coordinate_distance a b c d hab hbc hcd hac had hab1 hab2 hbc1 hbc2 hcd1 hcd2

def orient10 (x y : Fin 10 → ℝ) (i j k : Fin 10) : ℝ :=
  (x j-x i)*(y k-y i)-(y j-y i)*(x k-x i)

private theorem orient10_rotate (x y : Fin 10 → ℝ) (i j k : Fin 10) :
    orient10 x y i j k = orient10 x y j k i := by
  unfold orient10
  ring

private theorem oriented_cyclic_triple (x y : Fin 10 → ℝ)
    (hp : ∀ i j k : Fin 10, i < j → j < k → 0<orient10 x y i j k)
    (i j k : Fin 10)
    (hj : 0<(j.val+10-i.val)%10)
    (hjk : (j.val+10-i.val)%10 < (k.val+10-i.val)%10) :
    0<orient10 x y i j k := by
  have hcase : (i < j ∧ j < k) ∨ (j < k ∧ k < i) ∨ (k < i ∧ i < j) := by
    change (i.val < j.val ∧ j.val < k.val) ∨ (j.val < k.val ∧ k.val < i.val) ∨ (k.val < i.val ∧ i.val < j.val)
    have hi := i.isLt
    have hj' := j.isLt
    have hk := k.isLt
    omega
  rcases hcase with h|h|h
  · exact hp i j k h.1 h.2
  · rw [orient10_rotate x y i j k]
    exact hp j k i h.1 h.2
  · rw [orient10_rotate x y i j k,orient10_rotate x y j k i]
    exact hp k i j h.1 h.2

theorem decagon_global_c4_squared (x y : Fin 10 → ℝ)
    (hp : ∀ i j k : Fin 10, i < j → j < k →
      0<(x j-x i)*(y k-y i)-(y j-y i)*(x k-x i))
    (i a b c d : Fin 10)
    (ha : 0<(a.val+10-i.val)%10)
    (hab : (a.val+10-i.val)%10 < (b.val+10-i.val)%10)
    (hbc : (b.val+10-i.val)%10 < (c.val+10-i.val)%10)
    (hcd : (c.val+10-i.val)%10 < (d.val+10-i.val)%10)
    (ha1 : (x a-x i)^2+(y a-y i)^2 ≤ (x a-x b)^2+(y a-y b)^2)
    (hb1 : (x b-x i)^2+(y b-y i)^2 ≤ (x a-x b)^2+(y a-y b)^2)
    (hb2 : (x b-x i)^2+(y b-y i)^2 ≤ (x b-x c)^2+(y b-y c)^2)
    (hc1 : (x c-x i)^2+(y c-y i)^2 ≤ (x b-x c)^2+(y b-y c)^2)
    (hc2 : (x c-x i)^2+(y c-y i)^2 ≤ (x c-x d)^2+(y c-y d)^2)
    (hd1 : (x d-x i)^2+(y d-y i)^2 ≤ (x c-x d)^2+(y c-y d)^2) : False := by
  let p (j : Fin 10) : ℝ × ℝ := (x j-x i,y j-y i)
  have hor : ∀ j k : Fin 10, 0<(j.val+10-i.val)%10 →
     (j.val+10-i.val)%10 < (k.val+10-i.val)%10 → 0<det2 (p j) (p k) := by
    intro j k hj hk
    exact oriented_cyclic_triple x y hp i j k hj hk
  have hsq : ∀ j : Fin 10, dot2 (p j) (p j) = (x j-x i)^2+(y j-y i)^2 := by
    intro j
    unfold dot2 p
    ring
  have hdist : ∀ j k : Fin 10, distSq2 (p j) (p k) = (x j-x k)^2+(y j-y k)^2 := by
    intro j k
    unfold distSq2 p
    ring
  apply c4_coordinate_distance (p a) (p b) (p c) (p d)
  · exact hor a b ha hab
  · exact hor b c (lt_trans ha hab) hbc
  · exact hor c d (lt_trans (lt_trans ha hab) hbc) hcd
  · exact hor a c ha (lt_trans hab hbc)
  · exact hor a d ha (lt_trans hab (lt_trans hbc hcd))
  · rw [hsq,hdist]; exact ha1
  · rw [hsq,hdist]; exact hb1
  · rw [hsq,hdist]; exact hb2
  · rw [hsq,hdist]; exact hc1
  · rw [hsq,hdist]; exact hc2
  · rw [hsq,hdist]; exact hd1
