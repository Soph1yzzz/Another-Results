import Mathlib.Data.Real.Sqrt
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

theorem strict_cyclic_quad_diagonal_intersection (ax ay bx bY cx cy dx dy : ℝ)
    (hABC : 0 < (bx-ax)*(cy-ay)-(bY-ay)*(cx-ax))
    (hABD : 0 < (bx-ax)*(dy-ay)-(bY-ay)*(dx-ax))
    (hACD : 0 < (cx-ax)*(dy-ay)-(cy-ay)*(dx-ax))
    (hBCD : 0 < (cx-bx)*(dy-bY)-(cy-bY)*(dx-bx)) :
    ∃ t u : ℝ, 0<t ∧ t<1 ∧ 0<u ∧ u<1 ∧
      ax+t*(cx-ax)=bx+u*(dx-bx) ∧
      ay+t*(cy-ay)=bY+u*(dy-bY) := by
  let den : ℝ := (cx-ax)*(dy-bY)-(cy-ay)*(dx-bx)
  let nt : ℝ := (bx-ax)*(dy-bY)-(bY-ay)*(dx-bx)
  let nu : ℝ := (bx-ax)*(cy-ay)-(bY-ay)*(cx-ax)
  have hnt : 0<nt := by
    dsimp [nt]
    nlinarith only [hABD]
  have hnu : 0<nu := hABC
  have ht : nt<den := by
    dsimp [nt,den]
    nlinarith only [hBCD]
  have hu : nu<den := by
    dsimp [nu,den]
    nlinarith only [hACD]
  have hd : 0<den := lt_trans hnt ht
  refine ⟨nt/den,nu/den,div_pos hnt hd,?_,div_pos hnu hd,?_,?_,?_⟩
  · exact (div_lt_iff₀ hd).2 (by simpa using ht)
  · exact (div_lt_iff₀ hd).2 (by simpa using hu)
  · field_simp [ne_of_gt hd]
    dsimp [den,nt,nu]
    ring
  · field_simp [ne_of_gt hd]
    dsimp [den,nt,nu]
    ring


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


private theorem planar_scale_length (x y t : ℝ) (ht : 0≤t) :
    Real.sqrt ((t*x)^2+(t*y)^2) = t*Real.sqrt (x^2+y^2) := by
  rw [show (t*x)^2+(t*y)^2 = t^2*(x^2+y^2) by ring]
  rw [Real.sqrt_mul (sq_nonneg t), Real.sqrt_sq_eq_abs, abs_of_nonneg ht]

private theorem planar_split_length (L : ℝ → ℝ → ℝ → ℝ → ℝ)
    (hL : ∀ x y u v : ℝ, L x y u v = Real.sqrt ((u-x)^2+(v-y)^2))
    (ax ay cx cy ox oy t : ℝ) (ht : 0≤t) (ht1 : t≤1)
    (hx : ox=ax+t*(cx-ax)) (hy : oy=ay+t*(cy-ay)) :
    L ax ay ox oy + L ox oy cx cy = L ax ay cx cy := by
  have h1 : L ax ay ox oy = t*L ax ay cx cy := by
    simp only [hL]
    rw [hx,hy]
    convert planar_scale_length (cx-ax) (cy-ay) t ht using 1 <;> ring
  have h2 : L ox oy cx cy = (1-t)*L ax ay cx cy := by
    simp only [hL]
    rw [hx,hy]
    convert planar_scale_length (cx-ax) (cy-ay) (1-t) (by linarith only [ht1]) using 1 <;> ring
  rw [h1,h2]
  ring

theorem cyclic_quad_crossing_sums_coordinate (L : ℝ → ℝ → ℝ → ℝ → ℝ)
    (hL : ∀ x y u v : ℝ, L x y u v = Real.sqrt ((u-x)^2+(v-y)^2))
    (ax ay bx bY cx cy dx dy : ℝ)
    (hABC : 0 < (bx-ax)*(cy-ay)-(bY-ay)*(cx-ax))
    (hABD : 0 < (bx-ax)*(dy-ay)-(bY-ay)*(dx-ax))
    (hACD : 0 < (cx-ax)*(dy-ay)-(cy-ay)*(dx-ax))
    (hBCD : 0 < (cx-bx)*(dy-bY)-(cy-bY)*(dx-bx)) :
    L ax ay bx bY + L cx cy dx dy < L ax ay cx cy + L bx bY dx dy ∧
    L ax ay dx dy + L bx bY cx cy < L ax ay cx cy + L bx bY dx dy := by
  obtain ⟨t,u,ht0,ht1,hu0,hu1,hx,hy⟩ := strict_cyclic_quad_diagonal_intersection ax ay bx bY cx cy dx dy hABC hABD hACD hBCD
  let ox := ax+t*(cx-ax)
  let oy := ay+t*(cy-ay)
  have hX : ox=bx+u*(dx-bx) := hx
  have hY : oy=bY+u*(dy-bY) := hy
  have hsAC := planar_split_length L hL ax ay cx cy ox oy t ht0.le ht1.le rfl rfl
  have hsBD := planar_split_length L hL bx bY dx dy ox oy u hu0.le hu1.le hX hY
  have hsym : ∀ x y v w : ℝ, L x y v w = L v w x y := by
    intro x y v w
    simp only [hL]
    congr 1
    ring
  have h_AB : (ox-ax)*(bY-oy)-(oy-ay)*(bx-ox) ≠ 0 := by
    have he : (ox-ax)*(bY-oy)-(oy-ay)*(bx-ox) =
        -t*((bx-ax)*(cy-ay)-(bY-ay)*(cx-ax)) := by dsimp [ox,oy]; ring
    rw [he]
    exact mul_ne_zero (neg_ne_zero.mpr (ne_of_gt ht0)) (ne_of_gt hABC)
  have h_CD : (ox-cx)*(dy-oy)-(oy-cy)*(dx-ox) ≠ 0 := by
    have he : (ox-cx)*(dy-oy)-(oy-cy)*(dx-ox) =
        (t-1)*((cx-ax)*(dy-ay)-(cy-ay)*(dx-ax)) := by dsimp [ox,oy]; ring
    rw [he]
    exact mul_ne_zero (by linarith only [ht1]) (ne_of_gt hACD)
  have h_AD : (ox-ax)*(dy-oy)-(oy-ay)*(dx-ox) ≠ 0 := by
    have he : (ox-ax)*(dy-oy)-(oy-ay)*(dx-ox) =
        t*((cx-ax)*(dy-ay)-(cy-ay)*(dx-ax)) := by dsimp [ox,oy]; ring
    rw [he]
    exact mul_ne_zero (ne_of_gt ht0) (ne_of_gt hACD)
  have h_BC : (ox-bx)*(cy-oy)-(oy-bY)*(cx-ox) ≠ 0 := by
    have he : (ox-bx)*(cy-oy)-(oy-bY)*(cx-ox) =
        -u*((cx-bx)*(dy-bY)-(cy-bY)*(dx-bx)) := by rw [hX,hY]; ring
    rw [he]
    exact mul_ne_zero (neg_ne_zero.mpr (ne_of_gt hu0)) (ne_of_gt hBCD)
  have hab : L ax ay bx bY < L ax ay ox oy + L ox oy bx bY := by
    simp only [hL]
    convert planar_strict_triangle_of_nonzero_det (ox-ax) (oy-ay) (bx-ox) (bY-oy) h_AB using 1 <;> ring
  have hcd : L cx cy dx dy < L cx cy ox oy + L ox oy dx dy := by
    simp only [hL]
    convert planar_strict_triangle_of_nonzero_det (ox-cx) (oy-cy) (dx-ox) (dy-oy) h_CD using 1 <;> ring
  have had : L ax ay dx dy < L ax ay ox oy + L ox oy dx dy := by
    simp only [hL]
    convert planar_strict_triangle_of_nonzero_det (ox-ax) (oy-ay) (dx-ox) (dy-oy) h_AD using 1 <;> ring
  have hbc : L bx bY cx cy < L bx bY ox oy + L ox oy cx cy := by
    simp only [hL]
    convert planar_strict_triangle_of_nonzero_det (ox-bx) (oy-bY) (cx-ox) (cy-oy) h_BC using 1 <;> ring
  rw [hsym ox oy bx bY] at hab
  rw [hsym cx cy ox oy] at hcd
  exact ⟨by linarith only [hab,hcd,hsAC,hsBD],by linarith only [had,hbc,hsAC,hsBD]⟩

theorem decagon_global_c1_squared (x : Fin 10 → ℝ) (y : Fin 10 → ℝ)
    (hp : ∀ i j k : Fin 10, i<j → j<k →
      0<(x j-x i)*(y k-y i)-(y j-y i)*(x k-x i))
    (i j k l : Fin 10) (hij : i<j) (hjk : j<k) (hkl : k<l) :
    ¬ (((x k-x i)^2+(y k-y i)^2) ≤ ((x j-x i)^2+(y j-y i)^2) ∧ ((x l-x j)^2+(y l-y j)^2) ≤ ((x l-x k)^2+(y l-y k)^2)) ∧
    ¬ (((x l-x j)^2+(y l-y j)^2) ≤ ((x j-x i)^2+(y j-y i)^2) ∧ ((x k-x i)^2+(y k-y i)^2) ≤ ((x l-x k)^2+(y l-y k)^2)) ∧
    ¬ (((x k-x i)^2+(y k-y i)^2) ≤ ((x l-x i)^2+(y l-y i)^2) ∧ ((x l-x j)^2+(y l-y j)^2) ≤ ((x k-x j)^2+(y k-y j)^2)) ∧
    ¬ (((x l-x j)^2+(y l-y j)^2) ≤ ((x l-x i)^2+(y l-y i)^2) ∧ ((x k-x i)^2+(y k-y i)^2) ≤ ((x k-x j)^2+(y k-y j)^2)) := by
  let L (a b c d : ℝ) : ℝ := Real.sqrt ((c-a)^2+(d-b)^2)
  have hL : ∀ a b c d : ℝ, L a b c d = Real.sqrt ((c-a)^2+(d-b)^2) := by intros; rfl
  have hs := cyclic_quad_crossing_sums_coordinate L hL
    (x i) (y i) (x j) (y j) (x k) (y k) (x l) (y l)
    (hp i j k hij hjk) (hp i j l hij (lt_trans hjk hkl))
    (hp i k l (lt_trans hij hjk) hkl) (hp j k l hjk hkl)
  refine ⟨?_,?_,?_,?_⟩
  · intro hh
    have h1 : L (x i) (y i) (x k) (y k) ≤ L (x i) (y i) (x j) (y j) := Real.sqrt_le_sqrt hh.1
    have h2 : L (x j) (y j) (x l) (y l) ≤ L (x k) (y k) (x l) (y l) := Real.sqrt_le_sqrt hh.2
    linarith only [hs.1,h1,h2]
  · intro hh
    have h1 : L (x j) (y j) (x l) (y l) ≤ L (x i) (y i) (x j) (y j) := Real.sqrt_le_sqrt hh.1
    have h2 : L (x i) (y i) (x k) (y k) ≤ L (x k) (y k) (x l) (y l) := Real.sqrt_le_sqrt hh.2
    linarith only [hs.1,h1,h2]
  · intro hh
    have h1 : L (x i) (y i) (x k) (y k) ≤ L (x i) (y i) (x l) (y l) := Real.sqrt_le_sqrt hh.1
    have h2 : L (x j) (y j) (x l) (y l) ≤ L (x j) (y j) (x k) (y k) := Real.sqrt_le_sqrt hh.2
    linarith only [hs.2,h1,h2]
  · intro hh
    have h1 : L (x j) (y j) (x l) (y l) ≤ L (x i) (y i) (x l) (y l) := Real.sqrt_le_sqrt hh.1
    have h2 : L (x i) (y i) (x k) (y k) ≤ L (x j) (y j) (x k) (y k) := Real.sqrt_le_sqrt hh.2
    linarith only [hs.2,h1,h2]
