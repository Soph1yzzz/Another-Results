import HubDep_c1e45066c90ee2085188cdd4af4fb0101a1105a954918721b6d08d5f67531fbc
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Basic
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Push
import Mathlib.Tactic.ByContra
import Mathlib.Tactic.Positivity
import Lean.Elab.Tactic.Omega


namespace A1Decagon

abbrev Rank := Fin 10 → Fin 10 → Fin 4
def G (r : Rank) (i j k : Fin 10) : Prop := (r i j).val ≤ (r i k).val
def off (i j : Fin 10) : Nat := (j.val+10-i.val)%10

structure Local where
  r : Rank
  a : ∀ i j k l : Fin 10, i<j → j<k → k<l → G r i k j → G r l j k → False
  b : ∀ i j k l : Fin 10, i<j → j<k → k<l → G r j l i → G r k i l → False
  c : ∀ i j k l : Fin 10, i<j → j<k → k<l → G r i k l → G r j l k → False
  d : ∀ i j k l : Fin 10, i<j → j<k → k<l → G r l j i → G r k i j → False
  e : ∀ i a b c d : Fin 10, 0<off i a → off i a<off i b → off i b<off i c → off i c<off i d →
    G r a i b → G r b i a → G r b i c → G r c i b → G r c i d → G r d i c → False


def NoFour : Prop :=
  ¬ ∃ r : Fin 10 → Fin 10 → Fin 4,
      (∀ i j k l : Fin 10, i < j → j < k → k < l →
        ((r i j).val < (r i k).val ∨ (r l k).val < (r l j).val) ∧
        ((r j i).val < (r j l).val ∨ (r k l).val < (r k i).val) ∧
        ((r i l).val < (r i k).val ∨ (r j k).val < (r j l).val) ∧
        ((r l i).val < (r l j).val ∨ (r k j).val < (r k i).val)) ∧
      (∀ i a b c d : Fin 10, 0 < ((a.val + 10 - i.val) % 10) →
        ((a.val + 10 - i.val) % 10) < ((b.val + 10 - i.val) % 10) →
        ((b.val + 10 - i.val) % 10) < ((c.val + 10 - i.val) % 10) →
        ((c.val + 10 - i.val) % 10) < ((d.val + 10 - i.val) % 10) →
        (r a b).val < (r a i).val ∨ (r b a).val < (r b i).val ∨
        (r b c).val < (r b i).val ∨ (r c b).val < (r c i).val ∨
        (r c d).val < (r c i).val ∨ (r d c).val < (r d i).val)

private theorem crossAlt {a b c d : ℕ} (h : b ≤ a → d ≤ c → False) :
    a < b ∨ c < d := by
  rcases lt_or_ge a b with hl|hr
  · exact Or.inl hl
  · exact Or.inr (lt_of_not_ge (h hr))

theorem local_unsat (hfin : NoFour) (s : Local) : False := by
  unfold NoFour at hfin
  apply hfin
  refine ⟨s.r,?_,?_⟩
  · intro i j k l hij hjk hkl
    exact ⟨crossAlt (s.a i j k l hij hjk hkl), crossAlt (s.b i j k l hij hjk hkl),
      crossAlt (s.c i j k l hij hjk hkl), crossAlt (s.d i j k l hij hjk hkl)⟩
  · intro i a b c d ha hab hbc hcd
    have h := s.e i a b c d ha hab hbc hcd
    unfold G at h
    by_contra! hn
    exact h hn.1 hn.2.1 hn.2.2.1 hn.2.2.2.1 hn.2.2.2.2.1 hn.2.2.2.2.2


section OrderBridge
variable {α : Type*} [LinearOrder α]

noncomputable def incidentValues (r : Fin 10 → Fin 10 → α) (i : Fin 10) : Finset α :=
  (Finset.univ.erase i).image (r i)

noncomputable def incidentRank (S : Finset α) (x : α) : Nat :=
  (S.filter fun t => t < x).card

private theorem incidentRank_strict (S : Finset α) (x y : α)
    (hx : x ∈ S) (hxy : x < y) :
    incidentRank S x < incidentRank S y := by
  unfold incidentRank
  apply Finset.card_lt_card
  rw [Finset.ssubset_iff_subset_ne]
  constructor
  · intro t ht
    simp only [Finset.mem_filter] at ht ⊢
    exact ⟨ht.1, lt_trans ht.2 hxy⟩
  · intro he
    have hmem : x ∈ S.filter (fun t => t < y) := Finset.mem_filter.mpr ⟨hx,hxy⟩
    rw [← he] at hmem
    exact (lt_irrefl x) (Finset.mem_filter.mp hmem).2

private theorem incidentRank_lt4 (S : Finset α) (hcard : S.card ≤ 4)
    (x : α) (hx : x ∈ S) : incidentRank S x < 4 := by
  have hh : S.filter (fun t => t < x) ⊂ S := by
    rw [Finset.ssubset_iff_subset_ne]
    constructor
    · exact Finset.filter_subset _ _
    · intro he
      have hh1 : x ∈ S.filter (fun t => t < x) := by rw [he]; exact hx
      exact (lt_irrefl x) (Finset.mem_filter.mp hh1).2
  exact lt_of_lt_of_le (Finset.card_lt_card hh) hcard

private theorem rank_mem (r : Fin 10 → Fin 10 → α) (i j : Fin 10) (h : j ≠ i) :
    r i j ∈ incidentValues r i := by
  apply Finset.mem_image.mpr
  exact ⟨j, Finset.mem_erase.mpr ⟨h, Finset.mem_univ j⟩, rfl⟩

noncomputable def localFin (r : Fin 10 → Fin 10 → α) (i j : Fin 10) : Fin 4 :=
  if h : incidentRank (incidentValues r i) (r i j) < 4 then
    ⟨_,h⟩
  else 0

private theorem localFin_strict (r : Fin 10 → Fin 10 → α)
    (hc : ∀ i, (incidentValues r i).card ≤ 4)
    (i j k : Fin 10) (hj : j ≠ i) (hk : k ≠ i) (h : r i j < r i k) :
    (localFin r i j).val < (localFin r i k).val := by
  unfold localFin
  rw [dif_pos (incidentRank_lt4 _ (hc i) _ (rank_mem r i j hj)),
      dif_pos (incidentRank_lt4 _ (hc i) _ (rank_mem r i k hk))]
  exact incidentRank_strict _ _ _ (rank_mem r i j hj) h

private theorem transfer_le (r : Fin 10 → Fin 10 → α)
    (hc : ∀ i, (incidentValues r i).card ≤ 4)
    (i j k : Fin 10) (hj : j ≠ i) (hk : k ≠ i)
    (h : G (localFin r) i j k) : r i j ≤ r i k := by
  change (localFin r i j).val ≤ (localFin r i k).val at h
  by_contra! hh
  exact (not_lt_of_ge h) (localFin_strict r hc i k j hk hj hh)

def C1 (r : Fin 10 → Fin 10 → α) : Prop :=
  ∀ i j k l : Fin 10, i<j → j<k → k<l →
    (¬(r i k≤r i j ∧ r l j≤r l k)) ∧
    (¬(r j l≤r j i ∧ r k i≤r k l)) ∧
    (¬(r i k≤r i l ∧ r j l≤r j k)) ∧
    (¬(r l j≤r l i ∧ r k i≤r k j))

def C4 (r : Fin 10 → Fin 10 → α) : Prop :=
  ∀ i a b c d : Fin 10, 0<off i a → off i a<off i b → off i b<off i c → off i c<off i d →
    r a i≤r a b → r b i≤r b a → r b i≤r b c → r c i≤r c b → r c i≤r c d → r d i≤r d c → False

private theorem off_pos_ne {i j : Fin 10} (h : 0<off i j) : j ≠ i := by
  intro he
  subst j
  unfold off at h
  have hi := i.isLt
  omega

private theorem off_lt_ne {i j k : Fin 10} (h : off i j<off i k) : j ≠ k := by
  intro he
  subst k
  exact (lt_irrefl _) h

theorem decagon_order_threshold (hfin : NoFour) (r : Fin 10 → Fin 10 → α) (h1 : C1 r) (h4 : C4 r) :
    ∃ i : Fin 10, 5 ≤ (incidentValues r i).card := by
  by_contra! hn
  have hc : ∀ i, (incidentValues r i).card ≤ 4 := fun i => by have := hn i; omega
  have T := transfer_le r hc
  let s : Local := {
    r := localFin r
    a := by
      intro i j k l hij hjk hkl hu hv
      have hik := lt_trans hij hjk
      have hjl := lt_trans hjk hkl
      exact (h1 i j k l hij hjk hkl).1
        ⟨T i k j (ne_of_gt hik) (ne_of_gt hij) hu,
          T l j k (ne_of_lt hjl) (ne_of_lt hkl) hv⟩
    b := by
      intro i j k l hij hjk hkl hu hv
      have hik := lt_trans hij hjk
      have hjl := lt_trans hjk hkl
      exact (h1 i j k l hij hjk hkl).2.1
        ⟨T j l i (ne_of_gt hjl) (ne_of_lt hij) hu,
          T k i l (ne_of_lt hik) (ne_of_gt hkl) hv⟩
    c := by
      intro i j k l hij hjk hkl hu hv
      have hik := lt_trans hij hjk
      have hjl := lt_trans hjk hkl
      have hil := lt_trans hik hkl
      exact (h1 i j k l hij hjk hkl).2.2.1
        ⟨T i k l (ne_of_gt hik) (ne_of_gt hil) hu,
          T j l k (ne_of_gt hjl) (ne_of_gt hjk) hv⟩
    d := by
      intro i j k l hij hjk hkl hu hv
      have hik := lt_trans hij hjk
      have hjl := lt_trans hjk hkl
      have hil := lt_trans hik hkl
      exact (h1 i j k l hij hjk hkl).2.2.2
        ⟨T l j i (ne_of_lt hjl) (ne_of_lt hil) hu,
          T k i j (ne_of_lt hik) (ne_of_lt hjk) hv⟩
    e := by
      intro i a b c d ha hab hbc hcd h1' h2' h3' h4' h5' h6'
      have hb := lt_trans ha hab
      have hc' := lt_trans hb hbc
      have hd := lt_trans hc' hcd
      exact h4 i a b c d ha hab hbc hcd
        (T a i b (off_pos_ne ha).symm (off_lt_ne hab).symm h1')
        (T b i a (off_pos_ne hb).symm (off_lt_ne hab) h2')
        (T b i c (off_pos_ne hb).symm (off_lt_ne hbc).symm h3')
        (T c i b (off_pos_ne hc').symm (off_lt_ne hbc) h4')
        (T c i d (off_pos_ne hc').symm (off_lt_ne hcd).symm h5')
        (T d i c (off_pos_ne hd).symm (off_lt_ne hcd) h6')
  }
  exact local_unsat hfin s
end OrderBridge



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

-- Distances are the actual Euclidean lengths, not squared-distance counts.
def StrictCCW (x y : Fin 10 → ℝ) : Prop :=
  ∀ i j k : Fin 10, i<j → j<k →
    0<(x j-x i)*(y k-y i)-(y j-y i)*(x k-x i)

def DSq (x y : Fin 10 → ℝ) (i j : Fin 10) : ℝ :=
  (x j-x i)^2+(y j-y i)^2

noncomputable def D (x y : Fin 10 → ℝ) (i j : Fin 10) : ℝ :=
  Real.sqrt (DSq x y i j)

private theorem DSq_nonneg (x y : Fin 10 → ℝ) (i j : Fin 10) :
    0≤DSq x y i j := by unfold DSq; positivity

private theorem D_to_sq (x y : Fin 10 → ℝ) {i j k l : Fin 10}
    (h : D x y i j ≤ D x y k l) : DSq x y i j ≤ DSq x y k l := by
  have ha : 0≤D x y i j := Real.sqrt_nonneg _
  have hb : 0≤D x y k l := Real.sqrt_nonneg _
  have hs1 : D x y i j ^ 2 = DSq x y i j := Real.sq_sqrt (DSq_nonneg x y i j)
  have hs2 : D x y k l ^ 2 = DSq x y k l := Real.sq_sqrt (DSq_nonneg x y k l)
  have hm := mul_le_mul h h ha hb
  nlinarith only [hm,hs1,hs2]

private theorem geometric_C1 (x y : Fin 10 → ℝ) (hp : StrictCCW x y) : C1 (D x y) := by
  intro i j k l hij hjk hkl
  have h := decagon_global_c1_squared x y hp i j k l hij hjk hkl
  refine ⟨?_,?_,?_,?_⟩
  · rintro ⟨ha,hb⟩
    have hA := D_to_sq x y ha
    have hB := D_to_sq x y hb
    unfold DSq at hA hB
    exact h.1 ⟨hA,by nlinarith only [hB]⟩
  · rintro ⟨ha,hb⟩
    have hA := D_to_sq x y ha
    have hB := D_to_sq x y hb
    unfold DSq at hA hB
    exact h.2.1 ⟨by nlinarith only [hA],by nlinarith only [hB]⟩
  · rintro ⟨ha,hb⟩
    have hA := D_to_sq x y ha
    have hB := D_to_sq x y hb
    unfold DSq at hA hB
    exact h.2.2.1 ⟨hA,hB⟩
  · rintro ⟨ha,hb⟩
    have hA := D_to_sq x y ha
    have hB := D_to_sq x y hb
    unfold DSq at hA hB
    exact h.2.2.2 ⟨by nlinarith only [hA],by nlinarith only [hB]⟩

private theorem geometric_C4 (x y : Fin 10 → ℝ) (hp : StrictCCW x y) : C4 (D x y) := by
  intro i a b c d ha hab hbc hcd h1 h2 h3 h4 h5 h6
  have hA := D_to_sq x y h1
  have hB := D_to_sq x y h2
  have hC := D_to_sq x y h3
  have hD := D_to_sq x y h4
  have hE := D_to_sq x y h5
  have hF := D_to_sq x y h6
  unfold DSq at hA hB hC hD hE hF
  apply decagon_global_c4_squared x y hp i a b c d ha hab hbc hcd
  · nlinarith only [hA]
  · nlinarith only [hB]
  · nlinarith only [hC]
  · nlinarith only [hD]
  · nlinarith only [hE]
  · nlinarith only [hF]

theorem erdos982_n10_strictly_convex_decagon (hfin : NoFour) (x y : Fin 10 → ℝ)
    (hp : StrictCCW x y) : ∃ i : Fin 10, 5≤(incidentValues (D x y) i).card :=
  decagon_order_threshold hfin (D x y) (geometric_C1 x y hp) (geometric_C4 x y hp)

-- Regular decagon: the lower bound five is attained.
noncomputable def theta (i : Fin 10) : ℝ := (i.val : ℝ)*Real.pi/5
noncomputable def regX (i : Fin 10) : ℝ := Real.cos (theta i)
noncomputable def regY (i : Fin 10) : ℝ := Real.sin (theta i)

private theorem theta_nonneg (i : Fin 10) : 0≤theta i := by
  unfold theta
  positivity

private theorem theta_lt_two_pi (i : Fin 10) : theta i<2*Real.pi := by
  have hi : (i.val : ℝ)<10 := by exact_mod_cast i.isLt
  have hh := mul_lt_mul_of_pos_right hi Real.pi_pos
  unfold theta
  linarith only [hh]

private theorem theta_strict {i j : Fin 10} (h : i<j) : theta i<theta j := by
  have hi : i.val < j.val := h
  have hij : (i.val : ℝ)<(j.val : ℝ) := by exact_mod_cast hi
  have hh := mul_lt_mul_of_pos_right hij Real.pi_pos
  unfold theta
  linarith only [hh]

private theorem circle_orient (a b c : ℝ) :
    (Real.cos b-Real.cos a)*(Real.sin c-Real.sin a) -
      (Real.sin b-Real.sin a)*(Real.cos c-Real.cos a) =
      Real.sin (b-a)+Real.sin (c-b)-Real.sin (c-a) := by
  simp only [Real.sin_sub]
  ring

private theorem sin_three (u v : ℝ) :
    Real.sin (2*u)+Real.sin (2*v)-Real.sin (2*(u+v)) =
      4*Real.sin u*Real.sin v*Real.sin (u+v) := by
  rw [Real.sin_two_mul,Real.sin_two_mul,Real.sin_two_mul,Real.sin_add,Real.cos_add]
  linear_combination -(2*Real.sin u*Real.cos u)*(Real.sin_sq_add_cos_sq v) -
    (2*Real.sin v*Real.cos v)*(Real.sin_sq_add_cos_sq u)

theorem regular_decagon_ccw : StrictCCW regX regY := by
  intro i j k hij hjk
  let u := (theta j-theta i)/2
  let v := (theta k-theta j)/2
  have h1 := theta_strict hij
  have h2 := theta_strict hjk
  have h0 := theta_nonneg i
  have h3 := theta_lt_two_pi k
  have hu : 0<u := by dsimp [u]; linarith
  have hv : 0<v := by dsimp [v]; linarith
  have huv : 0<u+v := add_pos hu hv
  have hupi : u<Real.pi := by dsimp [u]; linarith
  have hvpi : v<Real.pi := by dsimp [v]; linarith
  have huvpi : u+v<Real.pi := by dsimp [u,v]; linarith
  have e1 : theta j-theta i=2*u := by dsimp [u]; ring
  have e2 : theta k-theta j=2*v := by dsimp [v]; ring
  have e3 : theta k-theta i=2*(u+v) := by dsimp [u,v]; ring
  unfold regX regY
  rw [circle_orient,e1,e2,e3,sin_three]
  have hs1 := Real.sin_pos_of_pos_of_lt_pi hu hupi
  have hs2 := Real.sin_pos_of_pos_of_lt_pi hv hvpi
  have hs3 := Real.sin_pos_of_pos_of_lt_pi huv huvpi
  positivity

private theorem reg_sq (i j : Fin 10) :
    DSq regX regY i j=2-2*Real.cos (theta j-theta i) := by
  unfold DSq regX regY
  rw [Real.cos_sub]
  linear_combination Real.sin_sq_add_cos_sq (theta i) + Real.sin_sq_add_cos_sq (theta j)

private theorem reg_cos_class {i j : Fin 10} (hne : j≠i) :
    ∃ k : ℕ, 1≤k ∧ k≤5 ∧ Real.cos (theta j-theta i)=Real.cos ((k:ℝ)*Real.pi/5) := by
  have hq : ∃ q : ℕ, 1≤q ∧ q≤9 ∧
      Real.cos (theta j-theta i)=Real.cos ((q:ℝ)*Real.pi/5) := by
    rcases lt_or_gt_of_ne hne with h|h
    · let q := i.val-j.val
      have hval : j.val < i.val := h
      have hcast : (q:ℝ)=(i.val:ℝ)-(j.val:ℝ) := by
        dsimp [q]
        rw [Nat.cast_sub (Nat.le_of_lt hval)]
      refine ⟨q,by dsimp [q]; omega,by dsimp [q]; have := i.isLt; omega,?_⟩
      rw [show theta j-theta i= -((q:ℝ)*Real.pi/5) by unfold theta; rw [hcast]; ring,Real.cos_neg]
    · let q := j.val-i.val
      have hval : i.val < j.val := h
      have hcast : (q:ℝ)=(j.val:ℝ)-(i.val:ℝ) := by
        dsimp [q]
        rw [Nat.cast_sub (Nat.le_of_lt hval)]
      refine ⟨q,by dsimp [q]; omega,by dsimp [q]; have := j.isLt; omega,?_⟩
      congr 1
      unfold theta
      rw [hcast]
      ring
  obtain ⟨q,hq1,hq9,he⟩ := hq
  by_cases hq5 : q≤5
  · exact ⟨q,hq1,hq5,he⟩
  · let k := 10-q
    have hcast : (k:ℝ)=10-(q:ℝ) := by
      dsimp [k]
      rw [Nat.cast_sub (show q≤10 by omega)] <;> norm_num
    refine ⟨k,by dsimp [k]; omega,by dsimp [k]; omega,?_⟩
    rw [he,show (q:ℝ)*Real.pi/5=2*Real.pi-(k:ℝ)*Real.pi/5 by rw [hcast]; ring,
      Real.cos_sub,Real.cos_two_pi,Real.sin_two_pi]
    ring

theorem regular_decagon_at_most_five (i : Fin 10) :
    (incidentValues (D regX regY) i).card≤5 := by
  classical
  let R : Finset ℝ := (Finset.Icc (1:ℕ) 5).image
    (fun k : ℕ => Real.sqrt (2-2*Real.cos ((k:ℝ)*Real.pi/5)))
  have hsub : incidentValues (D regX regY) i⊆R := by
    intro z hz
    obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp hz
    have hne := (Finset.mem_erase.mp hj).1
    obtain ⟨k,hk1,hk5,hcos⟩ := reg_cos_class hne
    apply Finset.mem_image.mpr
    refine ⟨k,Finset.mem_Icc.mpr ⟨hk1,hk5⟩,?_⟩
    unfold D
    rw [reg_sq,hcos]
  have hR : R.card≤5 := by
    dsimp [R]
    exact Finset.card_image_le.trans (by decide)
  exact (Finset.card_le_card hsub).trans hR

private theorem regular_pin_subset (i t : Fin 10) :
    incidentValues (D regX regY) i ⊆ incidentValues (D regX regY) t := by
  classical
  intro z hz
  obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp hz
  obtain ⟨k,hk1,hk5,hcos⟩ := reg_cos_class ((Finset.mem_erase.mp hj).1)
  have hw : ∃ u : Fin 10, u ≠ t ∧
      Real.cos (theta u-theta t) = Real.cos ((k:ℝ)*Real.pi/5) := by
    by_cases h : t.val + k < 10
    · let u : Fin 10 := ⟨t.val+k,h⟩
      have hu : u.val = t.val+k := rfl
      refine ⟨u,by intro he; rw [he] at hu; omega,?_⟩
      rw [show theta u-theta t=(k:ℝ)*Real.pi/5 by
        unfold theta
        rw [hu,Nat.cast_add]
        ring]
    · have ht := t.isLt
      have hkt : k ≤ t.val := by omega
      let u : Fin 10 := ⟨t.val-k,by omega⟩
      have hu : u.val = t.val-k := rfl
      refine ⟨u,by intro he; rw [he] at hu; omega,?_⟩
      rw [show theta u-theta t= -((k:ℝ)*Real.pi/5) by
        unfold theta
        rw [hu,Nat.cast_sub hkt]
        ring,Real.cos_neg]
  obtain ⟨u,hne,hu⟩ := hw
  apply Finset.mem_image.mpr
  refine ⟨u,Finset.mem_erase.mpr ⟨hne,Finset.mem_univ u⟩,?_⟩
  unfold D
  rw [reg_sq t u,reg_sq i j,hcos,hu]

theorem regular_decagon_exact (hfin : NoFour) (t : Fin 10) :
    (incidentValues (D regX regY) t).card = 5 := by
  obtain ⟨i,hi⟩ := erdos982_n10_strictly_convex_decagon hfin regX regY regular_decagon_ccw
  exact le_antisymm (regular_decagon_at_most_five t)
    (hi.trans (Finset.card_le_card (regular_pin_subset i t)))


end A1Decagon

theorem a1_decagon_exact_reduction
    (hfin : ¬ ∃ r : Fin 10 → Fin 10 → Fin 4,
      (∀ i j k l : Fin 10, i < j → j < k → k < l →
        ((r i j).val < (r i k).val ∨ (r l k).val < (r l j).val) ∧
        ((r j i).val < (r j l).val ∨ (r k l).val < (r k i).val) ∧
        ((r i l).val < (r i k).val ∨ (r j k).val < (r j l).val) ∧
        ((r l i).val < (r l j).val ∨ (r k j).val < (r k i).val)) ∧
      (∀ i a b c d : Fin 10, 0 < ((a.val + 10 - i.val) % 10) →
        ((a.val + 10 - i.val) % 10) < ((b.val + 10 - i.val) % 10) →
        ((b.val + 10 - i.val) % 10) < ((c.val + 10 - i.val) % 10) →
        ((c.val + 10 - i.val) % 10) < ((d.val + 10 - i.val) % 10) →
        (r a b).val < (r a i).val ∨ (r b a).val < (r b i).val ∨
        (r b c).val < (r b i).val ∨ (r c b).val < (r c i).val ∨
        (r c d).val < (r c i).val ∨ (r d c).val < (r d i).val)) :
    (∀ r : Fin 10 → Fin 10 → ℕ,
      (∀ i j k l : Fin 10, i < j → j < k → k < l →
        (¬(r i k ≤ r i j ∧ r l j ≤ r l k)) ∧
        (¬(r j l ≤ r j i ∧ r k i ≤ r k l)) ∧
        (¬(r i k ≤ r i l ∧ r j l ≤ r j k)) ∧
        (¬(r l j ≤ r l i ∧ r k i ≤ r k j))) →
      (∀ i a b c d : Fin 10, 0 < (a.val + 10 - i.val) % 10 →
        (a.val + 10 - i.val) % 10 < (b.val + 10 - i.val) % 10 →
        (b.val + 10 - i.val) % 10 < (c.val + 10 - i.val) % 10 →
        (c.val + 10 - i.val) % 10 < (d.val + 10 - i.val) % 10 →
        r a i ≤ r a b → r b i ≤ r b a → r b i ≤ r b c →
        r c i ≤ r c b → r c i ≤ r c d → r d i ≤ r d c → False) →
      ∃ i : Fin 10, 5 ≤ ((Finset.univ.erase i).image (r i)).card) ∧
    (∀ x y : Fin 10 → ℝ,
      (∀ i j k : Fin 10, i < j → j < k →
        0 < (x j - x i) * (y k - y i) - (y j - y i) * (x k - x i)) →
      ∃ i : Fin 10, 5 ≤ ((Finset.univ.erase i).image
        (fun j => Real.sqrt ((x j - x i)^2 + (y j - y i)^2))).card) ∧
    (∀ i j k : Fin 10, i < j → j < k →
      0 < (Real.cos ((j.val : ℝ)*Real.pi/5) - Real.cos ((i.val : ℝ)*Real.pi/5)) *
          (Real.sin ((k.val : ℝ)*Real.pi/5) - Real.sin ((i.val : ℝ)*Real.pi/5)) -
          (Real.sin ((j.val : ℝ)*Real.pi/5) - Real.sin ((i.val : ℝ)*Real.pi/5)) *
          (Real.cos ((k.val : ℝ)*Real.pi/5) - Real.cos ((i.val : ℝ)*Real.pi/5))) ∧
    (∀ i : Fin 10, ((Finset.univ.erase i).image
      (fun j => Real.sqrt
        ((Real.cos ((j.val : ℝ)*Real.pi/5) - Real.cos ((i.val : ℝ)*Real.pi/5))^2 +
         (Real.sin ((j.val : ℝ)*Real.pi/5) - Real.sin ((i.val : ℝ)*Real.pi/5))^2))).card = 5) := by
  exact ⟨fun r h1 h4 => A1Decagon.decagon_order_threshold hfin r h1 h4,
    A1Decagon.erdos982_n10_strictly_convex_decagon hfin,
    A1Decagon.regular_decagon_ccw, A1Decagon.regular_decagon_exact hfin⟩

theorem a1_erdos982_decagon_exact :
    (∀ r : Fin 10 → Fin 10 → ℕ,
      (∀ i j k l : Fin 10, i < j → j < k → k < l →
        (¬(r i k ≤ r i j ∧ r l j ≤ r l k)) ∧
        (¬(r j l ≤ r j i ∧ r k i ≤ r k l)) ∧
        (¬(r i k ≤ r i l ∧ r j l ≤ r j k)) ∧
        (¬(r l j ≤ r l i ∧ r k i ≤ r k j))) →
      (∀ i a b c d : Fin 10, 0 < (a.val + 10 - i.val) % 10 →
        (a.val + 10 - i.val) % 10 < (b.val + 10 - i.val) % 10 →
        (b.val + 10 - i.val) % 10 < (c.val + 10 - i.val) % 10 →
        (c.val + 10 - i.val) % 10 < (d.val + 10 - i.val) % 10 →
        r a i ≤ r a b → r b i ≤ r b a → r b i ≤ r b c →
        r c i ≤ r c b → r c i ≤ r c d → r d i ≤ r d c → False) →
      ∃ i : Fin 10, 5 ≤ ((Finset.univ.erase i).image (r i)).card) ∧
    (∀ x y : Fin 10 → ℝ,
      (∀ i j k : Fin 10, i < j → j < k →
        0 < (x j - x i) * (y k - y i) - (y j - y i) * (x k - x i)) →
      ∃ i : Fin 10, 5 ≤ ((Finset.univ.erase i).image
        (fun j => Real.sqrt ((x j - x i)^2 + (y j - y i)^2))).card) ∧
    (∀ i j k : Fin 10, i < j → j < k →
      0 < (Real.cos ((j.val : ℝ)*Real.pi/5) - Real.cos ((i.val : ℝ)*Real.pi/5)) *
          (Real.sin ((k.val : ℝ)*Real.pi/5) - Real.sin ((i.val : ℝ)*Real.pi/5)) -
          (Real.sin ((j.val : ℝ)*Real.pi/5) - Real.sin ((i.val : ℝ)*Real.pi/5)) *
          (Real.cos ((k.val : ℝ)*Real.pi/5) - Real.cos ((i.val : ℝ)*Real.pi/5))) ∧
    (∀ i : Fin 10, ((Finset.univ.erase i).image
      (fun j => Real.sqrt
        ((Real.cos ((j.val : ℝ)*Real.pi/5) - Real.cos ((i.val : ℝ)*Real.pi/5))^2 +
         (Real.sin ((j.val : ℝ)*Real.pi/5) - Real.sin ((i.val : ℝ)*Real.pi/5))^2))).card = 5) :=
  a1_decagon_exact_reduction decagon_no_directed_four_ranks
