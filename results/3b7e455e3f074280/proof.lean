import Mathlib.Algebra.Group.Pi.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Image
import Mathlib.Data.Fintype.Fin
import Mathlib.Tactic.Ring

namespace PrimitivePlane16

def slopeIdx (a b : ℤ) : Fin 16 :=
  if a = 0 then 0
  else if b = 0 then 1
  else if b = a then 2
  else if b = -a then 3
  else if b = 2 * a then 4
  else if b = -2 * a then 5
  else if b = 3 * a then 6
  else if b = -3 * a then 7
  else if 2 * b = a then 8
  else if 2 * b = -a then 9
  else if 3 * b = a then 10
  else if 3 * b = -a then 11
  else if 2 * b = 3 * a then 12
  else if 2 * b = -3 * a then 13
  else if 3 * b = 2 * a then 14
  else 15

def dirX (k : Fin 16) : ℤ :=
  match k.val with
  | 0 => 0
  | 1 => 1
  | 2 => 1
  | 3 => 1
  | 4 => 1
  | 5 => 1
  | 6 => 1
  | 7 => 1
  | 8 => 2
  | 9 => 2
  | 10 => 3
  | 11 => 3
  | 12 => 2
  | 13 => 2
  | 14 => 3
  | _ => 3

def dirY (k : Fin 16) : ℤ :=
  match k.val with
  | 0 => 1
  | 1 => 0
  | 2 => 1
  | 3 => -1
  | 4 => 2
  | 5 => -2
  | 6 => 3
  | 7 => -3
  | 8 => 1
  | 9 => -1
  | 10 => 1
  | 11 => -1
  | 12 => 3
  | 13 => -3
  | 14 => 2
  | _ => -2

theorem dirs_nonzero (k : Fin 16) : dirX k ≠ 0 ∨ dirY k ≠ 0 := by
  have ht : ∀ t : Fin 16, dirX t ≠ 0 ∨ dirY t ≠ 0 := by decide +kernel
  exact ht k

theorem slopeIdx_spec (a b : ℤ) (ha : -3 ≤ a ∧ a ≤ 3) (hb : -3 ≤ b ∧ b ≤ 3) :
    a * dirY (slopeIdx a b) = b * dirX (slopeIdx a b) := by
  let p : Fin 7 := ⟨(a+3).toNat, by omega⟩
  let q : Fin 7 := ⟨(b+3).toNat, by omega⟩
  have hp : (p.val : ℤ)-3 = a := by
    change ((a+3).toNat : ℤ)-3 = a
    omega
  have hq : (q.val : ℤ)-3 = b := by
    change ((b+3).toNat : ℤ)-3 = b
    omega
  have ht : ∀ p q : Fin 7,
      ((p.val : ℤ)-3) * dirY (slopeIdx ((p.val : ℤ)-3) ((q.val : ℤ)-3)) =
      ((q.val : ℤ)-3) * dirX (slopeIdx ((p.val : ℤ)-3) ((q.val : ℤ)-3)) := by
    decide +kernel
  simpa only [hp,hq] using ht p q

theorem slopeRel_cross (k : Fin 16) (a b c d : ℤ)
    (h1 : a * dirY k = b * dirX k) (h2 : c * dirY k = d * dirX k) :
    a * d = c * b := by
  by_cases hu : dirX k = 0
  · have hv : dirY k ≠ 0 := (dirs_nonzero k).resolve_left (fun h => h hu)
    have az : a * dirY k = 0 := by simpa only [hu, mul_zero] using h1
    have cz : c * dirY k = 0 := by simpa only [hu, mul_zero] using h2
    have ha : a = 0 := (Int.mul_eq_zero.mp az).resolve_right hv
    have hc : c = 0 := (Int.mul_eq_zero.mp cz).resolve_right hv
    rw [ha,hc]
    ring
  · apply Int.eq_of_mul_eq_mul_left hu
    calc
      dirX k * (a*d) = a*(d*dirX k) := by ring
      _ = a*(c*dirY k) := by rw [← h2]
      _ = c*(a*dirY k) := by ring
      _ = c*(b*dirX k) := by rw [h1]
      _ = dirX k * (c*b) := by ring

theorem proportional {ι : Type*} (x y : ι → ℤ) (a b : ℤ)
    (ha : -3 ≤ a ∧ a ≤ 3) (hb : -3 ≤ b ∧ b ≤ 3)
    (an : a ≠ 0) (bn : b ≠ 0)
    (px : ∀ d : ℤ, 2 ≤ d → ¬ ∀ k, d ∣ x k)
    (py : ∀ d : ℤ, 2 ≤ d → ¬ ∀ k, d ∣ y k)
    (h : ∀ k, a * x k = b * y k) : x = y ∨ x = -y := by
  have ha' : a = -3 ∨ a = -2 ∨ a = -1 ∨ a = 1 ∨ a = 2 ∨ a = 3 := by omega
  have hb' : b = -3 ∨ b = -2 ∨ b = -1 ∨ b = 1 ∨ b = 2 ∨ b = 3 := by omega
  rcases ha' with rfl | rfl | rfl | rfl | rfl | rfl <;>
    rcases hb' with rfl | rfl | rfl | rfl | rfl | rfl
  all_goals first
    | (left; funext k; have hh := h k; omega)
    | (right; funext k; change x k = -y k; have hh := h k; omega)
    | (exfalso; exact px 2 (by omega) (fun k => ⟨x k / 2, by have hh := h k; omega⟩))
    | (exfalso; exact px 3 (by omega) (fun k => ⟨x k / 3, by have hh := h k; omega⟩))
    | (exfalso; exact py 2 (by omega) (fun k => ⟨y k / 2, by have hh := h k; omega⟩))
    | (exfalso; exact py 3 (by omega) (fun k => ⟨y k / 3, by have hh := h k; omega⟩))

end PrimitivePlane16

theorem primitive_plane_rows_le_16 {ι : Type*}
    [DecidableEq (ι → ℤ)] (r s : ι → ℤ) (i j : ι)
    (hd : r i*s j-r j*s i ≠ 0)
    (S : Finset (ι → ℤ))
    (hb : ∀ x ∈ S, ∀ k, -3 ≤ x k ∧ x k ≤ 3)
    (hn : ∀ x ∈ S, x ≠ 0)
    (ha : ∀ x ∈ S, ∀ y ∈ S, x ≠ -y)
    (hp : ∀ x ∈ S, ∀ d : ℤ, 2 ≤ d → ¬ ∀ k, d ∣ x k)
    (hm : ∀ x ∈ S, ∀ k,
      (r i*s j-r j*s i)*x k =
        (x i*s j-x j*s i)*r k+(r i*x j-r j*x i)*s k) :
    S.card ≤ 16 := by
  let f : (ι → ℤ) → Fin 16 := fun x => PrimitivePlane16.slopeIdx (x i) (x j)
  have nz (x : ι → ℤ) (hx : x ∈ S) : x i ≠ 0 ∨ x j ≠ 0 := by
    by_cases hxi : x i = 0
    · right
      intro hxj
      apply hn x hx
      funext k
      change x k = 0
      apply Int.eq_of_mul_eq_mul_left hd
      have hmx := hm x hx k
      rw [hxi, hxj] at hmx
      omega
    · exact Or.inl hxi
  have rel (x y : ι → ℤ) (hx : x ∈ S) (hy : y ∈ S) (a b : ℤ)
      (h1 : a * x i = b * y i) (h2 : a * x j = b * y j) (k : ι) :
      a * x k = b * y k := by
    apply Int.eq_of_mul_eq_mul_left hd
    have hmx := hm x hx k
    have hmy := hm y hy k
    have key : (r i * s j - r j * s i) * (a * x k) - (r i * s j - r j * s i) * (b * y k) =
        a * ((r i * s j - r j * s i) * x k - ((x i * s j - x j * s i) * r k + (r i * x j - r j * x i) * s k)) -
        b * ((r i * s j - r j * s i) * y k - ((y i * s j - y j * s i) * r k + (r i * y j - r j * y i) * s k)) +
        (s j * r k - r j * s k) * (a * x i - b * y i) +
        (r i * s k - s i * r k) * (a * x j - b * y j) := by ring
    rw [hmx, hmy, h1, h2] at key
    omega
  have inj : Set.InjOn f ↑S := by
    intro x hx y hy e
    have hx' : x ∈ S := hx
    have hy' : y ∈ S := hy
    have h1 := PrimitivePlane16.slopeIdx_spec (x i) (x j) (hb x hx' i) (hb x hx' j)
    have h2 := PrimitivePlane16.slopeIdx_spec (y i) (y j) (hb y hy' i) (hb y hy' j)
    change PrimitivePlane16.slopeIdx (x i) (x j) =
      PrimitivePlane16.slopeIdx (y i) (y j) at e
    rw [← e] at h2
    have cross : x i * y j = y i * x j := PrimitivePlane16.slopeRel_cross _ _ _ _ _ h1 h2
    have eqor : x = y ∨ x = -y := by
      by_cases xi : x i = 0
      · have xj : x j ≠ 0 := (nz x hx').resolve_left (fun h0 => h0 xi)
        have yi : y i = 0 := by
          have zz : y i * x j = 0 := by rw [← cross, xi]; ring
          exact (Int.mul_eq_zero.mp zz).resolve_right xj
        have yj : y j ≠ 0 := (nz y hy').resolve_left (fun h0 => h0 yi)
        exact PrimitivePlane16.proportional x y (y j) (x j) (hb y hy' j) (hb x hx' j) yj xj
          (hp x hx') (hp y hy') (rel x y hx' hy' _ _ (by rw [xi, yi]; ring) (by ring))
      · have yi : y i ≠ 0 := by
          intro z
          have zz : x i * y j = 0 := by rw [cross, z]; ring
          exact (nz y hy').resolve_left (fun h0 => h0 z) ((Int.mul_eq_zero.mp zz).resolve_left xi)
        exact PrimitivePlane16.proportional x y (y i) (x i) (hb y hy' i) (hb x hx' i) yi xi
          (hp x hx') (hp y hy') (rel x y hx' hy' _ _ (by ring) cross.symm)
    exact eqor.elim id (fun en => (ha x hx' y hy' en).elim)
  have hcard : (S.image f).card = S.card := Finset.card_image_of_injOn inj
  have hle : (S.image f).card ≤ (Finset.univ : Finset (Fin 16)).card :=
    Finset.card_le_card (Finset.subset_univ _)
  rw [hcard, Finset.card_univ, Fintype.card_fin] at hle
  exact hle
