import Mathlib.Tactic

namespace PrimitivePlane16

def slope (q : ℤ × ℤ) : Option ℚ :=
  if q.1 = 0 then none else some ((q.2 : ℚ)/(q.1 : ℚ))

theorem proportional {ι : Type*} (x y : ι → ℤ) (a b : ℤ)
    (ha : -3 ≤ a ∧ a ≤ 3) (hb : -3 ≤ b ∧ b ≤ 3)
    (an : a ≠ 0) (bn : b ≠ 0)
    (px : ∀ d : ℤ, 2 ≤ d → ¬ ∀ k, d ∣ x k)
    (py : ∀ d : ℤ, 2 ≤ d → ¬ ∀ k, d ∣ y k)
    (h : ∀ k, a*x k = b*y k) : x = y ∨ x = -y := by
  obtain ⟨ha₁,ha₂⟩ := ha
  obtain ⟨hb₁,hb₂⟩ := hb
  interval_cases a <;> interval_cases b
  all_goals first
    | omega
    | (left; funext k; have hh := h k; omega)
    | (right; funext k; change x k = -y k; have hh := h k; omega)
    | (exfalso; apply px 2 (by decide); intro k; have hh := h k; omega)
    | (exfalso; apply px 3 (by decide); intro k; have hh := h k; omega)
    | (exfalso; apply py 2 (by decide); intro k; have hh := h k; omega)
    | (exfalso; apply py 3 (by decide); intro k; have hh := h k; omega)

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
  classical
  let f (x : ι → ℤ) := PrimitivePlane16.slope (x i,x j)
  let P : Finset (ℤ × ℤ) :=
    ((Finset.Icc (-3 : ℤ) 3).product (Finset.Icc (-3 : ℤ) 3)).erase (0,0)
  have pc : (P.image PrimitivePlane16.slope).card = 16 := by decide +kernel
  have nz (x : ι → ℤ) (hx : x ∈ S) : x i ≠ 0 ∨ x j ≠ 0 := by
    by_contra! hz
    apply hn x hx
    funext k
    apply mul_left_cancel₀ hd
    change (r i*s j-r j*s i)*x k = (r i*s j-r j*s i)*0
    rw [hm x hx k,hz.1,hz.2]
    ring
  have sub : S.image f ⊆ P.image PrimitivePlane16.slope := by
    intro q hq
    obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hq
    refine Finset.mem_image.mpr ⟨(x i,x j),?_,rfl⟩
    apply Finset.mem_erase.mpr
    refine ⟨?_,Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr (hb x hx i),Finset.mem_Icc.mpr (hb x hx j)⟩⟩
    intro e
    exact (nz x hx).elim (fun hh => hh (Prod.mk.inj e).1) (fun hh => hh (Prod.mk.inj e).2)
  have rel (x y : ι → ℤ) (hx : x ∈ S) (hy : y ∈ S) (a b : ℤ)
      (h1 : a*x i = b*y i) (h2 : a*x j = b*y j) (k : ι) :
      a*x k = b*y k := by
    apply mul_left_cancel₀ hd
    calc
      (r i*s j-r j*s i)*(a*x k) = a*((r i*s j-r j*s i)*x k) := by ring
      _ = a*((x i*s j-x j*s i)*r k+(r i*x j-r j*x i)*s k) := by rw [hm x hx k]
      _ = b*((y i*s j-y j*s i)*r k+(r i*y j-r j*y i)*s k) := by
        linear_combination (s j*r k-r j*s k)*h1 + (r i*s k-s i*r k)*h2
      _ = b*((r i*s j-r j*s i)*y k) := by rw [hm y hy k]
      _ = (r i*s j-r j*s i)*(b*y k) := by ring
  have inj : Set.InjOn f ↑S := by
    intro x hx y hy e
    have cross : x i*y j = y i*x j := by
      change PrimitivePlane16.slope (x i,x j) = PrimitivePlane16.slope (y i,y j) at e
      by_cases xi : x i = 0 <;> by_cases yi : y i = 0
      · simp [xi,yi]
      · simp [PrimitivePlane16.slope,xi,yi] at e
      · simp [PrimitivePlane16.slope,xi,yi] at e
      · have er : (x j : ℚ)/(x i : ℚ) = (y j : ℚ)/(y i : ℚ) := by
          simpa [PrimitivePlane16.slope,xi,yi] using e
        have qx : (x i : ℚ) ≠ 0 := by exact_mod_cast xi
        have qy : (y i : ℚ) ≠ 0 := by exact_mod_cast yi
        have ec := (div_eq_div_iff qx qy).mp er
        have ec' : x j*y i = y j*x i := by exact_mod_cast ec
        linarith only [show x i*y j = y j*x i by ring,show y i*x j = x j*y i by ring,ec']
    have eqor : x = y ∨ x = -y := by
      by_cases xi : x i = 0
      · have xj : x j ≠ 0 := (nz x hx).resolve_left (fun e => e xi)
        have yi : y i = 0 := by
          have zz : y i*x j = 0 := by simpa [xi] using cross.symm
          exact (mul_eq_zero.mp zz).resolve_right xj
        have yj : y j ≠ 0 := (nz y hy).resolve_left (fun e => e yi)
        exact PrimitivePlane16.proportional x y (y j) (x j) (hb y hy j) (hb x hx j) yj xj
          (hp x hx) (hp y hy) (rel x y hx hy _ _ (by simp [xi,yi]) (by ring))
      · have yi : y i ≠ 0 := by
          intro z
          have zz : x i*y j = 0 := by simpa [z] using cross
          exact (nz y hy).resolve_left (fun e => e z) ((mul_eq_zero.mp zz).resolve_left xi)
        exact PrimitivePlane16.proportional x y (y i) (x i) (hb y hy i) (hb x hx i) yi xi
          (hp x hx) (hp y hy) (rel x y hx hy _ _ (by ring) cross.symm)
    exact eqor.elim id (fun en => (ha x hx y hy en).elim)
  rw [← Finset.card_image_iff.mpr inj,← pc]
  exact Finset.card_le_card sub
