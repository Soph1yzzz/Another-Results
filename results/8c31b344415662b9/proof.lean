import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Lattice.Basic
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Algebra.Module.Pi
import Mathlib.LinearAlgebra.Span.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Push
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import HubDep_cbfd5138edac7b2fcce6353a5e59cdfb3d55805f4c264665bc1a9b33e4f343ae
import HubDep_39de2ab8ad5e2776ab5a1e206a2ded40093d1c3455aed784dcaf14586e2a00e3
import HubDep_4f7e143cbdfa17dacfb545fd9f9ad6339bc85ed149040da3cb61c333e370c754
import HubDep_91ea3de8211ece4a5e6b890e66e1f0cf3ade2dde5814eca9b5e310cb79bab715

private theorem mccParity {n : ℕ} (w B : Fin n → ℤ)
    (odd : ∀ i, B i % 2 = 1) (hz : (∑ i, w i * B i) = 0) :
    (∑ i, w i) % 2 = 0 := by
  have hb (i : Fin n) : B i = 2 * (B i / 2) + 1 := by
    have h := odd i
    omega
  have he : (∑ i, w i * B i) = 2 * (∑ i, w i * (B i / 2)) + ∑ i, w i := by
    calc
      (∑ i, w i * B i) = ∑ i, (2 * (w i * (B i / 2)) + w i) := by
        apply Finset.sum_congr rfl
        intro i _
        conv_lhs => rw [hb i]
        ring
      _ = _ := by rw [Finset.sum_add_distrib, Finset.mul_sum]
  omega

private theorem mccProd (a x : ℤ) (ha : -1 ≤ a ∧ a ≤ 1) (hx : -1 ≤ x ∧ x ≤ 1) :
    -1 ≤ a*x ∧ a*x ≤ 1 := by
  have h : a = -1 ∨ a = 0 ∨ a = 1 := by omega
  rcases h with h|h|h <;> subst a <;> simp only [neg_one_mul,zero_mul,one_mul] <;> omega

private theorem mccNonzero {n : ℕ} (u v g : Fin n → ℤ) (k : Fin n) (a b : ℤ)
    (hu : u k ≠ 0) (hv : v k ≠ 0)
    (hm : ∃ i j, u i = v i ∧ u i ≠ 0 ∧ u j = -v j ∧ u j ≠ 0)
    (ha : -1 ≤ a ∧ a ≤ 1) (hb : -1 ≤ b ∧ b ≤ 1)
    (hn : a ≠ 0 ∨ b ≠ 0) (h0 : g k = 0) (hg : ∀ j, -1 ≤ g j ∧ g j ≤ 1) :
    ∃ j, a*u j + b*v j + g j ≠ 0 := by
  by_contra h
  push Not at h
  have hk := h k
  rw [h0, add_zero] at hk
  have na : a ≠ 0 := by
    intro e
    rw [e,zero_mul,zero_add] at hk
    exact (hn.resolve_left (not_not.mpr e)) ((mul_eq_zero.mp hk).resolve_right hv)
  have nb : b ≠ 0 := by
    intro e
    rw [e,zero_mul,add_zero] at hk
    exact na ((mul_eq_zero.mp hk).resolve_right hu)
  obtain ⟨i,j,hi,ni,hj,nj⟩ := hm
  have ei := h i
  have ej := h j
  have gi := hg i
  have gj := hg j
  have ca : a = -1 ∨ a = 1 := by omega
  have cb : b = -1 ∨ b = 1 := by omega
  rcases ca with ca|ca <;> rcases cb with cb|cb <;>
    subst a <;> subst b <;> simp only [neg_one_mul,one_mul] at ei ej <;> omega

theorem mixedCubeCollapse {n : ℕ} {P : Type} [Nonempty P]
    (B : Fin n → ℤ) (u v : P → Fin n → ℤ) (W : P → Fin n → Fin n → ℤ)
    (odd : ∀ i, B i % 2 = 1)
    (free : ∀ t : Fin n → ℤ, (∀ i, -1 ≤ t i ∧ t i ≤ 1) →
      (∑ i, t i) % 2 = 0 → (∑ i, t i * B i) = 0 → ∀ i, t i = 0)
    (small : ∀ p i, (-1 ≤ u p i ∧ u p i ≤ 1) ∧ (-1 ≤ v p i ∧ v p i ≤ 1))
    (mixed : ∀ p, ∃ i j, u p i = v p i ∧ u p i ≠ 0 ∧ u p j = -v p j ∧ u p j ≠ 0)
    (rep : ∀ p k, u p k ≠ 0 → v p k ≠ 0 →
      ∃ (a b : ℤ) (g : Fin n → ℤ),
        (-1 ≤ a ∧ a ≤ 1) ∧ (-1 ≤ b ∧ b ≤ 1) ∧ (a ≠ 0 ∨ b ≠ 0) ∧
        g k = 0 ∧ (∀ j, -1 ≤ g j ∧ g j ≤ 1) ∧
        ∀ j, W p k j = a*u p j + b*v p j + g j)
    (orth : ∀ p k, u p k ≠ 0 → v p k ≠ 0 → (∑ j, W p k j * B j) = 0)
    (rank : ∀ p k q l, u p k ≠ 0 → v p k ≠ 0 → u q l ≠ 0 → v q l ≠ 0 →
      ∀ i j, W p k i * W q l j = W p k j * W q l i) :
    ∃ r : Fin n → ℤ, (∀ j, -2 ≤ r j ∧ r j ≤ 2) ∧
      (∃ j, r j = 2 ∨ r j = -2) ∧ (∃ j, r j = 1 ∨ r j = -1) ∧
      (∑ j, r j) % 2 = 0 ∧ (∑ j, r j * B j) = 0 ∧
      ∀ p k, u p k ≠ 0 → v p k ≠ 0 → W p k = r ∨ W p k = -r := by
  classical
  have free' (t : Fin n → ℤ) (ht : ∀ i, -1 ≤ t i ∧ t i ≤ 1)
      (hz : (∑ i, t i * B i) = 0) : ∀ i, t i = 0 :=
    free t ht (mccParity t B odd hz) hz
  have nonzero (p : P) (k : Fin n) (hu : u p k ≠ 0) (hv : v p k ≠ 0) :
      ∃ j, W p k j ≠ 0 := by
    obtain ⟨a,b,g,ha,hb,hn,h0,hg,he⟩ := rep p k hu hv
    obtain ⟨j,hj⟩ := mccNonzero (u p) (v p) g k a b hu hv (mixed p) ha hb hn h0 hg
    exact ⟨j,by rw [he j]; exact hj⟩
  have bounded (p : P) (k : Fin n) (hu : u p k ≠ 0) (hv : v p k ≠ 0) (j : Fin n) :
      -3 ≤ W p k j ∧ W p k j ≤ 3 := by
    obtain ⟨a,b,g,ha,hb,_,_,hg,he⟩ := rep p k hu hv
    have ea := mccProd a (u p j) ha (small p j).1
    have eb := mccProd b (v p j) hb (small p j).2
    have eg := hg j
    rw [he j]
    omega
  obtain ⟨p⟩ := (inferInstance : Nonempty P)
  obtain ⟨k,_,hk,hu,_,_⟩ := mixed p
  have hv : v p k ≠ 0 := by rw [← hk]; exact hu
  let r := W p k
  have hz : (∑ i, r i * B i) = 0 := orth p k hu hv
  have nr : ∃ j, r j ≠ 0 := nonzero p k hu hv
  have same (q : P) (l : Fin n) (hqu : u q l ≠ 0) (hqv : v q l ≠ 0) :
      W q l = r ∨ W q l = -r :=
    rankOneShortUnique B r (W q l) free' (bounded p k hu hv) (bounded q l hqu hqv)
      hz nr (nonzero q l hqu hqv) (rank p k q l hu hv hqu hqv)
  have short (j : Fin n) : -2 ≤ r j ∧ r j ≤ 2 := by
    by_cases hc : u p j ≠ 0 ∧ v p j ≠ 0
    · obtain ⟨a,b,g,ha,hb,_,h0,_,he⟩ := rep p j hc.1 hc.2
      have ea := mccProd a (u p j) ha (small p j).1
      have eb := mccProd b (v p j) hb (small p j).2
      have ej := he j
      rcases same p j hc.1 hc.2 with h|h
      · rw [h] at ej
        omega
      · rw [h, Pi.neg_apply] at ej
        omega
    · obtain ⟨a,b,g,ha,hb,_,_,hg,he⟩ := rep p k hu hv
      have ea := mccProd a (u p j) ha (small p j).1
      have eb := mccProd b (v p j) hb (small p j).2
      have eg := hg j
      have ej : r j = a*u p j + b*v p j + g j := he j
      by_cases h : u p j = 0
      · rw [h,mul_zero] at ej
        omega
      · have e : v p j = 0 := by by_contra ne; exact hc ⟨h,ne⟩
        rw [e,mul_zero] at ej
        omega
  obtain ⟨i,hi⟩ := nr
  have two : ∃ j, r j = 2 ∨ r j = -2 := by
    by_contra h
    push Not at h
    have ht (j : Fin n) : -1 ≤ r j ∧ r j ≤ 1 := by
      have hh := h j
      have bb := short j
      omega
    exact hi (free' r ht hz i)
  have one : ∃ j, r j = 1 ∨ r j = -1 := by
    by_contra h
    push Not at h
    let t := fun j => r j / 2
    have ht (j : Fin n) : -1 ≤ t j ∧ t j ≤ 1 := by
      have bb := short j
      dsimp only [t]
      omega
    have he (j : Fin n) : 2 * t j = r j := by
      have hh := h j
      have bb := short j
      dsimp only [t]
      omega
    have hd : 2 * (∑ j, t j * B j) = 0 := by
      rw [Finset.mul_sum]
      simp_rw [← mul_assoc, he]
      exact hz
    have hh : (∑ j, t j * B j) = 0 := by omega
    have hti := free' t ht hh i
    have hei := he i
    omega
  exact ⟨r,short,two,one,mccParity r B odd hz,hz,same⟩


namespace SparsePalette

def raw (E : ℕ → ℕ → ℕ) (c : List ℕ) : List ℕ × ℕ :=
  c.foldr (fun x s => (x :: s.1, s.1.foldr (fun y a => E x y ||| a) s.2))
    (([],0) : List ℕ × ℕ)

private theorem raw_list (E : ℕ → ℕ → ℕ) (c : List ℕ) :
    (raw E c).1 = c := by
  induction c with
  | nil => rfl
  | cons x xs ih =>
    change x :: (raw E xs).1 = x :: xs
    rw [ih]

private theorem zeroes {α : Type} (f : α → ℕ) (c : List α) (i a : ℕ)
    (h : (c.foldr (fun x s => f x ||| s) a).testBit i = false) :
    a.testBit i = false ∧ ∀ x ∈ c, (f x).testBit i = false := by
  induction c with
  | nil => exact ⟨h,by simp⟩
  | cons x xs ih =>
    rw [List.foldr_cons,Nat.testBit_or] at h
    have ht : (xs.foldr (fun y s => f y ||| s) a).testBit i = false := by
      cases e : (xs.foldr (fun y s => f y ||| s) a).testBit i
      · rfl
      · simp [e] at h
    have hx : (f x).testBit i = false := by simpa [ht] using h
    obtain ⟨h0,hs⟩ := ih ht
    refine ⟨h0,?_⟩
    intro z hz
    rcases List.mem_cons.mp hz with hzx | hzs
    · subst z; exact hx
    · exact hs z hzs

private theorem unicolored (E : ℕ → ℕ → ℕ) (c : List ℕ) (i : ℕ)
    (h : (raw E c).2.testBit i = false) :
    ∀ x ∈ c, ∀ y ∈ c, x ≠ y →
       (E x y).testBit i = false ∨ (E y x).testBit i = false := by
  induction c with
  | nil => simp
  | cons a t ih =>
    change ((raw E t).1.foldr (fun y s => E a y ||| s) (raw E t).2).testBit i = false at h
    rw [raw_list] at h
    obtain ⟨ht,ha⟩ := zeroes (E a) t i (raw E t).2 h
    intro x hx y hy ne
    rcases List.mem_cons.mp hx with hxa | hxt
    · subst x
      rcases List.mem_cons.mp hy with hya | hyt
      · exact (ne hya.symm).elim
      · exact Or.inl (ha y hyt)
    · rcases List.mem_cons.mp hy with hya | hyt
      · subst y
        exact Or.inr (ha x hxt)
      · exact ih ht x hxt y hyt ne

private theorem cover (c : List ℕ) (n : ℕ)
    (h : c.foldr (fun x a => 2^x ||| a) (0 : ℕ) = 2^n-1) :
    ∀ x < n, x ∈ c := by
  intro x hx
  by_contra hn
  have aux (d : List ℕ) (hnd : x ∉ d) :
      (d.foldr (fun z s => 2^z ||| s) (0 : ℕ)).testBit x = false := by
    induction d with
    | nil => simp
    | cons a t ih =>
      have ne : x ≠ a := fun e => hnd (List.mem_cons.mpr (Or.inl e))
      have nt : x ∉ t := fun e => hnd (List.mem_cons.mpr (Or.inr e))
      rw [List.foldr_cons, Nat.testBit_or, ih nt]
      simp [Ne.symm ne]
  have he := aux c hn
  rw [h,Nat.testBit_two_pow_sub_one] at he
  simp [hx] at he

private theorem count (S : Finset ℕ) (p : List (List ℕ))
    (h : ∀ c ∈ p, (S ∩ c.toFinset).card ≤ 1) :
    (S ∩ p.flatten.toFinset).card ≤ p.length := by
  induction p with
  | nil => simp
  | cons c cs ih =>
    have hc := h c List.mem_cons_self
    have ht := ih (fun d hd => h d (List.mem_cons_of_mem _ hd))
    have eq : S ∩ (c :: cs).flatten.toFinset =
        (S ∩ c.toFinset) ∪ (S ∩ cs.flatten.toFinset) := by
      ext x
      simp [and_or_left]
    rw [eq,List.length_cons]
    have u := Finset.card_union_le (S ∩ c.toFinset) (S ∩ cs.flatten.toFinset)
    omega

def mask (n k M : ℕ) (E : ℕ → ℕ → ℕ) (p : List (List ℕ)) : ℕ :=
  if p.length ≤ k ∧ p.flatten.foldr (fun x a => 2^x ||| a) (0 : ℕ) = 2^n-1 then
    p.foldr (fun c s => (raw E c).2 ||| s) 0
  else M

theorem bound (n k M i : ℕ) (E : ℕ → ℕ → ℕ) (P : List (List (List ℕ)))
    (S : Finset ℕ) (inRange : ∀ x ∈ S, x < n)
    (active : M.testBit i = true)
    (clique : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → (E x y).testBit i = true)
    (check : P.foldr (fun p a => mask n k M E p &&& a) M = 0) :
    S.card ≤ k := by
  by_contra big
  have bad (p : List (List ℕ)) : (mask n k M E p).testBit i = true := by
    unfold mask
    split
    · rename_i ok
      by_contra h
      have hh : (p.foldr (fun c s => (raw E c).2 ||| s) 0).testBit i = false := by
        simpa using h
      have small (c : List ℕ) (hc : c ∈ p) : (S ∩ c.toFinset).card ≤ 1 := by
        have hz := (zeroes (fun u => (raw E u).2) p i 0 hh).2 c hc
        apply Finset.card_le_one.mpr
        intro x hx y hy
        obtain ⟨xs,xc⟩ := Finset.mem_inter.mp hx
        obtain ⟨ys,yc⟩ := Finset.mem_inter.mp hy
        by_contra ne
        rcases unicolored E c i hz x (List.mem_toFinset.mp xc)
          y (List.mem_toFinset.mp yc) ne with hxy|hyx
        · rw [clique x xs y ys ne] at hxy
          contradiction
        · rw [clique y ys x xs (Ne.symm ne)] at hyx
          contradiction
      have sub : S ⊆ S ∩ p.flatten.toFinset := by
        intro x hx
        exact Finset.mem_inter.mpr ⟨hx,List.mem_toFinset.mpr (cover p.flatten n ok.2 x (inRange x hx))⟩
      exact big ((Finset.card_le_card sub).trans ((count S p small).trans ok.1))
    · exact active
  have all (Q : List (List (List ℕ))) :
      (Q.foldr (fun p a => mask n k M E p &&& a) M).testBit i = true := by
    induction Q with
    | nil => exact active
    | cons p ps ih => rw [List.foldr_cons,Nat.testBit_and,bad p,ih]; rfl
  have h := all P
  rw [check] at h
  simp at h

end SparsePalette

namespace RankCube
abbrev I := Fin 6
abbrev V := I → ℤ
def J : List I := [0,1,2,3,4,5]
theorem inJ (j : I) : j ∈ J := by fin_cases j <;> simp [J]

def digits (r : V) (j : I) : ℕ := (r j + 2).toNat
def code (r : V) : ℕ :=
  digits r 0 + 5 * digits r 1 + 25 * digits r 2 + 125 * digits r 3 +
  625 * digits r 4 + 3125 * digits r 5

def D (j : I) (x : ℤ) : ℕ :=
  if -2 ≤ x ∧ x ≤ 2 then
    DigitBlocks.grid 5 (5-j.val) (5 * 5^j.val)
      ((2^(5^j.val)-1) <<< ((x+2).toNat * 5^j.val))
  else 0

theorem gridBit (n w d a b : ℕ) (hd : d < 5) (ha : a < 5^n) (hb : b < w) :
    (DigitBlocks.grid 5 n (5*w) ((2^w-1) <<< (d*w))).testBit
      (a*(5*w)+(d*w+b)) = true := by
  have le : d*w+w ≤ 5*w := by
    have t := Nat.mul_le_mul_right w (Nat.succ_le_of_lt hd)
    rwa [Nat.succ_mul] at t
  have wd (i : ℕ) (hi : 5*w ≤ i) : (((2^w-1 : ℕ) <<< (d*w))).testBit i = false := by
    rw [Nat.testBit_shiftLeft,Nat.testBit_two_pow_sub_one]
    have h : ¬ i-d*w < w := by omega
    simp [h]
  rw [DigitBlocks.grid_lookup 5 (by decide) n (5*w) _ wd a _ ha (by omega)]
  rw [Nat.testBit_shiftLeft,Nat.testBit_two_pow_sub_one]
  have h : d*w ≤ d*w+b := by omega
  have h' : d*w+b-d*w < w := by omega
  simp [h,h',hb]

theorem digitAt (j : I) (x : ℤ) (i a b : ℕ)
    (h : -2 ≤ x ∧ x ≤ 2) (ha : a < 5^(5-j.val)) (hb : b < 5^j.val)
    (eq : i = a*(5*5^j.val)+((x+2).toNat*5^j.val+b)) :
    (D j x).testBit i = true := by
  rw [D, if_pos h, eq]
  exact gridBit _ _ _ _ _ (by omega) ha hb

theorem digitFacts (r : V) (h : ∀ j, -2 ≤ r j ∧ r j ≤ 2) :
    code r < 15625 ∧ ∀ j, (D j (r j)).testBit (code r) = true := by
  have hl (j : I) : digits r j < 5 := by
    have t := h j
    unfold digits
    omega
  have v0 := hl 0
  have v1 := hl 1
  have v2 := hl 2
  have v3 := hl 3
  have v4 := hl 4
  have v5 := hl 5
  constructor
  · unfold code
    omega
  intro j
  fin_cases j
  · refine digitAt 0 (r 0) (code r) (digits r 1 + 5 * digits r 2 + 25 * digits r 3 + 125 * digits r 4 + 625 * digits r 5) (0) (h 0) ?_ ?_ ?_
    · change digits r 1 + 5 * digits r 2 + 25 * digits r 3 + 125 * digits r 4 + 625 * digits r 5 < 3125
      omega
    · change 0 < 1
      omega
    · change code r = (digits r 1 + 5 * digits r 2 + 25 * digits r 3 + 125 * digits r 4 + 625 * digits r 5) * 5 + (digits r 0 * 1 + (0))
      unfold code
      omega
  · refine digitAt 1 (r 1) (code r) (digits r 2 + 5 * digits r 3 + 25 * digits r 4 + 125 * digits r 5) (digits r 0) (h 1) ?_ ?_ ?_
    · change digits r 2 + 5 * digits r 3 + 25 * digits r 4 + 125 * digits r 5 < 625
      omega
    · change digits r 0 < 5
      omega
    · change code r = (digits r 2 + 5 * digits r 3 + 25 * digits r 4 + 125 * digits r 5) * 25 + (digits r 1 * 5 + (digits r 0))
      unfold code
      omega
  · refine digitAt 2 (r 2) (code r) (digits r 3 + 5 * digits r 4 + 25 * digits r 5) (digits r 0 + 5 * digits r 1) (h 2) ?_ ?_ ?_
    · change digits r 3 + 5 * digits r 4 + 25 * digits r 5 < 125
      omega
    · change digits r 0 + 5 * digits r 1 < 25
      omega
    · change code r = (digits r 3 + 5 * digits r 4 + 25 * digits r 5) * 125 + (digits r 2 * 25 + (digits r 0 + 5 * digits r 1))
      unfold code
      omega
  · refine digitAt 3 (r 3) (code r) (digits r 4 + 5 * digits r 5) (digits r 0 + 5 * digits r 1 + 25 * digits r 2) (h 3) ?_ ?_ ?_
    · change digits r 4 + 5 * digits r 5 < 25
      omega
    · change digits r 0 + 5 * digits r 1 + 25 * digits r 2 < 125
      omega
    · change code r = (digits r 4 + 5 * digits r 5) * 625 + (digits r 3 * 125 + (digits r 0 + 5 * digits r 1 + 25 * digits r 2))
      unfold code
      omega
  · refine digitAt 4 (r 4) (code r) (digits r 5) (digits r 0 + 5 * digits r 1 + 25 * digits r 2 + 125 * digits r 3) (h 4) ?_ ?_ ?_
    · change digits r 5 < 5
      omega
    · change digits r 0 + 5 * digits r 1 + 25 * digits r 2 + 125 * digits r 3 < 625
      omega
    · change code r = (digits r 5) * 3125 + (digits r 4 * 625 + (digits r 0 + 5 * digits r 1 + 25 * digits r 2 + 125 * digits r 3))
      unfold code
      omega
  · refine digitAt 5 (r 5) (code r) (0) (digits r 0 + 5 * digits r 1 + 25 * digits r 2 + 125 * digits r 3 + 625 * digits r 4) (h 5) ?_ ?_ ?_
    · change 0 < 1
      omega
    · change digits r 0 + 5 * digits r 1 + 25 * digits r 2 + 125 * digits r 3 + 625 * digits r 4 < 3125
      omega
    · change code r = (0) * 15625 + (digits r 5 * 3125 + (digits r 0 + 5 * digits r 1 + 25 * digits r 2 + 125 * digits r 3 + 625 * digits r 4))
      unfold code
      omega

def full : ℕ := (1 <<< 15625)-1
def lo (j : I) := D j (-1) ||| D j 1
def hi (j : I) := D j (-2) ||| D j 2
def someDigit (m : I → ℕ) := J.foldr (fun j z => m j ||| z) 0
def par : List I → ℕ × ℕ
  | [] => (full,0)
  | j::l =>
    let a := par l
    let even := hi j ||| D j 0
    ((even &&& a.1) ||| (lo j &&& a.2), (even &&& a.2) ||| (lo j &&& a.1))
def M := someDigit hi &&& someDigit lo &&& (par J).1

theorem someHit (m : I → ℕ) (i : ℕ) (x : I) (hx : (m x).testBit i = true) :
    (someDigit m).testBit i = true := by
  have aux (l : List I) (hm : x ∈ l) :
      (l.foldr (fun y z => m y ||| z) 0).testBit i = true := by
    induction l with
    | nil => simp at hm
    | cons y ys ih =>
      rw [List.foldr_cons, Nat.testBit_or]
      rcases List.mem_cons.mp hm with h|h
      · subst y; simp [hx]
      · simp [ih h]
  exact aux J (inJ x)

theorem parityHit (r : V) (i : ℕ) (bound : ∀ j, -2 ≤ r j ∧ r j ≤ 2)
    (hu : full.testBit i = true) (hd : ∀ j, (D j (r j)).testBit i = true)
    (l : List I) :
    (((l.map r).sum % 2 = 0) → (par l).1.testBit i = true) ∧
    (((l.map r).sum % 2 = 1) → (par l).2.testBit i = true) := by
  induction l with
  | nil => simp [par,hu]
  | cons j l ih =>
    have v := bound j
    have d := hd j
    simp only [List.map_cons,List.sum_cons,par,Nat.testBit_or,Nat.testBit_and]
    rcases (show r j % 2 = 0 ∨ r j % 2 = 1 by omega) with e|e
    · have he : (hi j).testBit i = true ∨ (D j 0).testBit i = true := by
        rcases (show r j = -2 ∨ r j = 0 ∨ r j = 2 by omega) with v|v|v
        · left; rw [v] at d; simp [hi,d]
        · right; rwa [v] at d
        · left; rw [v] at d; simp [hi,d]
      have hon : ((hi j).testBit i || (D j 0).testBit i) = true := by
        rcases he with he|he <;> simp [he]
      constructor
      · intro h; have hl := ih.1 (by omega); simp [hon,hl]
      · intro h; have hl := ih.2 (by omega); simp [hon,hl]
    · have ho : (lo j).testBit i = true := by
        rcases (show r j = -1 ∨ r j = 1 by omega) with v|v <;>
          rw [v] at d <;> simp [lo,d]
      constructor
      · intro h; have hl := ih.2 (by omega); simp [ho,hl]
      · intro h; have hl := ih.1 (by omega); simp [ho,hl]

theorem maskHit (r : V) (h : ∀ j, -2 ≤ r j ∧ r j ≤ 2)
    (two : ∃ j, r j = 2 ∨ r j = -2) (one : ∃ j, r j = 1 ∨ r j = -1)
    (even : (∑ j, r j) % 2 = 0) :
    M.testBit (code r) = true ∧ ∀ j, (D j (r j)).testBit (code r) = true := by
  obtain ⟨hb,hd⟩ := digitFacts r h
  have hu : full.testBit (code r) = true := by
    rw [full,Nat.shiftLeft_eq,one_mul,Nat.testBit_two_pow_sub_one]
    simp [hb]
  have hhi : (someDigit hi).testBit (code r) = true := by
    obtain ⟨j,hj⟩ := two
    apply someHit hi _ j
    have hh := hd j
    rcases hj with hj|hj <;> rw [hj] at hh <;> simp [hi,hh]
  have hlo : (someDigit lo).testBit (code r) = true := by
    obtain ⟨j,hj⟩ := one
    apply someHit lo _ j
    have hh := hd j
    rcases hj with hj|hj <;> rw [hj] at hh <;> simp [lo,hh]
  have hsum : (J.map r).sum = ∑ j, r j := by
    simp [J,I,Fin.sum_univ_succ,add_assoc]
  have hp := (parityHit r (code r) h hu hd J).1 (by rw [hsum]; exact even)
  refine ⟨?_,hd⟩
  rw [M,Nat.testBit_and,Nat.testBit_and,hhi,hlo,hp]
  rfl


-- Store each canonical form by (first nonzero index, six suffix coefficients).
-- Consecutive differences recover ordinary coefficients; summation by parts
-- gives the form's value by a direct dot product on the positive gaps.
def rawRows : List (ℕ × List ℤ) := [(0, [-1,0,1,0,0,0]),
  (0, [-1,0,1,1,0,0]),
  (0, [-1,0,0,1,0,0]),
  (1, [-1,-1,0,1,0,0]),
  (0, [-1,0,1,1,1,0]),
  (0, [-1,0,0,1,1,0]),
  (1, [-1,-1,0,1,1,0]),
  (0, [-1,0,0,0,1,0]),
  (1, [-1,-1,0,0,1,0]),
  (2, [-1,-1,-1,0,1,0]),
  (0, [-3,-2,-1,0,1,0]),
  (0, [-1,-2,-1,0,1,0]),
  (0, [-1,0,-1,0,1,0]),
  (0, [1,0,-1,0,1,0]),
  (0, [-1,0,1,0,1,0]),
  (0, [-1,0,1,2,1,0]),
  (0, [-1,0,1,1,1,1]),
  (0, [-1,0,0,1,1,1]),
  (1, [-1,-1,0,1,1,1]),
  (0, [-1,0,0,0,1,1]),
  (1, [-1,-1,0,0,1,1]),
  (2, [-1,-1,-1,0,1,1]),
  (0, [-3,-2,-1,0,1,1]),
  (0, [-1,-2,-1,0,1,1]),
  (0, [-1,0,-1,0,1,1]),
  (0, [1,0,-1,0,1,1]),
  (0, [-1,0,1,0,1,1]),
  (0, [-1,0,1,2,1,1]),
  (0, [-1,0,0,0,0,1]),
  (1, [-1,-1,0,0,0,1]),
  (2, [-1,-1,-1,0,0,1]),
  (0, [-3,-2,-1,0,0,1]),
  (0, [-1,-2,-1,0,0,1]),
  (0, [-1,0,-1,0,0,1]),
  (0, [1,0,-1,0,0,1]),
  (0, [-1,0,1,0,0,1]),
  (0, [-1,0,1,2,2,1]),
  (3, [-1,-1,-1,-1,0,1]),
  (0, [-3,-2,-1,-1,0,1]),
  (0, [-1,-2,-1,-1,0,1]),
  (0, [-1,0,-1,-1,0,1]),
  (0, [1,0,-1,-1,0,1]),
  (0, [-1,0,1,1,0,1]),
  (0, [-1,0,1,1,2,1]),
  (0, [-3,-2,-2,-1,0,1]),
  (0, [-1,-2,-2,-1,0,1]),
  (0, [-1,0,0,-1,0,1]),
  (0, [1,0,0,-1,0,1]),
  (0, [-1,0,0,1,0,1]),
  (0, [-1,0,0,1,2,1]),
  (1, [-3,-3,-2,-1,0,1]),
  (1, [-1,-1,-2,-1,0,1]),
  (1, [-1,-1,0,-1,0,1]),
  (1, [1,1,0,-1,0,1]),
  (1, [-1,-1,0,1,0,1]),
  (1, [-1,-1,0,1,2,1])]
def line (x : ℕ) := rawRows[x]?.getD (0,[])
def T (x j : ℕ) : ℤ := (line x).2[j]?.getD 0
def U (x : ℕ) (j : I) := T x j.val - T x (j.val+1)
def basis (d : V) (j : I) : ℤ := ∑ k : I, if k.val ≤ j.val then d k else 0
def value (d : V) (x : ℕ) : ℤ := ∑ j : I, T x j.val * d j
def limit (d : V) (x : ℕ) : ℤ := ∑ j : I, if j.val ≤ (line x).1 then d j else 0
def cost (x : ℕ) (a : ℤ) (j : I) := a * T x j.val - (if j.val ≤ (line x).1 then 1 else 0)
def signs : List ℤ := [-1,1]
def blocked (x y : ℕ) : Bool := signs.any (fun a =>
  signs.any (fun b => J.all (fun k => decide (0 ≤ cost x a k + cost y b k))))
def mixed (x y : ℕ) : Bool :=
  J.any (fun i => decide (U x i = U y i ∧ U x i ≠ 0)) &&
  J.any (fun i => decide (U x i = -U y i ∧ U x i ≠ 0))
-- The packed selector is a hint only. A bad selector never proves an edge
-- impossible: zero still requires a checked static obstruction; a nonzero
-- hint is intersected with the actual common support and guarded by mixed.
def omitBits : ℕ := 0x18218000000000c00040021a038004016880102c0c2a698000000000001461450000000000000a108080080020008000000008000010d3012600000000000000e004a8000000c30a48001848051448000010000000400000000a000000006502480004480000000000000026122000000080312000000000004000100000b00aa201a00000000003203400010000a00030000210018c500000012016002200000014300b0000a000018000086000d0001200028000c00020090088a180002000008480008200000000000000000000000000000000000000000000000000000000000000000000000000000000005040001000000600005101030c1132d900940000000000545000140000000000109245100100000011600624940004000000001005000928a4000000d241340100414140000004000010a40000000144000000400c4900010002c02810104005500000001100000000000002960001100000045100000000000010000c000900008009000014000000440309000009019000000000440000011204004000000000161340440240100440140200000000000000000000000000000000000000000000000000000000000000000000000002200008023440400c0246b00000800000000001101264900000000000a04b0000400308400100c00000002c000a0280000000090000890004900800c00000000000130800000000100c0000000020a228630032402400000000000000002400030c000000000000300000000a0220012800030006000000400002c3000022000000000c430000c00000290210c8000081000000080442000080000000000000000000000000000000000000000000000000000000030000000000000a000000000000000000104004006086000000000000c00000240a00071431400000000000114015c00000000000000000000004000070030030000000a50001804c00000114800460000000000300001000000000000218c30040000140004910040000110004800400001800220000034400800c00000465521800050000111c10010000000401404450030000020064530050050000000000000000000000000000000000000000000000000009000000000000000140040000140005140000000000000a200000000000000000000001201201200000000084004000000000040100000000044045100000000000002c28900000000324000828800000000000000000c0000a100700600400c0001050061000000000000040230070000000000020400000000000000060010000c000000a0060030810870000280040c00800000000090000c20490c000000000000000000000000000000a00000000000c00000000000000030c00000000020028a0000000000002802800000090000080000000000002490000001800000000000000000001800011401400000000000000050000010c00000000000000005000040140010000000000440000180000050063430000000180005123800000000180120012000c200001101444c003000000000000000000000000304000000000280280000000249000000000180000005000000000180000
def hint (x y : ℕ) : ℕ := (omitBits >>> (6 * (x + y*(y-1)/2))) &&& 63
def keys (x y : ℕ) : List I :=
  (J.filter (fun k => decide (U x k ≠ 0 ∧ U y k ≠ 0))).filter
    (fun k => (hint x y).testBit k.val)
def E (x y : ℕ) : ℕ :=
  if hint x y = 0 then (if blocked x y then 0 else M) else if mixed x y then
    A1Box.edge D J (keys x y) M (U x) (U y)
  else M

private theorem shortTable : (List.range 56).all (fun x =>
    J.all (fun j => decide (-1 ≤ U x j ∧ U x j ≤ 1))) = true := by decide

theorem short (x : ℕ) (hx : x < 56) (j : I) : -1 ≤ U x j ∧ U x j ≤ 1 := by
  have h := shortTable
  simp only [List.all_eq_true,decide_eq_true_eq] at h
  exact h x (List.mem_range.mpr hx) j (inJ j)

theorem negCost (d : V) (x : ℕ) (a : ℤ) (ha : a ∈ signs)
    (h : |value d x| < limit d x) : (∑ i, cost x a i * d i) < 0 := by
  have he : (∑ i, cost x a i * d i) = a * value d x - limit d x := by
    unfold value limit
    rw [Finset.mul_sum,← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro i _
    unfold cost
    split <;> ring
  rw [he]
  have h1 := le_abs_self (value d x)
  have h2 := neg_le_abs (value d x)
  simp [signs] at ha
  rcases ha with ha|ha <;> subst a <;> simp only [neg_one_mul, one_mul] <;> omega

theorem live (d : V) (hd : ∀ i, 0 < d i) (x y : ℕ)
    (hx : |value d x| < limit d x) (hy : |value d y| < limit d y) :
    blocked x y = false := by
  by_contra h
  have ht : blocked x y = true := by simpa using h
  simp only [blocked,List.any_eq_true,List.all_eq_true,decide_eq_true_eq] at ht
  obtain ⟨a,ha,b,hb,hg⟩ := ht
  have h0 : 0 ≤ ∑ i, (cost x a i + cost y b i) * d i := by
    apply Finset.sum_nonneg
    intro i _
    exact mul_nonneg (hg i (inJ i)) (hd i).le
  simp only [add_mul,Finset.sum_add_distrib] at h0
  have hn := negCost d x a ha hx
  have hm := negCost d y b hb hy
  omega

def palettes : List (List (List ℕ)) := [[[40,47],[11,41,51],[33,34,53],[37],[6,24,25],[46,49],[28,31],[21,44],[10,17],[19,22],[30,50],[26,36,42],[1,7,23],[4,13,54],[5,45,48],[2,9,14],[8,29],[16,38,39],[3,35,43],[12,20,27],[0,18],[15,32,52,55]],
  [[27,31,32],[34,45],[39,47],[23,25,36],[35,54,55],[29,38],[21,44],[18,22],[1,7,11],[3,8,12,13],[2,9,14],[19,48],[15,42,49,52],[10,20],[5,28],[30,50],[4,33,46],[0,6,24],[41,43,51],[37],[17,26],[16,40,53]],
  [[3,14,21],[45,47,52],[46,51,53],[19,41,44],[9,27],[11,13,17],[15,26,49],[29,31],[28,50],[5,32,34],[37],[16,22],[8,12,42],[0,33,54,55],[4,39],[10,20],[30,36],[2,7,23],[35,38,48],[6],[18,24,25],[1,40,43]],
  [[11,36,42],[39,44,55],[24,25],[1,12,40],[9,27],[16,38,53],[2,7],[21],[17,22],[10,18],[49,50],[3,8,13],[0,5,33,54],[19,47],[20,31],[6,26,32],[14,37,48],[43,46],[15,30,52],[28,41,45],[4,23,35],[29,34,51]],
  [[26,42,44],[10,18],[17,34],[13,48],[29,38],[30,50],[3,9,14],[16,22],[35,36],[28,31],[1,7,11],[23,54],[4,24],[0,5],[6,25,33],[37,43],[2,32,49],[8,12,27],[15,20,51],[19,39,41],[21,46,47],[40,45,52,53,55]],
  [[7,15,45],[0,53],[26,44,55],[16,50],[35,40,48],[33,42,46],[10,17],[1,23],[12,43],[28,38],[4,39],[19,22],[24,31,36],[27,49],[11,13,37],[5,14,25,32],[20,41,54],[2,21],[3,9,34],[18,47,51],[8,29],[6,30,52]],
  [[35,39],[8,53],[20,22],[42,47,52],[29,50],[23,36,54],[10,16],[27,32,55],[19,38,41],[26,49],[0,12,40],[1,24],[43,44,46],[18,31],[13,37,48],[6,30],[3,21],[17,34,45],[2,7,51],[5,25,28],[9,14,15],[4,11,33]],
  [[26,34,51],[14,25,32],[0,40],[11,13,41,45],[21,44],[7],[4,10],[28,43],[5,33],[30,50],[9,15],[1,23],[17,47,52],[19,22,27],[2,46,49],[6,29],[16,24,31],[18,53],[3,35,39,55],[12,36,48],[8,37,42],[20,38,54]],
  [[39,41,50],[10,15,49],[16,38],[11,37],[13,34,45],[12,20,40],[0,32],[1],[5,48],[2,55],[6,33,54],[4],[7,28],[36,42],[19,22,27],[29,31,43],[17,44,52,53],[8,24],[3,21],[9,26,30],[18,46,47],[14,23,25,35,51]],
  [[39,46,53],[40,41,45],[32,34,44,51],[5,11],[8,13],[4,10],[15,49],[16,25,50],[7,42],[22,27,43],[17,52],[6,12],[29,33],[3,9,26],[0,18,24],[30,35],[28,31,55],[2,19,23],[1,20],[37,48],[14,21,54],[36,38,47]],
  [[47,51],[38,40,41],[46,53],[15,32,52],[10,19],[3,11,13],[1,8,12],[2,9,14],[7,27],[24,25,55],[37],[18,22,26],[28,31,36],[4,29],[5,30],[35,43,44],[21,42,50],[0,6,54],[16,39],[20,48],[17,34,45],[23,33,49]],
  [[40,52,53],[9],[11,13,43],[14,21,48],[6,10],[8,54],[2,19],[36,41,44],[30,35],[5,34],[18,24,25,31],[3,26,51],[4,39],[22,27,55],[37,42],[28,32,38],[29,49],[33,46,50],[1,12,20],[16,45,47],[0,17,23],[7,15]],
  [[2,14],[33,34,54],[0],[16,38,39,41],[3,26],[5,11,13],[24,25,45,55],[32,48,51],[27,43,52],[18,22],[10,15,49],[30,50],[21,44],[17,31],[8,37,42],[1,20,40],[4,29],[6,12,35],[36,47],[7,28],[19,23],[9,46,53]],
  [[41,50,51],[12,25,40],[10,13,24],[15,34,45],[37],[7,33],[3,55],[1],[11,16,39],[6,54],[0,49],[2,9,14],[8,29],[4,23],[20,22,27],[19,47,48],[18,38,46,53],[30,43,52],[5,28,32],[21,44],[17,31,35],[26,36,42]],
  [[12,43],[9,14,54],[37,42],[27,38,49],[7,11,48],[22,24,25,55],[16,50,53],[4,32],[36,40],[2,26],[15,39,46,51],[0,18],[30,47,52],[5,10],[20,44],[17,23,31],[1,19],[3,21],[6,35],[8,13],[29,33,34],[28,41,45]],
  [[35,41,51],[34,44,45],[6,39],[18,38,46],[11,13,33],[8,27,32],[9],[22,23,25,49],[28,47,50],[36,37],[40,42,53],[4,52,54],[14,15,55],[30,43],[3,20],[5,26],[2,7],[0,17],[24,29,31],[1,19],[10,12,16],[21,48]],
  [[39,41,50],[15,26],[2,46],[27,38,47,52],[1],[14,21],[9,45],[23,25,49,51],[37],[3,43],[7,11,42],[12,20],[19,22],[5,10],[4,28],[17,32,34],[13,30,55],[0,18,40],[16,31,33],[36,44,48,53],[6,35,54],[8,24,29]],
  [[3],[1],[15,40,45],[21,52],[7,11,42],[9,14,54],[17,35,44],[20,48],[36,37],[2,43],[8,10,12,13],[19,23,38],[22,24,25,55],[0,18],[27,39,41],[16,47],[5,30],[6,34],[46,51,53],[28,32,50],[26,31,49],[4,29,33]],
  [[27,35,43],[20,40,41],[2],[17,22],[18,44],[37,49],[3,9],[21,46,47],[26,36,42],[5,14],[29,33,34],[1,8],[16,38,53],[28,31,32],[0,6],[30,52],[4,12,13],[10,19,23],[15,54],[24,25,39,55],[48,50,51],[7,11,45]],
  [[6,10],[26,55],[22,36],[0,15,40],[18,31],[12,20],[11,19,39],[23,43,50],[4,33],[3,13],[27,44,49],[42,46,53],[29,34,51],[1,7],[16,38],[8,24,52],[5,30],[25,28,32],[9,37,48],[17,41,45],[2,14,21],[35,47,54]],
  [[5,10],[11,17],[14,36,41],[27,35,50],[13,46,47],[7,45],[19,38,48],[15,34,43],[0],[16,22],[28,31,49],[4,32],[1,55],[12,25,39,40],[9,30,53],[26,44],[8,37,54],[2,23,51],[6,29,33],[3,20],[18,24,52],[21,42]],
  [[12,13],[24,55],[44,49],[5,10],[29,51,53],[34,38,43],[9],[11,16,25,45],[8,42],[23,31,35,54],[6,48],[21,27,50],[36,37],[0,3,33],[4,39,46],[30,47,52],[1,20,40],[15,28,32],[17,22,26],[2,19],[14,18,41],[7]],
  [[11,13,48],[15,43],[38,55],[8,10],[24,29,31],[6,12],[23,42,44],[33,34,54],[9,53],[1,49],[16,39,41,51],[20,22,27],[7,47],[36,37],[26,30,50],[3,21,52],[25,28,45],[5,14],[2,19],[18,35,40],[4,46],[0,17,32]],
  [[15,32,42],[21,50,52],[1,11],[13,27,41],[5,34,45],[17,35],[4,39],[9],[44,46,49],[25,28,31],[7,47],[19,38,48],[29,51,53],[20,33,54],[12,40,43],[6,26,30],[2],[16,22,23],[14,37,55],[10,36],[0,18,24],[3,8]],
  [[18,31],[27,44],[20,48,50],[15,40],[3],[1,24],[23,35,54],[6,34,51],[11,13,43],[4,33],[10,26,55],[12,32,42],[29,49],[22,36],[16,25,39],[8,52,53],[0,17],[9,14,37],[5,30],[2,21,46],[19,38,41],[7,28,45,47]],
  [[44,46,53],[19,31,32],[47,52],[13,20],[3],[36,41,51],[1,22,49],[2],[26,40,50],[9,37],[6,12,42],[5,11,48],[21,27],[4,23,28],[10,14,18],[30,43],[16,25,33,38],[7,35],[8,24,29],[15,54],[0,39,55],[17,34,45]],
  [[19,39,41],[0,24],[6,32],[5,10,14],[22,36],[12,35],[13,55],[1,20,40],[18,25,50,51],[17,38,52],[15,26,42],[2,46],[30,43,44],[27,37],[16,33,34],[3,11,45],[7,28,47],[9],[8,29,53],[31,49],[21,48],[4,23,54]],
  [[5,32],[13,14,52],[20,50],[6,34,51],[4,42],[15,55],[16,41],[8,10,24],[2,21,46],[19,39,48],[27,38,49],[18,40,53],[29,33],[22,43],[9,37,54],[1,12],[23,25,28],[11,36],[26,30,44],[0,3],[7,45,47],[17,31,35]],
  [[47,52],[36,40,44],[26,38,42],[12,35,48],[17,39],[37,55],[8,53],[29,31,49],[2,24],[1,14],[5,32,33],[20,50,54],[0,18],[3,21],[19,41],[22,27],[4,13,46],[6,34,51],[9,30],[11,16,25,45],[10,15,43],[7,23,28]],
  [[10,15],[11,39,41],[21,48],[38,55],[9,46],[5,26],[17,31,35],[18,51,53],[6,52,54],[22,24,36],[4,12,32],[2],[30,43,50],[1,14],[7,37,42],[23,25,28],[8,29],[3,13,20],[16,33,34],[19,27,44],[0,49],[40,45,47]],
  [[3,35,43],[8,10],[15,42],[2],[12,13,27],[23,31,49],[16,41,44,51],[1,40],[7,28],[48,50],[9,14],[37,55],[5,26,30],[20,22],[21,47,52],[4,54],[19,38,39],[18,46,53],[0,17,32],[6,29,33,34],[11,25,45],[24,36]],
  [[22,55],[8,52],[10,15],[26,36,42],[16,39,44],[4,13],[11,33,53],[3,24],[41,51],[18,40,50],[1,14],[7,37,48],[29,38,49],[0,5,32],[27,35,43],[17,34,45],[21,46,47],[9,30],[2,19],[23,25,28],[20,31,54],[6,12]],
  [[3,26],[19,39,41],[1,40],[7],[11,25,49],[8],[16,34,45,53],[0,17,32],[14,15,54],[6,10,24],[21,47,52],[2,46],[27,37],[18,44,51],[20,31,48],[23,38,42],[9],[30,35,36,50],[12,13,55],[4,29,33],[5,28],[22,43]],
  [[0,33,54],[47,52],[41,44,51],[35,38,39,53],[37,42],[15,49],[4,32],[5,10],[9,27],[26,30,50],[8,24],[29,31,43],[3,14,21],[7,11],[6,48],[23,28,36],[17,34,45],[1,20,22],[16,25,40],[18,46],[2,19],[12,13,55]],
  [[31,49],[27,44],[24,38,48],[18,51],[19,22],[15,43],[5,34,45],[17,35],[36,41],[50,54],[7,10,23],[12,25,32],[4,29],[9,26,30],[2,46],[3,11,13],[0,6],[8,37,42],[16,33,53],[28,39,55],[1,20,40],[14,21,47,52]],
  [[11,13,48],[2,46],[23,25,31,33],[1],[24,39,55],[18,51,53],[21,50,52],[8,10],[7,35],[9,27],[20,22],[36,37,54],[15,19,32],[34,45,49],[28,44],[14,17,47],[0,3],[16,38,41],[5,26,30],[4,42],[12,40,43],[6,29]],
  [[13,47,52],[10,16],[42,44],[22,26],[20,50],[12,35],[14,25,36,51],[4,32],[0,24],[29,31,55],[27,38,43],[1],[3,8],[2,21],[23,28,49],[7,11,37],[18,46,53],[5,40,48],[19,39,41],[9,15,30],[17,34,45],[6,33,54]],
  [[5,10],[6,52],[11,15,49],[21,48],[2],[27,31,32,55],[3],[13,43,47],[17,44,45],[19,22],[26,30,50],[23,36,54],[9,40,53],[8,37,42],[0,33],[7,35],[1,12,20],[14,28,41],[18,51],[4,46],[16,34,39],[24,25,29,38]],
  [[24,46,47],[44,51,53],[21,50,52],[26,30],[3,33,34],[0,5],[6],[36,38,48],[9,40],[16,41,45],[31,49],[12,25,55],[17,35],[10,15],[27,43],[2,14,32],[7,11,37,42],[8,29],[13,20,54],[1,19,23],[4,28,39],[18,22]],
  [[0],[10,12,13],[35,44],[22,26,36],[11,42,45],[19,38,48],[9,15,30],[8,52,53],[16,31,34],[5,28],[4,33],[43,46,50],[2,7],[18,40,41],[17,39,47],[27,37,55],[20,54],[1,23],[3,21],[14,49,51],[24,25,32],[6,29]],
  [[34,40,45],[17,35],[39,41,51],[21,27],[30,52],[28,38,55],[29,31,49],[19,47],[36,37,42],[10,23,25],[4,11,13],[20,22],[18,46],[1,43],[0,5,48],[6,26],[2,7],[3,8,12],[9,14,54],[24,50],[16,44,53],[15,32,33]],
  [[19,23],[40,41,45],[4,32],[5,11,13],[10,15],[46,51,53],[16,38,39],[14,36,48],[25,31,33],[37,42],[1,12,20],[21,27],[22,24,55],[28,47,50],[3,9],[0,18],[8,29],[2,7],[17,26],[6,35,54],[30,43,44,52],[34,49]],
  [[32,34],[45,47],[37,42,55],[11,16],[38,39,40,41],[23,25,51],[26,30,36],[22,24],[33,44,54],[29,31,49],[0,6],[21,27,50],[9,14,15],[18,46],[10,12,43],[5,48],[4,28],[7,35],[17,52,53],[2,19],[3,8,13],[1,20]],
  [[38,39,48],[7,11],[10,14,55],[35,43],[19,47],[31,54],[8,12,13],[3,45],[21,42,44],[23,25],[1,49],[27,37],[2,46],[20,22],[17,32,34,50],[4,29,33],[16,51,53],[6,30,52],[0,18,24],[28,36,41],[9,15,40],[5,26]],
  [[9,54],[22,27,43],[23,35,38],[14,21],[7,37,48],[36,42],[25,32,51],[6,10],[40,41,45],[1,46],[3,20],[8,24,29],[5,33,34],[15,26,30],[0,17],[11,16],[28,31,49],[12,13,55],[4,39],[18,44,53],[47,50,52],[2,19]],
  [[16,34,51],[22,23,25],[10,11,13,36],[43,46],[6,48],[9,15,40],[29,49],[28,55],[14,32,52],[1,8,24],[41,45],[21,26,50],[4,12,54],[35,38],[7,37],[18,44,53],[31,42],[5,30],[0,17],[27,39,47],[2,19],[3,20,33]],
  [[10,15],[22,26],[39,46,53],[3,13,55],[40,47,52],[1,7],[2,49],[9,37],[0,18,24],[14,36],[6,29],[20,38,48],[19,23,31],[21,42],[32,34,43],[8,12,27],[16,25,51],[4,33,54],[11,17],[5,28],[41,44,45],[30,35,50]],
  [[5,26],[12,13,55],[3,20],[36,48,50],[4,28],[18,22,24],[16,41,45],[6,35],[0,33],[27,31,32],[14,54],[17,39,47],[9,15,40],[1,8],[23,25,49],[2,19],[29,51,53],[7,10,11],[21,52],[37,42],[34,38,46],[30,43,44]],
  [[16,41,45],[25,33,55],[8,10,12],[1,19,23],[5,11,13],[6,52],[17,22,26],[4,24,29],[9,14,15],[0,18],[38,46,53],[7,37],[40,47],[28,31],[2,21],[32,42],[20,27],[35,36,54],[48,50],[3,43],[30,44,49],[34,39,51]],
  [[36,41],[7,11,37],[42,47,52],[9,14],[24,29,31],[32,55],[3,8],[1,19],[30,49,50],[22,27],[5,45],[2,21,46],[0,6,33],[12,20],[17,34,39],[38,54],[16,25,51],[13,26],[18,40,53],[35,44,48],[10,15,43],[4,23,28]],
  [[11,16,45],[36,47],[10,12,43],[19,41],[0,5],[35,40,48],[33,42,46],[23,28,44],[17,34,50],[4,29],[15,49],[9,37],[2,14,21],[18,51,53],[6,30,52],[3,8,13],[27,39],[26,31,32],[38,55],[22,24,25],[1,7],[20,54]],
  [[0,32],[19,39,41],[33,34],[11,16,25],[48],[2,9],[18,46,53],[22,23,49],[4,29],[6,10,24],[5,28],[14,15,54],[1,8,12],[3,13,20],[43,44,51],[21,47,52],[7,37,42],[27,31],[30,50],[17,35,38],[40,45,55],[26,36]],
  [[29,34],[8,10,24],[1,19],[4,12,13],[2,32],[22,23,25],[14,55],[18,40,53],[0,6,33],[3,21,52],[36,48,50],[16,41,51],[38,42],[7,37],[11,17,45],[9,46],[5,26,30],[35,43],[15,54],[27,31,49],[28,39,47],[20,44]],
  [[18,40,41],[14,35],[2,49],[11,13,26,45],[0,23],[7,37],[5,33,54],[25,28,44],[9,46,53],[16,31,34],[4,39],[3,21],[20,22],[17,47],[1,8],[19,32,50],[6,30],[15,42],[29,51],[10,12,27,43],[24,36,48],[38,52,55]],
  [[25,45,50],[38,46,53],[14,35],[1,20,22],[34,39,51],[13,26],[21,27,47],[3,33,55],[23,36,54],[0],[5,30],[37,49],[15,43,52],[2,9],[4,42],[7,28],[6,12],[8,24,29],[17,32,44],[18,40,41],[10,11,16],[19,31,48]],
  [[44,52,53],[7,11,48],[32,34],[5,33],[29,50],[36,37],[4,10,23],[12,13,54],[39,47],[18,40,41],[15,45,55],[9,26],[2,14,21],[6,30],[20,22],[16,25,51],[27,35,43],[38,42,46],[28,31,49],[0,17],[1,19],[3,8,24]],
  [[27,35],[29,34,51],[46,50,53],[26,42],[9,15],[12,13,55],[16,22,25],[19,32,38],[40,41],[17,44,45],[4,11],[7,10,23],[36,37,48],[0,18],[30,43],[5,33],[1,20],[2,14,21],[6,52],[28,39,47],[3,8,24],[31,49,54]],
  [[17,22,26],[10,23,25],[30,35],[8,52],[39,44,48],[11,36],[31,32,42],[13,54],[3,21],[0,6,24],[14,15,55],[34,38,43],[29,49,50],[2,19],[5,28],[1,12,20],[16,41,51],[18,40,53],[27,33,45],[7,47],[9,37],[4,46]],
  [[5,32,34],[1,43],[2,14,49],[6,52],[17,39],[18,50,51,53],[38,42],[7,28],[8,24,29],[9,26,30],[16,41,45],[21,46,47],[3,12,20],[0,40],[4,23],[15,19],[25,33,55],[22,27],[31,35,54],[36,37],[10,11,13],[44,48]],
  [[43],[12,13,20],[14,48],[6,29,34],[16,50,51,53],[17,22],[3,11,45],[7,23],[25,33,44],[1,49],[2,32],[27,31,35,55],[19,39,41],[26,40],[24,38,52],[0,18],[36,37,42],[8,10],[9,15,30],[21,46,47],[4,28],[5,54]],
  [[28,45,47],[30,50],[10,14],[19,31,32],[7,42],[3,35],[6,26],[4,39],[0,5],[2,9],[21,48],[27,37,49],[18,40,41],[11,13],[34,46,51],[1,12,20],[15,43],[16,25,38],[17,22,23],[8,52,53],[24,29,36],[33,44,54,55]],
  [[7,23],[36,37,42],[0],[16,31],[25,32,50,51],[33,44,54],[14],[22,26,49],[38,43,52],[19,27,47],[4],[3,35,55],[18,46,53],[34,40,45],[8,10],[12,13,20,48],[2,21],[1,11],[9,15,30],[5,28],[6,24,29],[17,39,41]],
  [[11,13],[8,24],[9,34,40],[21,47,50],[31,42],[35,44],[6,12],[22,55],[7,37],[0,17,32],[20,38,48],[10,23,25],[1,49],[5,30],[18,46,53],[4,29,33],[27,52],[14,36,54],[2,19],[16,39,41,51],[15,28,43],[3,26,45]],
  [[10,11,13],[14,35],[38,43],[8,52],[1,40],[0,33],[15,42],[21,47,50],[9],[24,25,39],[36,37],[6,34,54],[4,29],[5,30],[22,27,55],[2,19,32],[17,26,31],[3,23,49],[16,41,51],[18,44,46,53],[12,20,48],[7,28,45]],
  [[16,41,51],[5,32,34],[12,25,39],[13,26,48],[7,35],[18,46,53],[0,24],[44,54],[20,33],[9,37],[6,30],[2,14,21],[11,17,45],[1,8],[4,23,28],[3,43],[29,31],[22,49],[36,40,50],[38,47,52],[10,19,27],[15,42,55]],
  [[20,40],[18,41,50,51],[10,11,13],[15,28,32],[8,12],[9,14,54],[6,34],[21,42,46],[17,31,35],[25,39,55],[43,44,52],[5,26,30],[1,7],[22,36],[0,48],[16,45,53],[2],[19,23,38],[4,24,29],[3,33],[27,47],[37,49]],
  [[26,42,50],[16,22],[20,31,48],[14,25,32,51],[36,44,54],[4,24],[5,33],[0,23],[3,21],[2,9],[13,27,55],[1,40],[38,39,47],[7,11,37],[28,49],[19,41],[17,35],[10,12,43],[8,29],[6,30,52],[18,46,53],[15,34,45]],
  [[22,24],[19,27,38],[31,33,34],[25,32,44],[30,43,52],[10,12,13],[8,42],[15,26,49],[2,21],[0,5,48],[3,20],[40,41],[37,55],[23,35,50],[1,7],[36,51],[6,29],[9,14,54],[4,28],[18,46,53],[17,39,47],[11,16,45]],
  [[27,38],[3,43],[5,10,11,13],[19,48],[32,34],[7,37,42],[0,6],[9,30],[1,20,40],[18,41,51],[22,24,36],[4,33,54],[16,39,53],[15,26],[2,14],[17,45],[8,29],[44,47,52],[12,25,55],[21,46,50],[23,35],[28,31,49]]]

-- An actual closed equality, not an additional assumption on the theorem.
private theorem computed :
    palettes.foldr (fun p a => SparsePalette.mask 56 22 M E p &&& a) M = 0 := by
  decide +kernel


abbrev Rows := ℕ → ℕ → I → V

def Witness (x y : ℕ) (k : I) (w : V) : Prop :=
  ∃ (a b : ℤ) (g : V),
    (-1 ≤ a ∧ a ≤ 1) ∧ (-1 ≤ b ∧ b ≤ 1) ∧
    (a ≠ 0 ∨ b ≠ 0 ∨ ∃ j, g j ≠ 0) ∧ g k = 0 ∧
    (∀ j, -1 ≤ g j ∧ g j ≤ 1) ∧ ∀ j, w j = a * U x j + b * U y j + g j

structure Pair (S : Finset ℕ) where
  x : ℕ
  y : ℕ
  hx : x ∈ S
  hy : y ∈ S
  ne : x ≠ y
  mix : mixed x y = true

theorem selectedBound (S : Finset ℕ) (d B : V) (W : Rows)
    (hd : ∀ i, 0 < d i) (odd : ∀ i, B i % 2 = 1)
    (free : ∀ t : V, (∀ j, -1 ≤ t j ∧ t j ≤ 1) →
      (∑ j, t j) % 2 = 0 → (∑ j, t j * B j) = 0 → ∀ j, t j = 0)
    (range : ∀ x ∈ S, x < 56)
    (valok : ∀ x ∈ S, |value d x| < limit d x)
    (chosen : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → ∀ k, Witness x y k (W x y k))
    (orth : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → ∀ k, (∑ j, W x y k j * B j) = 0)
    (rank : ∃ z : I → ℚ, ∀ x ∈ S, ∀ y ∈ S, x ≠ y → ∀ k,
      ∃ c : ℚ, ∀ j, (W x y k j : ℚ) = c * z j) :
    S.card ≤ 22 := by
  classical
  let u (p : Pair S) := U p.x
  let v (p : Pair S) := U p.y
  let w (p : Pair S) := W p.x p.y
  have sm (p : Pair S) (j : I) :
      (-1 ≤ u p j ∧ u p j ≤ 1) ∧ (-1 ≤ v p j ∧ v p j ≤ 1) :=
    ⟨short _ (range _ p.hx) j, short _ (range _ p.hy) j⟩
  have cross (p : Pair S) :
      ∃ i j, u p i = v p i ∧ u p i ≠ 0 ∧ u p j = -v p j ∧ u p j ≠ 0 := by
    have e := p.mix
    simp only [mixed,Bool.and_eq_true,List.any_eq_true,decide_eq_true_eq] at e
    obtain ⟨⟨i,_,ea,na⟩,j,_,eb,nb⟩ := e
    exact ⟨i,j,ea,na,eb,nb⟩
  have zrow (p : Pair S) (k : I) : (∑ j, w p k j * B j) = 0 :=
    orth p.x p.hx p.y p.hy p.ne k
  have data (p : Pair S) (k : I) :
      ∃ (a b : ℤ) (g : V),
        (-1 ≤ a ∧ a ≤ 1) ∧ (-1 ≤ b ∧ b ≤ 1) ∧ (a ≠ 0 ∨ b ≠ 0) ∧
        g k = 0 ∧ (∀ j, -1 ≤ g j ∧ g j ≤ 1) ∧
        ∀ j, w p k j = a*u p j + b*v p j + g j := by
    obtain ⟨a,b,g,ha,hb,hne,hg,bd,eq⟩ := chosen p.x p.hx p.y p.hy p.ne k
    refine ⟨a,b,g,ha,hb,?_,hg,bd,eq⟩
    by_contra h
    push Not at h
    have eg : w p k = g := by
      funext j
      change W p.x p.y k j = g j
      rw [eq j,h.1,h.2]
      simp
    have hg0 := zrow p k
    rw [eg] at hg0
    have zero := free g bd (mccParity g B odd hg0) hg0
    rcases hne with na|nb|⟨j,nj⟩
    · exact na h.1
    · exact nb h.2
    · exact nj (zero j)
  obtain ⟨z,hz⟩ := rank
  have proportional (p : Pair S) (k : I) (q : Pair S) (l : I) (i j : I) :
      w p k i * w q l j = w p k j * w q l i := by
    obtain ⟨a,ha⟩ := hz p.x p.hx p.y p.hy p.ne k
    obtain ⟨b,hb⟩ := hz q.x q.hx q.y q.hy q.ne l
    have he : (w p k i : ℚ) * (w q l j : ℚ) = (w p k j : ℚ) * (w q l i : ℚ) := by
      dsimp only [w]
      rw [ha i,ha j,hb i,hb j]
      ring
    exact_mod_cast he
  have get : ∃ r : V, M.testBit (code r) = true ∧
      (∀ j, (D j (r j)).testBit (code r) = true) ∧
      ∀ (p : Pair S) k, u p k ≠ 0 → v p k ≠ 0 → w p k = r ∨ w p k = -r := by
    by_cases h : Nonempty (Pair S)
    · letI : Nonempty (Pair S) := h
      obtain ⟨r,hr,ht,ho,hpar,_,hsame⟩ :=
        mixedCubeCollapse (n := 6) (P := Pair S) B u v w odd free sm cross
          (fun p k _ _ => data p k) (fun p k _ _ => zrow p k)
          (fun p k q l _ _ _ _ => proportional p k q l)
      have hits := maskHit r hr ht ho hpar
      exact ⟨r,hits.1,hits.2,hsame⟩
    · let r : V := fun j => if j.val = 0 then 2 else if j.val ≤ 2 then 1 else 0
      have hits := maskHit r (by unfold r; decide) (by unfold r; decide) (by unfold r; decide) (by unfold r; decide)
      exact ⟨r,hits.1,hits.2,fun p => (h ⟨p⟩).elim⟩
  obtain ⟨r,hM,hD,same⟩ := get
  refine SparsePalette.bound 56 22 M (code r) E palettes S range hM ?_ computed
  intro x hx y hy ne
  have hb : blocked x y ≠ true := by
    rw [live d hd x y (valok x hx) (valok y hy)]
    decide
  by_cases ht : hint x y = 0
  · rw [E, if_pos ht, if_neg hb]
    exact hM
  rw [E, if_neg ht]
  by_cases hm : mixed x y = true
  · rw [if_pos hm]
    let p : Pair S := ⟨x,y,hx,hy,ne,hm⟩
    apply A1Box.covered (U x) (U y) r M (code r) D J (keys x y) hM hD
    intro k hk
    have hxk : k ∈ J.filter (fun k => decide (U x k ≠ 0 ∧ U y k ≠ 0)) :=
      (List.mem_filter.mp hk).1
    have hxy : U x k ≠ 0 ∧ U y k ≠ 0 := of_decide_eq_true (List.mem_filter.mp hxk).2
    obtain ⟨a,b,g,ha,hb',hn,hg,bd,eq⟩ := data p k
    refine ⟨a,b,g,ha,hb',hn,hg,bd,?_⟩
    rcases same p k hxy.1 hxy.2 with h|h
    · left
      intro j
      exact (eq j).symm.trans (congrFun h j)
    · right
      intro j
      exact (eq j).symm.trans (congrFun h j)
  · rw [if_neg hm]
    exact hM


def baseSet (d : V) : Finset ℤ := Finset.univ.image (basis d)
def labels (O : Finset ℤ) (d : V) (f : ℤ → ℕ) : Finset ℕ := (O \ baseSet d).image f

theorem actual (O : Finset ℤ) (d : V) (f : ℤ → ℕ) (W : Rows)
    (hsub : baseSet d ⊆ O)
    (hd : ∀ i, 0 < d i) (ho : ∀ x ∈ O, 0 < x ∧ x % 2 = 1)
    (free : ∀ t : V, (∀ j, -1 ≤ t j ∧ t j ≤ 1) →
      (∑ j, t j) % 2 = 0 → (∑ j, t j * basis d j) = 0 → ∀ j, t j = 0)
    (hsel : ∀ x ∈ O \ baseSet d, f x < 56 ∧ x = |value d (f x)| ∧ x < limit d (f x))
    (chosen : ∀ x ∈ labels O d f, ∀ y ∈ labels O d f, x ≠ y → ∀ k, Witness x y k (W x y k))
    (orth : ∀ x ∈ labels O d f, ∀ y ∈ labels O d f, x ≠ y → ∀ k,
      (∑ j, W x y k j * basis d j) = 0)
    (rank : ∃ z : I → ℚ, ∀ x ∈ labels O d f, ∀ y ∈ labels O d f, x ≠ y → ∀ k,
      ∃ c : ℚ, ∀ j, (W x y k j : ℚ) = c * z j) :
    O.card ≤ 28 := by
  have odd (j : I) : basis d j % 2 = 1 := by
    have h : basis d j ∈ baseSet d := Finset.mem_image.mpr ⟨j,Finset.mem_univ _,rfl⟩
    exact (ho _ (hsub h)).2
  have range (x : ℕ) (hx : x ∈ labels O d f) : x < 56 := by
    obtain ⟨y,hy,rfl⟩ := Finset.mem_image.mp hx
    exact (hsel y hy).1
  have valok (x : ℕ) (hx : x ∈ labels O d f) : |value d x| < limit d x := by
    obtain ⟨y,hy,rfl⟩ := Finset.mem_image.mp hx
    rw [← (hsel y hy).2.1]
    exact (hsel y hy).2.2
  have hs := selectedBound (labels O d f) d (basis d) W hd odd free range valok chosen orth rank
  have hc : (labels O d f).card = (O \ baseSet d).card := by
    unfold labels
    apply Finset.card_image_iff.mpr
    intro x hx y hy eq
    exact (hsel x hx).2.1.trans ((congrArg (fun i => |value d i|) eq).trans (hsel y hy).2.1.symm)
  have hdiff : (O \ baseSet d).card = O.card - (baseSet d).card := Finset.card_sdiff_of_subset hsub
  have hbase : (baseSet d).card ≤ 6 := by
    calc
      (baseSet d).card ≤ (Finset.univ : Finset I).card := Finset.card_image_le
      _ = 6 := by simp [I]
  omega

-- 6 trits -> a checked 6-bit tag: 0..55 gives the exact form,
-- 56 an even coordinate sum, 57 the wrong orientation,
-- 58..63 a pivot at which one signed suffix majorizes the local limit.
def cWord : ℕ := 0x38ef8eb8eb8ef8eb8eb8f78eb8eb8ef8eb8eb8ef8eb8eb8f38eb8eb8ef8eb8eb8ef8eb8eb8f38eb8938ef8eb8eb8ef8eb8eb8f78eb8af8ef8eb8c78df8eb8eb8f38eb8eb8ef8eb8eb8ef8eb8eb8f38eb86f8ef8eb8eb8ef8eb8eb8ff8eb8438ef8eb84784b8eb8eb8f38eb86b8ef8eb84f85386786385785f85b8ef8eb8eb8ef8eb8eb8f78eb8ab8ef8eb8c38db8eb8eb8f38eb88f8ef8eb87387788b88787b88387f8d78bf8bb8d38a78a389789f89b8cf8b78b38cb8eb8eb8f38eb8eb8ef8eb8eb8ef8eb8eb8f38eb83f8ef8eb8eb8ef8eb8eb8fb8eb8138ef8eb81781b8eb8eb8f38eb83b8ef8eb81f82383783382782f82b8ef8eb8eb8ef8eb8eb8f78eb8078ef8eb80b80f8eb8eb8f38eb8038ef8eb8e78e78e78e78e78e78e78e78e78e78e78e78e78e78e78e78e78e78e78e78e78e78e78e78e78e78e78e78e78e78e78e78e78e78e78e78e78e78e78e78e78e78e78e78e78e78e78e78e78e78e78e78e78e78e78e78e78e78e78e78e78e78e78e78e78e78e78e78e78e78e78e78e78e78e78e78e78e78e78e78e78e78e78e78e78e78e78e78e78e78e78e78e78e78e78e78e78e78e78e78e78e78e78e78e78e78e78e78e78e78e78e78e78e78e78e78e78e78e78e78e78e78e78e78e78e78e78e78e78e78e78e78e78e78e78e78e78e78e78e78e78e78e78e78e78e78e78e78e78e78e78e78e78e78e78e78e78e78e78e78e78e78e78e78e78e78e78e78e78e78e78e78e78e78e78e78e78e78e78e78e78e78
def cTag (v : V) : ℕ :=
  (cWord >>> (6*((v 0+1).toNat + 3*(v 1+1).toNat + 9*(v 2+1).toNat +
    27*(v 3+1).toNat + 81*(v 4+1).toNat + 243*(v 5+1).toNat))) % 64
def cPivot (n : ℕ) : I :=
  ⟨(if n<56 then (line n).1 else n-58) % 6, Nat.mod_lt _ (by decide)⟩
def cTail (v : V) (j : I) : ℤ := ∑ k : I, if j.val ≤ k.val then v k else 0
def cBase (p j : I) : ℤ := if j.val ≤ p.val then 1 else 0
def cCheck (v : V) : Bool :=
  if cTag v < 56 then
    decide (v (cPivot (cTag v)) ≠ 0 ∧ (cPivot (cTag v)).val = (line (cTag v)).1 ∧
       ∀ j : I, U (cTag v) j = v j ∧ cTail v j = T (cTag v) j.val)
  else if cTag v = 56 then decide ((∑ j, v j) % 2 ≠ 1)
  else if cTag v = 57 then decide (¬∃ p : I, v p = 1 ∧ ∀ j : I, p.val < j.val → v j = 0)
  else
    decide (v (cPivot (cTag v)) ≠ 0 ∧
      ((∀ j, cBase (cPivot (cTag v)) j ≤ cTail v j) ∨
       (∀ j, cBase (cPivot (cTag v)) j ≤ - cTail v j)))

def cVec (a b c d e f : ℤ) (j : I) : ℤ :=
  if j.val = 0 then a else if j.val = 1 then b else if j.val = 2 then c else
  if j.val = 3 then d else if j.val = 4 then e else f
def cTri : List ℤ := [-1,0,1]
def cTest (a b : ℤ) : Bool :=
  cTri.all (fun c => cTri.all (fun d => cTri.all (fun e => cTri.all (fun f =>
    cCheck (cVec a b c d e f)))))
private theorem cTest00 : cTest (-1) (-1) = true := by decide
private theorem cTest01 : cTest (-1) (0) = true := by decide
private theorem cTest02 : cTest (-1) (1) = true := by decide
private theorem cTest10 : cTest (0) (-1) = true := by decide
private theorem cTest11 : cTest (0) (0) = true := by decide
private theorem cTest12 : cTest (0) (1) = true := by decide
private theorem cTest20 : cTest (1) (-1) = true := by decide
private theorem cTest21 : cTest (1) (0) = true := by decide
private theorem cTest22 : cTest (1) (1) = true := by decide
private theorem cTestAll (a b : ℤ) (ha : a ∈ cTri) (hb : b ∈ cTri) : cTest a b = true := by
  simp only [cTri, List.mem_cons, List.not_mem_nil, or_false] at ha hb
  rcases ha with ha|ha|ha <;> rcases hb with hb|hb|hb <;> subst a <;> subst b
  · exact cTest00
  · exact cTest01
  · exact cTest02
  · exact cTest10
  · exact cTest11
  · exact cTest12
  · exact cTest20
  · exact cTest21
  · exact cTest22

theorem cCorrect (v : V) (h : ∀ i, -1 ≤ v i ∧ v i ≤ 1) : cCheck v = true := by
  have ht (i : I) : v i ∈ cTri := by
    have hi := h i
    simp [cTri]
    omega
  have hs := cTestAll (v 0) (v 1) (ht 0) (ht 1)
  simp only [cTest,List.all_eq_true] at hs
  have he : cVec (v 0) (v 1) (v 2) (v 3) (v 4) (v 5) = v := by
    funext i
    fin_cases i <;> rfl
  have hx := hs (v 2) (ht 2) (v 3) (ht 3) (v 4) (ht 4) (v 5) (ht 5)
  rwa [he] at hx

theorem cDot (v d : V) : (∑ j, v j * basis d j) = ∑ j, cTail v j * d j := by
  unfold basis cTail
  simp only [Finset.mul_sum,Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  split <;> simp

theorem cEncode (d v : V) (hd : ∀ j, 0 < d j)
    (h : ∀ i, -1 ≤ v i ∧ v i ≤ 1) (hodd : (∑ j, v j) % 2 = 1)
    (hor : ∃ p : I, v p = 1 ∧ ∀ j : I, p.val < j.val → v j = 0)
    (hsmall : ∀ i, v i ≠ 0 → |∑ j, v j * basis d j| < basis d i) :
    cTag v < 56 ∧ U (cTag v) = v ∧ (∑ j, v j * basis d j) = value d (cTag v) ∧
      |∑ j, v j * basis d j| < limit d (cTag v) := by
  have ht := cCorrect v h
  by_cases hn : cTag v < 56
  · rw [cCheck, if_pos hn] at ht
    obtain ⟨hp,he,hv⟩ := of_decide_eq_true ht
    refine ⟨hn,funext (fun j => (hv j).1),?_,?_⟩
    · rw [cDot]
      unfold value
      apply Finset.sum_congr rfl
      intro j _
      rw [(hv j).2]
    · have hr := hsmall _ hp
      unfold basis at hr
      rw [he] at hr
      exact hr
  · have hn1 : cTag v ≠ 56 := by
      intro e
      rw [cCheck, if_neg hn,if_pos e] at ht
      exact of_decide_eq_true ht hodd
    have hn2 : cTag v ≠ 57 := by
      intro e
      rw [cCheck,if_neg hn,if_neg hn1,if_pos e] at ht
      exact of_decide_eq_true ht hor
    rw [cCheck,if_neg hn,if_neg hn1,if_neg hn2] at ht
    obtain ⟨hp,hm⟩ := of_decide_eq_true ht
    have hr := hsmall _ hp
    rw [cDot] at hr
    exfalso
    apply (not_le.mpr hr)
    unfold basis
    rcases hm with hm|hm
    · refine le_trans ?_ (le_abs_self _)
      apply Finset.sum_le_sum
      intro j _
      simpa only [cBase,ite_mul,one_mul,zero_mul] using
        mul_le_mul_of_nonneg_right (hm j) (hd j).le
    · refine le_trans ?_ (neg_le_abs _)
      rw [← Finset.sum_neg_distrib]
      apply Finset.sum_le_sum
      intro j _
      simpa only [cBase,ite_mul,one_mul,zero_mul,neg_mul] using
        mul_le_mul_of_nonneg_right (hm j) (hd j).le


theorem cGaps (B : V) (hpos : 0 < B 0) (hinc : StrictMono B) :
    ∃ d : V, (∀ j, 0 < d j) ∧ B = basis d := by
  let d := cVec (B 0) (B 1 - B 0) (B 2 - B 1) (B 3 - B 2) (B 4 - B 3) (B 5 - B 4)
  refine ⟨d,?_,?_⟩
  · intro j
    fin_cases j
    · exact hpos
    · exact sub_pos.mpr (hinc (by decide : (0 : I) < 1))
    · exact sub_pos.mpr (hinc (by decide : (1 : I) < 2))
    · exact sub_pos.mpr (hinc (by decide : (2 : I) < 3))
    · exact sub_pos.mpr (hinc (by decide : (3 : I) < 4))
    · exact sub_pos.mpr (hinc (by decide : (4 : I) < 5))
  · funext j
    fin_cases j <;> simp [basis,d,cVec,I,Fin.sum_univ_succ] <;> ring

private theorem cAbsParity {n : ℕ} (w B : Fin n → ℤ)
    (odd : ∀ i, B i % 2 = 1) (hz : |∑ i, w i * B i| % 2 = 1) :
    (∑ i, w i) % 2 = 1 := by
  have hb (i : Fin n) : B i = 2 * (B i / 2) + 1 := by
    have h := odd i
    omega
  have he : (∑ i, w i * B i) = 2 * (∑ i, w i * (B i / 2)) + ∑ i, w i := by
    calc
      (∑ i, w i * B i) = ∑ i, (2 * (w i * (B i / 2)) + w i) := by
        apply Finset.sum_congr rfl
        intro i _
        conv_lhs => rw [hb i]
        ring
      _ = _ := by rw [Finset.sum_add_distrib, Finset.mul_sum]
  rcases le_total 0 (∑ i, w i * B i) with h|h
  · rw [abs_of_nonneg h] at hz
    omega
  · rw [abs_of_nonpos h] at hz
    omega

theorem cLift :
  ∀ (O : Finset ℤ) (B : Fin 6 → ℤ) (R : ℤ → Fin 6 → ℤ)
    (W : ℤ → ℤ → Fin 6 → Fin 6 → ℤ),
    Finset.univ.image B ⊆ O → StrictMono B → (∀ x ∈ O, 0 < x ∧ x % 2 = 1) →
    (∀ t : Fin 6 → ℤ, (∀ j, -1 ≤ t j ∧ t j ≤ 1) →
      (∑ j, t j) % 2 = 0 → (∑ j, t j * B j) = 0 → ∀ j, t j = 0) →
    (∀ x ∈ O \ Finset.univ.image B, (∀ j, -1 ≤ R x j ∧ R x j ≤ 1) ∧
      (∃ p : Fin 6, R x p = 1 ∧ ∀ j : Fin 6, p.val < j.val → R x j = 0) ∧
      x = |∑ j, R x j * B j| ∧ (∀ j, R x j ≠ 0 → x < B j)) →
    (∀ x ∈ O \ Finset.univ.image B, ∀ y ∈ O \ Finset.univ.image B, x ≠ y → ∀ k,
      ∃ (a b : ℤ) (g : Fin 6 → ℤ),
        (-1 ≤ a ∧ a ≤ 1) ∧ (-1 ≤ b ∧ b ≤ 1) ∧
        (a ≠ 0 ∨ b ≠ 0 ∨ ∃ j, g j ≠ 0) ∧ g k = 0 ∧
        (∀ j, -1 ≤ g j ∧ g j ≤ 1) ∧ ∀ j, W x y k j = a * R x j + b * R y j + g j) →
    (∀ x ∈ O \ Finset.univ.image B, ∀ y ∈ O \ Finset.univ.image B, x ≠ y → ∀ k,
      (∑ j, W x y k j * B j) = 0) →
    (∃ z : Fin 6 → ℚ, ∀ x ∈ O \ Finset.univ.image B, ∀ y ∈ O \ Finset.univ.image B, x ≠ y → ∀ k,
      ∃ c : ℚ, ∀ j, (W x y k j : ℚ) = c * z j) →
    O.card ≤ 28 := by
  intro O B R W subB inc ho free sel chosen orth rank
  have hp : 0 < B 0 :=
    (ho _ (subB (Finset.mem_image.mpr ⟨0,Finset.mem_univ _,rfl⟩))).1
  obtain ⟨d,hd,he⟩ := cGaps B hp inc
  subst B
  let f (x : ℤ) := cTag (R x)
  let idx (i : ℕ) := |value d i|
  have hodd (i : I) : basis d i % 2 = 1 :=
    (ho _ (subB (Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩))).2
  have enc (x : ℤ) (hx : x ∈ O \ baseSet d) :
      f x < 56 ∧ x = idx (f x) ∧ x < limit d (f x) ∧ U (f x) = R x := by
    obtain ⟨tr,hor,dot,loc⟩ := sel x hx
    have hxo := (ho x (Finset.mem_sdiff.mp hx).1).2
    have hpar : (∑ j, R x j) % 2 = 1 := by
      apply cAbsParity (R x) (basis d) hodd
      rw [← dot]
      exact hxo
    obtain ⟨ht,hu,heq,hs⟩ := cEncode d (R x) hd tr hpar hor
      (fun j hj => by rw [← dot]; exact loc j hj)
    refine ⟨ht,?_,?_,hu⟩
    · exact dot.trans (congrArg (fun z : ℤ => |z|) heq)
    · rw [← dot] at hs
      exact hs
  have back (i : ℕ) (hi : i ∈ labels O d f) :
      idx i ∈ O \ baseSet d ∧ U i = R (idx i) ∧ f (idx i) = i := by
    obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hi
    have h := enc x hx
    rw [← h.2.1]
    exact ⟨hx,h.2.2.2,rfl⟩
  have diff (i : ℕ) (hi : i ∈ labels O d f) (j : ℕ) (hj : j ∈ labels O d f)
      (ne : i ≠ j) : idx i ≠ idx j := by
    intro e
    exact ne ((back i hi).2.2.symm.trans ((congrArg f e).trans (back j hj).2.2))
  refine actual O d f (fun i j => W (idx i) (idx j)) subB hd ho free ?_ ?_ ?_ ?_
  · intro x hx
    have h := enc x hx
    exact ⟨h.1,h.2.1,h.2.2.1⟩
  · intro i hi j hj ne k
    unfold Witness
    rw [(back i hi).2.1,(back j hj).2.1]
    exact chosen _ (back i hi).1 _ (back j hj).1 (diff i hi j hj ne) k
  · intro i hi j hj ne k
    exact orth _ (back i hi).1 _ (back j hj).1 (diff i hi j hj ne) k
  · obtain ⟨z,hz⟩ := rank
    refine ⟨z,?_⟩
    intro i hi j hj ne k
    exact hz _ (back i hi).1 _ (back j hj).1 (diff i hi j hj ne) k


def ZRows {n : Nat} (W : Submodule ℚ (Fin n → ℚ)) : Set (Fin n → Int) :=
  {w | (fun i => (w i : ℚ))∈W}
theorem rational_rows_closed {n : Nat} (W : Submodule ℚ (Fin n → ℚ)) : SaturatedOdd.Closed (ZRows W) := by
  intro u v hu hv a b
  change (fun i => ((a*u i+b*v i : Int) : ℚ))∈W
  have he : (fun i => ((a*u i+b*v i : Int) : ℚ)) =
      (a : ℚ) • (fun i => (u i : ℚ)) + (b : ℚ) • (fun i => (v i : ℚ)) := by
    funext i
    change ((a*u i+b*v i : Int) : ℚ)=(a:ℚ)*(u i:ℚ)+(b:ℚ)*(v i:ℚ)
    push_cast <;> ring
  rw [he]
  exact W.add_mem (W.smul_mem _ hu) (W.smul_mem _ hv)
theorem rational_rows_half_closed {n : Nat} (W : Submodule ℚ (Fin n → ℚ)) : SaturatedOdd.HalfClosed (ZRows W) := by
  intro u hu
  change (fun i => (u i : ℚ))∈W
  have he : (fun i => (u i : ℚ))=(1/2 : ℚ) • (fun i => ((2*u i : Int) : ℚ)) := by
    funext i
    change (u i : ℚ)=(1/2 : ℚ)*((2*u i : Int) : ℚ)
    push_cast <;> ring
  rw [he]
  exact W.smul_mem _ hu
theorem rational_saturated_parity (n : Nat) (W : Submodule ℚ (Fin n → ℚ)) :
    SaturatedOdd.EvenRows (ZRows W) ↔ ∃ x : Fin n → Int, (∀ i,x i%2=1) ∧
      ∀ w∈ZRows W, (∑ i,w i*x i)=0 :=
  SaturatedOdd.saturated_even_iff_odd_kernel (ZRows W) (rational_rows_closed W) (rational_rows_half_closed W)


end RankCube

theorem oddRankOneAndSaturated :
  (∀ (O : Finset ℤ) (B : Fin 6 → ℤ) (R : ℤ → Fin 6 → ℤ)
    (W : ℤ → ℤ → Fin 6 → Fin 6 → ℤ),
    Finset.univ.image B ⊆ O → StrictMono B → (∀ x ∈ O, 0 < x ∧ x % 2 = 1) →
    (∀ t : Fin 6 → ℤ, (∀ j, -1 ≤ t j ∧ t j ≤ 1) →
      (∑ j, t j) % 2 = 0 → (∑ j, t j * B j) = 0 → ∀ j, t j = 0) →
    (∀ x ∈ O \ Finset.univ.image B, (∀ j, -1 ≤ R x j ∧ R x j ≤ 1) ∧
      (∃ p : Fin 6, R x p = 1 ∧ ∀ j : Fin 6, p.val < j.val → R x j = 0) ∧
      x = |∑ j, R x j * B j| ∧ (∀ j, R x j ≠ 0 → x < B j)) →
    (∀ x ∈ O \ Finset.univ.image B, ∀ y ∈ O \ Finset.univ.image B, x ≠ y → ∀ k,
      ∃ (a b : ℤ) (g : Fin 6 → ℤ),
        (-1 ≤ a ∧ a ≤ 1) ∧ (-1 ≤ b ∧ b ≤ 1) ∧
        (a ≠ 0 ∨ b ≠ 0 ∨ ∃ j, g j ≠ 0) ∧ g k = 0 ∧
        (∀ j, -1 ≤ g j ∧ g j ≤ 1) ∧ ∀ j, W x y k j = a * R x j + b * R y j + g j) →
    (∀ x ∈ O \ Finset.univ.image B, ∀ y ∈ O \ Finset.univ.image B, x ≠ y → ∀ k,
      (∑ j, W x y k j * B j) = 0) →
    (∃ z : Fin 6 → ℚ, ∀ x ∈ O \ Finset.univ.image B, ∀ y ∈ O \ Finset.univ.image B, x ≠ y → ∀ k,
      ∃ c : ℚ, ∀ j, (W x y k j : ℚ) = c * z j) →
    O.card ≤ 28) ∧
  (∀ (n : ℕ) (W : Submodule ℚ (Fin n → ℚ)),
    (∀ w : Fin n → ℤ, (fun j => (w j : ℚ)) ∈ W → (∑ j, w j) % 2 = 0) ↔
    ∃ x : Fin n → ℤ, (∀ j, x j % 2 = 1) ∧
      ∀ w : Fin n → ℤ, (fun j => (w j : ℚ)) ∈ W → (∑ j, w j * x j) = 0) := by
  exact ⟨RankCube.cLift, RankCube.rational_saturated_parity⟩
