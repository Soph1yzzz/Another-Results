import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Finset.Card
import Mathlib.Data.Int.Basic
import Mathlib.Tactic.Ring
import Std
import Mathlib.Tactic.Linarith

def AffineFree (S : Finset ℤ) : Prop :=
  ∀ w : ℤ → ℤ, (∀ x ∈ S, w x = -1 ∨ w x = 0 ∨ w x = 1) →
    (∑ x ∈ S, w x) = 0 →
    (∑ x ∈ S, w x * x) = 0 →
    ∀ x ∈ S, w x = 0

theorem affine_free_double_translate (S : Finset ℤ) (p : ℤ) (hS : AffineFree S) :
    AffineFree (S.image (fun x : ℤ => 2*x+p)) := by
  classical
  have hi : Function.Injective (fun x : ℤ => 2*x+p) := by
    intro x y h
    dsimp at h
    omega
  intro w hw hcard hsum z hz
  rw [Finset.sum_image hi.injOn] at hcard hsum
  let v : ℤ → ℤ := fun x => w (2*x+p)
  have hv : ∀ x ∈ S, v x = -1 ∨ v x = 0 ∨ v x = 1 := by
    intro x hx
    exact hw (2*x+p) (Finset.mem_image_of_mem _ hx)
  have hc : (∑ x ∈ S, v x) = 0 := hcard
  have he : (∑ x ∈ S, w (2*x+p)*(2*x+p)) =
      2*(∑ x ∈ S, v x*x) + p*(∑ x ∈ S, v x) := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro x hx
    dsimp [v]
    ring
  have hs : (∑ x ∈ S, v x*x) = 0 := by rw [hc, mul_zero, add_zero] at he; omega
  obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hz
  exact hS v hv hc hs x hx

theorem affine_free_parity_extension (S : Finset ℤ) (z p : ℤ)
    (hS : AffineFree S) (hp : ∀ x ∈ S, x % 2 = p) (hz : z % 2 ≠ p) :
    AffineFree (insert z S) := by
  classical
  have hnot : z ∉ S := fun h => hz (hp z h)
  intro w hw hcard hsum x hx
  rw [Finset.sum_insert hnot] at hcard hsum
  have he : (∑ y ∈ S, w y*y) =
      2*(∑ y ∈ S, w y*(y/2)) + p*(∑ y ∈ S, w y) := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro y hy
    have hy0 := hp y hy
    have hy1 : y = 2*(y/2)+p := by omega
    calc w y*y = w y*(2*(y/2)+p) := congrArg (fun a => w y*a) hy1
         _ = _ := by ring
  have hwz : w z = 0 := by
    by_cases hne : S.Nonempty
    · obtain ⟨y,hy⟩ := hne
      have hypar := hp y hy
      have hp0 : 0 ≤ p := by omega
      have hp2 : p < 2 := by omega
      have hw0 := hw z (Finset.mem_insert_self _ _)
      have hpc : p*(∑ y ∈ S, w y) = -(p*w z) := by
        have hc : (∑ y ∈ S, w y) = -w z := by omega
        rw [hc, mul_neg]
      rw [he,hpc] at hsum
      rcases hw0 with h | h | h
      · rw [h,neg_one_mul,mul_neg,mul_one,neg_neg] at hsum
        exfalso
        apply hz
        omega
      · exact h
      · rw [h,one_mul,mul_one] at hsum
        exfalso
        apply hz
        omega
    · have he : S = ∅ := Finset.not_nonempty_iff_eq_empty.mp hne
      simpa [he] using hcard
  have hc : (∑ y ∈ S, w y) = 0 := by omega
  have hs : (∑ y ∈ S, w y*y) = 0 := by simpa [hwz] using hsum
  rcases Finset.mem_insert.mp hx with rfl | hx
  · exact hwz
  · exact hS w (fun y hy => hw y (Finset.mem_insert_of_mem hy)) hc hs x hx


theorem exists_affine_free_binary (P : Finset ℤ) (t : ℕ)
    (hp : ∀ x ∈ P, 0 ≤ x) (hc : 2^t / 2 < P.card) :
    ∃ S : Finset ℤ, S ⊆ P ∧ S.card = t+1 ∧ AffineFree S := by
  classical
  have go : ∀ N : ℕ, ∀ P : Finset ℤ, ∀ t : ℕ,
      (∀ x ∈ P, 0 ≤ x) → (∀ x ∈ P, x ≤ (N : ℤ)) →
      2^t / 2 < P.card →
      ∃ S : Finset ℤ, S ⊆ P ∧ S.card = t+1 ∧ AffineFree S := by
    clear P t hp hc
    intro N
    induction N using Nat.strong_induction_on with
    | ind N ih =>
      intro P t hp hb hc
      cases t with
      | zero =>
        have hne : P.Nonempty := Finset.card_pos.mp (by simpa using hc)
        obtain ⟨x,hx⟩ := hne
        refine ⟨{x}, Finset.singleton_subset_iff.mpr hx, by simp, ?_⟩
        intro w hw hcard hsum y hy
        have hyx : y = x := Finset.mem_singleton.mp hy
        simpa [hyx] using hcard
      | succ t =>
        have hpow : 2^(t+1)/2 = 2^t := by rw [pow_succ]; omega
        have hcard : 2^t < P.card := by simpa [Nat.succ_eq_add_one, hpow] using hc
        have hP2 : 2 ≤ P.card := by
          have h2 : 0 < (2:ℕ)^t := pow_pos (by decide) _
          omega
        have hN : 0 < N := by
          by_contra h
          have hzero : N=0 := by omega
          have hsub : P ⊆ ({0} : Finset ℤ) := by
            intro x hx
            have h0 := hp x hx
            have h1 := hb x hx
            have he : x=0 := by omega
            simp [he]
          have hh := Finset.card_le_card hsub
          simp at hh
          omega
        have hhalf : N/2 < N := by omega
        let E := P.filter (fun x => x % 2 = 0)
        let O := P.filter (fun x => x % 2 = 1)
        have hE : E ⊆ P := Finset.filter_subset _ _
        have hO : O ⊆ P := Finset.filter_subset _ _
        have hdis : Disjoint E O := by
          apply Finset.disjoint_left.mpr
          intro x hxe hxo
          have he := (Finset.mem_filter.mp hxe).2
          have ho := (Finset.mem_filter.mp hxo).2
          omega
        have hun : E ∪ O = P := by
          ext x
          constructor
          · intro hx
            rcases Finset.mem_union.mp hx with h | h
            · exact hE h
            · exact hO h
          · intro hx
            apply Finset.mem_union.mpr
            by_cases h : x % 2 = 0
            · left; exact Finset.mem_filter.mpr ⟨hx,h⟩
            · right; exact Finset.mem_filter.mpr ⟨hx,by omega⟩
        have hpartition : E.card + O.card = P.card := by
          rw [← Finset.card_union_of_disjoint hdis,hun]
        have pull : ∀ (C : Finset ℤ) (p : ℤ) (s : ℕ),
            C ⊆ P → (∀ x ∈ C, x % 2 = p) → 2^s/2 < C.card →
            ∃ U : Finset ℤ, U ⊆ C ∧ U.card = s+1 ∧ AffineFree U := by
          intro C p s hCP hpC hcC
          let Q := C.image (fun x : ℤ => x/2)
          have hi : Set.InjOn (fun x : ℤ => x/2) ↑C := by
            intro x hx y hy heq
            have h1 := hpC x hx
            have h2 := hpC y hy
            change x/2=y/2 at heq
            omega
          have hQcard : 2^s/2 < Q.card := by
            change 2^s/2 < (C.image (fun x : ℤ => x/2)).card
            rw [Finset.card_image_of_injOn hi]
            exact hcC
          have hQpos : ∀ y ∈ Q, 0 ≤ y := by
            intro y hy
            obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hy
            have hh := hp x (hCP hx)
            omega
          have hQbound : ∀ y ∈ Q, y ≤ ((N/2 : ℕ) : ℤ) := by
            intro y hy
            obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hy
            have hh := hb x (hCP hx)
            omega
          obtain ⟨V,hV,hVc,hVf⟩ := ih (N/2) hhalf Q s hQpos hQbound hQcard
          let U := V.image (fun y : ℤ => 2*y+p)
          have hm : Function.Injective (fun y : ℤ => 2*y+p) := by
            intro x y hh
            dsimp at hh
            omega
          refine ⟨U,?_,?_,affine_free_double_translate V p hVf⟩
          · intro x hx
            obtain ⟨y,hy,rfl⟩ := Finset.mem_image.mp hx
            obtain ⟨z,hz,heq⟩ := Finset.mem_image.mp (hV hy)
            have hpz := hpC z hz
            have he : 2*y+p=z := by omega
            rwa [he]
          · change (V.image (fun y : ℤ => 2*y+p)).card = s+1
            rw [Finset.card_image_of_injective V hm]
            exact hVc
        by_cases hEO : O.card ≤ E.card
        · have hEcard : 2^t/2 < E.card := by omega
          by_cases hne : O.Nonempty
          · obtain ⟨z,hz⟩ := hne
            have hzOdd := (Finset.mem_filter.mp hz).2
            obtain ⟨U,hU,hUc,hUf⟩ := pull E 0 t hE (fun x hx => (Finset.mem_filter.mp hx).2) hEcard
            have hpar : ∀ x ∈ U, x%2=0 := fun x hx => (Finset.mem_filter.mp (hU hx)).2
            have hnot : z ∉ U := by intro hzU; have hh := hpar z hzU; omega
            refine ⟨insert z U,?_,?_,affine_free_parity_extension U z 0 hUf hpar (by omega)⟩
            · intro x hx
              rcases Finset.mem_insert.mp hx with h | h
              · rw [h]; exact hO hz
              · exact hE (hU h)
            · rw [Finset.card_insert_of_notMem hnot,hUc]
          · have heq : E = P := by
              have hOempty : O = ∅ := Finset.not_nonempty_iff_eq_empty.mp hne
              simpa [hOempty] using hun
            have hEc : 2^(t+1)/2 < E.card := by rw [heq]; simpa [hpow] using hcard
            obtain ⟨U,hU,hUc,hUf⟩ := pull E 0 (t+1) hE (fun x hx => (Finset.mem_filter.mp hx).2) hEc
            exact ⟨U,hU.trans hE,by omega,hUf⟩
        · have hOcard : 2^t/2 < O.card := by omega
          by_cases hne : E.Nonempty
          · obtain ⟨z,hz⟩ := hne
            have hzEven := (Finset.mem_filter.mp hz).2
            obtain ⟨U,hU,hUc,hUf⟩ := pull O 1 t hO (fun x hx => (Finset.mem_filter.mp hx).2) hOcard
            have hpar : ∀ x ∈ U, x%2=1 := fun x hx => (Finset.mem_filter.mp (hU hx)).2
            have hnot : z ∉ U := by intro hzU; have hh := hpar z hzU; omega
            refine ⟨insert z U,?_,?_,affine_free_parity_extension U z 1 hUf hpar (by omega)⟩
            · intro x hx
              rcases Finset.mem_insert.mp hx with h | h
              · rw [h]; exact hE hz
              · exact hO (hU h)
            · rw [Finset.card_insert_of_notMem hnot,hUc]
          · have heq : O = P := by
              have hEempty : E = ∅ := Finset.not_nonempty_iff_eq_empty.mp hne
              simpa [hEempty] using hun
            have hOc : 2^(t+1)/2 < O.card := by rw [heq]; simpa [hpow] using hcard
            obtain ⟨U,hU,hUc,hUf⟩ := pull O 1 (t+1) hO (fun x hx => (Finset.mem_filter.mp hx).2) hOc
            exact ⟨U,hU.trans hO,by omega,hUf⟩
  let N := ∑ x ∈ P, x.natAbs
  apply go N P t hp
  · intro x hx
    have hle : x.natAbs ≤ N := Finset.single_le_sum (fun y hy => Nat.zero_le y.natAbs) hx
    have hh := hp x hx
    omega
  · exact hc

private theorem odd_sum_parity (S : Finset ℤ) (h : ∀ x ∈ S, x % 2 = 1) :
    S.sum id = 2 * (∑ x ∈ S, x / 2) + (S.card : ℤ) := by
  calc
    S.sum id = ∑ x ∈ S, (2 * (x / 2) + 1) := by
      apply Finset.sum_congr rfl
      intro x hx
      have ho := h x hx
      dsimp
      omega
    _ = _ := by rw [Finset.sum_add_distrib, Finset.mul_sum]; simp

private theorem short_odd_no_larger (A B : Finset ℤ) (m : ℤ)
    (hm : 0 < m)
    (hA : ∀ x ∈ A, m ≤ x ∧ x ≤ 2*m ∧ x % 2 = 1)
    (hB : ∀ x ∈ B, m ≤ x ∧ x ≤ 2*m ∧ x % 2 = 1)
    (hc : A.card + B.card ≤ 7)
    (hs : A.sum id = B.sum id)
    (hlt : B.card < A.card) : False := by
  classical
  have ha := odd_sum_parity A (fun x hx => (hA x hx).2.2)
  have hb := odd_sum_parity B (fun x hx => (hB x hx).2.2)
  have hgap : B.card + 2 ≤ A.card := by omega
  have hsmall : B.card ≤ 2 := by omega
  have hbig : 2 ≤ A.card := by omega
  have hgt : ∃ x ∈ A, m < x := by
    by_contra h
    push_neg at h
    have hsub : A ⊆ ({m} : Finset ℤ) := by
      intro x hx
      have hx1 := (hA x hx).1
      have hx2 := h x hx
      have he : x = m := by omega
      simp [he]
    have hh := Finset.card_le_card hsub
    simp at hh
    omega
  have hl : (A.card : ℤ) * m < A.sum id := by
    calc
      (A.card : ℤ) * m = ∑ _x ∈ A, m := by simp [nsmul_eq_mul]
      _ < A.sum id := by
        apply Finset.sum_lt_sum
        · intro x hx
          exact (hA x hx).1
        · exact hgt
  have hu : B.sum id ≤ (B.card : ℤ) * (2*m) := by
    calc
      B.sum id ≤ ∑ _x ∈ B, 2*m := by
        apply Finset.sum_le_sum
        intro x hx
        exact (hB x hx).2.1
      _ = _ := by simp [nsmul_eq_mul]
  have hcount : 2 * (B.card : ℤ) ≤ (A.card : ℤ) := by omega
  have hmul := mul_le_mul_of_nonneg_right hcount hm.le
  rw [hs] at hl
  nlinarith

theorem odd_short_equal_sum_balanced (A B : Finset ℤ) (m : ℤ)
    (hm : 0 < m)
    (hA : ∀ x ∈ A, m ≤ x ∧ x ≤ 2*m ∧ x % 2 = 1)
    (hB : ∀ x ∈ B, m ≤ x ∧ x ≤ 2*m ∧ x % 2 = 1)
    (hc : A.card + B.card ≤ 7)
    (hs : A.sum id = B.sum id) : A.card = B.card := by
  rcases lt_trichotomy A.card B.card with h | h | h
  · exact False.elim (short_odd_no_larger B A m hm hB hA (by omega) hs.symm h)
  · exact h
  · exact False.elim (short_odd_no_larger A B m hm hA hB hc hs h)

private theorem affine_odd7_ternary_free (S : Finset ℤ) (m : ℤ)
    (hm : 0 < m) (hp : ∀ x ∈ S, m ≤ x ∧ x ≤ 2*m ∧ x%2=1)
    (hc : S.card ≤ 7) (hf : AffineFree S) :
    ∀ w : ℤ → ℤ, (∀ x ∈ S, w x = -1 ∨ w x = 0 ∨ w x = 1) →
      (∑ x ∈ S, w x*x) = 0 → ∀ x ∈ S, w x = 0 := by
  classical
  intro w hw hsum
  let A := S.filter (fun x => w x=1)
  let B := S.filter (fun x => w x= -1)
  have hA : A ⊆ S := Finset.filter_subset _ _
  have hB : B ⊆ S := Finset.filter_subset _ _
  have hd : Disjoint A B := by
    apply Finset.disjoint_left.mpr
    intro x hxA hxB
    have h1 := (Finset.mem_filter.mp hxA).2
    have h2 := (Finset.mem_filter.mp hxB).2
    omega
  have hu : A ∪ B ⊆ S := Finset.union_subset hA hB
  have hcard : A.card+B.card ≤ 7 := by
    have h := (Finset.card_le_card hu).trans hc
    rw [Finset.card_union_of_disjoint hd] at h
    exact h
  have hsumAB : (∑ x ∈ S, w x*x) = A.sum id - B.sum id := by
    change _ = (∑ x ∈ S.filter (fun x => w x=1), x) -
      (∑ x ∈ S.filter (fun x => w x= -1), x)
    rw [Finset.sum_filter,Finset.sum_filter,← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro x hx
    rcases hw x hx with h | h | h <;> simp [h]
  have hEq : A.sum id = B.sum id := by omega
  have hC := odd_short_equal_sum_balanced A B m hm (fun x hx => hp x (hA hx))
    (fun x hx => hp x (hB hx)) hcard hEq
  have hcoeff : (∑ x ∈ S, w x) = (A.card : ℤ) - (B.card : ℤ) := by
    calc
      (∑ x ∈ S, w x) = (∑ _x ∈ A, (1 : ℤ)) -
          (∑ _x ∈ B, (1 : ℤ)) := by
        change _ = (∑ x ∈ S.filter (fun x => w x=1), (1:ℤ)) -
          (∑ x ∈ S.filter (fun x => w x= -1), (1:ℤ))
        rw [Finset.sum_filter,Finset.sum_filter,← Finset.sum_sub_distrib]
        apply Finset.sum_congr rfl
        intro x hx
        rcases hw x hx with h | h | h <;> simp [h]
      _ = _ := by simp
  exact hf w hw (by omega) hsum

theorem thirtythree_odds_ratio_two_dissociated7 (P : Finset ℤ) (m : ℤ)
    (hm : 0 < m) (hp : ∀ x ∈ P, m ≤ x ∧ x ≤ 2*m ∧ x % 2 = 1)
    (hc : 33 ≤ P.card) :
    ∃ S : Finset ℤ, S ⊆ P ∧ S.card = 7 ∧
      ∀ A B : Finset ℤ, A ⊆ S → B ⊆ S → A.sum id = B.sum id → A = B := by
  classical
  have hpos : ∀ x ∈ P, 0≤x := fun x hx => le_trans hm.le (hp x hx).1
  obtain ⟨S,hS,hSc,hSf⟩ := exists_affine_free_binary P 6 hpos (by norm_num; omega)
  have ht := affine_odd7_ternary_free S m hm (fun x hx => hp x (hS hx)) (by omega) hSf
  refine ⟨S,hS,by omega,?_⟩
  intro A B hA hB hsum
  let w : ℤ → ℤ := fun x => (if x∈A then 1 else 0) - (if x∈B then 1 else 0)
  have hw : ∀ x ∈ S, w x = -1 ∨ w x = 0 ∨ w x = 1 := by
    intro x hx
    dsimp [w]
    split_ifs <;> omega
  have hfilterA : S.filter (fun x => x∈A) = A := by
    ext x
    simp only [Finset.mem_filter]
    constructor
    · exact fun h => h.2
    · exact fun h => ⟨hA h,h⟩
  have hfilterB : S.filter (fun x => x∈B) = B := by
    ext x
    simp only [Finset.mem_filter]
    constructor
    · exact fun h => h.2
    · exact fun h => ⟨hB h,h⟩
  have hsumw : (∑ x ∈ S, w x*x) = 0 := by
    calc
      (∑ x ∈ S, w x*x) = (∑ x ∈ S, if x∈A then x else 0) -
          (∑ x ∈ S, if x∈B then x else 0) := by
        rw [← Finset.sum_sub_distrib]
        apply Finset.sum_congr rfl
        intro x hx
        dsimp [w]
        split_ifs <;> simp
      _ = A.sum id - B.sum id := by
        rw [← Finset.sum_filter,← Finset.sum_filter,hfilterA,hfilterB]
        rfl
      _ = 0 := by omega
  have hz := ht w hw hsumw
  ext x
  constructor
  · intro hx
    have hh := hz x (hA hx)
    by_contra hb
    simp [w,hx,hb] at hh
  · intro hx
    have hh := hz x (hB hx)
    by_contra ha
    simp [w,hx,ha] at hh
