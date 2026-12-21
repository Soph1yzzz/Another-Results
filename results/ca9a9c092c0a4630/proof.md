import Mathlib.RingTheory.Coprime.Basic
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

private theorem residue_sum_repr (S : Finset ℤ) (a q : ℤ)
    (h : ∀ x ∈ S, q ∣ x-a) :
    S.sum id = q * (∑ x ∈ S, (x-a)/q) + a*(S.card : ℤ) := by
  calc
    S.sum id = ∑ x ∈ S, (q*((x-a)/q)+a) := by
      apply Finset.sum_congr rfl
      intro x hx
      have hd := Int.ediv_mul_cancel (h x hx)
      dsimp
      rw [mul_comm q, hd]
      omega
    _ = _ := by
      rw [Finset.sum_add_distrib, Finset.mul_sum]
      simp [nsmul_eq_mul, mul_comm]

private theorem residue_short_no_larger (A B : Finset ℤ) (a q m M : ℤ) (t : ℕ)
    (hq : 0 < q) (hm : 0 < m) (hcop : IsCoprime a q)
    (hratio : 0 < ((t:ℤ)-q)/2 → ((t:ℤ)-q)/2*M ≤ (((t:ℤ)-q)/2+q)*m)
    (hA : ∀ x ∈ A, m ≤ x ∧ x ≤ M ∧ q ∣ x-a)
    (hB : ∀ x ∈ B, m ≤ x ∧ x ≤ M ∧ q ∣ x-a)
    (hc : A.card+B.card ≤ t) (hs : A.sum id = B.sum id)
    (hlt : B.card < A.card) : False := by
  classical
  have ha := residue_sum_repr A a q (fun x hx => (hA x hx).2.2)
  have hb := residue_sum_repr B a q (fun x hx => (hB x hx).2.2)
  let D : ℤ := (A.card:ℤ)-(B.card:ℤ)
  let E : ℤ := (∑ x ∈ B, (x-a)/q) - (∑ x ∈ A, (x-a)/q)
  have he : a*D = q*E := by
    dsimp [D,E]
    nlinarith only [ha,hb,hs] 
  obtain ⟨u,v,hbez⟩ := hcop
  have hd : q ∣ D := by
    refine ⟨u*E+v*D, ?_⟩
    calc
      D = (u*a+v*q)*D := by rw [hbez, one_mul]
      _ = u*(a*D)+v*q*D := by ring
      _ = q*(u*E+v*D) := by rw [he]; ring
  obtain ⟨k,hk⟩ := hd
  have hD : 0 < D := by dsimp [D]; omega
  have hk1 : 1 ≤ k := by
    by_contra hn
    have hk0 : k ≤ 0 := by omega
    have hbad := mul_nonpos_of_nonneg_of_nonpos hq.le hk0
    omega
  have hg : q ≤ D := by
    have h := mul_le_mul_of_nonneg_left hk1 hq.le
    rw [mul_one,←hk] at h
    exact h
  have hgap : (B.card:ℤ)+q ≤ (A.card:ℤ) := by dsimp [D] at hg; omega
  have hlower : (A.card:ℤ)*m ≤ A.sum id := by
    calc
      (A.card:ℤ)*m = ∑ _x ∈ A, m := by simp [nsmul_eq_mul]
      _ ≤ A.sum id := Finset.sum_le_sum (fun x hx => (hA x hx).1)
  have hu : B.sum id ≤ (B.card:ℤ)*M := by
    calc
      B.sum id ≤ ∑ _x ∈ B, M := Finset.sum_le_sum (fun x hx => (hB x hx).2.1)
      _ = _ := by simp [nsmul_eq_mul]
  have hBpos : 0 < (B.card:ℤ) := by
    by_contra hn
    have hz : (B.card:ℤ)=0 := by omega
    have hAp : 0 < (A.card:ℤ) := by omega
    have hmul := mul_pos hAp hm
    rw [hz,zero_mul] at hu
    omega
  let L : ℤ := ((t:ℤ)-q)/2
  have hsmall : (B.card:ℤ) ≤ L := by dsimp [L]; omega
  have hL : 0 < L := by omega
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
  have hl : (A.card : ℤ)*m < A.sum id := by
    calc
      (A.card : ℤ)*m = ∑ _x ∈ A, m := by simp [nsmul_eq_mul]
      _ < A.sum id := Finset.sum_lt_sum (fun x hx => (hA x hx).1) hgt
  have hr : L*M ≤ (L+q)*m := hratio hL
  have hmul := mul_le_mul_of_nonneg_left hr hBpos.le
  have hqm := mul_nonneg hq.le hm.le
  have hqm2 := mul_le_mul_of_nonneg_right hsmall hqm
  have hscaled : L*((B.card:ℤ)*M) ≤ L*(((B.card:ℤ)+q)*m) := by
    nlinarith only [hmul,hqm2]
  have hbound : (B.card:ℤ)*M ≤ ((B.card:ℤ)+q)*m := by
    by_contra hn
    push_neg at hn
    have hbad := mul_lt_mul_of_pos_left hn hL
    omega
  have hmul2 := mul_le_mul_of_nonneg_right hgap hm.le
  omega

theorem residue_short_equal_sum_balanced (A B : Finset ℤ) (a q m M : ℤ) (t : ℕ)
    (hq : 0 < q) (hm : 0 < m) (hcop : IsCoprime a q)
    (hratio : 0 < ((t:ℤ)-q)/2 → ((t:ℤ)-q)/2*M ≤ (((t:ℤ)-q)/2+q)*m)
    (hA : ∀ x ∈ A, m ≤ x ∧ x ≤ M ∧ q ∣ x-a)
    (hB : ∀ x ∈ B, m ≤ x ∧ x ≤ M ∧ q ∣ x-a)
    (hc : A.card+B.card ≤ t) (hs : A.sum id = B.sum id) : A.card=B.card := by
  rcases lt_trichotomy A.card B.card with h | h | h
  · exact False.elim (residue_short_no_larger B A a q m M t hq hm hcop hratio hB hA (by omega) hs.symm h)
  · exact h
  · exact False.elim (residue_short_no_larger A B a q m M t hq hm hcop hratio hA hB hc hs h)

private theorem affine_residue_ternary_free (S : Finset ℤ) (a q m M : ℤ) (t : ℕ)
    (hq : 0<q) (hm : 0<m) (hcop : IsCoprime a q)
    (hratio : 0 < ((t:ℤ)-q)/2 → ((t:ℤ)-q)/2*M ≤ (((t:ℤ)-q)/2+q)*m)
    (hp : ∀ x ∈ S, m ≤ x ∧ x ≤ M ∧ q ∣ x-a)
    (hc : S.card ≤ t) (hf : AffineFree S) :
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
  have hcard : A.card+B.card ≤ t := by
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
  have hC := residue_short_equal_sum_balanced A B a q m M t hq hm hcop hratio (fun x hx => hp x (hA hx))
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

theorem residue_interval_dissociated (P : Finset ℤ) (a q m M : ℤ) (t : ℕ)
    (ht : 2 ≤ t) (hq : 0 < q) (hm : 0 < m) (hcop : IsCoprime a q)
    (hratio : 0 < ((t:ℤ)-q)/2 → ((t:ℤ)-q)/2*M ≤ (((t:ℤ)-q)/2+q)*m)
    (hp : ∀ x ∈ P, m ≤ x ∧ x ≤ M ∧ q ∣ x-a)
    (hc : 2^(t-2) < P.card) :
    ∃ S : Finset ℤ, S ⊆ P ∧ S.card = t ∧
      ∀ A B : Finset ℤ, A ⊆ S → B ⊆ S → A.sum id = B.sum id → A = B := by
  classical
  have hpos : ∀ x ∈ P, 0≤x := fun x hx => le_trans hm.le (hp x hx).1
  have hexp : 2^(t-1)/2 = (2:ℕ)^(t-2) := by
    have he : t-1=(t-2)+1 := by omega
    rw [he,pow_succ]
    omega
  obtain ⟨S,hS,hSc,hSf⟩ := exists_affine_free_binary P (t-1) hpos (by rwa [hexp])
  have hfree := affine_residue_ternary_free S a q m M t hq hm hcop hratio (fun x hx => hp x (hS hx)) (by omega) hSf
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
  have hz := hfree w hw hsumw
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


private theorem high_gap_general (A B : Finset ℤ) (m M x L : ℤ) (n : ℕ)
    (hL : (n:ℤ) ≤ 2*L+2) (hm : 0 < m) (hM : m ≤ M) (hg : x + L*(M-m) < m)
    (hA : ∀ y ∈ A, m ≤ y ∧ y ≤ M)
    (hB : ∀ y ∈ B, m ≤ y ∧ y ≤ M)
    (hc : A.card+B.card ≤ n) (hlt : B.card < A.card) :
    B.sum id + x < A.sum id := by
  have hlow : (A.card:ℤ)*m ≤ A.sum id := by
    calc
      (A.card:ℤ)*m = ∑ _y ∈ A, m := by simp [nsmul_eq_mul]
      _ ≤ A.sum id := Finset.sum_le_sum (fun y hy => (hA y hy).1)
  have hupp : B.sum id ≤ (B.card:ℤ)*M := by
    calc
      B.sum id ≤ ∑ _y ∈ B, M := Finset.sum_le_sum (fun y hy => (hB y hy).2)
      _ = _ := by simp [nsmul_eq_mul]
  have hr : (B.card:ℤ)+1 ≤ (A.card:ℤ) := by omega
  have hs : (B.card:ℤ) ≤ L := by omega
  have h1 := mul_le_mul_of_nonneg_right hr hm.le
  have h2 := mul_le_mul_of_nonneg_right hs (sub_nonneg.mpr hM)
  nlinarith only [hlow, hupp, h1, h2, hg]

theorem residue_core_with_small_set
    (S Q : Finset ℤ) (a q m M L : ℤ) (n : ℕ)
    (hL : (n:ℤ) ≤ 2*L+2)
    (hm : 0 < m) (hM : m ≤ M) (hg : Q.sum id + L*(M-m) < m)
    (hc : S.card = n) (hdSQ : Disjoint S Q)
    (hp : ∀ y ∈ S, m ≤ y ∧ y ≤ M ∧ q ∣ y-a)
    (hQ : ∀ y ∈ Q, 0 ≤ y)
    (hmod : ∀ w : ℤ → ℤ, (∀ y ∈ Q, w y = -1 ∨ w y = 0 ∨ w y = 1) →
      (q ∣ ∑ y ∈ Q,w y*y) → ∀ y ∈ Q, w y = 0)
    (hf : ∀ w : ℤ → ℤ, (∀ y ∈ S, w y = -1 ∨ w y = 0 ∨ w y = 1) →
      (∑ y ∈ S, w y*y) = 0 → ∀ y ∈ S, w y = 0) :
    ∃ T : Finset ℤ, T ⊆ S ∪ Q ∧ T.card = n+Q.card ∧
      ∀ A B : Finset ℤ, A ⊆ T → B ⊆ T → A.sum id = B.sum id → A = B := by
  classical
  have ht : ∀ w : ℤ → ℤ, (∀ y ∈ S ∪ Q, w y = -1 ∨ w y = 0 ∨ w y = 1) →
      (∑ y ∈ S ∪ Q, w y*y) = 0 → ∀ y ∈ S ∪ Q, w y = 0 := by
    intro w hw hs y hy
    rw [Finset.sum_union hdSQ] at hs
    have hws : ∀ z ∈ S, w z = -1 ∨ w z = 0 ∨ w z = 1 :=
      fun z hz => hw z (Finset.mem_union.mpr (Or.inl hz))
    have hwq : ∀ z ∈ Q, w z = -1 ∨ w z = 0 ∨ w z = 1 :=
      fun z hz => hw z (Finset.mem_union.mpr (Or.inr hz))
    have hlow : |∑ z ∈ Q,w z*z| ≤ Q.sum id := by
      calc
        |∑ z ∈ Q,w z*z| ≤ ∑ z ∈ Q,|w z*z| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ Q.sum id := by
          apply Finset.sum_le_sum
          intro z hz
          have hz0 := hQ z hz
          rcases hwq z hz with h|h|h <;> simp [h,abs_of_nonneg hz0,hz0]
    have hlow1 := (abs_le.mp hlow).1
    have hlow2 := (abs_le.mp hlow).2
    let A := S.filter (fun z => w z=1)
    let B := S.filter (fun z => w z= -1)
    have hA : A ⊆ S := Finset.filter_subset _ _
    have hB : B ⊆ S := Finset.filter_subset _ _
    have hd : Disjoint A B := by
      apply Finset.disjoint_left.mpr
      intro z hzA hzB
      have ha := (Finset.mem_filter.mp hzA).2
      have hb := (Finset.mem_filter.mp hzB).2
      omega
    have hcards : A.card+B.card ≤ n := by
      have hh := Finset.card_le_card (Finset.union_subset hA hB)
      rw [Finset.card_union_of_disjoint hd,hc] at hh
      exact hh
    have hsumAB : (∑ z ∈ S, w z*z) = A.sum id - B.sum id := by
      change _ = (∑ z ∈ S.filter (fun z => w z=1), z) -
        (∑ z ∈ S.filter (fun z => w z= -1), z)
      rw [Finset.sum_filter,Finset.sum_filter,← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl
      intro z hz
      rcases hws z hz with h | h | h <;> simp [h]
    rw [hsumAB] at hs
    have hpA : ∀ z ∈ A, m ≤ z ∧ z ≤ M :=
      fun z hz => ⟨(hp z (hA hz)).1,(hp z (hA hz)).2.1⟩
    have hpB : ∀ z ∈ B, m ≤ z ∧ z ≤ M :=
      fun z hz => ⟨(hp z (hB hz)).1,(hp z (hB hz)).2.1⟩
    have hparA : ∀ z ∈ A, q ∣ z-a := fun z hz => (hp z (hA hz)).2.2
    have hparB : ∀ z ∈ B, q ∣ z-a := fun z hz => (hp z (hB hz)).2.2
    have hpa := residue_sum_repr A a q hparA
    have hpb := residue_sum_repr B a q hparB
    have hbal : A.card=B.card := by
      rcases lt_trichotomy A.card B.card with hlt | he | hgt
      · have hh := high_gap_general B A m M (Q.sum id) L n hL hm hM hg hpB hpA (by omega) hlt
        omega
      · exact he
      · have hh := high_gap_general A B m M (Q.sum id) L n hL hm hM hg hpA hpB hcards hgt
        omega
    have he' : (A.card:ℤ) = (B.card:ℤ) := by exact_mod_cast hbal
    rw [he'] at hpa
    have hqdiv : q ∣ ∑ z ∈ Q, w z*z := by
      refine ⟨(∑ z ∈ B,(z-a)/q)-(∑ z ∈ A,(z-a)/q),?_⟩
      nlinarith only [hpa,hpb,hs]
    have hzero := hmod w hwq hqdiv
    have hqsum : (∑ z ∈ Q,w z*z) = 0 := by
      apply Finset.sum_eq_zero
      intro z hz
      simp [hzero z hz]
    have hSsum : (∑ z ∈ S,w z*z) = 0 := by omega
    rcases Finset.mem_union.mp hy with hy | hy
    · exact hf w hws hSsum y hy
    · exact hzero y hy
  refine ⟨S ∪ Q,(by intro z hz; exact hz),by rw [Finset.card_union_of_disjoint hdSQ,hc],?_⟩
  intro A B hA hB hsum
  let T := S ∪ Q
  let w : ℤ → ℤ := fun z => (if z∈A then 1 else 0) - (if z∈B then 1 else 0)
  have hw : ∀ z ∈ T, w z = -1 ∨ w z = 0 ∨ w z = 1 := by
    intro z hz
    dsimp [w]
    split_ifs <;> omega
  have hfilterA : T.filter (fun z => z∈A) = A := by
    ext z
    simp only [Finset.mem_filter]
    exact ⟨fun h => h.2,fun h => ⟨hA h,h⟩⟩
  have hfilterB : T.filter (fun z => z∈B) = B := by
    ext z
    simp only [Finset.mem_filter]
    exact ⟨fun h => h.2,fun h => ⟨hB h,h⟩⟩
  have hsumw : (∑ z ∈ T,w z*z) = 0 := by
    calc
      (∑ z ∈ T,w z*z) = (∑ z ∈ T,if z∈A then z else 0) -
          (∑ z ∈ T,if z∈B then z else 0) := by
        rw [← Finset.sum_sub_distrib]
        apply Finset.sum_congr rfl
        intro z hz
        dsimp [w]
        split_ifs <;> simp
      _ = A.sum id - B.sum id := by
        rw [← Finset.sum_filter,← Finset.sum_filter,hfilterA,hfilterB]
        rfl
      _ = 0 := by omega
  have hz := ht w hw hsumw
  ext z
  constructor
  · intro hzA
    have hh := hz z (hA hzA)
    by_contra hb
    simp [w,hzA,hb] at hh
  · intro hzB
    have hh := hz z (hB hzB)
    by_contra ha
    simp [w,hzB,ha] at hh


theorem residue_interval_small_set_dissociated
    (P Q : Finset ℤ) (a q m M L : ℤ) (n : ℕ)
    (hn : 2 ≤ n)
    (hL0 : 0 ≤ L) (hL : (n:ℤ) ≤ 2*L+2)
    (hm : 0 < m) (hQ : ∀ y ∈ Q, 0 ≤ y)
    (hmod : ∀ w : ℤ → ℤ, (∀ y ∈ Q, w y = -1 ∨ w y = 0 ∨ w y = 1) →
      (q ∣ ∑ y ∈ Q,w y*y) → ∀ y ∈ Q, w y = 0)
    (hM : m ≤ M) (hg : Q.sum id + L*(M-m) < m)
    (hp : ∀ y ∈ P, m ≤ y ∧ y ≤ M ∧ q ∣ y-a)
    (hc : 2^(n-2) < P.card) :
    ∃ T : Finset ℤ, T ⊆ P ∪ Q ∧ T.card = n+Q.card ∧
      ∀ A B : Finset ℤ, A ⊆ T → B ⊆ T → A.sum id = B.sum id → A = B := by
  classical
  have hQsum : 0 ≤ Q.sum id := Finset.sum_nonneg (fun y hy => hQ y hy)
  have hsmall : Q.sum id < m := by
    have hh := mul_nonneg hL0 (sub_nonneg.mpr hM)
    omega
  have hdPQ : Disjoint P Q := by
    apply Finset.disjoint_left.mpr
    intro y hyP hyQ
    have hh := (hp y hyP).1
    have hy_le : y ≤ Q.sum id := Finset.single_le_sum (fun z hz => hQ z hz) hyQ
    omega
  have hpos : ∀ y ∈ P, 0 ≤ y := fun y hy => le_trans hm.le (hp y hy).1
  have hexp : 2^(n-1)/2 = (2:ℕ)^(n-2) := by
    have he : n-1=(n-2)+1 := by omega
    rw [he,pow_succ]
    omega
  obtain ⟨S,hS,hSc,hSf⟩ := exists_affine_free_binary P (n-1) hpos (by rwa [hexp])
  have hr : 0 < ((n:ℤ)-1)/2 → ((n:ℤ)-1)/2*M ≤ (((n:ℤ)-1)/2+1)*m := by
    intro hk
    have hkL : ((n:ℤ)-1)/2 ≤ L := by omega
    have hmul := mul_le_mul_of_nonneg_right hkL (sub_nonneg.mpr hM)
    nlinarith only [hmul,hg,hQsum]
  have hdiv : ∀ y ∈ S, m ≤ y ∧ y ≤ M ∧ (1:ℤ) ∣ y-0 := by
    intro y hy
    have hh := hp y (hS hy)
    exact ⟨hh.1,hh.2.1,one_dvd _⟩
  have hfree := affine_residue_ternary_free S 0 1 m M n (by norm_num) hm
    (by exact ⟨0,1,by norm_num⟩) hr hdiv (by omega) hSf
  have hdSQ : Disjoint S Q := Finset.disjoint_left.mpr
    (fun y hyS hyQ => Finset.disjoint_left.mp hdPQ (hS hyS) hyQ)
  obtain ⟨T,hT,hTc,hTu⟩ := residue_core_with_small_set S Q a q m M L n hL hm hM hg
      (by omega) hdSQ (fun y hy => hp y (hS hy)) hQ hmod hfree
  refine ⟨T,?_,hTc,hTu⟩
  exact hT.trans (Finset.union_subset_union hS (by intro y hy; exact hy))
