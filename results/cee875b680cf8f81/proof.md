import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Finset.Card
import Mathlib.Data.Int.Basic
import Mathlib.Tactic.Ring
import Std
import Mathlib.Data.Finset.Powerset
import Mathlib.Tactic.NormNum
import Mathlib.Data.Finset.Sort


theorem odd_greedy_rejection_support (B : Finset ℤ) (x : ℤ) (f : ℤ → ℤ)
    (hx : 0 < x) (hxo : x % 2 = 1) (hBo : ∀ z ∈ B, z % 2 = 1)
    (hB : B.card ≤ 5)
    (hf : ∀ z ∈ B, f z = -1 ∨ f z = 0 ∨ f z = 1)
    (hl : ∀ z ∈ B, f z ≠ 0 → x < z)
    (heq : x = ∑ z ∈ B, f z * z) :
    (B.filter (fun z => f z ≠ 0)).card = 3 ∨
    (B.filter (fun z => f z ≠ 0)).card = 5 := by
  classical
  let T := B.filter (fun z => f z ≠ 0)
  have hTB : T ⊆ B := Finset.filter_subset _ _
  have hcard : T.card ≤ 5 := (Finset.card_le_card hTB).trans hB
  have hsum : x = ∑ z ∈ T, f z * z := by
    rw [heq]
    symm
    apply Finset.sum_subset hTB
    intro z hz hzt
    have hz0 : f z = 0 := by
      by_contra h
      exact hzt (Finset.mem_filter.mpr ⟨hz,h⟩)
    rw [hz0,zero_mul]
  have hmod : ∀ z ∈ T, (f z * z) % 2 = 1 := by
    intro z hz
    have hzB := hTB hz
    have hodd := hBo z hzB
    have hne := (Finset.mem_filter.mp hz).2
    rcases hf z hzB with h | h | h
    · rw [h,neg_one_mul]; omega
    · exact False.elim (hne h)
    · rw [h,one_mul]; exact hodd
  have hsum2 : (∑ z ∈ T, f z * z) =
      2 * (∑ z ∈ T, (f z * z)/2) + (T.card : ℤ) := by
    calc
      (∑ z ∈ T, f z * z) = ∑ z ∈ T, (2 * ((f z*z)/2) + 1) := by
        apply Finset.sum_congr rfl
        intro z hz
        have hh := hmod z hz
        omega
      _ = _ := by rw [Finset.sum_add_distrib,Finset.mul_sum]; simp
  have hpar : T.card % 2 = 1 := by omega
  have hnot1 : T.card ≠ 1 := by
    intro h
    obtain ⟨z,hz⟩ := Finset.card_eq_one.mp h
    have hzT : z ∈ T := by rw [hz]; simp
    have hzB := hTB hzT
    have hne := (Finset.mem_filter.mp hzT).2
    have hlt := hl z hzB hne
    have hs := hsum
    rw [hz,Finset.sum_singleton] at hs
    rcases hf z hzB with he | he | he
    · rw [he,neg_one_mul] at hs
      omega
    · exact hne he
    · rw [he,one_mul] at hs
      omega
  change T.card = 3 ∨ T.card = 5
  omega



private theorem unique_value (x y u v w s t r s' t' r' : ℤ)
    (hx : 0 < x) (hxu : x < u) (hy : 0 < y) (hyu : y < u)
    (huv : u < v) (hvw : v < w)
    (hs : s = -1 ∨ s = 1) (ht : t = -1 ∨ t = 1) (hr : r = -1 ∨ r = 1)
    (hs' : s' = -1 ∨ s' = 1) (ht' : t' = -1 ∨ t' = 1) (hr' : r' = -1 ∨ r' = 1)
    (he : x = s*u+t*v+r*w) (he' : y = s'*u+t'*v+r'*w) : x=y := by
  rcases hs with rfl|rfl <;> rcases ht with rfl|rfl <;> rcases hr with rfl|rfl <;>
    rcases hs' with rfl|rfl <;> rcases ht' with rfl|rfl <;> rcases hr' with rfl|rfl <;>
    simp only [neg_one_mul,one_mul] at he he' <;> omega

private theorem sorted_triples_equal (u v w u' v' w' : ℤ)
    (huv : u < v) (hvw : v < w) (huv' : u' < v') (hvw' : v' < w')
    (he : ({u,v,w} : Finset ℤ) = {u',v',w'}) :
    u=u' ∧ v=v' ∧ w=w' := by
  have hu : u ∈ ({u',v',w'} : Finset ℤ) := by rw [← he]; simp
  have hu' : u' ∈ ({u,v,w} : Finset ℤ) := by rw [he]; simp
  have hw : w ∈ ({u',v',w'} : Finset ℤ) := by rw [← he]; simp
  have hw' : w' ∈ ({u,v,w} : Finset ℤ) := by rw [he]; simp
  have hv : v ∈ ({u',v',w'} : Finset ℤ) := by rw [← he]; simp
  simp only [Finset.mem_insert,Finset.mem_singleton] at hu hu' hw hw' hv
  have hgu : u=u' := by
    rcases hu with h|h|h <;> rcases hu' with h'|h'|h' <;> omega
  have hgw : w=w' := by
    rcases hw with h|h|h <;> rcases hw' with h'|h'|h' <;> omega
  exact ⟨hgu,by rcases hv with h|h|h <;> omega,hgw⟩

theorem count_smaller_signed_triples (B X : Finset ℤ)
    (h : ∀ x ∈ X, ∃ u v w s t r : ℤ,
      u ∈ B ∧ v ∈ B ∧ w ∈ B ∧ 0 < x ∧ x < u ∧ u < v ∧ v < w ∧
      (s = -1 ∨ s = 1) ∧ (t = -1 ∨ t = 1) ∧ (r = -1 ∨ r = 1) ∧
      x = s*u+t*v+r*w) :
    X.card ≤ Nat.choose B.card 3 := by
  classical
  let R : ℤ → Finset ℤ → Prop := fun x T =>
    ∃ u v w s t r : ℤ, T = {u,v,w} ∧
      0 < x ∧ x < u ∧ u < v ∧ v < w ∧
      (s = -1 ∨ s = 1) ∧ (t = -1 ∨ t = 1) ∧ (r = -1 ∨ r = 1) ∧
      x = s*u+t*v+r*w
  have hex : ∀ x ∈ X, ∃ T ∈ B.powersetCard 3, R x T := by
    intro x hx
    obtain ⟨u,v,w,s,t,r,hu,hv,hw,hx0,hxu,huv,hvw,hs,ht,hr,he⟩ := h x hx
    refine ⟨{u,v,w},Finset.mem_powersetCard.mpr ⟨?_,?_⟩,u,v,w,s,t,r,rfl,hx0,hxu,huv,hvw,hs,ht,hr,he⟩
    · intro z hz
      simp only [Finset.mem_insert,Finset.mem_singleton] at hz
      rcases hz with rfl|rfl|rfl <;> assumption
    · rw [Finset.card_insert_of_notMem (by simp; omega),Finset.card_insert_of_notMem (by simp; omega),Finset.card_singleton]
  let F : ℤ → Finset ℤ := fun x => if hx : x ∈ X then Classical.choose (hex x hx) else ∅
  have hF : ∀ x ∈ X, F x ∈ B.powersetCard 3 ∧ R x (F x) := by
    intro x hx
    simp only [F,dif_pos hx]
    exact Classical.choose_spec (hex x hx)
  have hinj : Set.InjOn F ↑X := by
    intro x hx y hy he
    obtain ⟨u,v,w,s,t,r,heT,hx0,hxu,huv,hvw,hs,ht,hr,hex⟩ := (hF x hx).2
    obtain ⟨u',v',w',s',t',r',heT',hy0,hyu,huv',hvw',hs',ht',hr',hey⟩ := (hF y hy).2
    have hT : ({u,v,w} : Finset ℤ) = {u',v',w'} := heT.symm.trans (he.trans heT')
    obtain ⟨hue,hve,hwe⟩ := sorted_triples_equal u v w u' v' w' huv hvw huv' hvw' hT
    subst u'
    subst v'
    subst w'
    exact unique_value x y u v w s t r s' t' r' hx0 hxu hy0 hyu huv hvw hs ht hr hs' ht' hr' hex hey
  have hsub : X.image F ⊆ B.powersetCard 3 := by
    intro T hT
    obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hT
    exact (hF x hx).1
  rw [← Finset.card_image_of_injOn hinj]
  calc
    (X.image F).card ≤ (B.powersetCard 3).card := Finset.card_le_card hsub
    _ = Nat.choose B.card 3 := by simp



private theorem list_length_three (l : List ℤ) (h : l.length=3) :
    ∃ a b c, l=[a,b,c] := by
  rcases l with _ | ⟨a,l⟩
  · simp at h
  rcases l with _ | ⟨b,l⟩
  · simp at h
  rcases l with _ | ⟨c,l⟩
  · simp at h
  rcases l with _ | ⟨d,l⟩
  · exact ⟨a,b,c,rfl⟩
  · simp at h

theorem sorted_triple_from_ternary_support (B : Finset ℤ) (x : ℤ) (f : ℤ → ℤ)
    (hx : 0 < x) (hf : ∀ z ∈ B, f z = -1 ∨ f z = 0 ∨ f z = 1)
    (hl : ∀ z ∈ B, f z ≠ 0 → x < z)
    (heq : x = ∑ z ∈ B, f z * z)
    (hc : (B.filter (fun z => f z ≠ 0)).card = 3) :
    ∃ u v w s t r : ℤ, u∈B ∧ v∈B ∧ w∈B ∧ 0<x ∧ x<u ∧ u<v ∧ v<w ∧
      (s = -1 ∨ s = 1) ∧ (t = -1 ∨ t = 1) ∧ (r = -1 ∨ r = 1) ∧ x = s*u+t*v+r*w := by
  classical
  let T := B.filter (fun z => f z ≠ 0)
  let L := T.sort (fun x y : ℤ => x≤y)
  have hs : L.Pairwise (fun x y => x<y) := List.sortedLT_iff_pairwise.mp (Finset.sortedLT_sort T)
  have hlen : L.length=3 := by simpa [L,T] using hc
  obtain ⟨u,v,w,hL⟩ := list_length_three L hlen
  have hu : u ∈ T := by
    have hu : u ∈ L := by rw [hL]; simp
    simpa [L] using hu
  have hv : v ∈ T := by
    have hv : v ∈ L := by rw [hL]; simp
    simpa [L] using hv
  have hw : w ∈ T := by
    have hw : w ∈ L := by rw [hL]; simp
    simpa [L] using hw
  rw [hL] at hs
  have huv : u<v := (List.pairwise_cons.mp hs).1 _ (by simp)
  have hvw : v<w := (List.pairwise_cons.mp (List.pairwise_cons.mp hs).2).1 _ (by simp)
  have huB := (Finset.mem_filter.mp hu).1
  have hvB := (Finset.mem_filter.mp hv).1
  have hwB := (Finset.mem_filter.mp hw).1
  have sign : ∀ y∈T, f y = -1 ∨ f y = 1 := by
    intro y hy
    rcases hf y (Finset.mem_filter.mp hy).1 with h|h|h
    · exact Or.inl h
    · exact False.elim ((Finset.mem_filter.mp hy).2 h)
    · exact Or.inr h
  have hT : T = {u,v,w} := by
    ext y
    have hmem : y ∈ L ↔ y ∈ T := by simp [L]
    rw [hL] at hmem
    simpa using hmem.symm
  have hsum : x = ∑ z ∈ T, f z * z := by
    rw [heq]
    symm
    apply Finset.sum_subset (Finset.filter_subset _ _)
    intro z hz hzt
    have hf0 : f z = 0 := by
      by_contra h
      exact hzt (Finset.mem_filter.mpr ⟨hz,h⟩)
    simp [hf0]
  rw [hT, Finset.sum_insert (by simp; omega), Finset.sum_insert (by simp; omega), Finset.sum_singleton] at hsum
  exact ⟨u,v,w,f u,f v,f w,huB,hvB,hwB,hx,hl u huB (Finset.mem_filter.mp hu).2,huv,hvw,sign u hu,sign v hv,sign w hw,by omega⟩


theorem odd19_basis_card_five (P B : Finset ℤ)
    (hc : 19 ≤ P.card)
    (hp : ∀ x∈P, 0<x ∧ x%2=1)
    (hBP : B ⊆ P) (hB : B.card ≤ 5)
    (hrej : ∀ x∈P, x∉B → ∃ f : ℤ → ℤ,
      (∀ z∈B, f z = -1 ∨ f z = 0 ∨ f z = 1) ∧
      (∀ z∈B, f z ≠ 0 → x<z) ∧ x = ∑ z ∈ B, f z*z) :
    B.card = 5 := by
  classical
  by_contra hn
  have hb4 : B.card ≤ 4 := by omega
  let X := P \ B
  have htr : ∀ x ∈ X, ∃ u v w s t r : ℤ,
      u ∈ B ∧ v ∈ B ∧ w ∈ B ∧ 0 < x ∧ x < u ∧ u < v ∧ v < w ∧
      (s = -1 ∨ s = 1) ∧ (t = -1 ∨ t = 1) ∧ (r = -1 ∨ r = 1) ∧
      x = s*u+t*v+r*w := by
    intro x hx
    obtain ⟨hxp,hxn⟩ := Finset.mem_sdiff.mp hx
    obtain ⟨f,hf,hl,he⟩ := hrej x hxp hxn
    have hsup := odd_greedy_rejection_support B x f (hp x hxp).1 (hp x hxp).2
      (fun z hz => (hp z (hBP hz)).2) hB hf hl he
    have hsupBound := Finset.card_le_card (Finset.filter_subset (fun z => f z ≠ 0) B)
    have hs3 : (B.filter (fun z => f z ≠ 0)).card = 3 := by omega
    exact sorted_triple_from_ternary_support B x f (hp x hxp).1 hf hl he hs3
  have hX := count_smaller_signed_triples B X htr
  have hchoose : Nat.choose B.card 3 ≤ 4 := by
    have he : B.card=0 ∨ B.card=1 ∨ B.card=2 ∨ B.card=3 ∨ B.card=4 := by omega
    rcases he with h|h|h|h|h <;> rw [h] <;> decide
  have hsum : X.card+B.card=P.card := by
    change (P \ B).card + B.card = P.card
    rw [Finset.card_sdiff_of_subset hBP]
    have hh := Finset.card_le_card hBP
    omega
  omega
