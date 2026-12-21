import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Int.Basic
import Mathlib.Tactic.NormNum
import Std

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
