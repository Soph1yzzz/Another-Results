import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Sort
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring
import Lean.Elab.Tactic.Omega

namespace AffineFourteen

def Good (S : Finset ℤ) : Prop :=
  ∀ A ⊆ S, ∀ B ⊆ S, A.card = B.card → A.sum id = B.sum id → A = B

def Contains (S : Finset ℤ) (k : ℕ) : Prop :=
  ∃ T ⊆ S, T.card = k ∧ Good T

theorem small_cancel {T : Finset ℤ} (h :
    ∀ U ⊆ T, ∀ V ⊆ T, Disjoint U V → U.card = V.card →
      U.sum id = V.sum id → 2 ≤ U.card → False) : Good T := by
  intro A ha B hb hc he
  let U := A \ B
  let V := B \ A
  have eqn : U.card = V.card := Finset.card_sdiff_eq_card_sdiff_iff.mpr hc
  have eqs : U.sum id = V.sum id := by
    have h1 := Finset.sum_sdiff (Finset.inter_subset_left (s₁:=A) (s₂:=B)) (f:=id)
    have h2 := Finset.sum_sdiff (Finset.inter_subset_right (s₁:=A) (s₂:=B)) (f:=id)
    have h3 : U.sum id + (A ∩ B).sum id = A.sum id := by simpa [U] using h1
    have h4 : V.sum id + (A ∩ B).sum id = B.sum id := by simpa [V] using h2
    omega
  have hd : Disjoint U V := Finset.disjoint_left.mpr (fun x hu hv =>
    (Finset.mem_sdiff.mp hu).2 (Finset.mem_sdiff.mp hv).1)
  have hz : U.card = 0 := by
    by_cases h2 : 2 ≤ U.card
    · exact (h _ (Finset.sdiff_subset.trans ha) _ (Finset.sdiff_subset.trans hb)
        hd eqn eqs h2).elim
    by_contra h0
    obtain ⟨u,hu⟩ := Finset.card_eq_one.mp (show U.card = 1 by omega)
    obtain ⟨v,hv⟩ := Finset.card_eq_one.mp (show V.card = 1 by omega)
    rw [hu,hv] at eqs hd
    simp at eqs
    subst v
    exact Finset.disjoint_left.mp hd (Finset.mem_singleton_self u) (Finset.mem_singleton_self u)
  exact Finset.Subset.antisymm
    (Finset.sdiff_eq_empty_iff_subset.mp (Finset.card_eq_zero.mp hz))
    (Finset.sdiff_eq_empty_iff_subset.mp (Finset.card_eq_zero.mp (eqn.symm.trans hz)))

def OrderedPairs (T : Finset ℤ) : Prop :=
  ∀ a ∈ T, ∀ b ∈ T, ∀ c ∈ T, ∀ d ∈ T, a < b → b < c → c < d → a+d ≠ b+c

theorem pair_order {T : Finset ℤ} (hc : T.card = 2) :
    ∃ a b : ℤ, a < b ∧ T = {a,b} := by
  obtain ⟨a,b,hn,he⟩ := Finset.card_eq_two.mp hc
  by_cases hab : a < b
  · exact ⟨a,b,hab,he⟩
  exact ⟨b,a,by omega, by rw [he,Finset.pair_comm]⟩

theorem no_pair {T : Finset ℤ} (hp : OrderedPairs T) {U V : Finset ℤ}
    (hu : U ⊆ T) (hv : V ⊆ T) (hd : Disjoint U V) (he : U.sum id = V.sum id)
    (cu : U.card = 2) (cv : V.card = 2) : False := by
  obtain ⟨a,b,hab,rfl⟩ := pair_order cu
  obtain ⟨c,d,hcd,rfl⟩ := pair_order cv
  have ha := hu (Finset.mem_insert_self a {b})
  have hb := hu (show b ∈ ({a,b} : Finset ℤ) by simp)
  have hc := hv (Finset.mem_insert_self c {d})
  have hd' := hv (show d ∈ ({c,d} : Finset ℤ) by simp)
  have hn : a ≠ c := by
    intro heq
    exact Finset.disjoint_left.mp hd (Finset.mem_insert_self a {b}) (by simp [heq])
  simp [hab.ne,hcd.ne] at he
  by_cases h : a < c
  · exact hp a ha c hc d hd' b hb h hcd (by omega) he
  exact hp c hc a ha b hb d hd' (by omega) hab (by omega) he.symm

theorem five {T : Finset ℤ} (hc : T.card = 5) (hp : OrderedPairs T) : Good T := by
  apply small_cancel
  intro U hu V hv hd hn he hl
  have hm := Finset.card_le_card (Finset.union_subset hu hv)
  rw [Finset.card_union_of_disjoint hd] at hm
  exact no_pair hp hu hv hd he (by omega) (by omega)

abbrev Clash5 (a b c d e : ℤ) : Prop :=
  a+d=b+c ∨ a+e=b+c ∨ a+e=b+d ∨ a+e=c+d ∨ b+e=c+d

theorem hit5 {S : Finset ℤ} (hf : ¬ Contains S 5)
    {a b c d e : ℤ} (ha : a∈S) (hb : b∈S) (hc : c∈S) (hd : d∈S) (he : e∈S)
    (hab : a<b) (hbc : b<c) (hcd : c<d) (hde : d<e) : Clash5 a b c d e := by
  have ht : ({a,b,c,d,e}:Finset ℤ).card = 5 := by
    rw [Finset.card_insert_of_notMem (by simp; omega),
        Finset.card_insert_of_notMem (by simp; omega),
        Finset.card_insert_of_notMem (by simp; omega),
        Finset.card_insert_of_notMem (by simp; omega), Finset.card_singleton]
  by_contra hm
  apply hf
  refine ⟨{a,b,c,d,e},?_,ht,five ht ?_⟩
  · exact Finset.insert_subset ha (Finset.insert_subset hb (Finset.insert_subset hc (Finset.insert_subset hd (Finset.singleton_subset_iff.mpr he))))
  intro x hx y hy z hz w hw hxy hyz hzw heq
  simp only [Finset.mem_insert, Finset.mem_singleton] at hx hy hz hw
  apply hm
  rcases hx with rfl|rfl|rfl|rfl|rfl <;> rcases hy with rfl|rfl|rfl|rfl|rfl
  all_goals try (clear hz hw; exfalso; omega)
  all_goals rcases hz with rfl|rfl|rfl|rfl|rfl
  all_goals try (clear hw; exfalso; omega)
  all_goals rcases hw with rfl|rfl|rfl|rfl|rfl
  all_goals first
    | exact Or.inl heq
    | exact Or.inr (Or.inl heq)
    | exact Or.inr (Or.inr (Or.inl heq))
    | exact Or.inr (Or.inr (Or.inr (Or.inl heq)))
    | exact Or.inr (Or.inr (Or.inr (Or.inr heq)))
    | (exfalso; omega)


structure Seven (S : Finset ℤ) where
  a : ℤ
  b : ℤ
  c : ℤ
  d : ℤ
  e : ℤ
  f : ℤ
  g : ℤ
  ha : a ∈ S
  hb : b ∈ S
  hc : c ∈ S
  hd : d ∈ S
  he : e ∈ S
  hf : f ∈ S
  hg : g ∈ S
  ord : a < b ∧ b < c ∧ c < d ∧ d < e ∧ e < f ∧ f < g
  bad : ¬ Contains S 5

def Shape {S : Finset ℤ} (t : Seven S) : Prop :=
  t.a+t.g=t.d+t.d ∧ t.b+t.f=t.d+t.d ∧ t.c+t.e=t.d+t.d ∧ t.e+t.f=t.d+t.g

theorem q0 {S : Finset ℤ} (t : Seven S) (e0 : (t.f-t.e) - (t.g-t.f) = 0) (e1 : (t.e-t.d) + (-2)*(t.g-t.f) = 0) (e2 : (t.d-t.c) - (t.g-t.f) = 0) (e3 : (t.c-t.b) - (t.g-t.f) = 0) (e4 : (t.b-t.a) - (t.g-t.f) = 0) : Shape t := by
  have ord := t.ord
  unfold Shape
  rcases hit5 t.bad t.ha t.hd t.he t.hf t.hg (by omega) (by omega) (by omega) (by omega) with z|z|z|z|z <;> omega

theorem q1 {S : Finset ℤ} (t : Seven S) (e0 : (t.f-t.e) - (t.g-t.f) = 0) (e1 : (t.e-t.d) - (t.g-t.f) = 0) (e2 : (t.d-t.c) - (t.g-t.f) = 0) (e3 : (t.c-t.b) + (-2)*(t.g-t.f) = 0) (e4 : (t.b-t.a) - (t.g-t.f) = 0) : Shape t := by
  have ord := t.ord
  unfold Shape
  rcases hit5 t.bad t.ha t.hc t.he t.hf t.hg (by omega) (by omega) (by omega) (by omega) with z|z|z|z|z <;> omega

theorem q2 {S : Finset ℤ} (t : Seven S) (e0 : 2*(t.f-t.e) - (t.g-t.f) = 0) (e1 : 2*(t.e-t.d) - (t.g-t.f) = 0) (e2 : 2*(t.d-t.c) - (t.g-t.f) = 0) (e3 : (t.c-t.b) - (t.g-t.f) = 0) (e4 : 2*(t.b-t.a) - (t.g-t.f) = 0) : Shape t := by
  have ord := t.ord
  unfold Shape
  rcases hit5 t.bad t.ha t.hb t.hd t.hf t.hg (by omega) (by omega) (by omega) (by omega) with z|z|z|z|z <;> omega

theorem q3 {S : Finset ℤ} (t : Seven S) (e0 : -(t.d-t.c) + (t.g-t.f) = 0) (e1 : (t.f-t.e) - (t.g-t.f) = 0) (e2 : (t.e-t.d) - (t.g-t.f) = 0) (e3 : (t.c-t.b) - (t.g-t.f) = 0) (e4 : (t.b-t.a) + (-2)*(t.g-t.f) = 0) : Shape t := by
  have ord := t.ord
  unfold Shape
  rcases hit5 t.bad t.ha t.hc t.he t.hf t.hg (by omega) (by omega) (by omega) (by omega) with z|z|z|z|z <;> omega

theorem q4 {S : Finset ℤ} (t : Seven S) (e0 : (t.e-t.d) + (-2)*(t.f-t.e) = 0) (e1 : (t.d-t.c) - (t.f-t.e) = 0) (e2 : (t.c-t.b) - (t.f-t.e) = 0) (e3 : (t.b-t.a) - (t.f-t.e) = 0) : Shape t := by
  have ord := t.ord
  unfold Shape
  rcases hit5 t.bad t.ha t.hb t.hc t.he t.hg (by omega) (by omega) (by omega) (by omega) with z|z|z|z|z
  · omega
  · omega
  · omega
  · exact q0 t (by omega) (by omega) (by omega) (by omega) (by omega)
  · omega

theorem q5 {S : Finset ℤ} (t : Seven S) (e0 : (t.e-t.d) + (-2)*(t.f-t.e) - (t.g-t.f) = 0) (e1 : (t.d-t.c) - (t.f-t.e) = 0) (e2 : (t.c-t.b) - (t.f-t.e) - (t.g-t.f) = 0) (e3 : (t.b-t.a) - (t.f-t.e) = 0) : Shape t := by
  have ord := t.ord
  unfold Shape
  rcases hit5 t.bad t.ha t.hb t.hd t.he t.hg (by omega) (by omega) (by omega) (by omega) with z|z|z|z|z <;> omega

theorem q6 {S : Finset ℤ} (t : Seven S) (e0 : (t.e-t.d) - (t.f-t.e) - (t.g-t.f) = 0) (e1 : (t.d-t.c) - (t.f-t.e) = 0) (e2 : (t.c-t.b) - (t.g-t.f) = 0) (e3 : (t.b-t.a) - (t.f-t.e) = 0) : Shape t := by
  have ord := t.ord
  unfold Shape
  rcases hit5 t.bad t.ha t.hd t.he t.hf t.hg (by omega) (by omega) (by omega) (by omega) with z|z|z|z|z <;> omega

theorem q7 {S : Finset ℤ} (t : Seven S) (e0 : -(t.d-t.c) + (t.f-t.e) = 0) (e1 : (t.e-t.d) - (t.f-t.e) = 0) (e2 : (t.c-t.b) + (-2)*(t.f-t.e) = 0) (e3 : (t.b-t.a) - (t.f-t.e) = 0) : Shape t := by
  have ord := t.ord
  unfold Shape
  rcases hit5 t.bad t.ha t.hb t.hc t.he t.hg (by omega) (by omega) (by omega) (by omega) with z|z|z|z|z
  · omega
  · omega
  · omega
  · exact q2 t (by omega) (by omega) (by omega) (by omega) (by omega)
  · exact q1 t (by omega) (by omega) (by omega) (by omega) (by omega)

theorem q8 {S : Finset ℤ} (t : Seven S) (e0 : -(t.c-t.b) + (t.f-t.e) = 0) (e1 : (t.e-t.d) - (t.f-t.e) - (t.g-t.f) = 0) (e2 : (t.d-t.c) - (t.f-t.e) - (t.g-t.f) = 0) (e3 : (t.b-t.a) - (t.f-t.e) - (t.g-t.f) = 0) : Shape t := by
  have ord := t.ord
  unfold Shape
  rcases hit5 t.bad t.ha t.hb t.hd t.hf t.hg (by omega) (by omega) (by omega) (by omega) with z|z|z|z|z <;> omega

theorem q9 {S : Finset ℤ} (t : Seven S) (e0 : -(t.c-t.b) + (t.f-t.e) + (t.g-t.f) = 0) (e1 : (t.e-t.d) - (t.f-t.e) = 0) (e2 : (t.d-t.c) - (t.f-t.e) = 0) (e3 : (t.b-t.a) - (t.f-t.e) = 0) : Shape t := by
  have ord := t.ord
  unfold Shape
  rcases hit5 t.bad t.ha t.hb t.hc t.hf t.hg (by omega) (by omega) (by omega) (by omega) with z|z|z|z|z
  · omega
  · omega
  · exact q1 t (by omega) (by omega) (by omega) (by omega) (by omega)
  · omega
  · omega

theorem q10 {S : Finset ℤ} (t : Seven S) (e0 : (t.e-t.d) - (t.f-t.e) = 0) (e1 : (t.d-t.c) - (t.f-t.e) = 0) (e2 : (t.c-t.b) - (t.g-t.f) = 0) (e3 : (t.b-t.a) - (t.f-t.e) = 0) : Shape t := by
  have ord := t.ord
  unfold Shape
  rcases hit5 t.bad t.ha t.hb t.hd t.hf t.hg (by omega) (by omega) (by omega) (by omega) with z|z|z|z|z <;> omega

theorem q11 {S : Finset ℤ} (t : Seven S) (e0 : (t.e-t.d) - (t.f-t.e) - (t.g-t.f) = 0) (e1 : (t.d-t.c) - (t.f-t.e) - (t.g-t.f) = 0) (e2 : (t.c-t.b) - (t.f-t.e) = 0) (e3 : (t.b-t.a) - (t.f-t.e) - (t.g-t.f) = 0) : Shape t := by
  have ord := t.ord
  unfold Shape
  rcases hit5 t.bad t.ha t.hb t.hd t.hf t.hg (by omega) (by omega) (by omega) (by omega) with z|z|z|z|z <;> omega

theorem q12 {S : Finset ℤ} (t : Seven S) (e0 : (t.f-t.e) - (t.g-t.f) = 0) (e1 : (t.d-t.c) - (t.g-t.f) = 0) (e2 : (t.c-t.b) + (-2)*(t.g-t.f) = 0) (e3 : (t.b-t.a) - (t.g-t.f) = 0) : Shape t := by
  have ord := t.ord
  unfold Shape
  rcases hit5 t.bad t.ha t.hc t.he t.hf t.hg (by omega) (by omega) (by omega) (by omega) with z|z|z|z|z <;> omega

theorem q13 {S : Finset ℤ} (t : Seven S) (e0 : (t.f-t.e) - (t.g-t.f) = 0) (e1 : (t.d-t.c) - (t.g-t.f) = 0) (e2 : (t.c-t.b) - (t.g-t.f) = 0) (e3 : (t.b-t.a) - (t.g-t.f) = 0) : Shape t := by
  have ord := t.ord
  unfold Shape
  rcases hit5 t.bad t.ha t.hd t.he t.hf t.hg (by omega) (by omega) (by omega) (by omega) with z|z|z|z|z <;> omega

theorem q14 {S : Finset ℤ} (t : Seven S) (e0 : -(t.d-t.c) + (t.f-t.e) = 0) (e1 : (t.e-t.d) + (t.f-t.e) - (t.g-t.f) = 0) (e2 : (t.c-t.b) - (t.g-t.f) = 0) (e3 : (t.b-t.a) - (t.g-t.f) = 0) : Shape t := by
  have ord := t.ord
  unfold Shape
  rcases hit5 t.bad t.ha t.hd t.he t.hf t.hg (by omega) (by omega) (by omega) (by omega) with z|z|z|z|z <;> omega

theorem q15 {S : Finset ℤ} (t : Seven S) (e0 : (t.e-t.d) + (t.f-t.e) - (t.g-t.f) = 0) (e1 : (t.d-t.c) - (t.f-t.e) = 0) (e2 : (t.c-t.b) - (t.g-t.f) = 0) (e3 : (t.b-t.a) - (t.g-t.f) = 0) : Shape t := by
  have ord := t.ord
  unfold Shape
  rcases hit5 t.bad t.ha t.hd t.he t.hf t.hg (by omega) (by omega) (by omega) (by omega) with z|z|z|z|z <;> omega

theorem q16 {S : Finset ℤ} (t : Seven S) (e0 : -(t.b-t.a) + (t.g-t.f) = 0) (e1 : -(t.d-t.c) + (t.g-t.f) = 0) (e2 : (t.e-t.d) - (t.f-t.e) - (t.g-t.f) = 0) (e3 : (t.c-t.b) - (t.f-t.e) - (t.g-t.f) = 0) : Shape t := by
  have ord := t.ord
  unfold Shape
  rcases hit5 t.bad t.ha t.hb t.hd t.he t.hg (by omega) (by omega) (by omega) (by omega) with z|z|z|z|z <;> omega

theorem q17 {S : Finset ℤ} (t : Seven S) (e0 : -(t.b-t.a) + (t.g-t.f) = 0) (e1 : -(t.d-t.c) + (t.g-t.f) = 0) (e2 : (t.e-t.d) - (t.f-t.e) = 0) (e3 : (t.c-t.b) - (t.f-t.e) = 0) : Shape t := by
  have ord := t.ord
  unfold Shape
  rcases hit5 t.bad t.ha t.hc t.hd t.he t.hf (by omega) (by omega) (by omega) (by omega) with z|z|z|z|z <;> omega

theorem q18 {S : Finset ℤ} (t : Seven S) (e0 : -(t.c-t.b) + (t.e-t.d) = 0) (e1 : -(t.d-t.c) + (t.g-t.f) = 0) (e2 : (t.f-t.e) - (t.g-t.f) = 0) (e3 : (t.b-t.a) - (t.e-t.d) - (t.g-t.f) = 0) : Shape t := by
  have ord := t.ord
  unfold Shape
  rcases hit5 t.bad t.ha t.hb t.hc t.hd t.hg (by omega) (by omega) (by omega) (by omega) with z|z|z|z|z
  · omega
  · omega
  · omega
  · exact q3 t (by omega) (by omega) (by omega) (by omega) (by omega)
  · omega

theorem q19 {S : Finset ℤ} (t : Seven S) (e0 : (t.e-t.d) + (t.f-t.e) - (t.g-t.f) = 0) (e1 : (t.d-t.c) - (t.f-t.e) = 0) (e2 : (t.c-t.b) + (t.f-t.e) - (t.g-t.f) = 0) (e3 : (t.b-t.a) - (t.f-t.e) = 0) : Shape t := by
  have ord := t.ord
  unfold Shape
  rcases hit5 t.bad t.ha t.hb t.hc t.he t.hg (by omega) (by omega) (by omega) (by omega) with z|z|z|z|z <;> omega

theorem q20 {S : Finset ℤ} (t : Seven S) (e0 : (t.e-t.d) - (t.g-t.f) = 0) (e1 : (t.d-t.c) - (t.f-t.e) = 0) (e2 : (t.c-t.b) - (t.g-t.f) = 0) (e3 : (t.b-t.a) - (t.f-t.e) = 0) : Shape t := by
  have ord := t.ord
  unfold Shape
  rcases hit5 t.bad t.ha t.hb t.hd t.hf t.hg (by omega) (by omega) (by omega) (by omega) with z|z|z|z|z <;> omega

theorem q21 {S : Finset ℤ} (t : Seven S) (e0 : (t.e-t.d) - (t.g-t.f) = 0) (e1 : (t.d-t.c) - (t.f-t.e) + (t.g-t.f) = 0) (e2 : (t.c-t.b) - (t.g-t.f) = 0) (e3 : (t.b-t.a) - (t.f-t.e) + (t.g-t.f) = 0) : Shape t := by
  have ord := t.ord
  unfold Shape
  rcases hit5 t.bad t.ha t.hb t.hc t.he t.hg (by omega) (by omega) (by omega) (by omega) with z|z|z|z|z <;> omega

theorem q22 {S : Finset ℤ} (t : Seven S) (e0 : (t.e-t.d) - (t.f-t.e) = 0) (e1 : (t.c-t.b) + (t.d-t.c) - (t.f-t.e) = 0) (e2 : (t.b-t.a) - (t.d-t.c) = 0) : Shape t := by
  have ord := t.ord
  unfold Shape
  rcases hit5 t.bad t.ha t.hb t.hc t.he t.hg (by omega) (by omega) (by omega) (by omega) with z|z|z|z|z <;> omega

theorem q23 {S : Finset ℤ} (t : Seven S) (e0 : (t.d-t.c) - (t.e-t.d) + (t.f-t.e) = 0) (e1 : (t.c-t.b) - (t.f-t.e) = 0) (e2 : (t.b-t.a) - (t.e-t.d) + (t.f-t.e) = 0) : Shape t := by
  have ord := t.ord
  unfold Shape
  rcases hit5 t.bad t.ha t.hb t.hd t.he t.hf (by omega) (by omega) (by omega) (by omega) with z|z|z|z|z
  · omega
  · omega
  · exact q4 t (by omega) (by omega) (by omega) (by omega)
  · omega
  · omega

theorem q24 {S : Finset ℤ} (t : Seven S) (e0 : (t.d-t.c) - (t.f-t.e) = 0) (e1 : (t.c-t.b) - (t.e-t.d) + (t.f-t.e) = 0) (e2 : (t.b-t.a) - (t.f-t.e) = 0) : Shape t := by
  have ord := t.ord
  unfold Shape
  rcases hit5 t.bad t.ha t.hb t.hc t.he t.hg (by omega) (by omega) (by omega) (by omega) with z|z|z|z|z
  · omega
  · omega
  · omega
  · exact q6 t (by omega) (by omega) (by omega) (by omega)
  · exact q5 t (by omega) (by omega) (by omega) (by omega)

theorem q25 {S : Finset ℤ} (t : Seven S) (e0 : (t.e-t.d) - (t.f-t.e) = 0) (e1 : (t.c-t.b) + (-2)*(t.f-t.e) = 0) (e2 : (t.b-t.a) - (t.f-t.e) = 0) : Shape t := by
  have ord := t.ord
  unfold Shape
  rcases hit5 t.bad t.ha t.hc t.hd t.he t.hf (by omega) (by omega) (by omega) (by omega) with z|z|z|z|z
  · omega
  · omega
  · omega
  · omega
  · exact q7 t (by omega) (by omega) (by omega) (by omega)

theorem q26 {S : Finset ℤ} (t : Seven S) (e0 : -(t.b-t.a) + (t.e-t.d) = 0) (e1 : -(t.c-t.b) + (t.f-t.e) = 0) (e2 : (t.d-t.c) - (t.e-t.d) = 0) : Shape t := by
  have ord := t.ord
  unfold Shape
  rcases hit5 t.bad t.ha t.hb t.hc t.he t.hg (by omega) (by omega) (by omega) (by omega) with z|z|z|z|z
  · omega
  · omega
  · exact q8 t (by omega) (by omega) (by omega) (by omega)
  · omega
  · omega

theorem q27 {S : Finset ℤ} (t : Seven S) (e0 : -(t.b-t.a) + (t.e-t.d) = 0) (e1 : (t.d-t.c) - (t.e-t.d) = 0) (e2 : (t.c-t.b) + (t.e-t.d) - (t.f-t.e) = 0) : Shape t := by
  have ord := t.ord
  unfold Shape
  rcases hit5 t.bad t.ha t.hb t.hc t.he t.hg (by omega) (by omega) (by omega) (by omega) with z|z|z|z|z <;> omega

theorem q28 {S : Finset ℤ} (t : Seven S) (e0 : (t.e-t.d) - (t.f-t.e) = 0) (e1 : (t.d-t.c) - (t.f-t.e) = 0) (e2 : (t.b-t.a) - (t.f-t.e) = 0) : Shape t := by
  have ord := t.ord
  unfold Shape
  rcases hit5 t.bad t.ha t.hb t.hc t.he t.hg (by omega) (by omega) (by omega) (by omega) with z|z|z|z|z
  · omega
  · omega
  · omega
  · exact q10 t (by omega) (by omega) (by omega) (by omega)
  · exact q9 t (by omega) (by omega) (by omega) (by omega)

theorem q29 {S : Finset ℤ} (t : Seven S) (e0 : -(t.b-t.a) + (t.e-t.d) = 0) (e1 : (t.d-t.c) - (t.e-t.d) = 0) (e2 : (t.c-t.b) - (t.f-t.e) = 0) : Shape t := by
  have ord := t.ord
  unfold Shape
  rcases hit5 t.bad t.ha t.hb t.hc t.he t.hg (by omega) (by omega) (by omega) (by omega) with z|z|z|z|z
  · omega
  · omega
  · exact q11 t (by omega) (by omega) (by omega) (by omega)
  · omega
  · omega

theorem q30 {S : Finset ℤ} (t : Seven S) (e0 : -(t.c-t.b) + (t.f-t.e) = 0) (e1 : (t.d-t.c) - (t.f-t.e) - (t.g-t.f) = 0) (e2 : (t.b-t.a) - (t.f-t.e) - (t.g-t.f) = 0) : Shape t := by
  have ord := t.ord
  unfold Shape
  rcases hit5 t.bad t.ha t.hc t.he t.hf t.hg (by omega) (by omega) (by omega) (by omega) with z|z|z|z|z <;> omega

theorem q31 {S : Finset ℤ} (t : Seven S) (e0 : -(t.c-t.b) + (t.f-t.e) = 0) (e1 : (t.d-t.c) - (t.g-t.f) = 0) (e2 : (t.b-t.a) - (t.g-t.f) = 0) : Shape t := by
  have ord := t.ord
  unfold Shape
  rcases hit5 t.bad t.ha t.hd t.he t.hf t.hg (by omega) (by omega) (by omega) (by omega) with z|z|z|z|z <;> omega

theorem q32 {S : Finset ℤ} (t : Seven S) (e0 : -(t.c-t.b) + (t.f-t.e) + (t.g-t.f) = 0) (e1 : (t.d-t.c) - (t.f-t.e) = 0) (e2 : (t.b-t.a) - (t.f-t.e) = 0) : Shape t := by
  have ord := t.ord
  unfold Shape
  rcases hit5 t.bad t.ha t.hb t.hc t.hf t.hg (by omega) (by omega) (by omega) (by omega) with z|z|z|z|z
  · omega
  · omega
  · exact q12 t (by omega) (by omega) (by omega) (by omega)
  · omega
  · omega

theorem q33 {S : Finset ℤ} (t : Seven S) (e0 : (t.d-t.c) - (t.f-t.e) = 0) (e1 : (t.c-t.b) - (t.g-t.f) = 0) (e2 : (t.b-t.a) - (t.f-t.e) = 0) : Shape t := by
  have ord := t.ord
  unfold Shape
  rcases hit5 t.bad t.ha t.hb t.hd t.hf t.hg (by omega) (by omega) (by omega) (by omega) with z|z|z|z|z
  · omega
  · omega
  · exact q13 t (by omega) (by omega) (by omega) (by omega)
  · omega
  · omega

theorem q34 {S : Finset ℤ} (t : Seven S) (e0 : -(t.c-t.b) + (t.e-t.d) + (t.f-t.e) = 0) (e1 : -(t.d-t.c) + (t.f-t.e) = 0) (e2 : (t.b-t.a) - (t.e-t.d) - (t.f-t.e) = 0) : Shape t := by
  have ord := t.ord
  unfold Shape
  rcases hit5 t.bad t.ha t.hb t.hc t.hd t.hg (by omega) (by omega) (by omega) (by omega) with z|z|z|z|z
  · omega
  · omega
  · omega
  · exact q14 t (by omega) (by omega) (by omega) (by omega)
  · omega

theorem q35 {S : Finset ℤ} (t : Seven S) (e0 : -(t.c-t.b) + (t.e-t.d) + (t.f-t.e) + (t.g-t.f) = 0) (e1 : (t.d-t.c) - (t.f-t.e) = 0) (e2 : (t.b-t.a) - (t.e-t.d) - (t.f-t.e) = 0) : Shape t := by
  have ord := t.ord
  unfold Shape
  rcases hit5 t.bad t.ha t.hc t.hd t.he t.hg (by omega) (by omega) (by omega) (by omega) with z|z|z|z|z <;> omega

theorem q36 {S : Finset ℤ} (t : Seven S) (e0 : (t.d-t.c) - (t.f-t.e) = 0) (e1 : (t.c-t.b) - (t.g-t.f) = 0) (e2 : (t.b-t.a) - (t.e-t.d) - (t.f-t.e) = 0) : Shape t := by
  have ord := t.ord
  unfold Shape
  rcases hit5 t.bad t.ha t.hc t.he t.hf t.hg (by omega) (by omega) (by omega) (by omega) with z|z|z|z|z
  · omega
  · omega
  · omega
  · omega
  · exact q15 t (by omega) (by omega) (by omega) (by omega)

theorem q37 {S : Finset ℤ} (t : Seven S) (e0 : -(t.b-t.a) + (t.g-t.f) = 0) (e1 : -(t.c-t.b) + (t.e-t.d) = 0) (e2 : -(t.d-t.c) + (t.g-t.f) = 0) : Shape t := by
  have ord := t.ord
  unfold Shape
  rcases hit5 t.bad t.ha t.hb t.hc t.he t.hg (by omega) (by omega) (by omega) (by omega) with z|z|z|z|z
  · omega
  · omega
  · omega
  · exact q17 t (by omega) (by omega) (by omega) (by omega)
  · exact q16 t (by omega) (by omega) (by omega) (by omega)

theorem q38 {S : Finset ℤ} (t : Seven S) (e0 : -(t.b-t.a) + (t.e-t.d) + (t.f-t.e) = 0) (e1 : -(t.c-t.b) + (t.e-t.d) = 0) (e2 : -(t.d-t.c) + (t.g-t.f) = 0) : Shape t := by
  have ord := t.ord
  unfold Shape
  rcases hit5 t.bad t.ha t.hc t.hd t.he t.hf (by omega) (by omega) (by omega) (by omega) with z|z|z|z|z
  · omega
  · omega
  · omega
  · omega
  · exact q18 t (by omega) (by omega) (by omega) (by omega)

theorem q39 {S : Finset ℤ} (t : Seven S) (e0 : -(t.b-t.a) + (t.e-t.d) + (t.f-t.e) + (t.g-t.f) = 0) (e1 : -(t.c-t.b) + (t.e-t.d) = 0) (e2 : -(t.d-t.c) + (t.g-t.f) = 0) : Shape t := by
  have ord := t.ord
  unfold Shape
  rcases hit5 t.bad t.ha t.hb t.he t.hf t.hg (by omega) (by omega) (by omega) (by omega) with z|z|z|z|z <;> omega

theorem q40 {S : Finset ℤ} (t : Seven S) (e0 : -(t.c-t.b) + (t.e-t.d) = 0) (e1 : (t.d-t.c) + (t.e-t.d) - (t.g-t.f) = 0) (e2 : (t.b-t.a) - (t.f-t.e) = 0) : Shape t := by
  have ord := t.ord
  unfold Shape
  rcases hit5 t.bad t.ha t.hb t.hc t.hd t.hg (by omega) (by omega) (by omega) (by omega) with z|z|z|z|z
  · exact q19 t (by omega) (by omega) (by omega) (by omega)
  · omega
  · omega
  · omega
  · omega

theorem q41 {S : Finset ℤ} (t : Seven S) (e0 : -(t.c-t.b) + (t.e-t.d) = 0) (e1 : (t.d-t.c) + (t.e-t.d) - (t.g-t.f) = 0) (e2 : (t.b-t.a) - (t.f-t.e) + (t.g-t.f) = 0) : Shape t := by
  have ord := t.ord
  unfold Shape
  rcases hit5 t.bad t.ha t.hc t.hd t.he t.hg (by omega) (by omega) (by omega) (by omega) with z|z|z|z|z <;> omega

theorem q42 {S : Finset ℤ} (t : Seven S) (e0 : (t.e-t.d) - (t.g-t.f) = 0) (e1 : (t.c-t.b) - (t.g-t.f) = 0) (e2 : (t.b-t.a) - (t.f-t.e) = 0) : Shape t := by
  have ord := t.ord
  unfold Shape
  rcases hit5 t.bad t.ha t.hb t.hc t.hd t.hg (by omega) (by omega) (by omega) (by omega) with z|z|z|z|z
  · exact q20 t (by omega) (by omega) (by omega) (by omega)
  · omega
  · omega
  · omega
  · omega

theorem q43 {S : Finset ℤ} (t : Seven S) (e0 : (t.e-t.d) - (t.g-t.f) = 0) (e1 : (t.c-t.b) - (t.g-t.f) = 0) (e2 : (t.b-t.a) - (t.f-t.e) + (t.g-t.f) = 0) : Shape t := by
  have ord := t.ord
  unfold Shape
  rcases hit5 t.bad t.ha t.hb t.hc t.hd t.hf (by omega) (by omega) (by omega) (by omega) with z|z|z|z|z
  · exact q21 t (by omega) (by omega) (by omega) (by omega)
  · omega
  · omega
  · omega
  · omega

theorem q44 {S : Finset ℤ} (t : Seven S) (e0 : (t.c-t.b) + (t.d-t.c) - (t.e-t.d) = 0) (e1 : (t.b-t.a) - (t.d-t.c) = 0) : Shape t := by
  have ord := t.ord
  unfold Shape
  rcases hit5 t.bad t.ha t.hb t.hc t.he t.hf (by omega) (by omega) (by omega) (by omega) with z|z|z|z|z
  · omega
  · omega
  · exact q24 t (by omega) (by omega) (by omega)
  · exact q22 t (by omega) (by omega) (by omega)
  · exact q23 t (by omega) (by omega) (by omega)

theorem q45 {S : Finset ℤ} (t : Seven S) (e0 : -(t.b-t.a) + (t.e-t.d) = 0) (e1 : -(t.c-t.b) + (t.e-t.d) + (t.f-t.e) = 0) : Shape t := by
  have ord := t.ord
  unfold Shape
  rcases hit5 t.bad t.ha t.hb t.hc t.he t.hf (by omega) (by omega) (by omega) (by omega) with z|z|z|z|z
  · omega
  · omega
  · exact q25 t (by omega) (by omega) (by omega)
  · omega
  · omega

theorem q46 {S : Finset ℤ} (t : Seven S) (e0 : -(t.b-t.a) + (t.e-t.d) = 0) (e1 : (t.d-t.c) - (t.e-t.d) = 0) : Shape t := by
  have ord := t.ord
  unfold Shape
  rcases hit5 t.bad t.ha t.hb t.hc t.he t.hf (by omega) (by omega) (by omega) (by omega) with z|z|z|z|z
  · omega
  · omega
  · exact q28 t (by omega) (by omega) (by omega)
  · exact q27 t (by omega) (by omega) (by omega)
  · exact q26 t (by omega) (by omega) (by omega)

theorem q47 {S : Finset ℤ} (t : Seven S) (e0 : -(t.b-t.a) + (t.e-t.d) = 0) (e1 : (t.c-t.b) - (t.f-t.e) = 0) : Shape t := by
  have ord := t.ord
  unfold Shape
  rcases hit5 t.bad t.ha t.hb t.hc t.hd t.hg (by omega) (by omega) (by omega) (by omega) with z|z|z|z|z
  · exact q29 t (by omega) (by omega) (by omega)
  · omega
  · omega
  · omega
  · omega

theorem q48 {S : Finset ℤ} (t : Seven S) (e0 : -(t.b-t.a) + (t.d-t.c) = 0) (e1 : -(t.c-t.b) + (t.f-t.e) = 0) : Shape t := by
  have ord := t.ord
  unfold Shape
  rcases hit5 t.bad t.ha t.hb t.hc t.he t.hg (by omega) (by omega) (by omega) (by omega) with z|z|z|z|z
  · omega
  · omega
  · exact q30 t (by omega) (by omega) (by omega)
  · exact q31 t (by omega) (by omega) (by omega)
  · omega

theorem q49 {S : Finset ℤ} (t : Seven S) (e0 : -(t.b-t.a) + (t.d-t.c) = 0) (e1 : (t.c-t.b) + (t.d-t.c) - (t.f-t.e) = 0) : Shape t := by
  have ord := t.ord
  unfold Shape
  rcases hit5 t.bad t.ha t.hb t.hc t.he t.hg (by omega) (by omega) (by omega) (by omega) with z|z|z|z|z <;> omega

theorem q50 {S : Finset ℤ} (t : Seven S) (e0 : (t.d-t.c) - (t.f-t.e) = 0) (e1 : (t.b-t.a) - (t.f-t.e) = 0) : Shape t := by
  have ord := t.ord
  unfold Shape
  rcases hit5 t.bad t.ha t.hb t.hc t.he t.hg (by omega) (by omega) (by omega) (by omega) with z|z|z|z|z
  · omega
  · omega
  · omega
  · exact q33 t (by omega) (by omega) (by omega)
  · exact q32 t (by omega) (by omega) (by omega)

theorem q51 {S : Finset ℤ} (t : Seven S) (e0 : -(t.b-t.a) + (t.d-t.c) + (t.e-t.d) = 0) (e1 : -(t.c-t.b) + (t.e-t.d) + (t.f-t.e) = 0) : Shape t := by
  have ord := t.ord
  unfold Shape
  rcases hit5 t.bad t.ha t.hc t.hd t.he t.hf (by omega) (by omega) (by omega) (by omega) with z|z|z|z|z
  · omega
  · omega
  · omega
  · omega
  · exact q34 t (by omega) (by omega) (by omega)

theorem q52 {S : Finset ℤ} (t : Seven S) (e0 : -(t.b-t.a) + (t.d-t.c) + (t.e-t.d) = 0) (e1 : (t.c-t.b) + (t.d-t.c) - (t.f-t.e) = 0) : Shape t := by
  have ord := t.ord
  unfold Shape
  rcases hit5 t.bad t.ha t.hb t.hc t.hd t.hg (by omega) (by omega) (by omega) (by omega) with z|z|z|z|z <;> omega

theorem q53 {S : Finset ℤ} (t : Seven S) (e0 : (t.d-t.c) - (t.f-t.e) = 0) (e1 : (t.b-t.a) - (t.e-t.d) - (t.f-t.e) = 0) : Shape t := by
  have ord := t.ord
  unfold Shape
  rcases hit5 t.bad t.ha t.hb t.hc t.hd t.hg (by omega) (by omega) (by omega) (by omega) with z|z|z|z|z
  · omega
  · omega
  · omega
  · exact q36 t (by omega) (by omega) (by omega)
  · exact q35 t (by omega) (by omega) (by omega)

theorem q54 {S : Finset ℤ} (t : Seven S) (e0 : -(t.c-t.b) + (t.e-t.d) = 0) (e1 : -(t.d-t.c) + (t.g-t.f) = 0) : Shape t := by
  have ord := t.ord
  unfold Shape
  rcases hit5 t.bad t.ha t.hb t.hd t.hf t.hg (by omega) (by omega) (by omega) (by omega) with z|z|z|z|z
  · exact q38 t (by omega) (by omega) (by omega)
  · exact q39 t (by omega) (by omega) (by omega)
  · exact q37 t (by omega) (by omega) (by omega)
  · omega
  · omega

theorem q55 {S : Finset ℤ} (t : Seven S) (e0 : -(t.c-t.b) + (t.e-t.d) = 0) (e1 : (t.d-t.c) + (t.e-t.d) - (t.g-t.f) = 0) : Shape t := by
  have ord := t.ord
  unfold Shape
  rcases hit5 t.bad t.ha t.hd t.he t.hf t.hg (by omega) (by omega) (by omega) (by omega) with z|z|z|z|z
  · exact q41 t (by omega) (by omega) (by omega)
  · exact q40 t (by omega) (by omega) (by omega)
  · omega
  · omega
  · omega

theorem q56 {S : Finset ℤ} (t : Seven S) (e0 : (t.e-t.d) - (t.g-t.f) = 0) (e1 : (t.c-t.b) - (t.g-t.f) = 0) : Shape t := by
  have ord := t.ord
  unfold Shape
  rcases hit5 t.bad t.ha t.hc t.he t.hf t.hg (by omega) (by omega) (by omega) (by omega) with z|z|z|z|z
  · exact q43 t (by omega) (by omega) (by omega)
  · exact q42 t (by omega) (by omega) (by omega)
  · omega
  · omega
  · omega

theorem q57 {S : Finset ℤ} (t : Seven S) (e0 : -(t.b-t.a) - (t.c-t.b) + (t.e-t.d) = 0) : Shape t := by
  have ord := t.ord
  unfold Shape
  rcases hit5 t.bad t.ha t.hb t.hc t.hd t.hf (by omega) (by omega) (by omega) (by omega) with z|z|z|z|z
  · exact q44 t (by omega) (by omega)
  · omega
  · omega
  · omega
  · omega

theorem q58 {S : Finset ℤ} (t : Seven S) (e0 : -(t.b-t.a) + (t.e-t.d) = 0) : Shape t := by
  have ord := t.ord
  unfold Shape
  rcases hit5 t.bad t.ha t.hb t.hc t.hd t.hf (by omega) (by omega) (by omega) (by omega) with z|z|z|z|z
  · exact q46 t (by omega) (by omega)
  · omega
  · omega
  · exact q47 t (by omega) (by omega)
  · exact q45 t (by omega) (by omega)

theorem q59 {S : Finset ℤ} (t : Seven S) (e0 : -(t.b-t.a) + (t.d-t.c) = 0) : Shape t := by
  have ord := t.ord
  unfold Shape
  rcases hit5 t.bad t.ha t.hb t.hc t.he t.hf (by omega) (by omega) (by omega) (by omega) with z|z|z|z|z
  · omega
  · omega
  · exact q50 t (by omega) (by omega)
  · exact q49 t (by omega) (by omega)
  · exact q48 t (by omega) (by omega)

theorem q60 {S : Finset ℤ} (t : Seven S) (e0 : -(t.b-t.a) + (t.d-t.c) + (t.e-t.d) = 0) : Shape t := by
  have ord := t.ord
  unfold Shape
  rcases hit5 t.bad t.ha t.hb t.hc t.hd t.hf (by omega) (by omega) (by omega) (by omega) with z|z|z|z|z
  · omega
  · omega
  · exact q53 t (by omega) (by omega)
  · exact q52 t (by omega) (by omega)
  · exact q51 t (by omega) (by omega)

theorem q61 {S : Finset ℤ} (t : Seven S) (e0 : -(t.c-t.b) + (t.e-t.d) = 0) : Shape t := by
  have ord := t.ord
  unfold Shape
  rcases hit5 t.bad t.hb t.hc t.hd t.hf t.hg (by omega) (by omega) (by omega) (by omega) with z|z|z|z|z
  · omega
  · omega
  · exact q56 t (by omega) (by omega)
  · exact q55 t (by omega) (by omega)
  · exact q54 t (by omega) (by omega)

theorem q62 {S : Finset ℤ} (t : Seven S)  : Shape t := by
  have ord := t.ord
  unfold Shape
  rcases hit5 t.bad t.ha t.hb t.hc t.hd t.he (by omega) (by omega) (by omega) (by omega) with z|z|z|z|z
  · exact q59 t (by omega)
  · exact q60 t (by omega)
  · exact q58 t (by omega)
  · exact q57 t (by omega)
  · exact q61 t (by omega)

theorem seven {S : Finset ℤ} (h : ¬ Contains S 5) {a b c d e f g : ℤ}
    (ha : a∈S) (hb : b∈S) (hc : c∈S) (hd : d∈S) (he : e∈S) (hf : f∈S) (hg : g∈S)
    (ab : a<b) (bc : b<c) (cd : c<d) (de : d<e) (ef : e<f) (fg : f<g) :
    a+g=d+d ∧ b+f=d+d ∧ c+e=d+d ∧ e+f=d+g := by
  exact q62 (S:=S) ⟨a,b,c,d,e,f,g,ha,hb,hc,hd,he,hf,hg,⟨ab,bc,cd,de,ef,fg⟩,h⟩

theorem eight (S : Finset ℤ) (h8 : 8 ≤ S.card) : Contains S 5 := by
  by_contra h
  obtain ⟨T,hs,ht⟩ := Finset.exists_subset_card_eq h8
  let f := T.orderEmbOfFin ht
  have hit (i : Fin 8) : f i ∈ S := hs (T.orderEmbOfFin_mem ht i)
  have inc : StrictMono f := f.strictMono
  have p := seven h (hit 0) (hit 1) (hit 2) (hit 3) (hit 5) (hit 6) (hit 7)
    (inc (by decide)) (inc (by decide)) (inc (by decide))
    (inc (by decide)) (inc (by decide)) (inc (by decide))
  have q := seven h (hit 0) (hit 1) (hit 2) (hit 4) (hit 5) (hit 6) (hit 7)
    (inc (by decide)) (inc (by decide)) (inc (by decide))
    (inc (by decide)) (inc (by decide)) (inc (by decide))
  have hm : f 3 < f 4 := inc (by decide)
  omega

def Sep (X Y : Finset ℤ) : Prop :=
  ∀ A ⊆ X, ∀ B ⊆ X, ∀ y ∈ Y, A.card + 1 = B.card → A.sum id + y ≠ B.sum id

theorem total_mod {m a : ℤ} {A : Finset ℤ} (h : ∀ x ∈ A, m ∣ x-a) :
    m ∣ A.sum id - (A.card : ℤ) * a := by
  have h' : m ∣ ∑ x ∈ A, (x - a) := Finset.dvd_sum h
  simpa [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, id] using h'

theorem sep_of_mod {m a : ℤ} {X Y : Finset ℤ}
    (hx : ∀ x ∈ X, m ∣ x-a) (hy : ∀ y ∈ Y, ¬ m ∣ y-a) : Sep X Y := by
  intro A hA B hB y hY hc he
  have u := total_mod (A:=A) (m:=m) (a:=a) (fun x h => hx x (hA h))
  have v := total_mod (A:=B) (m:=m) (a:=a) (fun x h => hx x (hB h))
  apply hy y hY
  have eq : y-a = (B.sum id - (B.card : ℤ)*a) - (A.sum id - (A.card : ℤ)*a) := by
    rw [← he, ← hc, Nat.cast_add, Nat.cast_one]
    ring
  rw [eq]
  exact dvd_sub v u

theorem big_pow (x y : ℤ) (h : x ≠ y) : ∃ k : ℕ, ¬ (2:ℤ)^k ∣ x-y := by
  let n := (x-y).natAbs
  refine ⟨n, ?_⟩
  intro hd
  have hn : n ≠ 0 := by
    dsimp [n]
    omega
  have hz : 2^n ∣ n := by
    simpa [n, Int.natAbs_pow] using Int.natAbs_dvd_natAbs.mpr hd
  exact (Nat.not_le.mpr (Nat.lt_two_pow_self (n:=n))) (Nat.le_of_dvd (Nat.pos_of_ne_zero hn) hz)

theorem twoClasses {m a b : ℤ}
    (hb : m ∣ b-a) (hbn : ¬ 2*m ∣ b-a) {x : ℤ}
    (hx : m ∣ x-a) (hxn : ¬ 2*m ∣ x-a) : 2*m ∣ x-b := by
  obtain ⟨v,hv⟩ := hb
  obtain ⟨u,hu⟩ := hx
  have hu' : ¬2 ∣ u := by
    rintro ⟨k,hk⟩
    apply hxn
    exact ⟨k, by rw [hu,hk]; ring⟩
  have hv' : ¬2 ∣ v := by
    rintro ⟨k,hk⟩
    apply hbn
    exact ⟨k, by rw [hv,hk]; ring⟩
  have hs : 2 ∣ u-v := by omega
  obtain ⟨k,hk⟩ := hs
  refine ⟨k, ?_⟩
  calc
    x-b = (x-a)-(b-a) := by omega
    _ = m*(u-v) := by rw [hu,hv,mul_sub]
    _ = 2*m*k := by rw [hk]; ring


structure Cut (X Y : Finset ℤ) : Prop where
  dis : Disjoint X Y
  data : ∃ m a b : ℤ, m ∣ b-a ∧ ¬2*m ∣ b-a ∧
            (∀ x ∈ X, 2*m ∣ x-a) ∧ (∀ y ∈ Y, 2*m ∣ y-b)

theorem split_exists (S : Finset ℤ) (hc : 2 ≤ S.card) : ∃ X Y, X ⊆ S ∧ Y ⊆ S ∧ X.card + Y.card = S.card ∧ X.Nonempty ∧ Y.Nonempty ∧ Cut X Y := by
  classical
  have hex : ∃ k : ℕ, ∃ a ∈ S, ∃ b ∈ S, ¬(2:ℤ)^k ∣ b-a := by
    obtain ⟨a,ha,b,hb,hab⟩ := Finset.one_lt_card.mp hc
    obtain ⟨k,hk⟩ := big_pow b a hab.symm
    exact ⟨k,a,ha,b,hb,hk⟩
  let k := Nat.find hex
  obtain ⟨a,ha,b,hb,hb0⟩ := Nat.find_spec hex
  change ¬(2:ℤ)^k ∣ b-a at hb0
  have hk : k ≠ 0 := by intro e; simp [e] at hb0
  let m : ℤ := 2^(k-1)

  have hk' : (2:ℤ)^k = 2*m := by
    change (2:ℤ)^k = 2*2^(k-1)
    rw [← pow_succ', Nat.sub_add_cancel (by omega)]
  rw [hk'] at hb0
  have hs : ∀ z ∈ S, m ∣ z-a := by
    intro z hz
    by_contra hf
    have hle : k ≤ k-1 := Nat.find_min' hex ⟨a, ha, z, hz, hf⟩
    omega
  let P := S.filter (fun z => 2*m ∣ z-a)
  let Q := S.filter (fun z => ¬2*m ∣ z-a)
  have hP : ∀ z ∈ P, 2*m ∣ z-a := fun _ h => (Finset.mem_filter.mp h).2
  have hQ : ∀ z ∈ Q, 2*m ∣ z-b := by
    intro z hz
    obtain ⟨h1,h2⟩ := Finset.mem_filter.mp hz
    exact twoClasses (hs b hb) hb0 (hs z h1) h2
  have hd : Disjoint P Q := by
    exact Finset.disjoint_left.mpr fun _ hp hq => (Finset.mem_filter.mp hq).2 (hP _ hp)
  have ht : P.card + Q.card = S.card :=
    Finset.card_filter_add_card_filter_not (s:=S) (p:=fun z => 2*m ∣ z-a)
  exact ⟨P,Q,Finset.filter_subset _ _,Finset.filter_subset _ _,ht,
    ⟨a,Finset.mem_filter.mpr ⟨ha,by simp⟩⟩,⟨b,Finset.mem_filter.mpr ⟨hb,hb0⟩⟩,
    hd,m,a,b,hs b hb,hb0,hP,hQ⟩

theorem Cut.sep {X Y : Finset ℤ} (p : Cut X Y) : Sep X Y := by
  obtain ⟨m,a,b,_,hn,u,v⟩ := p.data
  apply sep_of_mod u
  intro z hz hw
  exact hn (by
    have hk := dvd_sub hw (v z hz)
    rwa [show z-a-(z-b)=b-a by omega] at hk)

theorem decomposition {T U : Finset ℤ} {y : ℤ} (h : U ⊆ insert y T) :
    U ⊆ T ∨ ∃ R ⊆ T, U = insert y R := by
  by_cases hy : y ∈ U
  · right
    refine ⟨U.erase y, ?_, (Finset.insert_erase hy).symm⟩
    intro z hz
    exact (Finset.mem_insert.mp (h (Finset.mem_of_mem_erase hz))).resolve_left
      (Finset.mem_erase.mp hz).1
  · left
    intro z hz
    rcases Finset.mem_insert.mp (h hz) with rfl | hz'
    · exact (hy hz).elim
    · exact hz'

theorem Cut.extend {X Y T : Finset ℤ} (p : Cut X Y) (hT : T ⊆ X)
    (hf : Good T) {y : ℤ} (hy : y ∈ Y) : Good (insert y T) := by
  intro A hA B hB hc he
  have hn (U : Finset ℤ) (hU : U ⊆ T) : y ∉ U :=
    fun h => Finset.disjoint_left.mp p.dis (hT (hU h)) hy
  rcases decomposition hA with ha|⟨a,ha,rfl⟩ <;> rcases decomposition hB with hb|⟨b,hb,rfl⟩
  · exact hf A ha B hb hc he
  · rw [Finset.card_insert_of_notMem (hn b hb)] at hc
    rw [Finset.sum_insert (hn b hb), id_eq, add_comm] at he
    exact (p.sep b (hb.trans hT) A (ha.trans hT) y hy hc.symm he.symm).elim
  · rw [Finset.card_insert_of_notMem (hn a ha)] at hc
    rw [Finset.sum_insert (hn a ha), id_eq, add_comm] at he
    exact (p.sep a (ha.trans hT) B (hb.trans hT) y hy hc he).elim
  · rw [Finset.card_insert_of_notMem (hn a ha), Finset.card_insert_of_notMem (hn b hb)] at hc
    rw [Finset.sum_insert (hn a ha), Finset.sum_insert (hn b hb)] at he
    exact congrArg (insert y) (hf a ha b hb (Nat.add_right_cancel hc) (add_left_cancel he))

theorem Cut.rev {X Y : Finset ℤ} (p : Cut X Y) : Cut Y X := by
  obtain ⟨m,a,b,h,h',u,v⟩ := p.data
  refine ⟨p.dis.symm,m,b,a,?_,?_,v,u⟩
  · rw [← neg_sub b a]; exact dvd_neg.mpr h
  · rw [← neg_sub b a]; exact fun z => h' (dvd_neg.mp z)

theorem split_sum {U Y : Finset ℤ} :
    (U \ Y).sum id + (U ∩ Y).sum id = U.sum id := by
  simpa using Finset.sum_sdiff (Finset.inter_subset_left (s₁:=U) (s₂:=Y)) (f:=id)

theorem left_sub {U X Y : Finset ℤ} (h : U ⊆ X ∪ Y) : U \ Y ⊆ X := by
  intro x hx
  obtain ⟨hm,hn⟩ := Finset.mem_sdiff.mp hx
  exact (Finset.mem_union.mp (h hm)).resolve_right hn

theorem Cut.parity {X Y U V : Finset ℤ} (p : Cut X Y)
    (hu : U ⊆ X ∪ Y) (hv : V ⊆ X ∪ Y) (hc : U.card = V.card)
    (he : U.sum id = V.sum id) : 2 ∣ ((U ∩ Y).card + (V ∩ Y).card) := by
  obtain ⟨m,a,b,hm,hn,hx,hy⟩ := p.data
  have eval (Z : Finset ℤ) (hz : Z ⊆ X ∪ Y) :
      2*m ∣ (Z.sum id - (Z.card:ℤ)*a) - ((Z ∩ Y).card:ℤ)*(b-a) := by
    have ha := total_mod (A:=Z \ Y) (m:=2*m) (a:=a) (fun x h => hx x (left_sub hz h))
    have hb := total_mod (A:=Z ∩ Y) (m:=2*m) (a:=b)
      (fun x h => hy x (Finset.mem_inter.mp h).2)
    have eq : (Z.sum id - (Z.card:ℤ)*a) - ((Z ∩ Y).card:ℤ)*(b-a) =
       ((Z \ Y).sum id - ((Z \ Y).card:ℤ)*a) +
       ((Z ∩ Y).sum id - ((Z ∩ Y).card:ℤ)*b) := by
      rw [← split_sum (U:=Z) (Y:=Y), ← Finset.card_sdiff_add_card_inter Z Y, Nat.cast_add]
      ring
    rw [eq]; exact dvd_add ha hb
  have hu' := eval U hu
  rw [hc,he] at hu'
  have hd := dvd_sub (eval V hv) hu'
  by_contra h
  have hodd : ∃ k : ℤ, ((U ∩ Y).card:ℤ) - ((V ∩ Y).card:ℤ) = 2*k + 1 :=
    ⟨(((U ∩ Y).card:ℤ)-((V ∩ Y).card:ℤ))/2, by omega⟩
  obtain ⟨k,hk⟩ := hodd
  have eq : (((V.sum id - (V.card:ℤ)*a) - ((V ∩ Y).card:ℤ)*(b-a)) -
      ((V.sum id - (V.card:ℤ)*a) - ((U ∩ Y).card:ℤ)*(b-a))) =
      (((U ∩ Y).card:ℤ)-((V ∩ Y).card:ℤ))*(b-a) := by ring
  rw [eq,hk] at hd
  obtain ⟨w,hw⟩ := hm
  have hd' : 2*m ∣ 2*k*(b-a) := ⟨k*w, by rw [hw]; ring⟩
  apply hn
  have z := dvd_sub hd hd'
  rwa [show (2*k+1)*(b-a) - 2*k*(b-a) = b-a by ring] at z

def Compatible (X Y : Finset ℤ) : Prop :=
  ∀ a ∈ X, ∀ b ∈ X, ∀ c ∈ Y, ∀ d ∈ Y, a<b → c<d → a+b ≠ c+d ∧ b-a ≠ d-c

theorem pair_conflict {X Y U V : Finset ℤ} (h : Compatible X Y)
    (hu : U ⊆ X) (hv : V ⊆ Y) (cu : U.card = 2) (cv : V.card = 2)
    (he : U.sum id = V.sum id) : False := by
  obtain ⟨a,b,hab,rfl⟩ := pair_order cu
  obtain ⟨c,d,hcd,rfl⟩ := pair_order cv
  have hz := (h a (hu (by simp)) b (hu (by simp)) c (hv (by simp)) d (hv (by simp)) hab hcd).1
  exact hz (by simpa [hab.ne,hcd.ne] using he)

theorem triple_free {X Y : Finset ℤ} (p : Cut X Y) (h : Compatible X Y)
    (hx : X.card = 3) (hy : Y.card = 3) : Good (X ∪ Y) := by
  apply small_cancel
  intro U hu V hv hd hc he hl
  have hm := p.parity hu hv hc he
  have sx := left_sub hu
  have tx := left_sub hv
  have sy : U ∩ Y ⊆ Y := Finset.inter_subset_right
  have ty : V ∩ Y ⊆ Y := Finset.inter_subset_right
  have ix := Finset.card_le_card (Finset.union_subset sx tx)
  have iy := Finset.card_le_card (Finset.union_subset sy ty)
  have dx : Disjoint (U \ Y) (V \ Y) := hd.mono Finset.sdiff_subset Finset.sdiff_subset
  have dy : Disjoint (U ∩ Y) (V ∩ Y) := hd.mono Finset.inter_subset_left Finset.inter_subset_left
  rw [Finset.card_union_of_disjoint dx] at ix
  rw [Finset.card_union_of_disjoint dy] at iy
  have a := Finset.card_sdiff_add_card_inter U Y
  have b := Finset.card_sdiff_add_card_inter V Y
  have e := split_sum (U:=U) (Y:=Y)
  have f := split_sum (U:=V) (Y:=Y)
  by_cases hz : (U ∩ Y).card = 0
  · have z := Finset.card_eq_zero.mp hz
    have z' := Finset.card_eq_zero.mp (show (V \ Y).card = 0 by omega)
    rw [z,Finset.sum_empty,add_zero] at e
    rw [z',Finset.sum_empty,zero_add] at f
    exact pair_conflict h sx ty (by omega) (by omega) (by omega)
  by_cases hz' : (V ∩ Y).card = 0
  · have z := Finset.card_eq_zero.mp hz'
    have z' := Finset.card_eq_zero.mp (show (U \ Y).card = 0 by omega)
    rw [z,Finset.sum_empty,add_zero] at f
    rw [z',Finset.sum_empty,zero_add] at e
    exact pair_conflict h tx sy (by omega) (by omega) (by omega)
  obtain ⟨l,el⟩ := Finset.card_eq_one.mp (show (U \ Y).card = 1 by omega)
  obtain ⟨r,er⟩ := Finset.card_eq_one.mp (show (V \ Y).card = 1 by omega)
  obtain ⟨z,ez⟩ := Finset.card_eq_one.mp (show (U ∩ Y).card = 1 by omega)
  obtain ⟨w,ew⟩ := Finset.card_eq_one.mp (show (V ∩ Y).card = 1 by omega)
  rw [el,ez,Finset.sum_singleton,Finset.sum_singleton,id_eq,id_eq] at e
  rw [er,ew,Finset.sum_singleton,Finset.sum_singleton,id_eq,id_eq] at f
  rw [el,er] at dx
  rw [el] at sx
  rw [er] at tx
  rw [ez] at sy
  rw [ew] at ty
  have lX := Finset.singleton_subset_iff.mp sx
  have rX := Finset.singleton_subset_iff.mp tx
  have zY := Finset.singleton_subset_iff.mp sy
  have wY := Finset.singleton_subset_iff.mp ty
  have hlr : l ≠ r := by simpa using dx
  by_cases hlt : l < r
  · exact (h l lX r rX w wY z zY hlt (by omega)).2 (by omega)
  exact (h r rX l lX z zY w wY (by omega) (by omega)).2 (by omega)


def Blocked (a b c d e f : ℤ) : Prop :=
  b-a=e-d ∨ b-a=f-d ∨ b-a=f-e ∨ c-a=e-d ∨ c-a=f-d ∨ c-a=f-e ∨ c-b=e-d ∨ c-b=f-d ∨ c-b=f-e ∨ a+b=d+e ∨ a+b=d+f ∨ a+b=e+f ∨ a+c=d+e ∨ a+c=d+f ∨ a+c=e+f ∨ b+c=d+e ∨ b+c=d+f ∨ b+c=e+f

theorem tri_pair {a b c x y : ℤ} (hl : a<b) (hr : b<c)
    (hx : x ∈ ({a,b,c}:Finset ℤ)) (hy : y ∈ ({a,b,c}:Finset ℤ)) (hlt : x<y) :
    (x=a ∧ y=b) ∨ (x=a ∧ y=c) ∨ (x=b ∧ y=c) := by
  simp only [Finset.mem_insert,Finset.mem_singleton] at hx hy
  omega

theorem hit6 {X Y : Finset ℤ} (p : Cut X Y) (hf : ¬Contains (X ∪ Y) 6)
    {a b c d e f : ℤ} (ha : a∈X) (hb : b∈X) (hc : c∈X)
    (hd : d∈Y) (he : e∈Y) (hf' : f∈Y)
    (ab : a<b) (bc : b<c) (de : d<e) (ef : e<f) : Blocked a b c d e f := by
  by_contra hm
  let U : Finset ℤ := {a,b,c}
  let V : Finset ℤ := {d,e,f}
  have su : U ⊆ X := Finset.insert_subset ha (Finset.insert_subset hb (Finset.singleton_subset_iff.mpr hc))
  have sv : V ⊆ Y := Finset.insert_subset hd (Finset.insert_subset he (Finset.singleton_subset_iff.mpr hf'))
  have nu : U.card = 3 := by simp [U,ab.ne,bc.ne,ne_of_lt (lt_trans ab bc)]
  have nv : V.card = 3 := by simp [V,de.ne,ef.ne,ne_of_lt (lt_trans de ef)]
  have pp : Cut U V := by
    obtain ⟨m,r,s,hdiv,hnot,u,v⟩ := p.data
    exact ⟨p.dis.mono su sv, m,r,s,hdiv,hnot,fun x h => u x (su h),fun x h => v x (sv h)⟩
  apply hf
  refine ⟨U ∪ V,Finset.union_subset_union su sv,?_,triple_free pp ?_ nu nv⟩
  · rw [Finset.card_union_of_disjoint pp.dis,nu,nv]
  intro x hx y hy z hz w hw hxy hzw
  rcases tri_pair ab bc hx hy hxy with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;>
    rcases tri_pair de ef hz hw hzw with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;>
    constructor <;> intro hbad <;> apply hm <;> unfold Blocked
  all_goals repeat' first | exact hbad | exact Or.inl hbad | apply Or.inr


structure Hex (X : Finset ℤ) (u a b : ℤ) : Prop where
  pos : 0 < a
  gap : a < b
  m0 : u-a-b ∈ X
  m1 : u-b ∈ X
  m2 : u-a ∈ X
  m3 : u ∈ X
  m4 : u+a ∈ X
  m5 : u+b ∈ X
  m6 : u+a+b ∈ X

theorem from_seven {X : Finset ℤ} (hc : X.card = 7) (h : ¬Contains X 5) :
    ∃ u a b, Hex X u a b := by
  let f := X.orderEmbOfFin hc
  have hit (i : Fin 7) : f i ∈ X := X.orderEmbOfFin_mem hc i
  have inc : StrictMono f := f.strictMono
  obtain ⟨e1,e2,e3,e4⟩ := seven h (hit 0) (hit 1) (hit 2) (hit 3) (hit 4) (hit 5) (hit 6)
    (inc (by decide)) (inc (by decide)) (inc (by decide))
    (inc (by decide)) (inc (by decide)) (inc (by decide))
  have p1 : f 3 < f 4 := inc (by decide)
  have p2 : f 4 < f 5 := inc (by decide)
  refine ⟨f 3, f 4 - f 3, f 5 - f 3, by omega, by omega, ?_,?_,?_,hit 3,?_,?_,?_⟩
  · rw [show f 3 - (f 4-f 3) - (f 5-f 3) = f 0 by omega]; exact hit 0
  · rw [show f 3 - (f 5-f 3) = f 1 by omega]; exact hit 1
  · rw [show f 3 - (f 4-f 3) = f 2 by omega]; exact hit 2
  · rw [show f 3 + (f 4-f 3) = f 4 by omega]; exact hit 4
  · rw [show f 3 + (f 5-f 3) = f 5 by omega]; exact hit 5
  · rw [show f 3 + (f 4-f 3) + (f 5-f 3) = f 6 by omega]; exact hit 6

theorem r0 {X Y : Finset ℤ} (p : Cut X Y) (h : ¬Contains (X ∪ Y) 6)
    {u v a b c d : ℤ} (L : Hex X u a b) (R : Hex Y v c d) (huv : u<v)
    (e0 : (d-c) + (-2)*(v-u) = 0) (e1 : c + (-2)*(v-u) = 0) (e2 : 2*a + (b-a) + (-8)*(v-u) = 0) : False := by
  have ha := L.pos
  have hb := L.gap
  have hc := R.pos
  have hd := R.gap
  have cross := hit6 p h L.m0 L.m1 L.m5 R.m2 R.m4 R.m6 (by omega) (by omega) (by omega) (by omega)
  unfold Blocked at cross
  rcases cross with z|z|z|z|z|z|z|z|z|z|z|z|z|z|z|z|z|z <;> omega

theorem r1 {X Y : Finset ℤ} (p : Cut X Y) (h : ¬Contains (X ∪ Y) 6)
    {u v a b c d : ℤ} (L : Hex X u a b) (R : Hex Y v c d) (huv : u<v)
    (e0 : 2*c + (d-c) + (-8)*(v-u) = 0) (e1 : (b-a) + (-2)*(v-u) = 0) (e2 : a + (-2)*(v-u) = 0) : False := by
  have ha := L.pos
  have hb := L.gap
  have hc := R.pos
  have hd := R.gap
  have cross := hit6 p h L.m0 L.m1 L.m2 R.m0 R.m4 R.m6 (by omega) (by omega) (by omega) (by omega)
  unfold Blocked at cross
  rcases cross with z|z|z|z|z|z|z|z|z|z|z|z|z|z|z|z|z|z <;> omega

theorem r2 {X Y : Finset ℤ} (p : Cut X Y) (h : ¬Contains (X ∪ Y) 6)
    {u v a b c d : ℤ} (L : Hex X u a b) (R : Hex Y v c d) (huv : u<v)
    (e0 : 2*c + (d-c) + (-2)*(v-u) = 0) (e1 : 2*a + (b-a) + (-2)*(v-u) = 0) : False := by
  have ha := L.pos
  have hb := L.gap
  have hc := R.pos
  have hd := R.gap
  have cross := hit6 p h L.m0 L.m1 L.m2 R.m0 R.m3 R.m6 (by omega) (by omega) (by omega) (by omega)
  unfold Blocked at cross
  rcases cross with z|z|z|z|z|z|z|z|z|z|z|z|z|z|z|z|z|z <;> omega

theorem r3 {X Y : Finset ℤ} (p : Cut X Y) (h : ¬Contains (X ∪ Y) 6)
    {u v a b c d : ℤ} (L : Hex X u a b) (R : Hex Y v c d) (huv : u<v)
    (e0 : 2*c + (d-c) + (-2)*(v-u) = 0) (e1 : 2*a + (b-a) + (d-c) + (-2)*(v-u) = 0) : False := by
  have ha := L.pos
  have hb := L.gap
  have hc := R.pos
  have hd := R.gap
  have cross := hit6 p h L.m0 L.m1 L.m3 R.m1 R.m5 R.m6 (by omega) (by omega) (by omega) (by omega)
  unfold Blocked at cross
  rcases cross with z|z|z|z|z|z|z|z|z|z|z|z|z|z|z|z|z|z <;> omega

theorem r4 {X Y : Finset ℤ} (p : Cut X Y) (h : ¬Contains (X ∪ Y) 6)
    {u v a b c d : ℤ} (L : Hex X u a b) (R : Hex Y v c d) (huv : u<v)
    (e0 : 2*c + (d-c) + (-2)*(v-u) = 0) (e1 : 4*a + 2*(b-a) - (d-c) + (-2)*(v-u) = 0) : False := by
  have ha := L.pos
  have hb := L.gap
  have hc := R.pos
  have hd := R.gap
  have cross := hit6 p h L.m0 L.m1 L.m2 R.m1 R.m3 R.m5 (by omega) (by omega) (by omega) (by omega)
  unfold Blocked at cross
  rcases cross with z|z|z|z|z|z|z|z|z|z|z|z|z|z|z|z|z|z <;> omega

theorem r5 {X Y : Finset ℤ} (p : Cut X Y) (h : ¬Contains (X ∪ Y) 6)
    {u v a b c d : ℤ} (L : Hex X u a b) (R : Hex Y v c d) (huv : u<v)
    (e0 : 2*c + (d-c) + (-2)*(v-u) = 0) (e1 : 4*a + 2*(b-a) + (d-c) + (-6)*(v-u) = 0) : False := by
  have ha := L.pos
  have hb := L.gap
  have hc := R.pos
  have hd := R.gap
  have cross := hit6 p h L.m0 L.m3 L.m6 R.m0 R.m5 R.m6 (by omega) (by omega) (by omega) (by omega)
  unfold Blocked at cross
  rcases cross with z|z|z|z|z|z|z|z|z|z|z|z|z|z|z|z|z|z <;> omega

theorem r6 {X Y : Finset ℤ} (p : Cut X Y) (h : ¬Contains (X ∪ Y) 6)
    {u v a b c d : ℤ} (L : Hex X u a b) (R : Hex Y v c d) (huv : u<v)
    (e0 : 2*c + (d-c) + (-2)*(v-u) = 0) (e1 : 4*a + 2*(b-a) + (d-c) + (-2)*(v-u) = 0) : False := by
  have ha := L.pos
  have hb := L.gap
  have hc := R.pos
  have hd := R.gap
  have cross := hit6 p h L.m0 L.m2 L.m4 R.m0 R.m5 R.m6 (by omega) (by omega) (by omega) (by omega)
  unfold Blocked at cross
  rcases cross with z|z|z|z|z|z|z|z|z|z|z|z|z|z|z|z|z|z <;> omega

theorem r7 {X Y : Finset ℤ} (p : Cut X Y) (h : ¬Contains (X ∪ Y) 6)
    {u v a b c d : ℤ} (L : Hex X u a b) (R : Hex Y v c d) (huv : u<v)
    (e0 : 2*c + (d-c) + (-2)*(v-u) = 0) (e1 : 8*a + 4*(b-a) + (d-c) + (-2)*(v-u) = 0) : False := by
  have ha := L.pos
  have hb := L.gap
  have hc := R.pos
  have hd := R.gap
  have cross := hit6 p h L.m0 L.m3 L.m6 R.m0 R.m2 R.m4 (by omega) (by omega) (by omega) (by omega)
  unfold Blocked at cross
  rcases cross with z|z|z|z|z|z|z|z|z|z|z|z|z|z|z|z|z|z <;> omega

theorem r8 {X Y : Finset ℤ} (p : Cut X Y) (h : ¬Contains (X ∪ Y) 6)
    {u v a b c d : ℤ} (L : Hex X u a b) (R : Hex Y v c d) (huv : u<v)
    (e0 : (b-a) + (-2)*c + (-2)*(d-c) = 0) (e1 : a - c = 0) : False := by
  have ha := L.pos
  have hb := L.gap
  have hc := R.pos
  have hd := R.gap
  have cross := hit6 p h L.m0 L.m1 L.m2 R.m0 R.m3 R.m6 (by omega) (by omega) (by omega) (by omega)
  unfold Blocked at cross
  rcases cross with z|z|z|z|z|z|z|z|z|z|z|z|z|z|z|z|z|z <;> omega

theorem r9 {X Y : Finset ℤ} (p : Cut X Y) (h : ¬Contains (X ∪ Y) 6)
    {u v a b c d : ℤ} (L : Hex X u a b) (R : Hex Y v c d) (huv : u<v)
    (e0 : c + (-2)*(v-u) = 0) (e1 : 2*a + (b-a) - (d-c) + (-6)*(v-u) = 0) : False := by
  have ha := L.pos
  have hb := L.gap
  have hc := R.pos
  have hd := R.gap
  have cross := hit6 p h L.m0 L.m3 L.m6 R.m1 R.m3 R.m5 (by omega) (by omega) (by omega) (by omega)
  unfold Blocked at cross
  rcases cross with z|z|z|z|z|z|z|z|z|z|z|z|z|z|z|z|z|z
  · omega
  · exact r0 p h L R huv (by omega) (by omega) (by omega)
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact r0 p h L R huv (by omega) (by omega) (by omega)
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega

theorem r10 {X Y : Finset ℤ} (p : Cut X Y) (h : ¬Contains (X ∪ Y) 6)
    {u v a b c d : ℤ} (L : Hex X u a b) (R : Hex Y v c d) (huv : u<v)
    (e0 : (b-a) + (-2)*c - (d-c) + 6*(v-u) = 0) (e1 : a + (-2)*(v-u) = 0) : False := by
  have ha := L.pos
  have hb := L.gap
  have hc := R.pos
  have hd := R.gap
  have cross := hit6 p h L.m0 L.m2 L.m5 R.m0 R.m3 R.m6 (by omega) (by omega) (by omega) (by omega)
  unfold Blocked at cross
  rcases cross with z|z|z|z|z|z|z|z|z|z|z|z|z|z|z|z|z|z
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact r1 p h L R huv (by omega) (by omega) (by omega)
  · omega

theorem r11 {X Y : Finset ℤ} (p : Cut X Y) (h : ¬Contains (X ∪ Y) 6)
    {u v a b c d : ℤ} (L : Hex X u a b) (R : Hex Y v c d) (huv : u<v)
    (e0 : (b-a) + (-4)*c + (-2)*(d-c) + 2*(v-u) = 0) (e1 : a + 2*c + (d-c) + (-2)*(v-u) = 0) : False := by
  have ha := L.pos
  have hb := L.gap
  have hc := R.pos
  have hd := R.gap
  have cross := hit6 p h L.m1 L.m3 L.m5 R.m2 R.m4 R.m6 (by omega) (by omega) (by omega) (by omega)
  unfold Blocked at cross
  rcases cross with z|z|z|z|z|z|z|z|z|z|z|z|z|z|z|z|z|z <;> omega

theorem r12 {X Y : Finset ℤ} (p : Cut X Y) (h : ¬Contains (X ∪ Y) 6)
    {u v a b c d : ℤ} (L : Hex X u a b) (R : Hex Y v c d) (huv : u<v)
    (e0 : (b-a) + 2*c + (d-c) + (-2)*(v-u) = 0) (e1 : 2*a + (-2)*c - (d-c) = 0) : False := by
  have ha := L.pos
  have hb := L.gap
  have hc := R.pos
  have hd := R.gap
  have cross := hit6 p h L.m0 L.m1 L.m6 R.m2 R.m3 R.m6 (by omega) (by omega) (by omega) (by omega)
  unfold Blocked at cross
  rcases cross with z|z|z|z|z|z|z|z|z|z|z|z|z|z|z|z|z|z <;> omega

theorem r13 {X Y : Finset ℤ} (p : Cut X Y) (h : ¬Contains (X ∪ Y) 6)
    {u v a b c d : ℤ} (L : Hex X u a b) (R : Hex Y v c d) (huv : u<v)
    (e0 : (b-a) + 4*c + 2*(d-c) + (-6)*(v-u) = 0) (e1 : a + (-2)*c - (d-c) + 2*(v-u) = 0) : False := by
  have ha := L.pos
  have hb := L.gap
  have hc := R.pos
  have hd := R.gap
  have cross := hit6 p h L.m0 L.m1 L.m2 R.m0 R.m3 R.m6 (by omega) (by omega) (by omega) (by omega)
  unfold Blocked at cross
  rcases cross with z|z|z|z|z|z|z|z|z|z|z|z|z|z|z|z|z|z <;> omega

theorem r14 {X Y : Finset ℤ} (p : Cut X Y) (h : ¬Contains (X ∪ Y) 6)
    {u v a b c d : ℤ} (L : Hex X u a b) (R : Hex Y v c d) (huv : u<v)
    (e0 : (b-a) + 4*c + 2*(d-c) + (-2)*(v-u) = 0) (e1 : a + (-2)*c - (d-c) = 0) : False := by
  have ha := L.pos
  have hb := L.gap
  have hc := R.pos
  have hd := R.gap
  have cross := hit6 p h L.m0 L.m1 L.m3 R.m2 R.m3 R.m4 (by omega) (by omega) (by omega) (by omega)
  unfold Blocked at cross
  rcases cross with z|z|z|z|z|z|z|z|z|z|z|z|z|z|z|z|z|z <;> omega

theorem r15 {X Y : Finset ℤ} (p : Cut X Y) (h : ¬Contains (X ∪ Y) 6)
    {u v a b c d : ℤ} (L : Hex X u a b) (R : Hex Y v c d) (huv : u<v)
    (e0 : (b-a) + 8*c + 4*(d-c) + (-2)*(v-u) = 0) (e1 : a + (-4)*c + (-2)*(d-c) = 0) : False := by
  have ha := L.pos
  have hb := L.gap
  have hc := R.pos
  have hd := R.gap
  have cross := hit6 p h L.m0 L.m1 L.m3 R.m2 R.m3 R.m4 (by omega) (by omega) (by omega) (by omega)
  unfold Blocked at cross
  rcases cross with z|z|z|z|z|z|z|z|z|z|z|z|z|z|z|z|z|z <;> omega

theorem r16 {X Y : Finset ℤ} (p : Cut X Y) (h : ¬Contains (X ∪ Y) 6)
    {u v a b c d : ℤ} (L : Hex X u a b) (R : Hex Y v c d) (huv : u<v)
    (e0 : 3*c + (d-c) + (-2)*(v-u) = 0) (e1 : 6*a + 3*(b-a) + (d-c) + (-2)*(v-u) = 0) : False := by
  have ha := L.pos
  have hb := L.gap
  have hc := R.pos
  have hd := R.gap
  have cross := hit6 p h L.m0 L.m2 L.m4 R.m0 R.m5 R.m6 (by omega) (by omega) (by omega) (by omega)
  unfold Blocked at cross
  rcases cross with z|z|z|z|z|z|z|z|z|z|z|z|z|z|z|z|z|z <;> omega

theorem r17 {X Y : Finset ℤ} (p : Cut X Y) (h : ¬Contains (X ∪ Y) 6)
    {u v a b c d : ℤ} (L : Hex X u a b) (R : Hex Y v c d) (huv : u<v)
    (e0 : 4*c + (d-c) + (-2)*(v-u) = 0) (e1 : 4*a + 2*(b-a) + (d-c) + (-2)*(v-u) = 0) : False := by
  have ha := L.pos
  have hb := L.gap
  have hc := R.pos
  have hd := R.gap
  have cross := hit6 p h L.m0 L.m1 L.m3 R.m1 R.m5 R.m6 (by omega) (by omega) (by omega) (by omega)
  unfold Blocked at cross
  rcases cross with z|z|z|z|z|z|z|z|z|z|z|z|z|z|z|z|z|z <;> omega

theorem r18 {X Y : Finset ℤ} (p : Cut X Y) (h : ¬Contains (X ∪ Y) 6)
    {u v a b c d : ℤ} (L : Hex X u a b) (R : Hex Y v c d) (huv : u<v)
    (e0 : 5*c + 2*(d-c) + (-4)*(v-u) = 0) (e1 : 10*a + 5*(b-a) + (d-c) + (-2)*(v-u) = 0) : False := by
  have ha := L.pos
  have hb := L.gap
  have hc := R.pos
  have hd := R.gap
  have cross := hit6 p h L.m0 L.m2 L.m4 R.m0 R.m2 R.m5 (by omega) (by omega) (by omega) (by omega)
  unfold Blocked at cross
  rcases cross with z|z|z|z|z|z|z|z|z|z|z|z|z|z|z|z|z|z <;> omega

theorem r19 {X Y : Finset ℤ} (p : Cut X Y) (h : ¬Contains (X ∪ Y) 6)
    {u v a b c d : ℤ} (L : Hex X u a b) (R : Hex Y v c d) (huv : u<v)
    (e0 : 2*c - (d-c) = 0) (e1 : 2*a + (b-a) - (d-c) = 0) : False := by
  have ha := L.pos
  have hb := L.gap
  have hc := R.pos
  have hd := R.gap
  have cross := hit6 p h L.m0 L.m1 L.m2 R.m1 R.m4 R.m5 (by omega) (by omega) (by omega) (by omega)
  unfold Blocked at cross
  rcases cross with z|z|z|z|z|z|z|z|z|z|z|z|z|z|z|z|z|z <;> omega

theorem r20 {X Y : Finset ℤ} (p : Cut X Y) (h : ¬Contains (X ∪ Y) 6)
    {u v a b c d : ℤ} (L : Hex X u a b) (R : Hex Y v c d) (huv : u<v)
    (e0 : 2*c + (d-c) + (-2)*(v-u) = 0) : False := by
  have ha := L.pos
  have hb := L.gap
  have hc := R.pos
  have hd := R.gap
  have cross := hit6 p h L.m0 L.m3 L.m6 R.m2 R.m3 R.m4 (by omega) (by omega) (by omega) (by omega)
  unfold Blocked at cross
  rcases cross with z|z|z|z|z|z|z|z|z|z|z|z|z|z|z|z|z|z
  · exact r6 p h L R huv (by omega) (by omega)
  · exact r3 p h L R huv (by omega) (by omega)
  · exact r6 p h L R huv (by omega) (by omega)
  · exact r7 p h L R huv (by omega) (by omega)
  · exact r6 p h L R huv (by omega) (by omega)
  · exact r7 p h L R huv (by omega) (by omega)
  · exact r6 p h L R huv (by omega) (by omega)
  · exact r3 p h L R huv (by omega) (by omega)
  · exact r6 p h L R huv (by omega) (by omega)
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact r4 p h L R huv (by omega) (by omega)
  · exact r2 p h L R huv (by omega) (by omega)
  · exact r5 p h L R huv (by omega) (by omega)

theorem r21 {X Y : Finset ℤ} (p : Cut X Y) (h : ¬Contains (X ∪ Y) 6)
    {u v a b c d : ℤ} (L : Hex X u a b) (R : Hex Y v c d) (huv : u<v)
    (e0 : 2*a + (b-a) + (-4)*c + (-2)*(d-c) = 0) : False := by
  have ha := L.pos
  have hb := L.gap
  have hc := R.pos
  have hd := R.gap
  have cross := hit6 p h L.m0 L.m1 L.m5 R.m1 R.m5 R.m6 (by omega) (by omega) (by omega) (by omega)
  unfold Blocked at cross
  rcases cross with z|z|z|z|z|z|z|z|z|z|z|z|z|z|z|z|z|z
  · omega
  · omega
  · exact r8 p h L R huv (by omega) (by omega)
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega

theorem r22 {X Y : Finset ℤ} (p : Cut X Y) (h : ¬Contains (X ∪ Y) 6)
    {u v a b c d : ℤ} (L : Hex X u a b) (R : Hex Y v c d) (huv : u<v)
    (e0 : 2*a + (b-a) + (-2)*c - (d-c) + (-2)*(v-u) = 0) : False := by
  have ha := L.pos
  have hb := L.gap
  have hc := R.pos
  have hd := R.gap
  have cross := hit6 p h L.m0 L.m3 L.m6 R.m2 R.m3 R.m4 (by omega) (by omega) (by omega) (by omega)
  unfold Blocked at cross
  rcases cross with z|z|z|z|z|z|z|z|z|z|z|z|z|z|z|z|z|z
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact r9 p h L R huv (by omega) (by omega)
  · omega
  · omega
  · omega
  · omega
  · omega

theorem r23 {X Y : Finset ℤ} (p : Cut X Y) (h : ¬Contains (X ∪ Y) 6)
    {u v a b c d : ℤ} (L : Hex X u a b) (R : Hex Y v c d) (huv : u<v)
    (e0 : 2*a + (b-a) + (-2)*c - (d-c) = 0) : False := by
  have ha := L.pos
  have hb := L.gap
  have hc := R.pos
  have hd := R.gap
  have cross := hit6 p h L.m0 L.m1 L.m2 R.m0 R.m3 R.m6 (by omega) (by omega) (by omega) (by omega)
  unfold Blocked at cross
  rcases cross with z|z|z|z|z|z|z|z|z|z|z|z|z|z|z|z|z|z <;> omega

theorem r24 {X Y : Finset ℤ} (p : Cut X Y) (h : ¬Contains (X ∪ Y) 6)
    {u v a b c d : ℤ} (L : Hex X u a b) (R : Hex Y v c d) (huv : u<v)
    (e0 : 2*a + (b-a) + (-2)*c - (d-c) + 2*(v-u) = 0) : False := by
  have ha := L.pos
  have hb := L.gap
  have hc := R.pos
  have hd := R.gap
  have cross := hit6 p h L.m0 L.m2 L.m4 R.m0 R.m3 R.m6 (by omega) (by omega) (by omega) (by omega)
  unfold Blocked at cross
  rcases cross with z|z|z|z|z|z|z|z|z|z|z|z|z|z|z|z|z|z
  · omega
  · omega
  · omega
  · exact r10 p h L R huv (by omega) (by omega)
  · omega
  · exact r10 p h L R huv (by omega) (by omega)
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega

theorem r25 {X Y : Finset ℤ} (p : Cut X Y) (h : ¬Contains (X ∪ Y) 6)
    {u v a b c d : ℤ} (L : Hex X u a b) (R : Hex Y v c d) (huv : u<v)
    (e0 : 2*a + (b-a) + (-2)*(v-u) = 0) : False := by
  have ha := L.pos
  have hb := L.gap
  have hc := R.pos
  have hd := R.gap
  have cross := hit6 p h L.m2 L.m3 L.m4 R.m0 R.m3 R.m6 (by omega) (by omega) (by omega) (by omega)
  unfold Blocked at cross
  rcases cross with z|z|z|z|z|z|z|z|z|z|z|z|z|z|z|z|z|z
  · exact r14 p h L R huv (by omega) (by omega)
  · exact r15 p h L R huv (by omega) (by omega)
  · exact r14 p h L R huv (by omega) (by omega)
  · exact r12 p h L R huv (by omega) (by omega)
  · exact r14 p h L R huv (by omega) (by omega)
  · exact r12 p h L R huv (by omega) (by omega)
  · exact r14 p h L R huv (by omega) (by omega)
  · exact r15 p h L R huv (by omega) (by omega)
  · exact r14 p h L R huv (by omega) (by omega)
  · exact r13 p h L R huv (by omega) (by omega)
  · omega
  · omega
  · exact r2 p h L R huv (by omega) (by omega)
  · omega
  · omega
  · exact r11 p h L R huv (by omega) (by omega)
  · omega
  · omega

theorem r26 {X Y : Finset ℤ} (p : Cut X Y) (h : ¬Contains (X ∪ Y) 6)
    {u v a b c d : ℤ} (L : Hex X u a b) (R : Hex Y v c d) (huv : u<v)
    (e0 : 2*a + (b-a) + 2*c + (d-c) + (-2)*(v-u) = 0) : False := by
  have ha := L.pos
  have hb := L.gap
  have hc := R.pos
  have hd := R.gap
  have cross := hit6 p h L.m0 L.m3 L.m6 R.m2 R.m3 R.m4 (by omega) (by omega) (by omega) (by omega)
  unfold Blocked at cross
  rcases cross with z|z|z|z|z|z|z|z|z|z|z|z|z|z|z|z|z|z
  · exact r16 p h L R huv (by omega) (by omega)
  · exact r17 p h L R huv (by omega) (by omega)
  · exact r16 p h L R huv (by omega) (by omega)
  · exact r18 p h L R huv (by omega) (by omega)
  · exact r16 p h L R huv (by omega) (by omega)
  · exact r18 p h L R huv (by omega) (by omega)
  · exact r16 p h L R huv (by omega) (by omega)
  · exact r17 p h L R huv (by omega) (by omega)
  · exact r16 p h L R huv (by omega) (by omega)
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega

theorem r27 {X Y : Finset ℤ} (p : Cut X Y) (h : ¬Contains (X ∪ Y) 6)
    {u v a b c d : ℤ} (L : Hex X u a b) (R : Hex Y v c d) (huv : u<v)
    (e0 : 4*a + 2*(b-a) + (-2)*c - (d-c) = 0) : False := by
  have ha := L.pos
  have hb := L.gap
  have hc := R.pos
  have hd := R.gap
  have cross := hit6 p h L.m0 L.m3 L.m6 R.m4 R.m5 R.m6 (by omega) (by omega) (by omega) (by omega)
  unfold Blocked at cross
  rcases cross with z|z|z|z|z|z|z|z|z|z|z|z|z|z|z|z|z|z
  · exact r19 p h L R huv (by omega) (by omega)
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact r19 p h L R huv (by omega) (by omega)
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega

theorem hex_impossible {X Y : Finset ℤ} (p : Cut X Y) (h : ¬Contains (X ∪ Y) 6)
    {u v a b c d : ℤ} (L : Hex X u a b) (R : Hex Y v c d) (huv : u<v)
     : False := by
  have ha := L.pos
  have hb := L.gap
  have hc := R.pos
  have hd := R.gap
  have cross := hit6 p h L.m0 L.m3 L.m6 R.m0 R.m3 R.m6 (by omega) (by omega) (by omega) (by omega)
  unfold Blocked at cross
  rcases cross with z|z|z|z|z|z|z|z|z|z|z|z|z|z|z|z|z|z
  · exact r23 p h L R huv (by omega)
  · exact r21 p h L R huv (by omega)
  · exact r23 p h L R huv (by omega)
  · exact r27 p h L R huv (by omega)
  · exact r23 p h L R huv (by omega)
  · exact r27 p h L R huv (by omega)
  · exact r23 p h L R huv (by omega)
  · exact r21 p h L R huv (by omega)
  · exact r23 p h L R huv (by omega)
  · exact r24 p h L R huv (by omega)
  · omega
  · omega
  · exact r20 p h L R huv (by omega)
  · omega
  · omega
  · exact r26 p h L R huv (by omega)
  · exact r25 p h L R huv (by omega)
  · exact r22 p h L R huv (by omega)


theorem fourteen (S : Finset ℤ) (hs : S.card = 14) : Contains S 6 := by
  by_contra h
  obtain ⟨X,Y,hX,hY,hn,nx,ny,cut⟩ := split_exists S (by omega)
  have excl (U V : Finset ℤ) (hu : U⊆S) (hv : V⊆S) (ne : V.Nonempty)
      (p : Cut U V) : ¬ Contains U 5 := by
    rintro ⟨T,hT,hc,hf⟩
    obtain ⟨y,hy⟩ := ne
    have hx : y ∉ T := fun hy' => Finset.disjoint_left.mp p.dis (hT hy') hy
    exact h ⟨insert y T,Finset.insert_subset (hv hy) (hT.trans hu),
      by rw [Finset.card_insert_of_notMem hx,hc],p.extend hT hf hy⟩
  have qX := excl X Y hX hY ny cut
  have qY := excl Y X hY hX nx cut.rev
  have bx : ¬8 ≤ X.card := fun hz => qX (eight X hz)
  have by' : ¬8 ≤ Y.card := fun hz => qY (eight Y hz)
  obtain ⟨u,a,b,U⟩ := from_seven (X:=X) (by omega) qX
  obtain ⟨v,c,d,V⟩ := from_seven (X:=Y) (by omega) qY
  have ne : u ≠ v := by
    intro eq
    exact Finset.disjoint_left.mp cut.dis U.m3 (eq.symm ▸ V.m3)
  have lift (L : Finset ℤ) (g : L⊆S) : ¬Contains L 6 := by
    rintro ⟨T,hT,nT,fT⟩
    exact h ⟨T,hT.trans g,nT,fT⟩
  by_cases lt : u<v
  · exact hex_impossible cut (lift _ (Finset.union_subset hX hY)) U V lt
  exact hex_impossible cut.rev (lift _ (Finset.union_subset hY hX)) V U (by omega)

end AffineFourteen

theorem a1_integer_affine_fourteen :
  ∀ S : Finset ℤ, S.card = 14 → ∃ T ⊆ S, T.card = 6 ∧
    (∀ A ⊆ T, ∀ B ⊆ T, A.card = B.card → A.sum id = B.sum id → A = B) := AffineFourteen.fourteen
