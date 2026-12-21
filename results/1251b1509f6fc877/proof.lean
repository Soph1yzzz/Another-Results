import Mathlib.Basic.Real.Basic
import Mathlib.Data.Finset.Max
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

open scoped BigOperators

namespace Erdos963SharpPosDiffs

/-- A finite subset `B ⊆ ℝ` is dissociated if all its subset sums are distinct. -/
def IsDissociated (B : Finset ℝ) : Prop :=
  ∀ S ⊆ B, ∀ T ⊆ B, (∑ x ∈ S, x) = (∑ x ∈ T, x) → S = T

/-- The set of positive differences `{b - a : a, b ∈ B, a < b}`. -/
noncomputable def posDiffs (B : Finset ℝ) : Finset ℝ :=
  ((B ×ˢ B).filter (fun p => p.1 < p.2)).image (fun p => p.2 - p.1)

/-- Ordered pairs `(a, b)` in `B × B` with `a < b`. -/
noncomputable def ordPairs (B : Finset ℝ) : Finset (ℝ × ℝ) :=
  (B ×ˢ B).filter (fun p => p.1 < p.2)

/-- Pairs in `ordPairs B` with difference `d`. -/
noncomputable def diffFiber (B : Finset ℝ) (d : ℝ) : Finset (ℝ × ℝ) :=
  (ordPairs B).filter (fun p => p.2 - p.1 = d)

private lemma nat_sum_const (S : Finset ℕ) (c : ℕ) :
    (∑ _x ∈ S, c) = S.card * c := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.card_insert_of_notMem ha, ih, Nat.succ_mul]
    omega

private lemma real_cast_sum (S : Finset ℕ) :
    ((∑ x ∈ S, x : ℕ) : ℝ) = ∑ x ∈ S, (x : ℝ) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, Nat.cast_add, ih]

private lemma card_ordPairs (B : Finset ℝ) :
    (ordPairs B).card = Nat.choose B.card 2 := by
  classical
  let P := ordPairs B
  let Q := (B ×ˢ B).filter (fun p : ℝ × ℝ => p.2 < p.1)
  have hdisj : Disjoint P Q := by
    rw [Finset.disjoint_left]
    intro p hp hq
    simp only [P, Q, ordPairs, Finset.mem_filter] at hp hq
    linarith [hp.2, hq.2]
  let D := B.image (fun x : ℝ => (x, x))
  have hdisjD : Disjoint (P ∪ Q) D := by
    rw [Finset.disjoint_left]
    intro p hp hd
    simp only [P, Q, D, ordPairs, Finset.mem_union, Finset.mem_filter, Finset.mem_image] at hp hd
    rcases hd with ⟨x, _, rfl⟩
    rcases hp with ⟨_, hlt⟩ | ⟨_, hlt⟩ <;> linarith
  have hunion : (P ∪ Q) ∪ D = B ×ˢ B := by
    ext ⟨x, y⟩
    simp only [P, Q, D, ordPairs, Finset.mem_union, Finset.mem_filter, Finset.mem_product,
      Finset.mem_image, Prod.mk.injEq]
    constructor
    · rintro ((⟨⟨h1, h2⟩, _⟩ | ⟨⟨h1, h2⟩, _⟩) | ⟨z, hz, rfl, rfl⟩)
      · exact ⟨h1, h2⟩
      · exact ⟨h1, h2⟩
      · exact ⟨hz, hz⟩
    · rintro ⟨h1, h2⟩
      rcases lt_trichotomy x y with hlt | rfl | hgt
      · exact Or.inl (Or.inl ⟨⟨h1, h2⟩, hlt⟩)
      · exact Or.inr ⟨x, h1, rfl, rfl⟩
      · exact Or.inl (Or.inr ⟨⟨h1, h2⟩, hgt⟩)
  have hQ : Q = P.image Prod.swap := by
    ext ⟨x, y⟩
    simp only [P, Q, ordPairs, Finset.mem_filter, Finset.mem_product, Finset.mem_image,
      Prod.exists, Prod.swap_prod_mk, Prod.mk.injEq]
    constructor
    · rintro ⟨⟨h1, h2⟩, hlt⟩
      exact ⟨y, x, ⟨⟨h2, h1⟩, hlt⟩, rfl, rfl⟩
    · rintro ⟨a, b, ⟨⟨ha, hb⟩, hlt⟩, rfl, rfl⟩
      exact ⟨⟨hb, ha⟩, hlt⟩
  have hcardQ : Q.card = P.card := by
    rw [hQ, Finset.card_image_of_injective _ Prod.swap_injective]
  have hcardD : D.card = B.card := by
    apply Finset.card_image_of_injective
    intro a b hab
    exact (Prod.mk.inj hab).1
  have h2P : 2 * P.card = B.card * B.card - B.card := by
    have h1 := Finset.card_union_of_disjoint hdisjD
    have h2 := Finset.card_union_of_disjoint hdisj
    rw [hunion, Finset.card_product, h2, hcardQ, hcardD] at h1
    omega
  change P.card = Nat.choose B.card 2
  rw [Nat.choose_two_right]
  have hmul : B.card * (B.card - 1) = B.card * B.card - B.card := by
    cases h : B.card with
    | zero => simp
    | succ n =>
      rw [Nat.succ_sub_one, Nat.mul_succ, Nat.add_sub_cancel]
  omega

private lemma pair_sum_eq_of_dissociated {B : Finset ℝ} (hB : IsDissociated B)
    {a b c d : ℝ} (ha : a ∈ B) (hb : b ∈ B) (hc : c ∈ B) (hd : d ∈ B)
    (hab : a ≠ b) (hcd : c ≠ d) (hsum : a + b = c + d) :
    (a = c ∧ b = d) ∨ (a = d ∧ b = c) := by
  classical
  have hS : ({a, b} : Finset ℝ) ⊆ B := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl <;> assumption
  have hT : ({c, d} : Finset ℝ) ⊆ B := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl <;> assumption
  have heq : ({a, b} : Finset ℝ) = {c, d} := by
    apply hB _ hS _ hT
    rw [Finset.sum_pair hab, Finset.sum_pair hcd, hsum]
  have ha_mem : a ∈ ({c, d} : Finset ℝ) := by
    rw [← heq]; simp
  simp only [Finset.mem_insert, Finset.mem_singleton] at ha_mem
  rcases ha_mem with rfl | rfl
  · left; exact ⟨rfl, by linarith⟩
  · right; exact ⟨rfl, by linarith⟩

private lemma fiber_overlap {B : Finset ℝ} (hB : IsDissociated B) {d : ℝ}
    {p q : ℝ × ℝ} (hp : p ∈ diffFiber B d) (hq : q ∈ diffFiber B d) (hpq : p ≠ q) :
    p.2 = q.1 ∨ q.2 = p.1 := by
  simp only [diffFiber, ordPairs, Finset.mem_filter, Finset.mem_product] at hp hq
  rcases hp with ⟨⟨⟨hp1, hp2⟩, hplt⟩, hpd⟩
  rcases hq with ⟨⟨⟨hq1, hq2⟩, hqlt⟩, hqd⟩
  have h1ne : p.1 ≠ q.1 := by
    intro h
    apply hpq
    ext
    · exact h
    · linarith
  by_contra hno
  have hno1 : p.2 ≠ q.1 := fun h => hno (Or.inl h)
  have hno2 : q.2 ≠ p.1 := fun h => hno (Or.inr h)
  have hpair := pair_sum_eq_of_dissociated hB hp1 hq2 hq1 hp2
    (Ne.symm hno2) (Ne.symm hno1) (by linarith)
  rcases hpair with ⟨h, _⟩ | ⟨h, _⟩
  · exact h1ne h
  · linarith

private lemma card_diffFiber_le_two {B : Finset ℝ} (hB : IsDissociated B) (d : ℝ) :
    (diffFiber B d).card ≤ 2 := by
  by_contra hgt
  have h3 : 2 < (diffFiber B d).card := Nat.lt_of_not_le hgt
  obtain ⟨e1, he1, e2, he2, e3, he3, h12, h13, h23⟩ :=
    Finset.two_lt_card.mp h3
  have hfst_ne : ∀ {p q : ℝ × ℝ}, p ∈ diffFiber B d → q ∈ diffFiber B d → p ≠ q → p.1 ≠ q.1 := by
    intro p q hp hq hpq h
    simp only [diffFiber, Finset.mem_filter] at hp hq
    apply hpq
    ext
    · exact h
    · linarith [hp.2, hq.2]
  have hchain : ∀ {p q r : ℝ × ℝ}, p ∈ diffFiber B d → q ∈ diffFiber B d → r ∈ diffFiber B d →
      p.1 < q.1 → q.1 < r.1 → False := by
    intro p q r hp hq hr hpq hqr
    have hpq_ne : p ≠ q := fun h => by subst h; linarith
    have hpr_ne : p ≠ r := fun h => by subst h; linarith
    have hp_lt : p.1 < p.2 := by
      simp only [diffFiber, ordPairs, Finset.mem_filter] at hp; exact hp.1.2
    have hq_lt : q.1 < q.2 := by
      simp only [diffFiber, ordPairs, Finset.mem_filter] at hq; exact hq.1.2
    have hr_lt : r.1 < r.2 := by
      simp only [diffFiber, ordPairs, Finset.mem_filter] at hr; exact hr.1.2
    have h1 := fiber_overlap hB hp hq hpq_ne
    have h2 := fiber_overlap hB hp hr hpr_ne
    have hp2q : p.2 = q.1 := by
      rcases h1 with h | h
      · exact h
      · linarith
    have hp2r : p.2 = r.1 := by
      rcases h2 with h | h
      · exact h
      · linarith
    linarith
  have hne12 := hfst_ne he1 he2 h12
  have hne13 := hfst_ne he1 he3 h13
  have hne23 := hfst_ne he2 he3 h23
  rcases lt_or_gt_of_ne hne12 with h12' | h12'
  · rcases lt_or_gt_of_ne hne23 with h23' | h23'
    · exact hchain he1 he2 he3 h12' h23'
    · rcases lt_or_gt_of_ne hne13 with h13' | h13'
      · exact hchain he1 he3 he2 h13' h23'
      · exact hchain he3 he1 he2 h13' h12'
  · rcases lt_or_gt_of_ne hne13 with h13' | h13'
    · exact hchain he2 he1 he3 h12' h13'
    · rcases lt_or_gt_of_ne hne23 with h23' | h23'
      · exact hchain he2 he3 he1 h23' h13'
      · exact hchain he3 he2 he1 h23' h12'

private lemma card_diffFiber_pos_of_mem {B : Finset ℝ} {d : ℝ} (hd : d ∈ posDiffs B) :
    1 ≤ (diffFiber B d).card := by
  simp only [posDiffs, Finset.mem_image] at hd
  rcases hd with ⟨p, hp, rfl⟩
  have hmem : p ∈ diffFiber B (p.2 - p.1) := Finset.mem_filter.mpr ⟨hp, rfl⟩
  exact Finset.card_pos.mpr ⟨p, hmem⟩

private lemma exists_center_of_card_two {B : Finset ℝ} (hB : IsDissociated B) {d : ℝ}
    (hd : (diffFiber B d).card = 2) :
    0 < d ∧ ∃ c ∈ B, c - d ∈ B ∧ c + d ∈ B := by
  obtain ⟨p, q, hpq, hset⟩ := Finset.card_eq_two.mp hd
  have hp : p ∈ diffFiber B d := by rw [hset]; simp
  have hq : q ∈ diffFiber B d := by rw [hset]; simp
  have hover := fiber_overlap hB hp hq hpq
  simp only [diffFiber, ordPairs, Finset.mem_filter, Finset.mem_product] at hp hq
  rcases hp with ⟨⟨⟨hp1, hp2⟩, hplt⟩, hpd⟩
  rcases hq with ⟨⟨⟨hq1, hq2⟩, hqlt⟩, hqd⟩
  have hd_pos : 0 < d := by linarith
  refine ⟨hd_pos, ?_⟩
  rcases hover with h | h
  · refine ⟨p.2, hp2, ?_, ?_⟩
    · have : p.2 - d = p.1 := by linarith
      rw [this]; exact hp1
    · have : p.2 + d = q.2 := by linarith
      rw [this]; exact hq2
  · refine ⟨q.2, hq2, ?_, ?_⟩
    · have : q.2 - d = q.1 := by linarith
      rw [this]; exact hq1
    · have : q.2 + d = p.2 := by linarith
      rw [this]; exact hp2

private lemma card_ordPairs_eq_posDiffs_add_rep {B : Finset ℝ} (hB : IsDissociated B) :
    (ordPairs B).card =
      (posDiffs B).card + ((posDiffs B).filter (fun d => (diffFiber B d).card = 2)).card := by
  classical
  have hsum : (ordPairs B).card = ∑ d ∈ posDiffs B, (diffFiber B d).card := by
    have hunion : ordPairs B = (posDiffs B).biUnion (diffFiber B) := by
      ext p
      simp only [Finset.mem_biUnion, diffFiber, posDiffs, ordPairs, Finset.mem_image, Finset.mem_filter]
      constructor
      · intro hp
        exact ⟨p.2 - p.1, ⟨p, hp, rfl⟩, ⟨hp, rfl⟩⟩
      · rintro ⟨d, _, hp, _⟩
        exact hp
    have hdisj : Set.PairwiseDisjoint (posDiffs B : Set ℝ) (diffFiber B) := by
      intro d1 _ d2 _ hne
      refine Finset.disjoint_left.mpr ?_
      intro p hp1 hp2
      simp only [diffFiber, Finset.mem_filter] at hp1 hp2
      exact hne (hp1.2.symm.trans hp2.2)
    rw [hunion, Finset.card_biUnion hdisj]
  rw [hsum]
  have hpoint : ∀ d ∈ posDiffs B,
      (diffFiber B d).card = 1 + if (diffFiber B d).card = 2 then 1 else 0 := by
    intro d hd
    have h1 := card_diffFiber_pos_of_mem hd
    have h2 := card_diffFiber_le_two hB d
    by_cases h : (diffFiber B d).card = 2 <;> simp [h] <;> omega
  have hsum_one : ∀ (S : Finset ℝ), (∑ _x ∈ S, (1 : ℕ)) = S.card := by
    intro S
    induction S using Finset.induction_on with
    | empty => simp
    | insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.card_insert_of_notMem ha, ih]
      omega
  have hsum_filter : ∀ (S : Finset ℝ) (P : ℝ → Prop) [DecidablePred P],
      (∑ x ∈ S, if P x then (1 : ℕ) else 0) = (S.filter P).card := by
    intro S P _
    induction S using Finset.induction_on with
    | empty => simp
    | insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.filter_insert]
      by_cases hPa : P a
      · have ha' : a ∉ s.filter P := fun h => ha (Finset.mem_filter.mp h).1
        rw [if_pos hPa, if_pos hPa, Finset.card_insert_of_notMem ha', ih]
        omega
      · rw [if_neg hPa, if_neg hPa, zero_add, ih]
  rw [Finset.sum_congr rfl hpoint, Finset.sum_add_distrib, hsum_one, hsum_filter]

private lemma card_rep_le {B : Finset ℝ} (hB : IsDissociated B) (h2 : 2 ≤ B.card) :
    ((posDiffs B).filter (fun d => (diffFiber B d).card = 2)).card ≤ B.card - 2 := by
  classical
  have hne : B.Nonempty := Finset.card_pos.mp (by omega)
  let mn := B.min' hne
  let mx := B.max' hne
  let R := (posDiffs B).filter (fun d => (diffFiber B d).card = 2)
  let interior := (B.erase mn).erase mx
  have hmn_mem : mn ∈ B := Finset.min'_mem B hne
  have hmx_mem : mx ∈ B := Finset.max'_mem B hne
  have hmn_ne_mx : mn ≠ mx := by
    intro heq
    have hsub : B ⊆ {mn} := by
      intro x hx
      simp only [Finset.mem_singleton]
      have hle1 : mn ≤ x := Finset.min'_le B x hx
      have hle2 : x ≤ mx := Finset.le_max' B x hx
      linarith
    have := Finset.card_le_card hsub
    simp at this
    omega
  have hint_card : interior.card = B.card - 2 := by
    have hmx_in : mx ∈ B.erase mn := Finset.mem_erase.mpr ⟨Ne.symm hmn_ne_mx, hmx_mem⟩
    rw [Finset.card_erase_of_mem hmx_in, Finset.card_erase_of_mem hmn_mem]
    omega
  have hex : ∀ d ∈ R, ∃ c ∈ interior, c - d ∈ B ∧ c + d ∈ B ∧ 0 < d := by
    intro d hd
    simp only [R, Finset.mem_filter] at hd
    obtain ⟨hd_pos, c, hcB, hcm, hcp⟩ := exists_center_of_card_two hB hd.2
    have hcm_le : mn ≤ c - d := Finset.min'_le B (c - d) hcm
    have hcp_le : c + d ≤ mx := Finset.le_max' B (c + d) hcp
    have hc_ne_mn : c ≠ mn := by linarith
    have hc_ne_mx : c ≠ mx := by linarith
    have hc_int : c ∈ interior := by
      exact Finset.mem_erase.mpr ⟨hc_ne_mx, Finset.mem_erase.mpr ⟨hc_ne_mn, hcB⟩⟩
    exact ⟨c, hc_int, hcm, hcp, hd_pos⟩
  let f : ℝ → ℝ := fun d => if h : d ∈ R then Classical.choose (hex d h) else 0
  have hf_maps : Set.MapsTo f (R : Set ℝ) (interior : Set ℝ) := by
    intro d hd
    have hd' : d ∈ R := hd
    simp only [f, dif_pos hd']
    exact (Classical.choose_spec (hex d hd')).1
  have hf_inj : Set.InjOn f (R : Set ℝ) := by
    intro d1 hd1 d2 hd2 hfeq
    have hd1' : d1 ∈ R := hd1
    have hd2' : d2 ∈ R := hd2
    simp only [f, dif_pos hd1', dif_pos hd2'] at hfeq
    have hs1 := Classical.choose_spec (hex d1 hd1')
    have hs2 := Classical.choose_spec (hex d2 hd2')
    rw [hfeq] at hs1
    have hpair := pair_sum_eq_of_dissociated hB hs1.2.1 hs1.2.2.1 hs2.2.1 hs2.2.2.1
      (by linarith [hs1.2.2.2]) (by linarith [hs2.2.2.2]) (by linarith)
    rcases hpair with ⟨h, _⟩ | ⟨h, _⟩
    · linarith
    · linarith [hs1.2.2.2, hs2.2.2.2]
  have hle : R.card ≤ interior.card := Finset.card_le_card_of_injOn f hf_maps hf_inj
  change R.card ≤ B.card - 2
  omega

/-- Lower bound: every dissociated real `k`-set (`k ≥ 2`) has at least `C(k,2) - (k-2)` positive differences. -/
theorem lower_bound_posDiffs (B : Finset ℝ) (k : ℕ) (hk : 2 ≤ k)
    (hcard : B.card = k) (hB : IsDissociated B) :
    Nat.choose k 2 - (k - 2) ≤ (posDiffs B).card := by
  have h1 := card_ordPairs B
  have h2 := card_ordPairs_eq_posDiffs_add_rep hB
  have h3 := card_rep_le hB (by omega)
  rw [hcard] at h1 h3
  omega

private lemma sum_pow_two_range (m : ℕ) :
    (∑ i ∈ Finset.range m, (2 : ℕ) ^ i) + 1 = 2 ^ m := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, pow_succ]
    omega

private lemma binary_sum_unique : ∀ (m : ℕ) (U V : Finset ℕ),
    U ⊆ Finset.range m → V ⊆ Finset.range m →
    (∑ i ∈ U, (2 : ℕ) ^ i) = (∑ i ∈ V, (2 : ℕ) ^ i) → U = V := by
  intro m
  induction m with
  | zero =>
    intro U V hU hV _
    rw [Finset.range_zero, Finset.subset_empty] at hU hV
    rw [hU, hV]
  | succ m ih =>
    intro U V hU hV hsum
    have hbound : ∀ W : Finset ℕ, W ⊆ Finset.range m → (∑ i ∈ W, (2 : ℕ) ^ i) < 2 ^ m := by
      intro W hW
      have hle : (∑ i ∈ W, (2 : ℕ) ^ i) ≤ ∑ i ∈ Finset.range m, (2 : ℕ) ^ i :=
        Finset.sum_le_sum_of_subset hW
      have htot := sum_pow_two_range m
      omega
    have hmem_iff : m ∈ U ↔ m ∈ V := by
      constructor
      · intro hmU
        by_contra hmV
        have hVsub : V ⊆ Finset.range m := by
          intro x hx
          have hx' := hV hx
          rw [Finset.mem_range] at hx' ⊢
          have hne : x ≠ m := fun h => hmV (h ▸ hx)
          omega
        have hlt := hbound V hVsub
        have hge : 2 ^ m ≤ ∑ i ∈ U, (2 : ℕ) ^ i :=
          Finset.single_le_sum (f := fun i => (2 : ℕ) ^ i) (fun _ _ => Nat.zero_le _) hmU
        omega
      · intro hmV
        by_contra hmU
        have hUsub : U ⊆ Finset.range m := by
          intro x hx
          have hx' := hU hx
          rw [Finset.mem_range] at hx' ⊢
          have hne : x ≠ m := fun h => hmU (h ▸ hx)
          omega
        have hlt := hbound U hUsub
        have hge : 2 ^ m ≤ ∑ i ∈ V, (2 : ℕ) ^ i :=
          Finset.single_le_sum (f := fun i => (2 : ℕ) ^ i) (fun _ _ => Nat.zero_le _) hmV
        omega
    have hU' : U.erase m ⊆ Finset.range m := by
      intro x hx
      rw [Finset.mem_erase] at hx
      have hx' := hU hx.2
      rw [Finset.mem_range] at hx' ⊢
      omega
    have hV' : V.erase m ⊆ Finset.range m := by
      intro x hx
      rw [Finset.mem_erase] at hx
      have hx' := hV hx.2
      rw [Finset.mem_range] at hx' ⊢
      omega
    by_cases hmU : m ∈ U
    · have hmV : m ∈ V := hmem_iff.mp hmU
      have hsum' : (∑ i ∈ U.erase m, (2 : ℕ) ^ i) = (∑ i ∈ V.erase m, (2 : ℕ) ^ i) := by
        have h1 := Finset.add_sum_erase U (fun i => (2 : ℕ) ^ i) hmU
        have h2 := Finset.add_sum_erase V (fun i => (2 : ℕ) ^ i) hmV
        omega
      have herase := ih (U.erase m) (V.erase m) hU' hV' hsum'
      rw [← Finset.insert_erase hmU, ← Finset.insert_erase hmV, herase]
    · have hmV : m ∉ V := fun h => hmU (hmem_iff.mpr h)
      have hUeq : U.erase m = U := Finset.erase_eq_of_notMem hmU
      have hVeq : V.erase m = V := Finset.erase_eq_of_notMem hmV
      rw [hUeq] at hU'
      rw [hVeq] at hV'
      exact ih U V hU' hV' hsum

/-- Sharpness: for every `k ≥ 2`, there is a positive integer dissociated `k`-set attaining `C(k,2) - (k-2)` positive differences. -/
theorem sharpness_posDiffs (k : ℕ) (hk : 2 ≤ k) :
    ∃ A : Finset ℕ, (∀ n ∈ A, 0 < n) ∧ A.card = k ∧
      IsDissociated (A.image (fun n : ℕ => (n : ℝ))) ∧
      (posDiffs (A.image (fun n : ℕ => (n : ℝ)))).card = Nat.choose k 2 - (k - 2) := by
  classical
  let M : ℕ := 2 ^ (k - 1)
  let pows : Finset ℕ := (Finset.range (k - 1)).image (fun i => 2 ^ i)
  let P : Finset ℕ := insert 0 pows
  let A : Finset ℕ := P.image (fun p => M + p)
  let B : Finset ℝ := A.image (fun n : ℕ => (n : ℝ))
  have hM_pos : 0 < M := Nat.two_pow_pos (k - 1)
  have hpow_inj : Function.Injective (fun i : ℕ => (2 : ℕ) ^ i) := by
    intro a b hab
    rcases lt_trichotomy a b with h | rfl | h
    · exact absurd hab (ne_of_lt (Nat.pow_lt_pow_right (by omega) h))
    · rfl
    · exact absurd hab.symm (ne_of_lt (Nat.pow_lt_pow_right (by omega) h))
  have h0_not_pows : 0 ∉ pows := by
    simp only [pows, Finset.mem_image]
    rintro ⟨i, _, hi⟩
    have := Nat.two_pow_pos i
    omega
  have hA_pos : ∀ n ∈ A, 0 < n := by
    intro n hn
    simp only [A, Finset.mem_image] at hn
    rcases hn with ⟨p, _, rfl⟩
    omega
  have hadd_inj : Function.Injective (fun p : ℕ => M + p) :=
    add_right_injective M
  have hA_card : A.card = k := by
    rw [Finset.card_image_of_injective _ hadd_inj, Finset.card_insert_of_notMem h0_not_pows,
      Finset.card_image_of_injective _ hpow_inj, Finset.card_range]
    omega
  have hB_card : B.card = k := by
    rw [Finset.card_image_of_injective _ Nat.cast_injective, hA_card]
  have hP_sum_lt : ∑ p ∈ P, p < M := by
    rw [Finset.sum_insert h0_not_pows, zero_add,
      Finset.sum_image (fun _ _ _ _ h => hpow_inj h)]
    have htot := sum_pow_two_range (k - 1)
    omega
  have hA_diss : ∀ S ⊆ A, ∀ T ⊆ A, (∑ x ∈ S, x) = (∑ x ∈ T, x) → S = T := by
    intro S hS T hT hsum
    obtain ⟨SP, hSP_sub, rfl⟩ := Finset.subset_image_iff.mp hS
    obtain ⟨TP, hTP_sub, rfl⟩ := Finset.subset_image_iff.mp hT
    rw [Finset.sum_image (fun _ _ _ _ h => hadd_inj h),
      Finset.sum_image (fun _ _ _ _ h => hadd_inj h),
      Finset.sum_add_distrib, Finset.sum_add_distrib,
      nat_sum_const, nat_sum_const] at hsum
    have hSP_lt : ∑ p ∈ SP, p < M :=
      lt_of_le_of_lt (Finset.sum_le_sum_of_subset hSP_sub) hP_sum_lt
    have hTP_lt : ∑ p ∈ TP, p < M :=
      lt_of_le_of_lt (Finset.sum_le_sum_of_subset hTP_sub) hP_sum_lt
    have hcard_eq : SP.card = TP.card := by
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hlt
      · have h1 : (SP.card + 1) * M ≤ TP.card * M :=
          Nat.mul_le_mul_right M hlt
        rw [Nat.add_mul, one_mul] at h1
        omega
      · have h1 : (TP.card + 1) * M ≤ SP.card * M :=
          Nat.mul_le_mul_right M hlt
        rw [Nat.add_mul, one_mul] at h1
        omega
    have hsumP_eq : ∑ p ∈ SP, p = ∑ p ∈ TP, p := by
      rw [hcard_eq] at hsum; omega
    have hSP_erase_sub : SP.erase 0 ⊆ pows := by
      intro x hx
      rw [Finset.mem_erase] at hx
      have hxP := hSP_sub hx.2
      rw [Finset.mem_insert] at hxP
      rcases hxP with rfl | hxp
      · exact absurd rfl hx.1
      · exact hxp
    have hTP_erase_sub : TP.erase 0 ⊆ pows := by
      intro x hx
      rw [Finset.mem_erase] at hx
      have hxP := hTP_sub hx.2
      rw [Finset.mem_insert] at hxP
      rcases hxP with rfl | hxp
      · exact absurd rfl hx.1
      · exact hxp
    obtain ⟨U, hU_sub, hU_eq⟩ := Finset.subset_image_iff.mp hSP_erase_sub
    obtain ⟨V, hV_sub, hV_eq⟩ := Finset.subset_image_iff.mp hTP_erase_sub
    have hsum_erase : ∀ W : Finset ℕ, ∑ p ∈ W.erase 0, p = ∑ p ∈ W, p := by
      intro W
      by_cases h0 : 0 ∈ W
      · have := Finset.add_sum_erase W (fun p => p) h0
        omega
      · rw [Finset.erase_eq_of_notMem h0]
    have hU_sum : ∑ p ∈ SP.erase 0, p = ∑ i ∈ U, (2 : ℕ) ^ i := by
      rw [← hU_eq, Finset.sum_image (fun _ _ _ _ h => hpow_inj h)]
    have hV_sum : ∑ p ∈ TP.erase 0, p = ∑ i ∈ V, (2 : ℕ) ^ i := by
      rw [← hV_eq, Finset.sum_image (fun _ _ _ _ h => hpow_inj h)]
    have hUV_sum : (∑ i ∈ U, (2 : ℕ) ^ i) = (∑ i ∈ V, (2 : ℕ) ^ i) := by
      rw [← hU_sum, ← hV_sum, hsum_erase, hsum_erase, hsumP_eq]
    have hUV : U = V := binary_sum_unique (k - 1) U V hU_sub hV_sub hUV_sum
    have herase_eq : SP.erase 0 = TP.erase 0 := by
      rw [← hU_eq, ← hV_eq, hUV]
    have h0_iff : 0 ∈ SP ↔ 0 ∈ TP := by
      by_cases h0S : 0 ∈ SP <;> by_cases h0T : 0 ∈ TP
      · simp [h0S, h0T]
      · have h1 := Finset.card_erase_of_mem h0S
        have h2 : (TP.erase 0).card = TP.card := by rw [Finset.erase_eq_of_notMem h0T]
        rw [herase_eq] at h1
        have hpos : 0 < SP.card := Finset.card_pos.mpr ⟨0, h0S⟩
        omega
      · have h1 := Finset.card_erase_of_mem h0T
        have h2 : (SP.erase 0).card = SP.card := by rw [Finset.erase_eq_of_notMem h0S]
        rw [← herase_eq] at h1
        have hpos : 0 < TP.card := Finset.card_pos.mpr ⟨0, h0T⟩
        omega
      · simp [h0S, h0T]
    have hSPTP : SP = TP := by
      by_cases h0S : 0 ∈ SP
      · have h0T := h0_iff.mp h0S
        rw [← Finset.insert_erase h0S, ← Finset.insert_erase h0T, herase_eq]
      · have h0T : 0 ∉ TP := fun h => h0S (h0_iff.mpr h)
        rw [← Finset.erase_eq_of_notMem h0S, ← Finset.erase_eq_of_notMem h0T, herase_eq]
    rw [hSPTP]
  have hB_diss : IsDissociated B := by
    intro S hS T hT hsum
    obtain ⟨SN, hSN_sub, rfl⟩ := Finset.subset_image_iff.mp hS
    obtain ⟨TN, hTN_sub, rfl⟩ := Finset.subset_image_iff.mp hT
    rw [Finset.sum_image (fun _ _ _ _ h => Nat.cast_injective h),
      Finset.sum_image (fun _ _ _ _ h => Nat.cast_injective h)] at hsum
    have hsumN : (∑ x ∈ SN, x) = (∑ x ∈ TN, x) := by
      apply Nat.cast_injective (R := ℝ)
      rw [real_cast_sum, real_cast_sum]
      exact hsum
    rw [hA_diss SN hSN_sub TN hTN_sub hsumN]
  have hR_ge : k - 2 ≤ ((posDiffs B).filter (fun d => (diffFiber B d).card = 2)).card := by
    let repGaps : Finset ℝ := (Finset.range (k - 2)).image (fun i => ((2 ^ i : ℕ) : ℝ))
    have hrep_inj : Function.Injective (fun i : ℕ => ((2 ^ i : ℕ) : ℝ)) :=
      Nat.cast_injective.comp hpow_inj
    have hrep_card : repGaps.card = k - 2 := by
      rw [Finset.card_image_of_injective _ hrep_inj, Finset.card_range]
    rw [← hrep_card]
    apply Finset.card_le_card
    intro d hd
    simp only [repGaps, Finset.mem_image, Finset.mem_range] at hd
    rcases hd with ⟨i, hi, rfl⟩
    have hmemB : ∀ p ∈ P, ((M + p : ℕ) : ℝ) ∈ B := by
      intro p hp
      exact Finset.mem_image_of_mem _ (Finset.mem_image_of_mem _ hp)
    have h0B : ((M + 0 : ℕ) : ℝ) ∈ B := hmemB 0 (Finset.mem_insert_self 0 pows)
    have hiB : ((M + 2 ^ i : ℕ) : ℝ) ∈ B :=
      hmemB (2 ^ i) (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ (Finset.mem_range.mpr (by omega))))
    have hi1B : ((M + 2 ^ (i + 1) : ℕ) : ℝ) ∈ B :=
      hmemB (2 ^ (i + 1)) (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ (Finset.mem_range.mpr (by omega))))
    have h2pos : (0 : ℝ) < ((2 ^ i : ℕ) : ℝ) :=
      Nat.cast_pos.mpr (Nat.two_pow_pos i)
    let e1 : ℝ × ℝ := (((M + 0 : ℕ) : ℝ), ((M + 2 ^ i : ℕ) : ℝ))
    let e2 : ℝ × ℝ := (((M + 2 ^ i : ℕ) : ℝ), ((M + 2 ^ (i + 1) : ℕ) : ℝ))
    have he1_diff : e1.2 - e1.1 = ((2 ^ i : ℕ) : ℝ) := by
      simp only [e1, Nat.cast_add, Nat.cast_zero]; ring
    have he2_diff : e2.2 - e2.1 = ((2 ^ i : ℕ) : ℝ) := by
      have hnat : M + 2 ^ (i + 1) = (M + 2 ^ i) + 2 ^ i := by
        rw [pow_succ]; omega
      simp only [e2, hnat, Nat.cast_add]; ring
    have he1_ord : e1 ∈ ordPairs B := by
      simp only [ordPairs, Finset.mem_filter, Finset.mem_product]
      exact ⟨⟨h0B, hiB⟩, by linarith [he1_diff, h2pos]⟩
    have he2_ord : e2 ∈ ordPairs B := by
      simp only [ordPairs, Finset.mem_filter, Finset.mem_product]
      exact ⟨⟨hiB, hi1B⟩, by linarith [he2_diff, h2pos]⟩
    have he1_fib : e1 ∈ diffFiber B ((2 ^ i : ℕ) : ℝ) :=
      Finset.mem_filter.mpr ⟨he1_ord, he1_diff⟩
    have he2_fib : e2 ∈ diffFiber B ((2 ^ i : ℕ) : ℝ) :=
      Finset.mem_filter.mpr ⟨he2_ord, he2_diff⟩
    have he12_ne : e1 ≠ e2 := by
      intro h
      have h1 : e1.1 = e2.1 := congrArg Prod.fst h
      simp only [e1, e2, Nat.cast_add, Nat.cast_zero] at h1
      linarith [h2pos]
    have hcard_ge2 : 2 ≤ (diffFiber B ((2 ^ i : ℕ) : ℝ)).card := by
      have hsub : ({e1, e2} : Finset (ℝ × ℝ)) ⊆ diffFiber B ((2 ^ i : ℕ) : ℝ) := by
        intro x hx
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl <;> assumption
      have hle := Finset.card_le_card hsub
      rw [Finset.card_pair he12_ne] at hle
      exact hle
    have hcard_le2 := card_diffFiber_le_two hB_diss ((2 ^ i : ℕ) : ℝ)
    have hmem_pos : ((2 ^ i : ℕ) : ℝ) ∈ posDiffs B := by
      rw [← he1_diff]
      exact Finset.mem_image_of_mem _ he1_ord
    exact Finset.mem_filter.mpr ⟨hmem_pos, by omega⟩
  have h1 := card_ordPairs B
  have h2 := card_ordPairs_eq_posDiffs_add_rep hB_diss
  have h3 := card_rep_le hB_diss (by omega)
  rw [hB_card] at h1 h3
  have hgoal : (posDiffs B).card = Nat.choose k 2 - (k - 2) := by omega
  exact ⟨A, hA_pos, hA_card, hB_diss, hgoal⟩

/-- Main combined theorem matching `clm_f2e66caeac@1`: sharp positive-difference lower bound for arbitrary dissociated `k`-sets (`k ≥ 2`), positive-integer sharpness for every `k ≥ 2`, and the `k = 7` corollary (`≥ 16`). -/
theorem sharp_pos_diffs_dissociated :
    (∀ (B : Finset ℝ) (k : ℕ), 2 ≤ k → B.card = k → IsDissociated B →
      Nat.choose k 2 - (k - 2) ≤ (posDiffs B).card) ∧
    (∀ k : ℕ, 2 ≤ k →
      ∃ A : Finset ℕ, (∀ n ∈ A, 0 < n) ∧ A.card = k ∧
        IsDissociated (A.image (fun n : ℕ => (n : ℝ))) ∧
        (posDiffs (A.image (fun n : ℕ => (n : ℝ)))).card = Nat.choose k 2 - (k - 2)) ∧
    (∀ (B : Finset ℝ), B.card = 7 → IsDissociated B → 16 ≤ (posDiffs B).card) := by
  refine ⟨lower_bound_posDiffs, sharpness_posDiffs, ?_⟩
  intro B hcard hB
  have h := lower_bound_posDiffs B 7 (by omega) hcard hB
  have hch : Nat.choose 7 2 = 21 := by decide
  omega

/-- Expanded statement using only standard Mathlib identifiers for Expected.lean compatibility. -/
theorem sharp_pos_diffs_dissociated_expanded :
    (∀ (B : Finset ℝ) (k : ℕ), 2 ≤ k → B.card = k →
      (∀ S ⊆ B, ∀ T ⊆ B, Finset.sum S (fun x => x) = Finset.sum T (fun x => x) → S = T) →
      Nat.choose k 2 - (k - 2) ≤ (Finset.image (fun p : ℝ × ℝ => p.2 - p.1) (Finset.filter (fun p : ℝ × ℝ => p.1 < p.2) (Finset.product B B))).card) ∧
    (∀ k : ℕ, 2 ≤ k →
      ∃ A : Finset ℕ, (∀ n ∈ A, 0 < n) ∧ A.card = k ∧
        (∀ S ⊆ Finset.image (fun n : ℕ => (n : ℝ)) A, ∀ T ⊆ Finset.image (fun n : ℕ => (n : ℝ)) A,
          Finset.sum S (fun x => x) = Finset.sum T (fun x => x) → S = T) ∧
        (Finset.image (fun p : ℝ × ℝ => p.2 - p.1) (Finset.filter (fun p : ℝ × ℝ => p.1 < p.2) (Finset.product (Finset.image (fun n : ℕ => (n : ℝ)) A) (Finset.image (fun n : ℕ => (n : ℝ)) A)))).card = Nat.choose k 2 - (k - 2)) ∧
    (∀ (B : Finset ℝ), B.card = 7 →
      (∀ S ⊆ B, ∀ T ⊆ B, Finset.sum S (fun x => x) = Finset.sum T (fun x => x) → S = T) →
      16 ≤ (Finset.image (fun p : ℝ × ℝ => p.2 - p.1) (Finset.filter (fun p : ℝ × ℝ => p.1 < p.2) (Finset.product B B))).card) :=
  sharp_pos_diffs_dissociated

end Erdos963SharpPosDiffs
