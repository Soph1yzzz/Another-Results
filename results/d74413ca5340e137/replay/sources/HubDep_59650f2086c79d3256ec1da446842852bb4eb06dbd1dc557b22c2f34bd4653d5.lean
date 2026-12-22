import Mathlib

private lemma two_pow_dvd_iff_le_v2 {x k : ℕ} (hx : 0 < x) :
    2 ^ k ∣ x ↔ k ≤ x.factorization 2 :=
  Nat.Prime.pow_dvd_iff_le_factorization Nat.prime_two (Nat.ne_of_gt hx)

private lemma dissociated_image_mul {B : Finset ℕ} {m : ℕ} (hm : 0 < m)
    (hdiss : ∀ S T : Finset ℕ, S ⊆ B → T ⊆ B → (∑ x ∈ S, x) = (∑ x ∈ T, x) → S = T) :
    ∀ S T : Finset ℕ, S ⊆ B.image (fun x => m * x) → T ⊆ B.image (fun x => m * x) →
      (∑ x ∈ S, x) = (∑ x ∈ T, x) → S = T := by
  classical
  intro S T hS hT hsum
  let S' := B.filter (fun x => m * x ∈ S)
  let T' := B.filter (fun x => m * x ∈ T)
  have hS_img : S'.image (fun x => m * x) = S := by
    ext y
    simp only [S', Finset.mem_image, Finset.mem_filter]
    constructor
    · rintro ⟨x, ⟨_, hmx⟩, rfl⟩; exact hmx
    · intro hy
      rcases Finset.mem_image.mp (hS hy) with ⟨x, hxB, rfl⟩
      exact ⟨x, ⟨hxB, hy⟩, rfl⟩
  have hT_img : T'.image (fun x => m * x) = T := by
    ext y
    simp only [T', Finset.mem_image, Finset.mem_filter]
    constructor
    · rintro ⟨x, ⟨_, hmx⟩, rfl⟩; exact hmx
    · intro hy
      rcases Finset.mem_image.mp (hT hy) with ⟨x, hxB, rfl⟩
      exact ⟨x, ⟨hxB, hy⟩, rfl⟩
  have hinj : Function.Injective (fun x : ℕ => m * x) := mul_right_injective₀ (Nat.ne_of_gt hm)
  have hsumS : (∑ y ∈ S, y) = m * ∑ x ∈ S', x := by
    rw [← hS_img, Finset.sum_image (fun a _ b _ h => hinj h), Finset.mul_sum]
  have hsumT : (∑ y ∈ T, y) = m * ∑ x ∈ T', x := by
    rw [← hT_img, Finset.sum_image (fun a _ b _ h => hinj h), Finset.mul_sum]
  rw [hsumS, hsumT] at hsum
  have hsum' : (∑ x ∈ S', x) = ∑ x ∈ T', x := Nat.eq_of_mul_eq_mul_left hm hsum
  have hST' : S' = T' := hdiss S' T' (Finset.filter_subset _ _) (Finset.filter_subset _ _) hsum'
  rw [← hS_img, ← hT_img, hST']

private lemma sum_mod_two_eq_zero_of_even {S : Finset ℕ} (heven : ∀ x ∈ S, x % 2 = 0) :
    (∑ x ∈ S, x) % 2 = 0 := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    have ha0 : a % 2 = 0 := heven a (Finset.mem_insert_self a s)
    have hs0 : (∑ x ∈ s, x) % 2 = 0 := ih (fun x hx => heven x (Finset.mem_insert_of_mem hx))
    omega

private lemma dissociated_insert_odd_of_even {B : Finset ℕ} {x : ℕ}
    (heven : ∀ b ∈ B, b % 2 = 0) (hx : x % 2 = 1)
    (hdiss : ∀ S T : Finset ℕ, S ⊆ B → T ⊆ B → (∑ a ∈ S, a) = (∑ a ∈ T, a) → S = T) :
    x ∉ B ∧
    (∀ S T : Finset ℕ, S ⊆ insert x B → T ⊆ insert x B → (∑ a ∈ S, a) = (∑ a ∈ T, a) → S = T) := by
  classical
  have hxB : x ∉ B := fun h => by have := heven x h; omega
  refine ⟨hxB, ?_⟩
  intro S T hS hT hsum
  have hSe : S.erase x ⊆ B := fun a ha => by
    have h1 := hS (Finset.mem_of_mem_erase ha)
    rcases Finset.mem_insert.mp h1 with rfl | hB
    · exact absurd rfl (Finset.ne_of_mem_erase ha)
    · exact hB
  have hTe : T.erase x ⊆ B := fun a ha => by
    have h1 := hT (Finset.mem_of_mem_erase ha)
    rcases Finset.mem_insert.mp h1 with rfl | hB
    · exact absurd rfl (Finset.ne_of_mem_erase ha)
    · exact hB
  have hSmod : (∑ a ∈ S.erase x, a) % 2 = 0 :=
    sum_mod_two_eq_zero_of_even (fun a ha => heven a (hSe ha))
  have hTmod : (∑ a ∈ T.erase x, a) % 2 = 0 :=
    sum_mod_two_eq_zero_of_even (fun a ha => heven a (hTe ha))
  by_cases hxS : x ∈ S <;> by_cases hxT : x ∈ T
  · have h1 := Finset.add_sum_erase S (fun a => a) hxS
    have h2 := Finset.add_sum_erase T (fun a => a) hxT
    have heq : (∑ a ∈ S.erase x, a) = ∑ a ∈ T.erase x, a := by omega
    have hSTe := hdiss (S.erase x) (T.erase x) hSe hTe heq
    rw [← Finset.insert_erase hxS, ← Finset.insert_erase hxT, hSTe]
  · have h1 := Finset.add_sum_erase S (fun a => a) hxS
    have h2 : T.erase x = T := Finset.erase_eq_of_notMem hxT
    rw [h2] at hTmod
    omega
  · have h1 : S.erase x = S := Finset.erase_eq_of_notMem hxS
    have h2 := Finset.add_sum_erase T (fun a => a) hxT
    rw [h1] at hSmod
    omega
  · have h1 : S.erase x = S := Finset.erase_eq_of_notMem hxS
    have h2 : T.erase x = T := Finset.erase_eq_of_notMem hxT
    rw [h1] at hSe
    rw [h2] at hTe
    exact hdiss S T hSe hTe hsum

private lemma exists_normalized_with_odd {A : Finset ℕ} (hpos : ∀ x ∈ A, 0 < x) (hne : A.Nonempty) :
    ∃ (v : ℕ) (A' : Finset ℕ),
      (∀ y ∈ A', 0 < y) ∧
      A'.card = A.card ∧
      (∃ y ∈ A', y % 2 = 1) ∧
      (∀ B' : Finset ℕ, B' ⊆ A' → B'.image (fun y => 2 ^ v * y) ⊆ A) := by
  classical
  obtain ⟨x₀, hx₀A, hx₀min⟩ := Finset.exists_min_image A (fun x => x.factorization 2) hne
  set v := x₀.factorization 2
  have hdvd_all : ∀ x ∈ A, 2 ^ v ∣ x := fun x hx =>
    (two_pow_dvd_iff_le_v2 (hpos x hx)).mpr (hx₀min x hx)
  let A' := A.image (fun x => x / 2 ^ v)
  refine ⟨v, A', ?_, ?_, ?_, ?_⟩
  · intro y hy
    rcases Finset.mem_image.mp hy with ⟨x, hxA, rfl⟩
    have hmul : 2 ^ v * (x / 2 ^ v) = x := Nat.mul_div_cancel' (hdvd_all x hxA)
    have hxpos := hpos x hxA
    by_contra h0
    have hzero : x / 2 ^ v = 0 := Nat.eq_zero_of_not_pos h0
    rw [hzero, mul_zero] at hmul
    omega
  · exact Finset.card_image_of_injOn fun x₁ hx₁ x₂ hx₂ heq => by
      have h1 : 2 ^ v * (x₁ / 2 ^ v) = x₁ := Nat.mul_div_cancel' (hdvd_all x₁ hx₁)
      have h2 : 2 ^ v * (x₂ / 2 ^ v) = x₂ := Nat.mul_div_cancel' (hdvd_all x₂ hx₂)
      rw [← h1, ← h2, heq]
  · refine ⟨x₀ / 2 ^ v, Finset.mem_image_of_mem _ hx₀A, ?_⟩
    by_contra h
    have h2 : 2 ∣ x₀ / 2 ^ v := Nat.dvd_of_mod_eq_zero (by omega)
    rcases h2 with ⟨t, ht⟩
    have hmul : 2 ^ v * (x₀ / 2 ^ v) = x₀ := Nat.mul_div_cancel' (hdvd_all x₀ hx₀A)
    have hdv : 2 ^ (v + 1) ∣ x₀ := ⟨t, by rw [← hmul, ht, pow_succ]; ring⟩
    have hle := (two_pow_dvd_iff_le_v2 (hpos x₀ hx₀A)).mp hdv
    omega
  · intro B' hB' y hy
    rcases Finset.mem_image.mp hy with ⟨z, hzB', rfl⟩
    rcases Finset.mem_image.mp (hB' hzB') with ⟨x, hxA, rfl⟩
    rwa [Nat.mul_div_cancel' (hdvd_all x hxA)]

private lemma dissociated_triple_of_lt_ne_sum {a b c : ℕ}
    (ha : 0 < a) (hab : a < b) (hbc : b < c) (hne : a + b ≠ c) :
    ∀ S T : Finset ℕ, S ⊆ ({a, b, c} : Finset ℕ) → T ⊆ ({a, b, c} : Finset ℕ) →
      (∑ x ∈ S, x) = (∑ x ∈ T, x) → S = T := by
  classical
  have hsum_eq : ∀ U : Finset ℕ, U ⊆ ({a, b, c} : Finset ℕ) →
      (∑ x ∈ U, x) =
        (if a ∈ U then a else 0) + (if b ∈ U then b else 0) + (if c ∈ U then c else 0) := by
    intro U hU
    have h1 : (∑ x ∈ U, x) = ∑ x ∈ ({a, b, c} : Finset ℕ), if x ∈ U then x else 0 := by
      rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.inter_eq_right.mpr hU]
    rw [h1]
    rw [Finset.sum_insert (by simp; omega), Finset.sum_insert (by simp; omega), Finset.sum_singleton]
    omega
  intro S T hS hT hsum
  rw [hsum_eq S hS, hsum_eq T hT] at hsum
  have hiff : (a ∈ S ↔ a ∈ T) ∧ (b ∈ S ↔ b ∈ T) ∧ (c ∈ S ↔ c ∈ T) := by
    by_cases haS : a ∈ S <;> by_cases hbS : b ∈ S <;> by_cases hcS : c ∈ S <;>
    by_cases haT : a ∈ T <;> by_cases hbT : b ∈ T <;> by_cases hcT : c ∈ T <;>
    simp only [haS, hbS, hcS, haT, hbT, hcT, ↓reduceIte] at hsum <;>
    first | exact ⟨by tauto, by tauto, by tauto⟩ | (exfalso; omega)
  ext x
  constructor
  · intro hxS
    have hx := hS hxS
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl
    · exact hiff.1.mp hxS
    · exact hiff.2.1.mp hxS
    · exact hiff.2.2.mp hxS
  · intro hxT
    have hx := hT hxT
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl
    · exact hiff.1.mpr hxT
    · exact hiff.2.1.mpr hxT
    · exact hiff.2.2.mpr hxT

private lemma pos4_ds3 (A : Finset ℕ) (hpos : ∀ x ∈ A, 0 < x) (h4 : 4 ≤ A.card) :
    ∃ B : Finset ℕ, B ⊆ A ∧ B.card = 3 ∧
      (∀ S T : Finset ℕ, S ⊆ B → T ⊆ B → (∑ x ∈ S, x) = (∑ x ∈ T, x) → S = T) := by
  classical
  have hAne : A.Nonempty := Finset.card_pos.mp (by omega)
  let a := A.min' hAne
  have haA : a ∈ A := Finset.min'_mem A hAne
  let A1 := A.erase a
  have hA1card : 3 ≤ A1.card := by rw [Finset.card_erase_of_mem haA]; omega
  have hA1ne : A1.Nonempty := Finset.card_pos.mp (by omega)
  let b := A1.min' hA1ne
  have hbA1 : b ∈ A1 := Finset.min'_mem A1 hA1ne
  have hbA : b ∈ A := Finset.mem_of_mem_erase hbA1
  have hab : a < b := lt_of_le_of_ne (Finset.min'_le A b hbA) (Ne.symm (Finset.ne_of_mem_erase hbA1))
  let A2 := A1.erase b
  have hA2card : 1 < A2.card := by rw [Finset.card_erase_of_mem hbA1]; omega
  obtain ⟨c₁, hc₁, c₂, hc₂, hc12⟩ := Finset.one_lt_card.mp hA2card
  have hpick : ∃ c ∈ A2, a + b ≠ c := by
    by_cases h1 : a + b ≠ c₁
    · exact ⟨c₁, hc₁, h1⟩
    · exact ⟨c₂, hc₂, by omega⟩
  rcases hpick with ⟨c, hcA2, hne⟩
  have hcA1 : c ∈ A1 := Finset.mem_of_mem_erase hcA2
  have hcA : c ∈ A := Finset.mem_of_mem_erase hcA1
  have hbc : b < c := lt_of_le_of_ne (Finset.min'_le A1 c hcA1) (Ne.symm (Finset.ne_of_mem_erase hcA2))
  refine ⟨{a, b, c}, ?_, ?_, dissociated_triple_of_lt_ne_sum (hpos a haA) hab hbc hne⟩
  · intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl <;> assumption
  · rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
    · simp; omega
    · simp; omega

private lemma parity_extension_step (k m r : ℕ) (hm : 1 ≤ m) (hr : 1 ≤ r)
    (hOdd : ∀ (O : Finset ℕ), (∀ x ∈ O, 0 < x ∧ x % 2 = 1) → m ≤ O.card →
      ∃ B : Finset ℕ, B ⊆ O ∧ B.card = k + 1 ∧
        (∀ S T : Finset ℕ, S ⊆ B → T ⊆ B → (∑ x ∈ S, x) = (∑ x ∈ T, x) → S = T))
    (hPos : ∀ (E : Finset ℕ), (∀ x ∈ E, 0 < x) → r ≤ E.card →
      ∃ B : Finset ℕ, B ⊆ E ∧ B.card = k ∧
        (∀ S T : Finset ℕ, S ⊆ B → T ⊆ B → (∑ x ∈ S, x) = (∑ x ∈ T, x) → S = T))
    (A : Finset ℕ) (hpos : ∀ x ∈ A, 0 < x) (hcard : m + r - 1 ≤ A.card) :
    ∃ B : Finset ℕ, B ⊆ A ∧ B.card = k + 1 ∧
      (∀ S T : Finset ℕ, S ⊆ B → T ⊆ B → (∑ x ∈ S, x) = (∑ x ∈ T, x) → S = T) := by
  classical
  have hAne : A.Nonempty := Finset.card_pos.mp (by omega)
  obtain ⟨v, A', hA'pos, hA'card, ⟨y₀, hy₀A', hy₀odd⟩, hlift⟩ := exists_normalized_with_odd hpos hAne
  let O := A'.filter (fun y => y % 2 = 1)
  let E := A'.filter (fun y => y % 2 = 0)
  have hdisj : Disjoint O E := Finset.disjoint_left.mpr fun y h1 h2 => by
    have := (Finset.mem_filter.mp h1).2
    have := (Finset.mem_filter.mp h2).2
    omega
  have hunion : O ∪ E = A' := by
    ext y
    simp only [O, E, Finset.mem_union, Finset.mem_filter]
    constructor
    · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
    · intro h
      by_cases h1 : y % 2 = 1
      · exact Or.inl ⟨h, h1⟩
      · exact Or.inr ⟨h, by omega⟩
  have hsum_card : O.card + E.card = A'.card := by
    rw [← Finset.card_union_of_disjoint hdisj, hunion]
  have h2pos : 0 < 2 ^ v := Nat.pow_pos (by omega)
  by_cases hOm : m ≤ O.card
  · obtain ⟨B', hB'O, hB'card, hB'diss⟩ :=
      hOdd O (fun y hy => ⟨hA'pos y (Finset.mem_filter.mp hy).1, (Finset.mem_filter.mp hy).2⟩) hOm
    have hB'A' : B' ⊆ A' := hB'O.trans (Finset.filter_subset _ _)
    refine ⟨B'.image (fun y => 2 ^ v * y), hlift B' hB'A', ?_, dissociated_image_mul h2pos hB'diss⟩
    rw [Finset.card_image_of_injective _ (mul_right_injective₀ (Nat.ne_of_gt h2pos)), hB'card]
  · have hEr : r ≤ E.card := by omega
    let E' := E.image (fun y => y / 2)
    have hE'pos : ∀ z ∈ E', 0 < z := fun z hz => by
      rcases Finset.mem_image.mp hz with ⟨y, hyE, rfl⟩
      have hypos := hA'pos y (Finset.mem_filter.mp hyE).1
      have hyeven := (Finset.mem_filter.mp hyE).2
      omega
    have hE'card : E'.card = E.card := Finset.card_image_of_injOn fun y₁ hy₁ y₂ hy₂ heq => by
      have h1 := (Finset.mem_filter.mp hy₁).2
      have h2 := (Finset.mem_filter.mp hy₂).2
      omega
    obtain ⟨B0, hB0E', hB0card, hB0diss⟩ := hPos E' hE'pos (by omega)
    let B1 := B0.image (fun z => 2 * z)
    have hB1E : B1 ⊆ E := fun y hy => by
      rcases Finset.mem_image.mp hy with ⟨z, hzB0, rfl⟩
      rcases Finset.mem_image.mp (hB0E' hzB0) with ⟨w, hwE, rfl⟩
      have hweven := (Finset.mem_filter.mp hwE).2
      rwa [show 2 * (w / 2) = w by omega]
    have hB1card : B1.card = k := by
      rw [Finset.card_image_of_injective _ (mul_right_injective₀ (by omega : (2 : ℕ) ≠ 0)), hB0card]
    have hB1diss := dissociated_image_mul (by omega : 0 < 2) hB0diss
    have hB1even : ∀ y ∈ B1, y % 2 = 0 := fun y hy => (Finset.mem_filter.mp (hB1E hy)).2
    obtain ⟨hy₀_not, hB2diss⟩ := dissociated_insert_odd_of_even hB1even hy₀odd hB1diss
    let B2 := insert y₀ B1
    have hB2A' : B2 ⊆ A' :=
      Finset.insert_subset_iff.mpr ⟨hy₀A', hB1E.trans (Finset.filter_subset _ _)⟩
    have hB2card : B2.card = k + 1 := by rw [Finset.card_insert_of_notMem hy₀_not, hB1card]
    refine ⟨B2.image (fun y => 2 ^ v * y), hlift B2 hB2A', ?_, dissociated_image_mul h2pos hB2diss⟩
    rw [Finset.card_image_of_injective _ (mul_right_injective₀ (Nat.ne_of_gt h2pos)), hB2card]

private lemma odd3_even1_not_dissociated {p q r e : ℕ}
    (hp : 0 < p) (hpq : p < q) (hqr : q < r) (he : 0 < e)
    (hpodd : p % 2 = 1) (hqodd : q % 2 = 1) (hrodd : r % 2 = 1) (heeven : e % 2 = 0)
    (hnd : ¬ ∀ S T : Finset ℕ, S ⊆ ({p, q, r, e} : Finset ℕ) → T ⊆ ({p, q, r, e} : Finset ℕ) →
      (∑ x ∈ S, x) = (∑ x ∈ T, x) → S = T) :
    (q - p = e ∨ p + q = e) ∨ (r - p = e ∨ p + r = e) ∨ (r - q = e ∨ q + r = e) := by
  classical
  push Not at hnd
  rcases hnd with ⟨S, T, hS, hT, hsum_nat, hne⟩
  have hpe : p ≠ e := by omega
  have hqe : q ≠ e := by omega
  have hre : r ≠ e := by omega
  have hsum_eq : ∀ U : Finset ℕ, U ⊆ ({p, q, r, e} : Finset ℕ) →
      (∑ x ∈ U, (x : ℤ)) =
        (if p ∈ U then (p : ℤ) else 0) + (if q ∈ U then (q : ℤ) else 0) +
        (if r ∈ U then (r : ℤ) else 0) + (if e ∈ U then (e : ℤ) else 0) := by
    intro U hU
    have h1 : (∑ x ∈ U, (x : ℤ)) = ∑ x ∈ ({p, q, r, e} : Finset ℕ), if x ∈ U then (x : ℤ) else 0 := by
      rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.inter_eq_right.mpr hU]
    rw [h1]
    rw [Finset.sum_insert (by simp; omega), Finset.sum_insert (by simp; omega),
      Finset.sum_insert (by simp; omega), Finset.sum_singleton]
    ring
  have hsum_int : (∑ x ∈ S, (x : ℤ)) = ∑ x ∈ T, (x : ℤ) := by
    rw [← Nat.cast_sum, ← Nat.cast_sum, hsum_nat]
  rw [hsum_eq S hS, hsum_eq T hT] at hsum_int
  set ep : ℤ := (if p ∈ S then 1 else 0) - (if p ∈ T then 1 else 0)
  set eq : ℤ := (if q ∈ S then 1 else 0) - (if q ∈ T then 1 else 0)
  set er : ℤ := (if r ∈ S then 1 else 0) - (if r ∈ T then 1 else 0)
  set ee : ℤ := (if e ∈ S then 1 else 0) - (if e ∈ T then 1 else 0)
  have hlin : ep * (p : ℤ) + eq * (q : ℤ) + er * (r : ℤ) + ee * (e : ℤ) = 0 := by
    dsimp only [ep, eq, er, ee]
    split_ifs at hsum_int ⊢ <;> linarith
  have hnonzero : ep ≠ 0 ∨ eq ≠ 0 ∨ er ≠ 0 ∨ ee ≠ 0 := by
    by_contra hall
    push Not at hall
    apply hne
    have hiffp : p ∈ S ↔ p ∈ T := by dsimp only [ep] at hall; split_ifs at hall <;> simp_all
    have hiffq : q ∈ S ↔ q ∈ T := by dsimp only [eq] at hall; split_ifs at hall <;> simp_all
    have hiffr : r ∈ S ↔ r ∈ T := by dsimp only [er] at hall; split_ifs at hall <;> simp_all
    have hiffe : e ∈ S ↔ e ∈ T := by dsimp only [ee] at hall; split_ifs at hall <;> simp_all
    ext x
    constructor
    · intro hxS
      have hx := hS hxS
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl | rfl
      · exact hiffp.mp hxS
      · exact hiffq.mp hxS
      · exact hiffr.mp hxS
      · exact hiffe.mp hxS
    · intro hxT
      have hx := hT hxT
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl | rfl
      · exact hiffp.mpr hxT
      · exact hiffq.mpr hxT
      · exact hiffr.mpr hxT
      · exact hiffe.mpr hxT
  have hep : ep = -1 ∨ ep = 0 ∨ ep = 1 := by dsimp only [ep]; split_ifs <;> omega
  have heq : eq = -1 ∨ eq = 0 ∨ eq = 1 := by dsimp only [eq]; split_ifs <;> omega
  have her : er = -1 ∨ er = 0 ∨ er = 1 := by dsimp only [er]; split_ifs <;> omega
  have hee : ee = -1 ∨ ee = 0 ∨ ee = 1 := by dsimp only [ee]; split_ifs <;> omega
  rcases hee with hee | hee | hee <;>
  rcases hep with hep | hep | hep <;>
  rcases heq with heq | heq | heq <;>
  rcases her with her | her | her <;>
  simp only [hee, hep, heq, her] at hlin hnonzero <;>
  omega

private lemma four_odd_three_even_contra {a b c d u v w : ℕ}
    (ha : 0 < a) (hab : a < b) (hbc : b < c) (hcd : c < d)
    (hu : 0 < u) (huv : u < v) (_hvw : v < w) (huvw : u + v = w)
    (h1 : ∀ e, (e = u ∨ e = v ∨ e = w) →
      ((b - a = e ∨ a + b = e) ∨ (c - a = e ∨ a + c = e) ∨ (c - b = e ∨ b + c = e)) ∧
      ((b - a = e ∨ a + b = e) ∨ (d - a = e ∨ a + d = e) ∨ (d - b = e ∨ b + d = e)) ∧
      ((c - a = e ∨ a + c = e) ∨ (d - a = e ∨ a + d = e) ∨ (d - c = e ∨ c + d = e)) ∧
      ((c - b = e ∨ b + c = e) ∨ (d - b = e ∨ b + d = e) ∨ (d - c = e ∨ c + d = e))) :
    False := by
  have hmatch : ∀ e, (e = u ∨ e = v ∨ e = w) →
      ((b - a = e ∨ a + b = e) ∧ (d - c = e ∨ c + d = e)) ∨
      ((c - a = e ∨ a + c = e) ∧ (d - b = e ∨ b + d = e)) ∨
      ((d - a = e ∨ a + d = e) ∧ (c - b = e ∨ b + c = e)) := by
    intro e he
    have h := h1 e he
    omega
  have hM1_uniq : ∀ e₁ e₂,
      ((b - a = e₁ ∨ a + b = e₁) ∧ (d - c = e₁ ∨ c + d = e₁)) →
      ((b - a = e₂ ∨ a + b = e₂) ∧ (d - c = e₂ ∨ c + d = e₂)) → e₁ = e₂ := by
    intro e₁ e₂ hA hB; omega
  have hM2_uniq : ∀ e₁ e₂,
      ((c - a = e₁ ∨ a + c = e₁) ∧ (d - b = e₁ ∨ b + d = e₁)) →
      ((c - a = e₂ ∨ a + c = e₂) ∧ (d - b = e₂ ∨ b + d = e₂)) → e₁ = e₂ := by
    intro e₁ e₂ hA hB; omega
  have hM3_uniq : ∀ e₁ e₂,
      ((d - a = e₁ ∨ a + d = e₁) ∧ (c - b = e₁ ∨ b + c = e₁)) →
      ((d - a = e₂ ∨ a + d = e₂) ∧ (c - b = e₂ ∨ b + c = e₂)) → e₁ = e₂ := by
    intro e₁ e₂ hA hB; omega
  rcases hmatch u (Or.inl rfl) with hu1 | hu2 | hu3 <;>
  rcases hmatch v (Or.inr (Or.inl rfl)) with hv1 | hv2 | hv3 <;>
  rcases hmatch w (Or.inr (Or.inr rfl)) with hw1 | hw2 | hw3 <;>
  first
  | (have := hM1_uniq _ _ hu1 hv1; omega)
  | (have := hM1_uniq _ _ hu1 hw1; omega)
  | (have := hM1_uniq _ _ hv1 hw1; omega)
  | (have := hM2_uniq _ _ hu2 hv2; omega)
  | (have := hM2_uniq _ _ hu2 hw2; omega)
  | (have := hM2_uniq _ _ hv2 hw2; omega)
  | (have := hM3_uniq _ _ hu3 hv3; omega)
  | (have := hM3_uniq _ _ hu3 hw3; omega)
  | (have := hM3_uniq _ _ hv3 hw3; omega)
  | omega

private lemma pos7_ds4_of_odd5
    (hOdd5 : ∀ (O : Finset ℕ), (∀ x ∈ O, 0 < x ∧ x % 2 = 1) → 5 ≤ O.card →
      ∃ B : Finset ℕ, B ⊆ O ∧ B.card = 4 ∧
        (∀ S T : Finset ℕ, S ⊆ B → T ⊆ B → (∑ x ∈ S, x) = (∑ x ∈ T, x) → S = T))
    (A : Finset ℕ) (hpos : ∀ x ∈ A, 0 < x) (h7 : 7 ≤ A.card) :
    ∃ B : Finset ℕ, B ⊆ A ∧ B.card = 4 ∧
      (∀ S T : Finset ℕ, S ⊆ B → T ⊆ B → (∑ x ∈ S, x) = (∑ x ∈ T, x) → S = T) := by
  classical
  have hAne : A.Nonempty := Finset.card_pos.mp (by omega)
  obtain ⟨v, A', hA'pos, hA'card, ⟨y₀, hy₀A', hy₀odd⟩, hlift⟩ := exists_normalized_with_odd hpos hAne
  let O := A'.filter (fun y => y % 2 = 1)
  let E := A'.filter (fun y => y % 2 = 0)
  have hdisj : Disjoint O E := Finset.disjoint_left.mpr fun y h1 h2 => by
    have := (Finset.mem_filter.mp h1).2
    have := (Finset.mem_filter.mp h2).2
    omega
  have hunion : O ∪ E = A' := by
    ext y
    simp only [O, E, Finset.mem_union, Finset.mem_filter]
    constructor
    · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
    · intro h
      by_cases h1 : y % 2 = 1
      · exact Or.inl ⟨h, h1⟩
      · exact Or.inr ⟨h, by omega⟩
  have hsum_card : O.card + E.card = A'.card := by
    rw [← Finset.card_union_of_disjoint hdisj, hunion]
  have h2pos : 0 < 2 ^ v := Nat.pow_pos (by omega)
  by_cases hO5 : 5 ≤ O.card
  · obtain ⟨B', hB'O, hB'card, hB'diss⟩ :=
      hOdd5 O (fun y hy => ⟨hA'pos y (Finset.mem_filter.mp hy).1, (Finset.mem_filter.mp hy).2⟩) hO5
    refine ⟨B'.image (fun y => 2 ^ v * y), hlift B' (hB'O.trans (Finset.filter_subset _ _)),
      ?_, dissociated_image_mul h2pos hB'diss⟩
    rw [Finset.card_image_of_injective _ (mul_right_injective₀ (Nat.ne_of_gt h2pos)), hB'card]
  · by_cases hE4 : 4 ≤ E.card
    · let E' := E.image (fun y => y / 2)
      have hE'pos : ∀ z ∈ E', 0 < z := fun z hz => by
        rcases Finset.mem_image.mp hz with ⟨y, hyE, rfl⟩
        have hypos := hA'pos y (Finset.mem_filter.mp hyE).1
        have hyeven := (Finset.mem_filter.mp hyE).2
        omega
      have hE'card : E'.card = E.card := Finset.card_image_of_injOn fun y₁ hy₁ y₂ hy₂ heq => by
        have h1 := (Finset.mem_filter.mp hy₁).2
        have h2 := (Finset.mem_filter.mp hy₂).2
        omega
      obtain ⟨B0, hB0E', hB0card, hB0diss⟩ := pos4_ds3 E' hE'pos (by omega)
      let B1 := B0.image (fun z => 2 * z)
      have hB1E : B1 ⊆ E := fun y hy => by
        rcases Finset.mem_image.mp hy with ⟨z, hzB0, rfl⟩
        rcases Finset.mem_image.mp (hB0E' hzB0) with ⟨w, hwE, rfl⟩
        have hweven := (Finset.mem_filter.mp hwE).2
        rwa [show 2 * (w / 2) = w by omega]
      have hB1card : B1.card = 3 := by
        rw [Finset.card_image_of_injective _ (mul_right_injective₀ (by omega : (2 : ℕ) ≠ 0)), hB0card]
      have hB1diss := dissociated_image_mul (by omega : 0 < 2) hB0diss
      have hB1even : ∀ y ∈ B1, y % 2 = 0 := fun y hy => (Finset.mem_filter.mp (hB1E hy)).2
      obtain ⟨hy₀_not, hB2diss⟩ := dissociated_insert_odd_of_even hB1even hy₀odd hB1diss
      let B2 := insert y₀ B1
      have hB2A' : B2 ⊆ A' :=
        Finset.insert_subset_iff.mpr ⟨hy₀A', hB1E.trans (Finset.filter_subset _ _)⟩
      have hB2card : B2.card = 4 := by rw [Finset.card_insert_of_notMem hy₀_not, hB1card]
      refine ⟨B2.image (fun y => 2 ^ v * y), hlift B2 hB2A', ?_, dissociated_image_mul h2pos hB2diss⟩
      rw [Finset.card_image_of_injective _ (mul_right_injective₀ (Nat.ne_of_gt h2pos)), hB2card]
    · have hOcard : O.card = 4 := by omega
      have hEcard : E.card = 3 := by omega
      have hEne : E.Nonempty := Finset.card_pos.mp (by omega)
      let u := E.min' hEne
      have huE : u ∈ E := Finset.min'_mem E hEne
      let E1 := E.erase u
      have hE1ne : E1.Nonempty := Finset.card_pos.mp (by rw [Finset.card_erase_of_mem huE]; omega)
      let v1 := E1.min' hE1ne
      have hv1E1 : v1 ∈ E1 := Finset.min'_mem E1 hE1ne
      have hv1E : v1 ∈ E := Finset.mem_of_mem_erase hv1E1
      have huv1 : u < v1 := lt_of_le_of_ne (Finset.min'_le E v1 hv1E) (Ne.symm (Finset.ne_of_mem_erase hv1E1))
      let E2 := E1.erase v1
      have hE2card : E2.card = 1 := by rw [Finset.card_erase_of_mem hv1E1, Finset.card_erase_of_mem huE]; omega
      obtain ⟨w, hE2eq⟩ := Finset.card_eq_one.mp hE2card
      have hwE2 : w ∈ E2 := by rw [hE2eq]; exact Finset.mem_singleton_self w
      have hwE1 : w ∈ E1 := Finset.mem_of_mem_erase hwE2
      have hwE : w ∈ E := Finset.mem_of_mem_erase hwE1
      have hv1w : v1 < w := lt_of_le_of_ne (Finset.min'_le E1 w hwE1) (Ne.symm (Finset.ne_of_mem_erase hwE2))
      have hEeq : E = ({u, v1, w} : Finset ℕ) := by
        have h1 : E1 = insert v1 E2 := (Finset.insert_erase hv1E1).symm
        have h2 : E = insert u E1 := (Finset.insert_erase huE).symm
        rw [h2, h1, hE2eq]
      by_cases huvw : u + v1 ≠ w
      · have hEdiss : ∀ S T : Finset ℕ, S ⊆ E → T ⊆ E → (∑ x ∈ S, x) = (∑ x ∈ T, x) → S = T := by
          rw [hEeq]
          exact dissociated_triple_of_lt_ne_sum (hA'pos u (Finset.mem_filter.mp huE).1) huv1 hv1w huvw
        obtain ⟨hy₀_not, hB2diss⟩ :=
          dissociated_insert_odd_of_even (fun y hy => (Finset.mem_filter.mp hy).2) hy₀odd hEdiss
        let B2 := insert y₀ E
        have hB2A' : B2 ⊆ A' :=
          Finset.insert_subset_iff.mpr ⟨hy₀A', Finset.filter_subset _ _⟩
        have hB2card : B2.card = 4 := by rw [Finset.card_insert_of_notMem hy₀_not, hEcard]
        refine ⟨B2.image (fun y => 2 ^ v * y), hlift B2 hB2A', ?_, dissociated_image_mul h2pos hB2diss⟩
        rw [Finset.card_image_of_injective _ (mul_right_injective₀ (Nat.ne_of_gt h2pos)), hB2card]
      · have huvw_eq : u + v1 = w := by omega
        have hOne : O.Nonempty := Finset.card_pos.mp (by omega)
        let a := O.min' hOne
        have haO : a ∈ O := Finset.min'_mem O hOne
        let O1 := O.erase a
        have hO1ne : O1.Nonempty := Finset.card_pos.mp (by rw [Finset.card_erase_of_mem haO]; omega)
        let b := O1.min' hO1ne
        have hbO1 : b ∈ O1 := Finset.min'_mem O1 hO1ne
        have hbO : b ∈ O := Finset.mem_of_mem_erase hbO1
        have hab : a < b := lt_of_le_of_ne (Finset.min'_le O b hbO) (Ne.symm (Finset.ne_of_mem_erase hbO1))
        let O2 := O1.erase b
        have hO2ne : O2.Nonempty := Finset.card_pos.mp (by rw [Finset.card_erase_of_mem hbO1, Finset.card_erase_of_mem haO]; omega)
        let c := O2.min' hO2ne
        have hcO2 : c ∈ O2 := Finset.min'_mem O2 hO2ne
        have hcO1 : c ∈ O1 := Finset.mem_of_mem_erase hcO2
        have hcO : c ∈ O := Finset.mem_of_mem_erase hcO1
        have hbc : b < c := lt_of_le_of_ne (Finset.min'_le O1 c hcO1) (Ne.symm (Finset.ne_of_mem_erase hcO2))
        let O3 := O2.erase c
        have hO3card : O3.card = 1 := by
          rw [Finset.card_erase_of_mem hcO2, Finset.card_erase_of_mem hbO1, Finset.card_erase_of_mem haO]; omega
        obtain ⟨d, hO3eq⟩ := Finset.card_eq_one.mp hO3card
        have hdO3 : d ∈ O3 := by rw [hO3eq]; exact Finset.mem_singleton_self d
        have hdO2 : d ∈ O2 := Finset.mem_of_mem_erase hdO3
        have hdO1 : d ∈ O1 := Finset.mem_of_mem_erase hdO2
        have hdO : d ∈ O := Finset.mem_of_mem_erase hdO1
        have hcd : c < d := lt_of_le_of_ne (Finset.min'_le O2 d hdO2) (Ne.symm (Finset.ne_of_mem_erase hdO3))
        by_contra hno
        have hno4 : ∀ (p q r e : ℕ), p ∈ O → q ∈ O → r ∈ O → e ∈ E → p < q → q < r →
            ¬ ∀ S T : Finset ℕ, S ⊆ ({p, q, r, e} : Finset ℕ) → T ⊆ ({p, q, r, e} : Finset ℕ) →
              (∑ x ∈ S, x) = (∑ x ∈ T, x) → S = T := by
          intro p q r e hpO hqO hrO heE hpq hqr hdiss4
          have hpe : p ≠ e := by
            have := (Finset.mem_filter.mp hpO).2; have := (Finset.mem_filter.mp heE).2; omega
          have hqe : q ≠ e := by
            have := (Finset.mem_filter.mp hqO).2; have := (Finset.mem_filter.mp heE).2; omega
          have hre : r ≠ e := by
            have := (Finset.mem_filter.mp hrO).2; have := (Finset.mem_filter.mp heE).2; omega
          let B' : Finset ℕ := {p, q, r, e}
          have hB'A' : B' ⊆ A' := by
            intro x hx
            simp only [B', Finset.mem_insert, Finset.mem_singleton] at hx
            rcases hx with rfl | rfl | rfl | rfl
            · exact (Finset.mem_filter.mp hpO).1
            · exact (Finset.mem_filter.mp hqO).1
            · exact (Finset.mem_filter.mp hrO).1
            · exact (Finset.mem_filter.mp heE).1
          have hB'card : B'.card = 4 := by
            rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
              Finset.card_insert_of_notMem, Finset.card_singleton]
            · simp; omega
            · simp; omega
            · simp; omega
          apply hno
          refine ⟨B'.image (fun y => 2 ^ v * y), hlift B' hB'A', ?_, dissociated_image_mul h2pos hdiss4⟩
          rw [Finset.card_image_of_injective _ (mul_right_injective₀ (Nat.ne_of_gt h2pos)), hB'card]
        have ha_pos := hA'pos a (Finset.mem_filter.mp haO).1
        have hb_pos := hA'pos b (Finset.mem_filter.mp hbO).1
        have ha_odd := (Finset.mem_filter.mp haO).2
        have hb_odd := (Finset.mem_filter.mp hbO).2
        have hc_odd := (Finset.mem_filter.mp hcO).2
        have hd_odd := (Finset.mem_filter.mp hdO).2
        have hu_pos := hA'pos u (Finset.mem_filter.mp huE).1
        refine four_odd_three_even_contra ha_pos hab hbc hcd hu_pos huv1 hv1w huvw_eq ?_
        intro e he
        have heE : e ∈ E := by rcases he with rfl | rfl | rfl <;> assumption
        have he_pos := hA'pos e (Finset.mem_filter.mp heE).1
        have he_even := (Finset.mem_filter.mp heE).2
        exact ⟨
          odd3_even1_not_dissociated ha_pos hab hbc he_pos ha_odd hb_odd hc_odd he_even
            (hno4 a b c e haO hbO hcO heE hab hbc),
          odd3_even1_not_dissociated ha_pos hab (by omega) he_pos ha_odd hb_odd hd_odd he_even
            (hno4 a b d e haO hbO hdO heE hab (by omega)),
          odd3_even1_not_dissociated ha_pos (by omega) hcd he_pos ha_odd hc_odd hd_odd he_even
            (hno4 a c d e haO hcO hdO heE (by omega) hcd),
          odd3_even1_not_dissociated hb_pos hbc hcd he_pos hb_odd hc_odd hd_odd he_even
            (hno4 b c d e hbO hcO hdO heE hbc hcd)⟩

theorem erdos963_positive_parity_ladder_and_pos7_ds4_engine :
    (∀ (A : Finset ℕ), (∀ x ∈ A, 0 < x) → 4 ≤ A.card →
      ∃ B : Finset ℕ, B ⊆ A ∧ B.card = 3 ∧
        (∀ S T : Finset ℕ, S ⊆ B → T ⊆ B → (∑ x ∈ S, x) = (∑ x ∈ T, x) → S = T)) ∧
    ((∀ (O : Finset ℕ), (∀ x ∈ O, 0 < x ∧ x % 2 = 1) → 5 ≤ O.card →
        ∃ B : Finset ℕ, B ⊆ O ∧ B.card = 4 ∧
          (∀ S T : Finset ℕ, S ⊆ B → T ⊆ B → (∑ x ∈ S, x) = (∑ x ∈ T, x) → S = T)) →
      ∀ (A : Finset ℕ), (∀ x ∈ A, 0 < x) → 7 ≤ A.card →
        ∃ B : Finset ℕ, B ⊆ A ∧ B.card = 4 ∧
          (∀ S T : Finset ℕ, S ⊆ B → T ⊆ B → (∑ x ∈ S, x) = (∑ x ∈ T, x) → S = T)) ∧
    (∀ (k m r : ℕ), 1 ≤ m → 1 ≤ r →
      (∀ (O : Finset ℕ), (∀ x ∈ O, 0 < x ∧ x % 2 = 1) → m ≤ O.card →
        ∃ B : Finset ℕ, B ⊆ O ∧ B.card = k + 1 ∧
          (∀ S T : Finset ℕ, S ⊆ B → T ⊆ B → (∑ x ∈ S, x) = (∑ x ∈ T, x) → S = T)) →
      (∀ (E : Finset ℕ), (∀ x ∈ E, 0 < x) → r ≤ E.card →
        ∃ B : Finset ℕ, B ⊆ E ∧ B.card = k ∧
          (∀ S T : Finset ℕ, S ⊆ B → T ⊆ B → (∑ x ∈ S, x) = (∑ x ∈ T, x) → S = T)) →
      ∀ (A : Finset ℕ), (∀ x ∈ A, 0 < x) → m + r - 1 ≤ A.card →
        ∃ B : Finset ℕ, B ⊆ A ∧ B.card = k + 1 ∧
          (∀ S T : Finset ℕ, S ⊆ B → T ⊆ B → (∑ x ∈ S, x) = (∑ x ∈ T, x) → S = T)) ∧
    ((∀ (O : Finset ℕ), (∀ x ∈ O, 0 < x ∧ x % 2 = 1) → 5 ≤ O.card →
        ∃ B : Finset ℕ, B ⊆ O ∧ B.card = 4 ∧
          (∀ S T : Finset ℕ, S ⊆ B → T ⊆ B → (∑ x ∈ S, x) = (∑ x ∈ T, x) → S = T)) →
      (∀ (O : Finset ℕ), (∀ x ∈ O, 0 < x ∧ x % 2 = 1) → 8 ≤ O.card →
        ∃ B : Finset ℕ, B ⊆ O ∧ B.card = 5 ∧
          (∀ S T : Finset ℕ, S ⊆ B → T ⊆ B → (∑ x ∈ S, x) = (∑ x ∈ T, x) → S = T)) →
      (∀ (O : Finset ℕ), (∀ x ∈ O, 0 < x ∧ x % 2 = 1) → 15 ≤ O.card →
        ∃ B : Finset ℕ, B ⊆ O ∧ B.card = 6 ∧
          (∀ S T : Finset ℕ, S ⊆ B → T ⊆ B → (∑ x ∈ S, x) = (∑ x ∈ T, x) → S = T)) →
      (∀ (O : Finset ℕ), (∀ x ∈ O, 0 < x ∧ x % 2 = 1) → 37 ≤ O.card →
        ∃ B : Finset ℕ, B ⊆ O ∧ B.card = 7 ∧
          (∀ S T : Finset ℕ, S ⊆ B → T ⊆ B → (∑ x ∈ S, x) = (∑ x ∈ T, x) → S = T)) →
      (∀ (A : Finset ℕ), (∀ x ∈ A, 0 < x) → 14 ≤ A.card →
        ∃ B : Finset ℕ, B ⊆ A ∧ B.card = 5 ∧
          (∀ S T : Finset ℕ, S ⊆ B → T ⊆ B → (∑ x ∈ S, x) = (∑ x ∈ T, x) → S = T)) ∧
      (∀ (A : Finset ℕ), (∀ x ∈ A, 0 < x) → 28 ≤ A.card →
        ∃ B : Finset ℕ, B ⊆ A ∧ B.card = 6 ∧
          (∀ S T : Finset ℕ, S ⊆ B → T ⊆ B → (∑ x ∈ S, x) = (∑ x ∈ T, x) → S = T)) ∧
      (∀ (A : Finset ℕ), (∀ x ∈ A, 0 < x) → 64 ≤ A.card →
        ∃ B : Finset ℕ, B ⊆ A ∧ B.card = 7 ∧
          (∀ S T : Finset ℕ, S ⊆ B → T ⊆ B → (∑ x ∈ S, x) = (∑ x ∈ T, x) → S = T))) := by
  refine ⟨pos4_ds3, pos7_ds4_of_odd5, parity_extension_step, ?_⟩
  intro hOdd5 hOdd8 hOdd15 hOdd37
  have hPos7 := pos7_ds4_of_odd5 hOdd5
  have hPos14 := parity_extension_step 4 8 7 (by omega) (by omega) hOdd8 hPos7
  have hPos28 := parity_extension_step 5 15 14 (by omega) (by omega) hOdd15 hPos14
  have hPos64 := parity_extension_step 6 37 28 (by omega) (by omega) hOdd37 hPos28
  exact ⟨hPos14, hPos28, hPos64⟩
