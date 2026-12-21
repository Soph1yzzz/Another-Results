import Mathlib.Algebra.Order.Ring.Int

theorem astra3_mixed_omission_nonzero {ι : Type*}
    (f g v : ι → ℤ) (a b : ℤ) (k : ι)
    (ha : -1 ≤ a ∧ a ≤ 1) (hb : -1 ≤ b ∧ b ≤ 1)
    (hf : ∀ i, -1 ≤ f i ∧ f i ≤ 1)
    (hg : ∀ i, -1 ≤ g i ∧ g i ≤ 1)
    (hv : ∀ i, -1 ≤ v i ∧ v i ≤ 1)
    (hk : f k ≠ 0 ∧ g k ≠ 0 ∧ v k = 0)
    (hm : (∃ i, f i = g i ∧ f i ≠ 0) ∧
      (∃ i, f i = -g i ∧ f i ≠ 0))
    (hn : a ≠ 0 ∨ b ≠ 0 ∨ ∃ i, v i ≠ 0) :
    ∃ i, a*f i+b*g i+v i ≠ 0 := by
  apply Classical.byContradiction
  intro hno
  have hz : ∀ i, a * f i + b * g i + v i = 0 := fun i =>
    Classical.byContradiction fun hne => hno ⟨i, hne⟩
  have h0 := hz k
  rw [hk.2.2, add_zero] at h0
  by_cases hza : a = 0
  · have hzb : b = 0 := by
      rw [hza, zero_mul, zero_add] at h0
      exact (mul_eq_zero.mp h0).resolve_right hk.2.1
    cases hn with
    | inl h => exact h hza
    | inr hn2 =>
      cases hn2 with
      | inl h => exact h hzb
      | inr h =>
        cases h with
        | intro i hi =>
          have hi0 := hz i
          rw [hza, hzb, zero_mul, zero_mul, zero_add, zero_add] at hi0
          exact hi hi0
  · have hzb : b ≠ 0 := by
      intro e
      rw [e, zero_mul, add_zero] at h0
      exact hza ((mul_eq_zero.mp h0).resolve_right hk.1)
    have bound (z r d : ℤ) (hr : r ≠ 0) (hr' : -1 ≤ r ∧ r ≤ 1)
        (hd : -1 ≤ d ∧ d ≤ 1) (eq : z * r + d = 0) : -1 ≤ z ∧ z ≤ 1 := by
      have casesR : r = 1 ∨ r = -1 := by omega
      cases casesR with
      | inl hp => rw [hp, mul_one] at eq; omega
      | inr hn' => rw [hn', mul_neg, mul_one] at eq; omega
    obtain ⟨i,he,hi⟩ := hm.1
    obtain ⟨j,ho,hj⟩ := hm.2
    have hi' := hz i
    have hj' := hz j
    have opp : g j = -f j := by omega
    rw [← he, ← add_mul] at hi'
    rw [opp, mul_neg, ← sub_eq_add_neg, ← sub_mul] at hj'
    have plus := bound (a+b) (f i) (v i) hi (hf i) (hv i) hi'
    have minus := bound (a-b) (f j) (v j) hj (hf j) (hv j) hj'
    omega
