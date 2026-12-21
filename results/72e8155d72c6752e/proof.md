import Mathlib.Tactic

theorem mixed_omission_nonzero {ι : Type*}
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
  by_contra! hz
  have h0 := hz k
  rw [hk.2.2,add_zero] at h0
  by_cases hza : a = 0
  · have hzb : b = 0 := by
      rw [hza,zero_mul,zero_add] at h0
      exact (mul_eq_zero.mp h0).resolve_right hk.2.1
    rcases hn with h|h|⟨i,hi⟩
    · exact h hza
    · exact h hzb
    · exact hi (by simpa [hza,hzb] using hz i)
  have hzb : b ≠ 0 := by
    intro e
    rw [e,zero_mul,add_zero] at h0
    exact hza ((mul_eq_zero.mp h0).resolve_right hk.1)
  have sa : a = 1 ∨ a = -1 := by omega
  have sb : b = 1 ∨ b = -1 := by omega
  obtain ⟨⟨i,he,hi⟩,⟨j,hn',hj⟩⟩ := hm
  have fi := hf i
  have fj := hf j
  have vi := hv i
  have vj := hv j
  have ei := hz i
  have ej := hz j
  rw [← he] at ei
  have hj' : g j = -f j := by omega
  rw [hj'] at ej
  rcases sa with sa|sa <;> rcases sb with sb|sb <;>
    rw [sa,sb] at ei ej <;>
    simp only [one_mul,neg_one_mul] at ei ej <;> omega
