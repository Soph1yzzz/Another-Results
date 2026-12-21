import HubDep_cbf0d158491c9ca3a24ad15a5d9fc7008c0353a94cbf9775284ffcd10fc13c1b

theorem residue_extreme_dissociated_sharp8_formal (P : Finset ℤ) (a : ℤ) (q L t : ℕ)
    (ht : 5 ≤ t) (hq : 0 < q) (hcop : IsCoprime a (q:ℤ))
    (hp : ∀ x ∈ P, 0 < x ∧ (q:ℤ) ∣ x-a)
    (hsize : 2*L+q ≤ P.card) (htL : t ≤ 2*L+q+1)
    (hgap0 : ∀ A B : Finset ℤ, A ⊆ P → B ⊆ P →
      A.card = L+q → B.card = L → B.sum id < A.sum id)
    (hc : 7*2^(t-5) < P.card) :
    ∃ S : Finset ℤ, S ⊆ P ∧ S.card = t ∧
      ∀ A B : Finset ℤ, A ⊆ S → B ⊆ S → A.sum id = B.sum id → A = B :=
  residue_extreme_dissociated_sharp8 P a q L t ht hq hcop hp hsize htL hgap0 hc
