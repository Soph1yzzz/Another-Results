import Mathlib.Data.Int.Basic
import Mathlib.Order.Monotone.Basic
import Lean.Elab.Tactic.Omega

private theorem index_step (u : ℕ → ℕ) (hu : StrictMono u) (i d : ℕ) :
    u i + d ≤ u (i+d) := by
  induction d with
  | zero => simp
  | succ d hd =>
    have hs := hu (show i+d < i+(d+1) by omega)
    omega

theorem odd37_extreme_windows_exact (a : ℕ → ℤ) (ha : Monotone a)
    (n : ℕ) (hn : 37 ≤ n) :
    (∃ j : ℕ, j ≤ 8 ∧
      a (n-10+j) + a (n-9+j) < a j + a (j+1) + a (j+2) + a (j+3)) ↔
    (∀ u : ℕ → ℕ, StrictMono u → u 36 < n → ∃ j : ℕ, j ≤ 8 ∧
      a (u (j+27)) + a (u (j+28)) <
        a (u j) + a (u (j+1)) + a (u (j+2)) + a (u (j+3))) := by
  constructor
  · rintro ⟨j,hj,hgap⟩ u hu hlast
    have hlow : ∀ i : ℕ, i ≤ u i := by
      intro i
      have h := index_step u hu 0 i
      simp only [Nat.zero_add] at h
      omega
    have hhigh : ∀ i : ℕ, i ≤ 36 → u i ≤ n-37+i := by
      intro i hi
      have h := index_step u hu i (36-i)
      rw [show i+(36-i)=36 by omega] at h
      omega
    have h1 := ha (hlow j)
    have h2 := ha (hlow (j+1))
    have h3 := ha (hlow (j+2))
    have h4 := ha (hlow (j+3))
    have h5 := ha (show u (j+27) ≤ n-10+j by
      have h := hhigh (j+27) (by omega)
      omega)
    have h6 := ha (show u (j+28) ≤ n-9+j by
      have h := hhigh (j+28) (by omega)
      omega)
    exact ⟨j,hj,by omega⟩
  · intro h
    let u : ℕ → ℕ := fun i => if i < 27 then i else i+(n-37)
    have hu : StrictMono u := by
      intro i k hik
      dsimp [u]
      split_ifs <;> omega
    have hulast : u 36 < n := by
      dsimp [u]
      omega
    obtain ⟨j,hj,hgap⟩ := h u hu hulast
    have h0 : u j = j := by simp [u,show j<27 by omega]
    have h1 : u (j+1) = j+1 := by simp [u,show j+1<27 by omega]
    have h2 : u (j+2) = j+2 := by simp [u,show j+2<27 by omega]
    have h3 : u (j+3) = j+3 := by simp [u,show j+3<27 by omega]
    have h4 : u (j+27) = n-10+j := by
      simp only [u,if_neg (show ¬ j+27<27 by omega)]
      omega
    have h5 : u (j+28) = n-9+j := by
      simp only [u,if_neg (show ¬ j+28<27 by omega)]
      omega
    rw [h0,h1,h2,h3,h4,h5] at hgap
    exact ⟨j,hj,hgap⟩
