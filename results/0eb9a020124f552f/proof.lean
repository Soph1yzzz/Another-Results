import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Finset.Card
import Mathlib.Data.Int.Basic
import Mathlib.Tactic.Ring
import Std

theorem reduce_positive_integer_problem_to_odd_member (n k : ℕ) (hn : 0 < n)
    (H : ∀ P : Finset ℤ, n ≤ P.card → (∀ x ∈ P, 0 < x) →
      (∃ o ∈ P, o % 2 = 1) →
      ∃ S : Finset ℤ, S ⊆ P ∧ S.card = k ∧
        ∀ w : ℤ → ℤ, (∀ z ∈ S, w z = -1 ∨ w z = 0 ∨ w z = 1) →
          (∑ z ∈ S, w z * z) = 0 → ∀ z ∈ S, w z = 0) :
    ∀ P : Finset ℤ, n ≤ P.card → (∀ x ∈ P, 0 < x) →
      ∃ S : Finset ℤ, S ⊆ P ∧ S.card = k ∧
        ∀ w : ℤ → ℤ, (∀ z ∈ S, w z = -1 ∨ w z = 0 ∨ w z = 1) →
          (∑ z ∈ S, w z * z) = 0 → ∀ z ∈ S, w z = 0 := by
  classical
  have go : ∀ N : ℕ, ∀ P : Finset ℤ, n ≤ P.card → (∀ x ∈ P, 0 < x) →
      (∀ x ∈ P, x ≤ (N : ℤ)) →
      ∃ S : Finset ℤ, S ⊆ P ∧ S.card = k ∧
        ∀ w : ℤ → ℤ, (∀ z ∈ S, w z = -1 ∨ w z = 0 ∨ w z = 1) →
          (∑ z ∈ S, w z * z) = 0 → ∀ z ∈ S, w z = 0 := by
    intro N
    induction N using Nat.strong_induction_on with
    | ind N ih =>
      intro P hc hp hb
      by_cases ho : ∃ o ∈ P, o % 2 = 1
      · exact H P hc hp ho
      have he : ∀ x ∈ P, x % 2 = 0 := by
        intro x hx
        have hh : x % 2 ≠ 1 := fun h => ho ⟨x,hx,h⟩
        omega
      have hN : 0 < N := by
        have hnp : P.Nonempty := Finset.card_pos.mp (by omega)
        obtain ⟨x,hx⟩ := hnp
        have h1 := hp x hx
        have h2 := hb x hx
        omega
      let Q := P.image (fun x : ℤ => x / 2)
      have hinj : Set.InjOn (fun x : ℤ => x / 2) ↑P := by
        intro x hx y hy hh
        have h1 := he x hx
        have h2 := he y hy
        change x / 2 = y / 2 at hh
        omega
      have hcQ : n ≤ Q.card := by
        change n ≤ (P.image (fun x : ℤ => x/2)).card
        rw [Finset.card_image_of_injOn hinj]
        exact hc
      have hpQ : ∀ y ∈ Q, 0 < y := by
        intro y hy
        obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hy
        have h1 := hp x hx
        have h2 := he x hx
        omega
      have hbQ : ∀ y ∈ Q, y ≤ ((N-1 : ℕ) : ℤ) := by
        intro y hy
        obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hy
        have h1 := hp x hx
        have h2 := hb x hx
        have h3 := he x hx
        omega
      obtain ⟨T,hT,hk,ht⟩ := ih (N-1) (by omega) Q hcQ hpQ hbQ
      let S := T.image (fun x : ℤ => 2*x)
      have hm : Function.Injective (fun x : ℤ => 2*x) := by
        intro x y h
        change 2*x=2*y at h
        omega
      have hSP : S ⊆ P := by
        intro z hz
        obtain ⟨y,hy,rfl⟩ := Finset.mem_image.mp hz
        obtain ⟨x,hx,heq⟩ := Finset.mem_image.mp (hT hy)
        have h0 := he x hx
        have hxx : 2*y=x := by omega
        rwa [hxx]
      have hsCard : S.card = k := by
        change (T.image (fun x : ℤ => 2*x)).card = k
        rw [Finset.card_image_of_injective T hm]
        exact hk
      refine ⟨S,hSP,hsCard,?_⟩
      intro w hw hsum z hz
      let v : ℤ → ℤ := fun x => w (2*x)
      have hv : ∀ x ∈ T, v x = -1 ∨ v x = 0 ∨ v x = 1 := by
        intro x hx
        exact hw (2*x) (Finset.mem_image.mpr ⟨x,hx,rfl⟩)
      have hh : (∑ x ∈ T, w (2*x)*(2*x)) = 0 := by
        change (∑ z ∈ T.image (fun x : ℤ => 2*x), w z*z) = 0 at hsum
        rw [Finset.sum_image hm.injOn] at hsum
        exact hsum
      have heq : (∑ x ∈ T, w (2*x)*(2*x)) = 2*(∑ x ∈ T, v x*x) := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro x hx
        dsimp [v]
        ring
      have hzT : (∑ x ∈ T, v x*x) = 0 := by omega
      obtain ⟨y,hy,rfl⟩ := Finset.mem_image.mp hz
      exact ht v hv hzT y hy
  intro P hc hp
  let N := ∑ x ∈ P, x.natAbs
  apply go N P hc hp
  intro x hx
  have hle : x.natAbs ≤ N := Finset.single_le_sum (fun y hy => Nat.zero_le y.natAbs) hx
  have hpos := hp x hx
  omega
