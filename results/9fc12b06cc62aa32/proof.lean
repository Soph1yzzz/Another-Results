import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Int.Basic

theorem finset_ternary_relation_to_tuple (n : ℕ) (P : Finset ℤ) (z : Fin n → ℤ)
    (hinj : Function.Injective z) (hz : ∀ i, z i ∈ P)
    (hbad : ∀ B : Finset ℤ, B ⊆ P → B.card = n →
      ∃ f : ℤ → ℤ, (∀ x∈B, f x = -1 ∨ f x = 0 ∨ f x = 1) ∧
        (∃ x∈B, f x ≠ 0) ∧ ∑ x ∈ B, f x*x = 0) :
    ∃ g : Fin n → ℤ, (∀ i, g i = -1 ∨ g i = 0 ∨ g i = 1) ∧
      (∃ i, g i ≠ 0) ∧ ∑ i, g i * z i = 0 := by
  classical
  let B := Finset.univ.image z
  have hBP : B ⊆ P := by
    intro x hx
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hx
    exact hz i
  have hBc : B.card = n := by
    dsimp [B]
    rw [Finset.card_image_of_injective _ hinj]
    simp
  obtain ⟨f,hf,hnz,hs⟩ := hbad B hBP hBc
  let g : Fin n → ℤ := fun i => f (z i)
  refine ⟨g, ?_, ?_, ?_⟩
  · intro i
    exact hf (z i) (Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩)
  · obtain ⟨x,hx,hfx⟩ := hnz
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hx
    exact ⟨i,hfx⟩
  · change ∑ i, f (z i) * z i = 0
    change ∑ x ∈ Finset.univ.image z, f x*x = 0 at hs
    rw [Finset.sum_image (fun i hi j hj h => hinj h)] at hs
    exact hs
