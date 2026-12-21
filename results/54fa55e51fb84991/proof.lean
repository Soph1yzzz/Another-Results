import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Algebra.Algebra.Rat
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

theorem lift_ternary_free_integer_subset (P : Finset ℝ) (f : ℝ →ₗ[ℚ] ℚ)
    (D : ℕ) (g : ℝ → ℤ)
    (hg : ∀ x ∈ P, (g x : ℚ) = (D : ℚ) * f x)
    (hi : Set.InjOn g ↑P)
    (T : Finset ℤ) (hT : T ⊆ P.image g)
    (ht : ∀ w : ℤ → ℤ, (∀ z ∈ T, w z = -1 ∨ w z = 0 ∨ w z = 1) →
      (∑ z ∈ T, w z * z) = 0 → ∀ z ∈ T, w z = 0) :
    ∃ S : Finset ℝ, S ⊆ P ∧ S.card = T.card ∧
      ∀ w : ℝ → ℤ, (∀ x ∈ S, w x = -1 ∨ w x = 0 ∨ w x = 1) →
      (∑ x ∈ S, w x • x) = 0 → ∀ x ∈ S, w x = 0 := by
  classical
  let S := P.filter (fun x => g x ∈ T)
  have hSP : S ⊆ P := fun _ h => (Finset.mem_filter.mp h).1
  have hST : ∀ x ∈ S, g x ∈ T := fun _ h => (Finset.mem_filter.mp h).2
  have hSI : Set.InjOn g ↑S := fun x hx y hy h => hi (hSP hx) (hSP hy) h
  have hIm : S.image g = T := by
    ext z
    constructor
    · intro hz
      obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hz
      exact hST x hx
    · intro hz
      obtain ⟨x,hx,he⟩ := Finset.mem_image.mp (hT hz)
      exact Finset.mem_image.mpr ⟨x,Finset.mem_filter.mpr ⟨hx,by rwa [he]⟩,he⟩
  have hcard : S.card = T.card := by
    rw [← hIm, Finset.card_image_of_injOn hSI]
  refine ⟨S,hSP,hcard,?_⟩
  intro w hw hsum x hx
  have hex : ∀ z ∈ T, ∃ y ∈ S, g y = z := by
    intro z hz
    rw [← hIm] at hz
    exact Finset.mem_image.mp hz
  let u : ℤ → ℤ := fun z => if hz : z ∈ T then w (Classical.choose (hex z hz)) else 0
  have hux : ∀ y ∈ S, u (g y) = w y := by
    intro y hy
    have hm := hST y hy
    simp only [u,dif_pos hm]
    have hh := Classical.choose_spec (hex (g y) hm)
    have hEq : Classical.choose (hex (g y) hm) = y := hSI hh.1 hy hh.2
    rw [hEq]
  have hu : ∀ z ∈ T, u z = -1 ∨ u z = 0 ∨ u z = 1 := by
    intro z hz
    obtain ⟨y,hy,rfl⟩ := hex z hz
    rw [hux y hy]
    exact hw y hy
  have hf : (∑ y ∈ S, w y • f y) = 0 := by
    have h := congrArg f hsum
    simpa only [map_sum,map_zsmul,map_zero] using h
  have hq : (∑ y ∈ S, (w y : ℚ) * f y) = 0 := by
    simpa only [zsmul_eq_mul] using hf
  have hr : (∑ y ∈ S, (w y : ℚ) * (g y : ℚ)) = 0 := by
    calc
      (∑ y ∈ S, (w y : ℚ) * (g y : ℚ)) =
          ∑ y ∈ S, (D : ℚ) * ((w y : ℚ) * f y) := by
            apply Finset.sum_congr rfl
            intro y hy
            rw [hg y (hSP hy)]
            ring
      _ = (D : ℚ) * (∑ y ∈ S, (w y : ℚ) * f y) := by rw [Finset.mul_sum]
      _ = 0 := by rw [hq,mul_zero]
  have hz : (∑ y ∈ S, w y * g y) = 0 := by exact_mod_cast hr
  have hsumT : (∑ z ∈ T, u z * z) = 0 := by
    rw [← hIm,Finset.sum_image hSI]
    calc
      (∑ y ∈ S, u (g y) * g y) = ∑ y ∈ S, w y * g y := by
        apply Finset.sum_congr rfl
        intro y hy
        rw [hux y hy]
      _ = 0 := hz
  have hzero := ht u hu hsumT (g x) (hST x hx)
  rwa [hux x hx] at hzero
