import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Image
import Mathlib.Data.Fintype.Fin
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases

namespace FarkasMatching
def lin (b1 b2 b3 b4 b5 b6 : ℤ) (i : Fin 56) : ℤ :=
  (![
    (0-b1-b2+b3),
    (0-b1-b2+b4),
    (0-b1-b3+b4),
    (0-b2-b3+b4),
    (0-b1-b2+b5),
    (0-b1-b3+b5),
    (0-b2-b3+b5),
    (0-b1-b4+b5),
    (0-b2-b4+b5),
    (0-b3-b4+b5),
    (0-b1-b2-b3-b4+b5),
    (0+b1-b2-b3-b4+b5),
    (0-b1+b2-b3-b4+b5),
    (0+b1+b2-b3-b4+b5),
    (0-b1-b2+b3-b4+b5),
    (0-b1-b2-b3+b4+b5),
    (0-b1-b2+b6),
    (0-b1-b3+b6),
    (0-b2-b3+b6),
    (0-b1-b4+b6),
    (0-b2-b4+b6),
    (0-b3-b4+b6),
    (0-b1-b2-b3-b4+b6),
    (0+b1-b2-b3-b4+b6),
    (0-b1+b2-b3-b4+b6),
    (0+b1+b2-b3-b4+b6),
    (0-b1-b2+b3-b4+b6),
    (0-b1-b2-b3+b4+b6),
    (0-b1-b5+b6),
    (0-b2-b5+b6),
    (0-b3-b5+b6),
    (0-b1-b2-b3-b5+b6),
    (0+b1-b2-b3-b5+b6),
    (0-b1+b2-b3-b5+b6),
    (0+b1+b2-b3-b5+b6),
    (0-b1-b2+b3-b5+b6),
    (0-b1-b2-b3+b5+b6),
    (0-b4-b5+b6),
    (0-b1-b2-b4-b5+b6),
    (0+b1-b2-b4-b5+b6),
    (0-b1+b2-b4-b5+b6),
    (0+b1+b2-b4-b5+b6),
    (0-b1-b2+b4-b5+b6),
    (0-b1-b2-b4+b5+b6),
    (0-b1-b3-b4-b5+b6),
    (0+b1-b3-b4-b5+b6),
    (0-b1+b3-b4-b5+b6),
    (0+b1+b3-b4-b5+b6),
    (0-b1-b3+b4-b5+b6),
    (0-b1-b3-b4+b5+b6),
    (0-b2-b3-b4-b5+b6),
    (0+b2-b3-b4-b5+b6),
    (0-b2+b3-b4-b5+b6),
    (0+b2+b3-b4-b5+b6),
    (0-b2-b3+b4-b5+b6),
    (0-b2-b3-b4+b5+b6)
  ] : Fin 56 → ℤ) i
def pivot (b1 b2 b3 b4 b5 b6 : ℤ) (i : Fin 56) : ℤ :=
  (![b1,b1,b1,b2,b1,b1,b2,b1,b2,b3,b1,b1,b1,b1,b1,b1,b1,b1,b2,b1,b2,b3,b1,b1,b1,b1,b1,b1,b1,b2,b3,b1,b1,b1,b1,b1,b1,b4,b1,b1,b1,b1,b1,b1,b1,b1,b1,b1,b1,b1,b2,b2,b2,b2,b2,b2] : Fin 56 → ℤ) i
def a : Fin 12 → Fin 56 := ![10,11,20,22,25,31,34,38,41,45,46,50]
def b : Fin 12 → Fin 56 := ![14,13,44,49,40,48,39,43,51,53,47,52]
theorem a_inj : Function.Injective a := by decide
theorem b_inj : Function.Injective b := by decide
theorem ab_disj : ∀ i j, a i ≠ b j := by decide
theorem main (b1 b2 b3 b4 b5 b6 : ℤ)
    (h1 : 0 < b1) (h12 : b1 < b2) (h23 : b2 < b3)
    (h34 : b3 < b4) (h45 : b4 < b5) (h56 : b5 < b6)
    (S : Finset (Fin 56))
    (h : ∀ i ∈ S,
      -pivot b1 b2 b3 b4 b5 b6 i < lin b1 b2 b3 b4 b5 b6 i ∧
      lin b1 b2 b3 b4 b5 b6 i < pivot b1 b2 b3 b4 b5 b6 i) :
    S.card ≤ 44 := by
  classical
  have hinc : ∀ i : Fin 12, ¬ (a i ∈ S ∧ b i ∈ S) := by
    intro i hi
    have ha := h (a i) hi.1
    have hb := h (b i) hi.2
    fin_cases i <;> simp [a, b, lin, pivot] at ha hb <;> omega
  let bad : Finset (Fin 56) := Finset.univ.filter (fun i => i ∉ S)
  let pick : Fin 12 → Fin 56 := fun i => if a i ∈ S then b i else a i
  have hp : ∀ i, pick i ∈ bad := by
    intro i
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    by_cases hi : a i ∈ S
    · simp only [pick, hi, ↓reduceIte]
      exact fun hj => hinc i ⟨hi, hj⟩
    · change pick i ∉ S
      dsimp only [pick]
      rw [if_neg hi]
      exact hi
  have hinj : Function.Injective pick := by
    intro i j hij
    by_cases hi : a i ∈ S <;> by_cases hj : a j ∈ S
    · simp only [pick, hi, hj, ↓reduceIte] at hij
      exact b_inj hij
    · simp only [pick, hi, hj, ↓reduceIte] at hij
      exact absurd hij.symm (ab_disj j i)
    · simp only [pick, hi, hj, ↓reduceIte] at hij
      exact absurd hij (ab_disj i j)
    · simp only [pick, hi, hj, ↓reduceIte] at hij
      exact a_inj hij
  have hsub : (Finset.univ.image pick) ⊆ bad := by
    intro i hi
    rcases Finset.mem_image.mp hi with ⟨j, _, rfl⟩
    exact hp j
  have hc : (Finset.univ.image pick).card = 12 := by
    rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin]
  have hbad : 12 ≤ bad.card := by
    rw [← hc]
    exact Finset.card_le_card hsub
  have hd : Disjoint S bad := by
    refine Finset.disjoint_left.mpr ?_
    intro i hi hb
    exact (Finset.mem_filter.mp hb).2 hi
  have hu : S ∪ bad = Finset.univ := by
    ext i
    simp only [bad, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
    exact Classical.em (i ∈ S)
  have hs := Finset.card_union_of_disjoint hd
  rw [hu, Finset.card_univ, Fintype.card_fin] at hs
  omega

theorem mainExact (b1 b2 b3 b4 b5 b6 : ℤ)
    (h1 : 0 < b1) (h12 : b1 < b2) (h23 : b2 < b3)
    (h34 : b3 < b4) (h45 : b4 < b5) (h56 : b5 < b6)
    (S : Finset (Fin 56))
    (h : ∀ i ∈ S, -((![b1,b1,b1,b2,b1,b1,b2,b1,b2,b3,b1,b1,b1,b1,b1,b1,b1,b1,b2,b1,b2,b3,b1,b1,b1,b1,b1,b1,b1,b2,b3,b1,b1,b1,b1,b1,b1,b4,b1,b1,b1,b1,b1,b1,b1,b1,b1,b1,b1,b1,b2,b2,b2,b2,b2,b2] : Fin 56 → ℤ) i) < (![
    (0-b1-b2+b3),
    (0-b1-b2+b4),
    (0-b1-b3+b4),
    (0-b2-b3+b4),
    (0-b1-b2+b5),
    (0-b1-b3+b5),
    (0-b2-b3+b5),
    (0-b1-b4+b5),
    (0-b2-b4+b5),
    (0-b3-b4+b5),
    (0-b1-b2-b3-b4+b5),
    (0+b1-b2-b3-b4+b5),
    (0-b1+b2-b3-b4+b5),
    (0+b1+b2-b3-b4+b5),
    (0-b1-b2+b3-b4+b5),
    (0-b1-b2-b3+b4+b5),
    (0-b1-b2+b6),
    (0-b1-b3+b6),
    (0-b2-b3+b6),
    (0-b1-b4+b6),
    (0-b2-b4+b6),
    (0-b3-b4+b6),
    (0-b1-b2-b3-b4+b6),
    (0+b1-b2-b3-b4+b6),
    (0-b1+b2-b3-b4+b6),
    (0+b1+b2-b3-b4+b6),
    (0-b1-b2+b3-b4+b6),
    (0-b1-b2-b3+b4+b6),
    (0-b1-b5+b6),
    (0-b2-b5+b6),
    (0-b3-b5+b6),
    (0-b1-b2-b3-b5+b6),
    (0+b1-b2-b3-b5+b6),
    (0-b1+b2-b3-b5+b6),
    (0+b1+b2-b3-b5+b6),
    (0-b1-b2+b3-b5+b6),
    (0-b1-b2-b3+b5+b6),
    (0-b4-b5+b6),
    (0-b1-b2-b4-b5+b6),
    (0+b1-b2-b4-b5+b6),
    (0-b1+b2-b4-b5+b6),
    (0+b1+b2-b4-b5+b6),
    (0-b1-b2+b4-b5+b6),
    (0-b1-b2-b4+b5+b6),
    (0-b1-b3-b4-b5+b6),
    (0+b1-b3-b4-b5+b6),
    (0-b1+b3-b4-b5+b6),
    (0+b1+b3-b4-b5+b6),
    (0-b1-b3+b4-b5+b6),
    (0-b1-b3-b4+b5+b6),
    (0-b2-b3-b4-b5+b6),
    (0+b2-b3-b4-b5+b6),
    (0-b2+b3-b4-b5+b6),
    (0+b2+b3-b4-b5+b6),
    (0-b2-b3+b4-b5+b6),
    (0-b2-b3-b4+b5+b6)
  ] : Fin 56 → ℤ) i ∧ (![
    (0-b1-b2+b3),
    (0-b1-b2+b4),
    (0-b1-b3+b4),
    (0-b2-b3+b4),
    (0-b1-b2+b5),
    (0-b1-b3+b5),
    (0-b2-b3+b5),
    (0-b1-b4+b5),
    (0-b2-b4+b5),
    (0-b3-b4+b5),
    (0-b1-b2-b3-b4+b5),
    (0+b1-b2-b3-b4+b5),
    (0-b1+b2-b3-b4+b5),
    (0+b1+b2-b3-b4+b5),
    (0-b1-b2+b3-b4+b5),
    (0-b1-b2-b3+b4+b5),
    (0-b1-b2+b6),
    (0-b1-b3+b6),
    (0-b2-b3+b6),
    (0-b1-b4+b6),
    (0-b2-b4+b6),
    (0-b3-b4+b6),
    (0-b1-b2-b3-b4+b6),
    (0+b1-b2-b3-b4+b6),
    (0-b1+b2-b3-b4+b6),
    (0+b1+b2-b3-b4+b6),
    (0-b1-b2+b3-b4+b6),
    (0-b1-b2-b3+b4+b6),
    (0-b1-b5+b6),
    (0-b2-b5+b6),
    (0-b3-b5+b6),
    (0-b1-b2-b3-b5+b6),
    (0+b1-b2-b3-b5+b6),
    (0-b1+b2-b3-b5+b6),
    (0+b1+b2-b3-b5+b6),
    (0-b1-b2+b3-b5+b6),
    (0-b1-b2-b3+b5+b6),
    (0-b4-b5+b6),
    (0-b1-b2-b4-b5+b6),
    (0+b1-b2-b4-b5+b6),
    (0-b1+b2-b4-b5+b6),
    (0+b1+b2-b4-b5+b6),
    (0-b1-b2+b4-b5+b6),
    (0-b1-b2-b4+b5+b6),
    (0-b1-b3-b4-b5+b6),
    (0+b1-b3-b4-b5+b6),
    (0-b1+b3-b4-b5+b6),
    (0+b1+b3-b4-b5+b6),
    (0-b1-b3+b4-b5+b6),
    (0-b1-b3-b4+b5+b6),
    (0-b2-b3-b4-b5+b6),
    (0+b2-b3-b4-b5+b6),
    (0-b2+b3-b4-b5+b6),
    (0+b2+b3-b4-b5+b6),
    (0-b2-b3+b4-b5+b6),
    (0-b2-b3-b4+b5+b6)
  ] : Fin 56 → ℤ) i < (![b1,b1,b1,b2,b1,b1,b2,b1,b2,b3,b1,b1,b1,b1,b1,b1,b1,b1,b2,b1,b2,b3,b1,b1,b1,b1,b1,b1,b1,b2,b3,b1,b1,b1,b1,b1,b1,b4,b1,b1,b1,b1,b1,b1,b1,b1,b1,b1,b1,b1,b2,b2,b2,b2,b2,b2] : Fin 56 → ℤ) i) : S.card ≤ 44 := by
  exact main b1 b2 b3 b4 b5 b6 h1 h12 h23 h34 h45 h56 S h

end FarkasMatching
