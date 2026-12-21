import Mathlib.LinearAlgebra.FiniteDimensional.Defs
import Mathlib.LinearAlgebra.Dimension.Free
import Mathlib.LinearAlgebra.Matrix.Integer
import Mathlib.Data.Real.Basic
import Mathlib.Algebra.Algebra.Rat
import Mathlib.Tactic

import Mathlib.Algebra.BigOperators.Fin

open scoped BigOperators
namespace Rank128IntegerModel

theorem split (t : ℤ) (d : ℕ) (v : Fin (d+1) → ℤ) :
    (∑ j : Fin (d+1), v j * t^j.val) =
      v 0 + t * (∑ j : Fin d, v j.succ * t^j.val) := by
  rw [Fin.sum_univ_succ, Finset.mul_sum]
  simp only [Fin.val_zero, pow_zero, mul_one, Fin.val_succ, pow_succ]
  congr 1
  apply Finset.sum_congr rfl
  intro i hi
  ring

theorem noCancel (t : ℤ) (ht : 0 < t) (d : ℕ) :
    ∀ (v : Fin d → ℤ), (∀ j, -t < v j ∧ v j < t) →
      (∑ j, v j * t^j.val) = 0 → ∀ j, v j = 0 := by
  induction d with
  | zero =>
      intro v hb hz j
      exact Fin.elim0 j
  | succ d ih =>
      intro v hb hz
      rw [split] at hz
      let u : ℤ := ∑ j : Fin d, v j.succ * t^j.val
      change v 0 + t*u = 0 at hz
      have h0 := hb 0
      have hu : u = 0 := by
        by_contra hne
        rcases lt_or_gt_of_ne hne with hneg | hpos
        · have hn : u ≤ -1 := by omega
          have hm : t*u ≤ t*(-1) := mul_le_mul_of_nonneg_left hn (le_of_lt ht)
          linarith only [hm, h0.2, hz]
        · have hp : 1 ≤ u := by omega
          have hm : t*1 ≤ t*u := mul_le_mul_of_nonneg_left hp (le_of_lt ht)
          linarith only [hm, h0.1, hz]
      have hv : v 0 = 0 := by simpa [hu] using hz
      have htail : ∀ j : Fin d, v j.succ = 0 :=
        ih (fun j => v j.succ) (fun j => hb j.succ) hu
      exact Fin.cases hv htail

theorem relationEq {ι : Type*} [Fintype ι] (d : ℕ) (t : ℤ)
    (ht : 0 < t) (V : ι → Fin d → ℤ) (c : ι → ℤ)
    (hb : ∀ j, -t < (∑ i, c i * V i j) ∧ (∑ i, c i * V i j) < t) :
    (∑ i, c i * (∑ j : Fin d, V i j * t^j.val)) = 0 ↔
      ∀ j, (∑ i, c i * V i j) = 0 := by
  classical
  have heq : (∑ i, c i * (∑ j : Fin d, V i j * t^j.val)) =
      ∑ j : Fin d, (∑ i, c i * V i j) * t^j.val := by
    simp_rw [Finset.mul_sum, Finset.sum_mul, mul_assoc]
    rw [Finset.sum_comm]
  rw [heq]
  constructor
  · exact noCancel t ht d (fun j => ∑ i, c i * V i j) hb
  · intro h
    simp [h]

end Rank128IntegerModel

theorem rank128IntegerModel {ι : Type*} [Fintype ι] (d : ℕ)
    (V : ι → Fin d → ℤ) :
    ∃ y : ι → ℤ, ∀ c : ι → ℤ,
      (∀ i, c i = -1 ∨ c i = 0 ∨ c i = 1) →
      ((∑ i, c i * y i) = 0 ↔ ∀ j, (∑ i, c i * V i j) = 0) := by
  classical
  let B : ℤ := ∑ i, ∑ j : Fin d, |V i j|
  let t : ℤ := B + 1
  have hB : 0 ≤ B := by
    dsimp [B]
    exact Finset.sum_nonneg (fun i _ =>
      Finset.sum_nonneg (fun j _ => abs_nonneg (V i j)))
  have ht : 0 < t := by dsimp [t]; omega
  refine ⟨fun i => ∑ j : Fin d, V i j * t^j.val, ?_⟩
  intro c hc
  apply Rank128IntegerModel.relationEq d t ht V c
  intro j
  have hsum : (∑ i, |V i j|) ≤ B := by
    dsimp [B]
    apply Finset.sum_le_sum
    intro i hi
    exact Finset.single_le_sum (fun k _ => abs_nonneg (V i k))
      (Finset.mem_univ j)
  have term (i : ι) :
      -|V i j| ≤ c i * V i j ∧ c i * V i j ≤ |V i j| := by
    have h1 : -|V i j| ≤ V i j := by
      rcases le_total 0 (V i j) with h | h
      · rw [abs_of_nonneg h]; linarith
      · rw [abs_of_nonpos h]; linarith
    have h2 : V i j ≤ |V i j| := le_abs_self _
    rcases hc i with h | h | h
    · rw [h, neg_one_mul]
      constructor <;> linarith
    · rw [h, zero_mul]
      constructor <;> linarith [abs_nonneg (V i j)]
    · rw [h, one_mul]
      exact ⟨h1,h2⟩
  have hl : (∑ i, -|V i j|) ≤ ∑ i, c i * V i j :=
    Finset.sum_le_sum (fun i _ => (term i).1)
  rw [Finset.sum_neg_distrib] at hl
  have hh : (∑ i, c i * V i j) ≤ ∑ i, |V i j| :=
    Finset.sum_le_sum (fun i _ => (term i).2)
  dsimp [t]
  omega

theorem rank128RealIntegerTransfer {ι : Type*} [Fintype ι] (x : ι → ℝ) :
    ∃ y : ι → ℤ, ∀ c : ι → ℤ,
      (∀ i, c i = -1 ∨ c i = 0 ∨ c i = 1) →
      ((∑ i, c i * y i) = 0 ↔ (∑ i, (c i : ℝ) * x i) = 0) := by
  classical
  let U : Submodule ℚ ℝ := Submodule.span ℚ (Set.range x)
  letI : FiniteDimensional ℚ U := FiniteDimensional.span_of_finite ℚ (Set.finite_range x)
  let u : ι → U := fun i => ⟨x i, Submodule.subset_span ⟨i, rfl⟩⟩
  let d := Module.finrank ℚ U
  let e : U ≃ₗ[ℚ] (Fin d → ℚ) := (Module.finBasis ℚ U).equivFun
  let Q : Matrix ι (Fin d) ℚ := fun i j => e (u i) j
  let V : Matrix ι (Fin d) ℤ := Q.num
  have hD : (Q.den : ℚ) ≠ 0 := by exact_mod_cast Q.den_ne_zero
  have hn (i : ι) (j : Fin d) : (V i j : ℚ) = (Q.den : ℚ) * Q i j := by
    have h := (div_eq_iff hD).mp (Q.num_div_den i j)
    simpa [V, mul_comm] using h
  obtain ⟨y, hy⟩ := rank128IntegerModel d V
  refine ⟨y, ?_⟩
  intro c hc
  have hS (j : Fin d) :
      ((∑ i, c i * V i j : ℤ) : ℚ) = (Q.den : ℚ) * (∑ i, (c i : ℚ) * Q i j) := by
    push_cast
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i hi
    rw [hn]
    ring
  have hQ : (∀ j, (∑ i, c i * V i j) = 0) ↔
      ∀ j, (∑ i, (c i : ℚ) * Q i j) = 0 := by
    constructor
    · intro h j
      have hh := hS j
      rw [h j, Int.cast_zero] at hh
      exact (mul_eq_zero.mp hh.symm).resolve_left hD
    · intro h j
      have hh := hS j
      rw [h j, mul_zero] at hh
      exact_mod_cast hh
  have hCoord :
      e (∑ i, c i • u i) = fun j => ∑ i, (c i : ℚ) * Q i j := by
    funext j
    simp only [map_sum, map_zsmul, Finset.sum_apply, Pi.smul_apply, zsmul_eq_mul] <;> rfl
  have hU : (∀ j, (∑ i, (c i : ℚ) * Q i j) = 0) ↔
      (∑ i, c i • u i) = 0 := by
    constructor
    · intro h
      apply e.injective
      rw [map_zero, hCoord]
      funext j
      exact h j
    · intro h j
      have hh := congrFun hCoord j
      rw [h, map_zero] at hh
      exact hh.symm
  have hReal : (∑ i, (c i : ℝ) * x i) = 0 ↔ (∑ i, c i • u i) = 0 := by
    let F := U.subtype
    have hh : F (∑ i, c i • u i) = ∑ i, (c i : ℝ) * x i := by
      rw [map_sum]
      apply Finset.sum_congr rfl
      intro i hi
      rw [map_zsmul]
      change c i • x i = _
      exact zsmul_eq_mul _ _
    constructor
    · intro h
      apply Subtype.ext
      change F (∑ i, c i • u i) = 0
      rw [hh, h]
    · intro h
      rw [← hh, h, map_zero]
  exact (hy c hc).trans (hQ.trans (hU.trans hReal.symm))
