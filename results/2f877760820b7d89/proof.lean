import Mathlib.Data.Finset.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Fin
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Field.Basic

namespace K4CyclePolynomialCore

private lemma pow_sub_pow_eq_mul_sum {K : Type*} [CommRing K] (x y : K) (k : ℕ) :
    x ^ k - y ^ k = (x - y) * (Finset.range k).sum (fun r => y ^ (k - 1 - r) * x ^ r) := by
  induction k with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, mul_add]
    have hrew : ∀ r ∈ Finset.range m, y ^ (m - r) * x ^ r = y * (y ^ (m - 1 - r) * x ^ r) := by
      intro r hr
      have hrm : r < m := Finset.mem_range.mp hr
      have hexp : m - r = (m - 1 - r) + 1 := by omega
      rw [hexp, pow_succ', mul_assoc]
    simp only [Nat.add_sub_cancel]
    rw [Finset.sum_congr rfl hrew, ← Finset.mul_sum]
    have h1 : (x - y) * (y * (Finset.range m).sum (fun r => y ^ (m - 1 - r) * x ^ r)) =
        y * ((x - y) * (Finset.range m).sum (fun r => y ^ (m - 1 - r) * x ^ r)) := by
      rw [← mul_assoc, mul_comm (x - y) y, mul_assoc]
    rw [h1, ← ih]
    simp only [Nat.sub_self, pow_zero, one_mul, pow_succ, sub_mul, mul_sub]
    rw [mul_comm y (x ^ m), mul_comm x (x ^ m), mul_comm y (y ^ m), add_comm, sub_add_sub_cancel]

private lemma prod_erase_succ {K : Type*} [CommMonoid K] {d : ℕ}
    (i : Fin (d + 1)) (f : Fin (d + 2) → K) :
    (Finset.univ.erase i.succ).prod f =
      f 0 * (Finset.univ.erase i).prod (fun j : Fin (d + 1) => f j.succ) := by
  have h0 : (0 : Fin (d + 2)) ∈ Finset.univ.erase i.succ :=
    Finset.mem_erase.mpr ⟨(Fin.succ_ne_zero i).symm, Finset.mem_univ _⟩
  rw [← Finset.mul_prod_erase (Finset.univ.erase i.succ) f h0]
  congr 1
  refine (Finset.prod_bij (fun (j : Fin (d + 1)) _ => j.succ) ?_ ?_ ?_ ?_).symm
  · intro j hj
    have hji : j ≠ i := (Finset.mem_erase.mp hj).1
    refine Finset.mem_erase.mpr ⟨Fin.succ_ne_zero j, Finset.mem_erase.mpr ⟨?_, Finset.mem_univ _⟩⟩
    intro heq
    exact hji (Fin.succ_injective _ heq)
  · intro j1 _ j2 _ h
    exact Fin.succ_injective _ h
  · intro x hx
    have hx0 : x ≠ 0 := (Finset.mem_erase.mp hx).1
    have hxi : x ≠ i.succ := (Finset.mem_erase.mp (Finset.mem_erase.mp hx).2).1
    cases x using Fin.cases with
    | zero => exact absurd rfl hx0
    | succ j =>
      refine ⟨j, Finset.mem_erase.mpr ⟨?_, Finset.mem_univ _⟩, rfl⟩
      intro heq
      exact hxi (congrArg Fin.succ heq)
  · intro j _
    rfl

private lemma prod_erase_castSucc {K : Type*} [CommMonoid K] {d : ℕ}
    (i : Fin (d + 1)) (f : Fin (d + 2) → K) :
    (Finset.univ.erase i.castSucc).prod f =
      f (Fin.last (d + 1)) * (Finset.univ.erase i).prod (fun j : Fin (d + 1) => f j.castSucc) := by
  have hlast : Fin.last (d + 1) ∈ Finset.univ.erase i.castSucc := by
    refine Finset.mem_erase.mpr ⟨?_, Finset.mem_univ _⟩
    intro heq
    have hval := congrArg Fin.val heq
    simp only [Fin.val_last, Fin.val_castSucc] at hval
    omega
  rw [← Finset.mul_prod_erase (Finset.univ.erase i.castSucc) f hlast]
  congr 1
  refine (Finset.prod_bij (fun (j : Fin (d + 1)) _ => j.castSucc) ?_ ?_ ?_ ?_).symm
  · intro j hj
    have hji : j ≠ i := (Finset.mem_erase.mp hj).1
    refine Finset.mem_erase.mpr ⟨?_, Finset.mem_erase.mpr ⟨?_, Finset.mem_univ _⟩⟩
    · intro heq
      have hval := congrArg Fin.val heq
      simp only [Fin.val_castSucc, Fin.val_last] at hval
      omega
    · intro heq
      exact hji (Fin.castSucc_injective _ heq)
  · intro j1 _ j2 _ h
    exact Fin.castSucc_injective _ h
  · intro x hx
    have hxl : x ≠ Fin.last (d + 1) := (Finset.mem_erase.mp hx).1
    have hxi : x ≠ i.castSucc := (Finset.mem_erase.mp (Finset.mem_erase.mp hx).2).1
    cases x using Fin.lastCases with
    | last => exact absurd rfl hxl
    | cast j =>
      refine ⟨j, Finset.mem_erase.mpr ⟨?_, Finset.mem_univ _⟩, rfl⟩
      intro heq
      exact hxi (congrArg Fin.castSucc heq)
  · intro j _
    rfl

private lemma prod_erase_ne_zero {K : Type*} [Field K] {n : ℕ}
    (a : Fin n → K) (hinj : Function.Injective a) (i : Fin n) :
    (Finset.univ.erase i).prod (fun j => a i - a j) ≠ 0 := by
  refine Finset.prod_ne_zero_iff.mpr ?_
  intro j hj
  exact sub_ne_zero.mpr (fun heq => (Finset.mem_erase.mp hj).1 (hinj heq.symm))

lemma euler_lagrange_divided_diff {K : Type*} [Field K] :
    ∀ (d : ℕ) (a : Fin (d + 1) → K), Function.Injective a → ∀ k : ℕ, k ≤ d →
      Finset.univ.sum (fun i : Fin (d + 1) =>
        (a i) ^ k / (Finset.univ.erase i).prod (fun j => a i - a j)) =
        if k = d then 1 else 0 := by
  intro d
  induction d with
  | zero =>
    intro a _ k hk
    have hk0 : k = 0 := by omega
    subst hk0
    simp
  | succ d ih =>
    intro a hinj k hk
    let aL : Fin (d + 1) → K := fun i => a i.castSucc
    let aR : Fin (d + 1) → K := fun i => a i.succ
    have hinjL : Function.Injective aL := fun i j h => Fin.castSucc_injective _ (hinj h)
    have hinjR : Function.Injective aR := fun i j h => Fin.succ_injective _ (hinj h)
    have hzero : Finset.univ.sum (fun i : Fin (d + 2) =>
        (1 : K) / (Finset.univ.erase i).prod (fun j => a i - a j)) = 0 := by
      let c : K := a (Fin.last (d + 1)) - a 0
      have hc : c ≠ 0 := by
        refine sub_ne_zero.mpr (fun heq => ?_)
        have hval := congrArg Fin.val (hinj heq)
        simp at hval
      have hsumL := ih aL hinjL 0 (Nat.zero_le d)
      have hsumR := ih aR hinjR 0 (Nat.zero_le d)
      simp only [pow_zero] at hsumL hsumR
      have hdiff0 :
          Finset.univ.sum (fun i : Fin (d + 1) =>
            (1 : K) / (Finset.univ.erase i).prod (fun j => aR i - aR j)) -
          Finset.univ.sum (fun i : Fin (d + 1) =>
            (1 : K) / (Finset.univ.erase i).prod (fun j => aL i - aL j)) = 0 := by
        rw [hsumR, hsumL, sub_self]
      have hmul : c * Finset.univ.sum (fun i : Fin (d + 2) =>
            (1 : K) / (Finset.univ.erase i).prod (fun j => a i - a j)) =
          Finset.univ.sum (fun i : Fin (d + 1) =>
            (1 : K) / (Finset.univ.erase i).prod (fun j => aR i - aR j)) -
          Finset.univ.sum (fun i : Fin (d + 1) =>
            (1 : K) / (Finset.univ.erase i).prod (fun j => aL i - aL j)) := by
        rw [Finset.mul_sum, Fin.sum_univ_succ, Fin.sum_univ_castSucc]
        rw [Fin.sum_univ_castSucc (f := fun i : Fin (d + 1) =>
              (1 : K) / (Finset.univ.erase i).prod (fun j => aR i - aR j))]
        rw [Fin.sum_univ_succ (f := fun i : Fin (d + 1) =>
              (1 : K) / (Finset.univ.erase i).prod (fun j => aL i - aL j))]
        have h0term :
            c * (1 / (Finset.univ.erase (0 : Fin (d + 2))).prod (fun j => a 0 - a j)) =
            -(1 / (Finset.univ.erase (0 : Fin (d + 1))).prod (fun j => aL 0 - aL j)) := by
          have h0eq : (0 : Fin (d + 2)) = (0 : Fin (d + 1)).castSucc := rfl
          rw [h0eq, prod_erase_castSucc]
          have hneg : a (0 : Fin (d + 1)).castSucc - a (Fin.last (d + 1)) = -c := by
            simp only [c, h0eq]; rw [neg_sub]
          rw [hneg]
          have hPL : (Finset.univ.erase (0 : Fin (d + 1))).prod (fun j => aL 0 - aL j) ≠ 0 :=
            prod_erase_ne_zero aL hinjL 0
          change c * (1 / (-c * (Finset.univ.erase (0 : Fin (d + 1))).prod (fun j => aL 0 - aL j))) = _
          rw [mul_one_div, neg_mul, div_neg, div_mul_eq_div_div, div_self hc]
        have hlastterm :
            c * (1 / (Finset.univ.erase (Fin.last d).succ).prod (fun j => a (Fin.last d).succ - a j)) =
            1 / (Finset.univ.erase (Fin.last d)).prod (fun j => aR (Fin.last d) - aR j) := by
          rw [prod_erase_succ]
          have hls : (Fin.last d).succ = Fin.last (d + 1) := Fin.succ_last d
          change c * (1 / ((a (Fin.last d).succ - a 0) *
            (Finset.univ.erase (Fin.last d)).prod (fun j => aR (Fin.last d) - aR j))) = _
          rw [hls]
          change c * (1 / (c * (Finset.univ.erase (Fin.last d)).prod (fun j => aR (Fin.last d) - aR j))) = _
          rw [mul_one_div, div_mul_eq_div_div, div_self hc]
        have hmid :
            Finset.univ.sum (fun i : Fin d =>
              c * (1 / (Finset.univ.erase i.castSucc.succ).prod (fun j => a i.castSucc.succ - a j))) =
            Finset.univ.sum (fun i : Fin d =>
              (1 : K) / (Finset.univ.erase i.castSucc).prod (fun j => aR i.castSucc - aR j)) -
            Finset.univ.sum (fun i : Fin d =>
              (1 : K) / (Finset.univ.erase i.succ).prod (fun j => aL i.succ - aL j)) := by
          rw [← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl ?_
          intro i _
          have hsplit : c = (a i.castSucc.succ - a 0) - (a i.castSucc.succ - a (Fin.last (d + 1))) := by
            simp only [c, sub_sub_sub_cancel_left]
          have hPR : (Finset.univ.erase i.castSucc.succ).prod (fun j => a i.castSucc.succ - a j) =
              (a i.castSucc.succ - a 0) *
              (Finset.univ.erase i.castSucc).prod (fun j => aR i.castSucc - aR j) :=
            prod_erase_succ i.castSucc (fun j => a i.castSucc.succ - a j)
          have hPL : (Finset.univ.erase i.castSucc.succ).prod (fun j => a i.castSucc.succ - a j) =
              (a i.castSucc.succ - a (Fin.last (d + 1))) *
              (Finset.univ.erase i.succ).prod (fun j => aL i.succ - aL j) := by
            have heq : i.castSucc.succ = i.succ.castSucc := (Fin.succ_castSucc i).symm
            rw [heq]
            exact prod_erase_castSucc i.succ (fun j => a i.succ.castSucc - a j)
          have hnz1 : a i.castSucc.succ - a 0 ≠ 0 :=
            sub_ne_zero.mpr (fun h => Fin.succ_ne_zero i.castSucc (hinj h))
          have hnz2 : a i.castSucc.succ - a (Fin.last (d + 1)) ≠ 0 := by
            refine sub_ne_zero.mpr (fun h => ?_)
            have hval := congrArg Fin.val (hinj h)
            simp only [Fin.val_succ, Fin.val_castSucc, Fin.val_last] at hval
            omega
          rw [mul_one_div, hsplit, sub_div]
          rw [hPR]
          conv_lhs =>
            arg 2
            rw [← hPR, hPL]
          rw [div_mul_eq_div_div, div_self hnz1, div_mul_eq_div_div, div_self hnz2]
        rw [h0term, hlastterm, hmid]
        simp only [sub_eq_add_neg, neg_add, add_assoc, add_left_comm, add_comm]
      rw [hdiff0] at hmul
      exact (mul_eq_zero.mp hmul).resolve_left hc
    cases k with
    | zero =>
      simp only [pow_zero, Nat.zero_ne_add_one, ↓reduceIte]
      exact hzero
    | succ m =>
      have hsub : Finset.univ.sum (fun i : Fin (d + 2) =>
            (a i) ^ (m + 1) / (Finset.univ.erase i).prod (fun j => a i - a j)) =
          Finset.univ.sum (fun i : Fin (d + 2) =>
            ((a i) ^ (m + 1) - (a 0) ^ (m + 1)) /
              (Finset.univ.erase i).prod (fun j => a i - a j)) := by
        have hzero_scaled :
            Finset.univ.sum (fun i : Fin (d + 2) =>
              (a 0) ^ (m + 1) / (Finset.univ.erase i).prod (fun j => a i - a j)) = 0 := by
          have hrew : ∀ i ∈ (Finset.univ : Finset (Fin (d + 2))),
              (a 0) ^ (m + 1) / (Finset.univ.erase i).prod (fun j => a i - a j) =
              (a 0) ^ (m + 1) * (1 / (Finset.univ.erase i).prod (fun j => a i - a j)) := by
            intro i _; rw [mul_one_div]
          rw [Finset.sum_congr rfl hrew, ← Finset.mul_sum, hzero, mul_zero]
        have hdiff : ∀ i ∈ (Finset.univ : Finset (Fin (d + 2))),
            ((a i) ^ (m + 1) - (a 0) ^ (m + 1)) /
              (Finset.univ.erase i).prod (fun j => a i - a j) =
            (a i) ^ (m + 1) / (Finset.univ.erase i).prod (fun j => a i - a j) -
            (a 0) ^ (m + 1) / (Finset.univ.erase i).prod (fun j => a i - a j) := by
          intro i _; exact sub_div _ _ _
        rw [Finset.sum_congr rfl hdiff, Finset.sum_sub_distrib, hzero_scaled, sub_zero]
      rw [hsub, Fin.sum_univ_succ]
      simp only [sub_self, zero_div, zero_add]
      have hterm : ∀ i ∈ (Finset.univ : Finset (Fin (d + 1))),
          ((a i.succ) ^ (m + 1) - (a 0) ^ (m + 1)) /
            (Finset.univ.erase i.succ).prod (fun j => a i.succ - a j) =
          (Finset.range (m + 1)).sum (fun r =>
            (a 0) ^ (m - r) *
              ((aR i) ^ r / (Finset.univ.erase i).prod (fun j => aR i - aR j))) := by
        intro i _
        rw [pow_sub_pow_eq_mul_sum, prod_erase_succ]
        have hnz : a i.succ - a 0 ≠ 0 :=
          sub_ne_zero.mpr (fun h => Fin.succ_ne_zero i (hinj h))
        change ((a i.succ - a 0) * (Finset.range (m + 1)).sum (fun r => (a 0) ^ (m - r) * (aR i) ^ r)) /
            ((a i.succ - a 0) * (Finset.univ.erase i).prod (fun j => aR i - aR j)) = _
        rw [mul_div_mul_left _ _ hnz, div_eq_mul_inv, Finset.sum_mul]
        refine Finset.sum_congr rfl ?_
        intro r _
        rw [← div_eq_mul_inv, mul_div_assoc]
      rw [Finset.sum_congr rfl hterm, Finset.sum_comm]
      have hinner : ∀ r ∈ Finset.range (m + 1),
          Finset.univ.sum (fun i : Fin (d + 1) =>
            (a 0) ^ (m - r) * ((aR i) ^ r / (Finset.univ.erase i).prod (fun j => aR i - aR j))) =
          if r = d then 1 else 0 := by
        intro r hr
        have hrm : r ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
        have hrd : r ≤ d := by omega
        rw [← Finset.mul_sum, ih aR hinjR r hrd]
        by_cases hreq : r = d
        · subst hreq
          have hmd : m = r := by omega
          subst hmd
          simp
        · simp [hreq]
      rw [Finset.sum_congr rfl hinner]
      by_cases hmd : m = d
      · subst hmd
        rw [Finset.sum_eq_single m]
        · simp
        · intro r _ hrm; simp [hrm]
        · intro hnot; exfalso; exact hnot (Finset.mem_range.mpr (Nat.lt_succ_self m))
      · have hlt : m < d := by omega
        have hzero_sum : (Finset.range (m + 1)).sum (fun r => if r = d then (1 : K) else 0) = 0 := by
          refine Finset.sum_eq_zero ?_
          intro r hr
          have hrm : r < m + 1 := Finset.mem_range.mp hr
          have hrd : r ≠ d := by omega
          simp [hrd]
        rw [hzero_sum]
        have hne : m + 1 ≠ d + 1 := by omega
        rw [if_neg hne]

private lemma comb_null_7_monomial {K : Type*} [Field K]
    (d0 d1 d2 d3 d4 d5 d6 : ℕ)
    (A0 : Fin (d0 + 1) → K) (A1 : Fin (d1 + 1) → K) (A2 : Fin (d2 + 1) → K)
    (A3 : Fin (d3 + 1) → K) (A4 : Fin (d4 + 1) → K) (A5 : Fin (d5 + 1) → K)
    (A6 : Fin (d6 + 1) → K)
    (h0 : Function.Injective A0) (h1 : Function.Injective A1) (h2 : Function.Injective A2)
    (h3 : Function.Injective A3) (h4 : Function.Injective A4) (h5 : Function.Injective A5)
    (h6 : Function.Injective A6)
    (c : K) (e0 e1 e2 e3 e4 e5 e6 : ℕ)
    (hdeg : e0 + e1 + e2 + e3 + e4 + e5 + e6 ≤ d0 + d1 + d2 + d3 + d4 + d5 + d6) :
    let w := fun {d : ℕ} (A : Fin (d + 1) → K) (i : Fin (d + 1)) =>
      (1 : K) / (Finset.univ.erase i).prod (fun j => A i - A j)
    Finset.univ.sum (fun i0 : Fin (d0 + 1) =>
      Finset.univ.sum (fun i1 : Fin (d1 + 1) =>
        Finset.univ.sum (fun i2 : Fin (d2 + 1) =>
          Finset.univ.sum (fun i3 : Fin (d3 + 1) =>
            Finset.univ.sum (fun i4 : Fin (d4 + 1) =>
              Finset.univ.sum (fun i5 : Fin (d5 + 1) =>
                Finset.univ.sum (fun i6 : Fin (d6 + 1) =>
                  w A0 i0 * w A1 i1 * w A2 i2 * w A3 i3 * w A4 i4 * w A5 i5 * w A6 i6 *
                    (c * (A0 i0) ^ e0 * (A1 i1) ^ e1 * (A2 i2) ^ e2 * (A3 i3) ^ e3 *
                      (A4 i4) ^ e4 * (A5 i5) ^ e5 * (A6 i6) ^ e6)))))))) =
    if (e0, e1, e2, e3, e4, e5, e6) = (d0, d1, d2, d3, d4, d5, d6) then c else 0 := by
  intro w
  let S := fun {d : ℕ} (A : Fin (d + 1) → K) (e : ℕ) =>
    Finset.univ.sum (fun i : Fin (d + 1) =>
      (A i) ^ e / (Finset.univ.erase i).prod (fun j => A i - A j))
  have hfact :
      Finset.univ.sum (fun i0 : Fin (d0 + 1) =>
        Finset.univ.sum (fun i1 : Fin (d1 + 1) =>
          Finset.univ.sum (fun i2 : Fin (d2 + 1) =>
            Finset.univ.sum (fun i3 : Fin (d3 + 1) =>
              Finset.univ.sum (fun i4 : Fin (d4 + 1) =>
                Finset.univ.sum (fun i5 : Fin (d5 + 1) =>
                  Finset.univ.sum (fun i6 : Fin (d6 + 1) =>
                    w A0 i0 * w A1 i1 * w A2 i2 * w A3 i3 * w A4 i4 * w A5 i5 * w A6 i6 *
                      (c * (A0 i0) ^ e0 * (A1 i1) ^ e1 * (A2 i2) ^ e2 * (A3 i3) ^ e3 *
                        (A4 i4) ^ e4 * (A5 i5) ^ e5 * (A6 i6) ^ e6)))))))) =
      c * S A0 e0 * S A1 e1 * S A2 e2 * S A3 e3 * S A4 e4 * S A5 e5 * S A6 e6 := by
    have hstep : ∀ (i0 : Fin (d0 + 1)) (i1 : Fin (d1 + 1)) (i2 : Fin (d2 + 1))
        (i3 : Fin (d3 + 1)) (i4 : Fin (d4 + 1)) (i5 : Fin (d5 + 1)) (i6 : Fin (d6 + 1)),
        w A0 i0 * w A1 i1 * w A2 i2 * w A3 i3 * w A4 i4 * w A5 i5 * w A6 i6 *
          (c * (A0 i0) ^ e0 * (A1 i1) ^ e1 * (A2 i2) ^ e2 * (A3 i3) ^ e3 *
            (A4 i4) ^ e4 * (A5 i5) ^ e5 * (A6 i6) ^ e6) =
        (c * ((A0 i0) ^ e0 / (Finset.univ.erase i0).prod (fun j => A0 i0 - A0 j)) *
          ((A1 i1) ^ e1 / (Finset.univ.erase i1).prod (fun j => A1 i1 - A1 j)) *
          ((A2 i2) ^ e2 / (Finset.univ.erase i2).prod (fun j => A2 i2 - A2 j)) *
          ((A3 i3) ^ e3 / (Finset.univ.erase i3).prod (fun j => A3 i3 - A3 j)) *
          ((A4 i4) ^ e4 / (Finset.univ.erase i4).prod (fun j => A4 i4 - A4 j)) *
          ((A5 i5) ^ e5 / (Finset.univ.erase i5).prod (fun j => A5 i5 - A5 j))) *
          ((A6 i6) ^ e6 / (Finset.univ.erase i6).prod (fun j => A6 i6 - A6 j)) := by
      intro i0 i1 i2 i3 i4 i5 i6
      simp only [w, div_eq_mul_inv, one_mul]
      ac_rfl
    simp_rw [hstep]
    simp_rw [← Finset.mul_sum]
    simp_rw [← Finset.sum_mul]
    simp_rw [← Finset.mul_sum]
    simp_rw [← Finset.sum_mul]
    simp_rw [← Finset.mul_sum]
    simp_rw [← Finset.sum_mul]
    simp_rw [← Finset.mul_sum]
    simp_rw [← Finset.sum_mul]
    simp_rw [← Finset.mul_sum]
    simp_rw [← Finset.sum_mul]
    simp_rw [← Finset.mul_sum]
    simp_rw [← Finset.sum_mul]
    simp_rw [← Finset.mul_sum]
    simp only [S]
  rw [hfact]
  by_cases heq : (e0, e1, e2, e3, e4, e5, e6) = (d0, d1, d2, d3, d4, d5, d6)
  · simp only [heq, ↓reduceIte]
    have h0e : e0 = d0 := by cases heq; rfl
    have h1e : e1 = d1 := by cases heq; rfl
    have h2e : e2 = d2 := by cases heq; rfl
    have h3e : e3 = d3 := by cases heq; rfl
    have h4e : e4 = d4 := by cases heq; rfl
    have h5e : e5 = d5 := by cases heq; rfl
    have h6e : e6 = d6 := by cases heq; rfl
    subst h0e h1e h2e h3e h4e h5e h6e
    simp only [S, euler_lagrange_divided_diff _ _ h0 _ (le_refl _),
      euler_lagrange_divided_diff _ _ h1 _ (le_refl _),
      euler_lagrange_divided_diff _ _ h2 _ (le_refl _),
      euler_lagrange_divided_diff _ _ h3 _ (le_refl _),
      euler_lagrange_divided_diff _ _ h4 _ (le_refl _),
      euler_lagrange_divided_diff _ _ h5 _ (le_refl _),
      euler_lagrange_divided_diff _ _ h6 _ (le_refl _), ↓reduceIte, mul_one]
  · simp only [heq, ↓reduceIte]
    have hlt : e0 < d0 ∨ e1 < d1 ∨ e2 < d2 ∨ e3 < d3 ∨ e4 < d4 ∨ e5 < d5 ∨ e6 < d6 := by
      by_cases h0l : e0 < d0
      · exact Or.inl h0l
      by_cases h1l : e1 < d1
      · exact Or.inr (Or.inl h1l)
      by_cases h2l : e2 < d2
      · exact Or.inr (Or.inr (Or.inl h2l))
      by_cases h3l : e3 < d3
      · exact Or.inr (Or.inr (Or.inr (Or.inl h3l)))
      by_cases h4l : e4 < d4
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h4l))))
      by_cases h5l : e5 < d5
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h5l)))))
      by_cases h6l : e6 < d6
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h6l)))))
      exfalso
      apply heq
      have h0e : e0 = d0 := by omega
      have h1e : e1 = d1 := by omega
      have h2e : e2 = d2 := by omega
      have h3e : e3 = d3 := by omega
      have h4e : e4 = d4 := by omega
      have h5e : e5 = d5 := by omega
      have h6e : e6 = d6 := by omega
      subst h0e h1e h2e h3e h4e h5e h6e
      rfl
    rcases hlt with hlt | hlt | hlt | hlt | hlt | hlt | hlt
    · have hz : S A0 e0 = 0 := by
        simpa [S, Nat.ne_of_lt hlt] using euler_lagrange_divided_diff d0 A0 h0 e0 (le_of_lt hlt)
      simp [hz]
    · have hz : S A1 e1 = 0 := by
        simpa [S, Nat.ne_of_lt hlt] using euler_lagrange_divided_diff d1 A1 h1 e1 (le_of_lt hlt)
      simp [hz]
    · have hz : S A2 e2 = 0 := by
        simpa [S, Nat.ne_of_lt hlt] using euler_lagrange_divided_diff d2 A2 h2 e2 (le_of_lt hlt)
      simp [hz]
    · have hz : S A3 e3 = 0 := by
        simpa [S, Nat.ne_of_lt hlt] using euler_lagrange_divided_diff d3 A3 h3 e3 (le_of_lt hlt)
      simp [hz]
    · have hz : S A4 e4 = 0 := by
        simpa [S, Nat.ne_of_lt hlt] using euler_lagrange_divided_diff d4 A4 h4 e4 (le_of_lt hlt)
      simp [hz]
    · have hz : S A5 e5 = 0 := by
        simpa [S, Nat.ne_of_lt hlt] using euler_lagrange_divided_diff d5 A5 h5 e5 (le_of_lt hlt)
      simp [hz]
    · have hz : S A6 e6 = 0 := by
        simpa [S, Nat.ne_of_lt hlt] using euler_lagrange_divided_diff d6 A6 h6 e6 (le_of_lt hlt)
      simp [hz]

lemma comb_nullstellensatz_7 {K : Type*} [Field K]
    (d0 d1 d2 d3 d4 d5 d6 : ℕ)
    (A0 : Fin (d0 + 1) → K) (A1 : Fin (d1 + 1) → K) (A2 : Fin (d2 + 1) → K)
    (A3 : Fin (d3 + 1) → K) (A4 : Fin (d4 + 1) → K) (A5 : Fin (d5 + 1) → K)
    (A6 : Fin (d6 + 1) → K)
    (h0 : Function.Injective A0) (h1 : Function.Injective A1) (h2 : Function.Injective A2)
    (h3 : Function.Injective A3) (h4 : Function.Injective A4) (h5 : Function.Injective A5)
    (h6 : Function.Injective A6)
    (terms : List (K × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ))
    (hdeg : ∀ t ∈ terms,
      t.2.1 + t.2.2.1 + t.2.2.2.1 + t.2.2.2.2.1 + t.2.2.2.2.2.1 + t.2.2.2.2.2.2.1 + t.2.2.2.2.2.2.2 ≤
      d0 + d1 + d2 + d3 + d4 + d5 + d6)
    (hcoeff : (terms.map (fun t =>
      if t.2 = (d0, d1, d2, d3, d4, d5, d6) then t.1 else 0)).sum ≠ 0) :
    ∃ (i0 : Fin (d0 + 1)) (i1 : Fin (d1 + 1)) (i2 : Fin (d2 + 1))
      (i3 : Fin (d3 + 1)) (i4 : Fin (d4 + 1)) (i5 : Fin (d5 + 1))
      (i6 : Fin (d6 + 1)),
      (terms.map (fun t =>
        t.1 * (A0 i0) ^ t.2.1 * (A1 i1) ^ t.2.2.1 * (A2 i2) ^ t.2.2.2.1 *
          (A3 i3) ^ t.2.2.2.2.1 * (A4 i4) ^ t.2.2.2.2.2.1 *
          (A5 i5) ^ t.2.2.2.2.2.2.1 * (A6 i6) ^ t.2.2.2.2.2.2.2)).sum ≠ 0 := by
  let w := fun {d : ℕ} (A : Fin (d + 1) → K) (i : Fin (d + 1)) =>
    (1 : K) / (Finset.univ.erase i).prod (fun j => A i - A j)
  have hsum :
      Finset.univ.sum (fun i0 : Fin (d0 + 1) =>
        Finset.univ.sum (fun i1 : Fin (d1 + 1) =>
          Finset.univ.sum (fun i2 : Fin (d2 + 1) =>
            Finset.univ.sum (fun i3 : Fin (d3 + 1) =>
              Finset.univ.sum (fun i4 : Fin (d4 + 1) =>
                Finset.univ.sum (fun i5 : Fin (d5 + 1) =>
                  Finset.univ.sum (fun i6 : Fin (d6 + 1) =>
                    w A0 i0 * w A1 i1 * w A2 i2 * w A3 i3 * w A4 i4 * w A5 i5 * w A6 i6 *
                      (terms.map (fun t =>
                        t.1 * (A0 i0) ^ t.2.1 * (A1 i1) ^ t.2.2.1 * (A2 i2) ^ t.2.2.2.1 *
                          (A3 i3) ^ t.2.2.2.2.1 * (A4 i4) ^ t.2.2.2.2.2.1 *
                          (A5 i5) ^ t.2.2.2.2.2.2.1 * (A6 i6) ^ t.2.2.2.2.2.2.2)).sum))))))) =
      (terms.map (fun t =>
        if t.2 = (d0, d1, d2, d3, d4, d5, d6) then t.1 else 0)).sum := by
    clear hcoeff
    induction terms with
    | nil => simp
    | cons hd tl ih =>
      simp only [List.map_cons, List.sum_cons, mul_add, Finset.sum_add_distrib]
      have hhd := comb_null_7_monomial d0 d1 d2 d3 d4 d5 d6 A0 A1 A2 A3 A4 A5 A6
        h0 h1 h2 h3 h4 h5 h6 hd.1 hd.2.1 hd.2.2.1 hd.2.2.2.1 hd.2.2.2.2.1 hd.2.2.2.2.2.1
        hd.2.2.2.2.2.2.1 hd.2.2.2.2.2.2.2 (hdeg hd List.mem_cons_self)
      have htl := ih (fun t ht => hdeg t (List.mem_cons_of_mem _ ht))
      rw [htl]
      exact congrArg (· + _) hhd
  refine Classical.byContradiction fun hvanish => ?_
  have hall : ∀ i0 i1 i2 i3 i4 i5 i6,
      (terms.map (fun t =>
        t.1 * (A0 i0) ^ t.2.1 * (A1 i1) ^ t.2.2.1 * (A2 i2) ^ t.2.2.2.1 *
          (A3 i3) ^ t.2.2.2.2.1 * (A4 i4) ^ t.2.2.2.2.2.1 *
          (A5 i5) ^ t.2.2.2.2.2.2.1 * (A6 i6) ^ t.2.2.2.2.2.2.2)).sum = 0 := by
    intro i0 i1 i2 i3 i4 i5 i6
    exact Classical.byContradiction fun hne => hvanish ⟨i0, i1, i2, i3, i4, i5, i6, hne⟩
  simp_rw [hall, mul_zero, Finset.sum_const_zero] at hsum
  exact hcoeff hsum.symm

private def qValPoly (x0 x1 x2 x3 x4 x5 : ℤ) : ℤ :=
  (fun c0 c1 c2 c3 c4 c5 c6 =>
    (fun p s0 s1 s2 s3 s4 s5 s6 =>
      if p == 0 then 0
      else -(p * (s0 * s1 * s2 * s3 + s0 * s1 * s2 * s4 + s0 * s1 * s2 * s5 + s0 * s1 * s2 * s6 +
        s0 * s1 * s3 * s4 + s0 * s1 * s3 * s5 + s0 * s1 * s3 * s6 + s0 * s1 * s4 * s5 +
        s0 * s1 * s4 * s6 + s0 * s1 * s5 * s6 + s0 * s2 * s3 * s4 + s0 * s2 * s3 * s5 +
        s0 * s2 * s3 * s6 + s0 * s2 * s4 * s5 + s0 * s2 * s4 * s6 + s0 * s2 * s5 * s6 +
        s0 * s3 * s4 * s5 + s0 * s3 * s4 * s6 + s0 * s3 * s5 * s6 + s0 * s4 * s5 * s6 +
        s1 * s2 * s3 * s4 + s1 * s2 * s3 * s5 + s1 * s2 * s3 * s6 + s1 * s2 * s4 * s5 +
        s1 * s2 * s4 * s6 + s1 * s2 * s5 * s6 + s1 * s3 * s4 * s5 + s1 * s3 * s4 * s6 +
        s1 * s3 * s5 * s6 + s1 * s4 * s5 * s6 + s2 * s3 * s4 * s5 + s2 * s3 * s4 * s6 +
        s2 * s3 * s5 * s6 + s2 * s4 * s5 * s6 + s3 * s4 * s5 * s6)))
      (c0 * c1 * c2 * c3 * c4 * c5 * c6)
      (c0 * c0) (c1 * c1) (c2 * c2) (c3 * c3) (c4 * c4) (c5 * c5) (c6 * c6))
    (x0 + x3 - x1) (x0 + x4 - x2) (x1 + x5 - x2) (x3 + x5 - x4)
    (x0 + x3 + x5 - x2) (x0 + x4 - x5 - x1) (x1 - x3 + x4 - x2)

private def sliceSum4 (x0 k0 x1 k1 x2 k2 x3 k3 : ℤ) (init : ℤ) : ℤ :=
  ([(0, -1), (1, 3), (2, -3), (3, 1)] : List (ℤ × ℤ)).foldl (fun a4 p4 =>
    ([(0, -1), (1, 3), (2, -3), (3, 1)] : List (ℤ × ℤ)).foldl (fun a5 p5 =>
      a5 + k0 * k1 * k2 * k3 * p4.2 * p5.2 * qValPoly x0 x1 x2 x3 p4.1 p5.1) a4) init

private def sliceSum3 (x0 k0 x1 k1 x2 k2 : ℤ) (init : ℤ) : ℤ :=
  ([(0, -1), (1, 3), (2, -3), (3, 1)] : List (ℤ × ℤ)).foldl (fun a3 p3 =>
    sliceSum4 x0 k0 x1 k1 x2 k2 p3.1 p3.2 a3) init

private def sliceSum2 (x0 k0 x1 k1 : ℤ) (init : ℤ) : ℤ :=
  ([(0, 1), (1, -2), (2, 1)] : List (ℤ × ℤ)).foldl (fun a2 p2 =>
    sliceSum3 x0 k0 x1 k1 p2.1 p2.2 a2) init

private def sliceSum1 (x0 k0 : ℤ) (init : ℤ) : ℤ :=
  ([(0, 1), (1, -2), (2, 1)] : List (ℤ × ℤ)).foldl (fun a1 p1 =>
    sliceSum2 x0 k0 p1.1 p1.2 a1) init

private lemma h_s_0 : sliceSum4 0 1 0 1 0 1 0 (-1) 0 = 0 := by decide
private lemma h_s_1 : sliceSum4 0 1 0 1 0 1 1 3 0 = (-2936088) := by decide
private lemma h_s_2 : sliceSum4 0 1 0 1 0 1 2 (-3) (-2936088) = 120042648 := by decide
private lemma h_s_3 : sliceSum4 0 1 0 1 0 1 3 1 120042648 = (-572158080) := by decide
private lemma h_s_4 : sliceSum4 0 1 0 1 1 (-2) 0 (-1) (-572158080) = (-572158080) := by decide
private lemma h_s_5 : sliceSum4 0 1 0 1 1 (-2) 1 3 (-572158080) = (-550353744) := by decide
private lemma h_s_6 : sliceSum4 0 1 0 1 1 (-2) 2 (-3) (-550353744) = (-1154145456) := by decide
private lemma h_s_7 : sliceSum4 0 1 0 1 1 (-2) 3 1 (-1154145456) = 1284232320 := by decide
private lemma h_s_8 : sliceSum4 0 1 0 1 2 1 0 (-1) 1284232320 = 1284232320 := by decide
private lemma h_s_9 : sliceSum4 0 1 0 1 2 1 1 3 1284232320 = 1273330152 := by decide
private lemma h_s_10 : sliceSum4 0 1 0 1 2 1 2 (-3) 1273330152 = 1575226008 := by decide
private lemma h_s_11 : sliceSum4 0 1 0 1 2 1 3 1 1575226008 = 356037120 := by decide
private lemma h_s_12 : sliceSum4 0 1 1 (-2) 0 1 0 (-1) 356037120 = 354814992 := by decide
private lemma h_s_13 : sliceSum4 0 1 1 (-2) 0 1 1 3 354814992 = 354814992 := by decide
private lemma h_s_14 : sliceSum4 0 1 1 (-2) 0 1 2 (-3) 354814992 = 192800736 := by decide
private lemma h_s_15 : sliceSum4 0 1 1 (-2) 0 1 3 1 192800736 = 1271842560 := by decide
private lemma h_s_16 : sliceSum4 0 1 1 (-2) 1 (-2) 0 (-1) 1271842560 = 1271107296 := by decide
private lemma h_s_17 : sliceSum4 0 1 1 (-2) 1 (-2) 1 3 1271107296 = 1271107296 := by decide
private lemma h_s_18 : sliceSum4 0 1 1 (-2) 1 (-2) 2 (-3) 1271107296 = 2095495488 := by decide
private lemma h_s_19 : sliceSum4 0 1 1 (-2) 1 (-2) 3 1 2095495488 = (-2440938240) := by decide
private lemma h_s_20 : sliceSum4 0 1 1 (-2) 2 1 0 (-1) (-2440938240) = (-2440040688) := by decide
private lemma h_s_21 : sliceSum4 0 1 1 (-2) 2 1 1 3 (-2440040688) = (-2440040688) := by decide
private lemma h_s_22 : sliceSum4 0 1 1 (-2) 2 1 2 (-3) (-2440040688) = (-2985394464) := by decide
private lemma h_s_23 : sliceSum4 0 1 1 (-2) 2 1 3 1 (-2985394464) = (-258577920) := by decide
private lemma h_s_24 : sliceSum4 0 1 2 1 0 1 0 (-1) (-258577920) = (-243808272) := by decide
private lemma h_s_25 : sliceSum4 0 1 2 1 0 1 1 3 (-243808272) = (-189343224) := by decide
private lemma h_s_26 : sliceSum4 0 1 2 1 0 1 2 (-3) (-189343224) = (-189343224) := by decide
private lemma h_s_27 : sliceSum4 0 1 2 1 0 1 3 1 (-189343224) = (-498130560) := by decide
private lemma h_s_28 : sliceSum4 0 1 2 1 1 (-2) 0 (-1) (-498130560) = (-506426976) := by decide
private lemma h_s_29 : sliceSum4 0 1 2 1 1 (-2) 1 3 (-506426976) = (-548932752) := by decide
private lemma h_s_30 : sliceSum4 0 1 2 1 1 (-2) 2 (-3) (-548932752) = (-548932752) := by decide
private lemma h_s_31 : sliceSum4 0 1 2 1 1 (-2) 3 1 (-548932752) = 793411200 := by decide
private lemma h_s_32 : sliceSum4 0 1 2 1 2 1 0 (-1) 793411200 = 792248688 := by decide
private lemma h_s_33 : sliceSum4 0 1 2 1 2 1 1 3 792248688 = 834220296 := by decide
private lemma h_s_34 : sliceSum4 0 1 2 1 2 1 2 (-3) 834220296 = 834220296 := by decide
private lemma h_s_35 : sliceSum4 0 1 2 1 2 1 3 1 834220296 = (-134784000) := by decide
private lemma h_s_36 : sliceSum4 1 (-2) 0 1 0 1 0 (-1) (-134784000) = (-133561872) := by decide
private lemma h_s_37 : sliceSum4 1 (-2) 0 1 0 1 1 3 (-133561872) = (-174383280) := by decide
private lemma h_s_38 : sliceSum4 1 (-2) 0 1 0 1 2 (-3) (-174383280) = 341122752 := by decide
private lemma h_s_39 : sliceSum4 1 (-2) 0 1 0 1 3 1 341122752 = (-551473920) := by decide
private lemma h_s_40 : sliceSum4 1 (-2) 0 1 1 (-2) 0 (-1) (-551473920) = (-550738656) := by decide
private lemma h_s_41 : sliceSum4 1 (-2) 0 1 1 (-2) 1 3 (-550738656) = (-564688800) := by decide
private lemma h_s_42 : sliceSum4 1 (-2) 0 1 1 (-2) 2 (-3) (-564688800) = (-61029504) := by decide
private lemma h_s_43 : sliceSum4 1 (-2) 0 1 1 (-2) 3 1 (-61029504) = (-2383084800) := by decide
private lemma h_s_44 : sliceSum4 1 (-2) 0 1 2 1 0 (-1) (-2383084800) = (-2383982352) := by decide
private lemma h_s_45 : sliceSum4 1 (-2) 0 1 2 1 1 3 (-2383982352) = (-2361075120) := by decide
private lemma h_s_46 : sliceSum4 1 (-2) 0 1 2 1 2 (-3) (-2361075120) = (-2837579328) := by decide
private lemma h_s_47 : sliceSum4 1 (-2) 0 1 2 1 3 1 (-2837579328) = (-1091543040) := by decide
private lemma h_s_48 : sliceSum4 1 (-2) 1 (-2) 0 1 0 (-1) (-1091543040) = (-1091543040) := by decide
private lemma h_s_49 : sliceSum4 1 (-2) 1 (-2) 0 1 1 3 (-1091543040) = (-1039558752) := by decide
private lemma h_s_50 : sliceSum4 1 (-2) 1 (-2) 0 1 2 (-3) (-1039558752) = (-1680382368) := by decide
private lemma h_s_51 : sliceSum4 1 (-2) 1 (-2) 0 1 3 1 (-1680382368) = (-258163200) := by decide
private lemma h_s_52 : sliceSum4 1 (-2) 1 (-2) 1 (-2) 0 (-1) (-258163200) = (-258163200) := by decide
private lemma h_s_53 : sliceSum4 1 (-2) 1 (-2) 1 (-2) 1 3 (-258163200) = (-234674496) := by decide
private lemma h_s_54 : sliceSum4 1 (-2) 1 (-2) 1 (-2) 2 (-3) (-234674496) = (-1218504384) := by decide
private lemma h_s_55 : sliceSum4 1 (-2) 1 (-2) 1 (-2) 3 1 (-1218504384) = 4319101440 := by decide
private lemma h_s_56 : sliceSum4 1 (-2) 1 (-2) 2 1 0 (-1) 4319101440 = 4319101440 := by decide
private lemma h_s_57 : sliceSum4 1 (-2) 1 (-2) 2 1 1 3 4319101440 = 4275492768 := by decide
private lemma h_s_58 : sliceSum4 1 (-2) 1 (-2) 2 1 2 (-3) 4275492768 = 5483076192 := by decide
private lemma h_s_59 : sliceSum4 1 (-2) 1 (-2) 2 1 3 1 5483076192 = 606320640 := by decide
private lemma h_s_60 : sliceSum4 1 (-2) 2 1 0 1 0 (-1) 606320640 = 552682512 := by decide
private lemma h_s_61 : sliceSum4 1 (-2) 2 1 0 1 1 3 552682512 = 552682512 := by decide
private lemma h_s_62 : sliceSum4 1 (-2) 2 1 0 1 2 (-3) 552682512 = 328633056 := by decide
private lemma h_s_63 : sliceSum4 1 (-2) 2 1 0 1 3 1 328633056 = 172212480 := by decide
private lemma h_s_64 : sliceSum4 1 (-2) 2 1 1 (-2) 0 (-1) 172212480 = 174656736 := by decide
private lemma h_s_65 : sliceSum4 1 (-2) 2 1 1 (-2) 1 3 174656736 = 174656736 := by decide
private lemma h_s_66 : sliceSum4 1 (-2) 2 1 1 (-2) 2 (-3) 174656736 = 498685248 := by decide
private lemma h_s_67 : sliceSum4 1 (-2) 2 1 1 (-2) 3 1 498685248 = (-1659398400) := by decide
private lemma h_s_68 : sliceSum4 1 (-2) 2 1 2 1 0 (-1) (-1659398400) = (-1659030768) := by decide
private lemma h_s_69 : sliceSum4 1 (-2) 2 1 2 1 1 3 (-1659030768) = (-1659030768) := by decide
private lemma h_s_70 : sliceSum4 1 (-2) 2 1 2 1 2 (-3) (-1659030768) = (-2071224864) := by decide
private lemma h_s_71 : sliceSum4 1 (-2) 2 1 2 1 3 1 (-2071224864) = 196992000 := by decide
private lemma h_s_72 : sliceSum4 2 1 0 1 0 1 0 (-1) 196992000 = 182222352 := by decide
private lemma h_s_73 : sliceSum4 2 1 0 1 0 1 1 3 182222352 = 243864648 := by decide
private lemma h_s_74 : sliceSum4 2 1 0 1 0 1 2 (-3) 243864648 = (-503121240) := by decide
private lemma h_s_75 : sliceSum4 2 1 0 1 0 1 3 1 (-503121240) = 1653851520 := by decide
private lemma h_s_76 : sliceSum4 2 1 0 1 1 (-2) 0 (-1) 1653851520 = 1662147936 := by decide
private lemma h_s_77 : sliceSum4 2 1 0 1 1 (-2) 1 3 1662147936 = 1592154864 := by decide
private lemma h_s_78 : sliceSum4 2 1 0 1 1 (-2) 2 (-3) 1592154864 = 1953388080 := by decide
private lemma h_s_79 : sliceSum4 2 1 0 1 1 (-2) 3 1 1953388080 = 1219743360 := by decide
private lemma h_s_80 : sliceSum4 2 1 0 1 2 1 0 (-1) 1219743360 = 1220905872 := by decide
private lemma h_s_81 : sliceSum4 2 1 0 1 2 1 1 3 1220905872 = 1219251528 := by decide
private lemma h_s_82 : sliceSum4 2 1 0 1 2 1 2 (-3) 1219251528 = 1321819560 := by decide
private lemma h_s_83 : sliceSum4 2 1 0 1 2 1 3 1 1321819560 = 980190720 := by decide
private lemma h_s_84 : sliceSum4 2 1 1 (-2) 0 1 0 (-1) 980190720 = 1033828848 := by decide
private lemma h_s_85 : sliceSum4 2 1 1 (-2) 0 1 1 3 1033828848 = 764047440 := by decide
private lemma h_s_86 : sliceSum4 2 1 1 (-2) 0 1 2 (-3) 764047440 = 2589550272 := by decide
private lemma h_s_87 : sliceSum4 2 1 1 (-2) 0 1 3 1 2589550272 = (-2248300800) := by decide
private lemma h_s_88 : sliceSum4 2 1 1 (-2) 1 (-2) 0 (-1) (-2248300800) = (-2250745056) := by decide
private lemma h_s_89 : sliceSum4 2 1 1 (-2) 1 (-2) 1 3 (-2250745056) = (-2169102240) := by decide
private lemma h_s_90 : sliceSum4 2 1 1 (-2) 1 (-2) 2 (-3) (-2169102240) = (-3200114304) := by decide
private lemma h_s_91 : sliceSum4 2 1 1 (-2) 1 (-2) 3 1 (-3200114304) = (-1414920960) := by decide
private lemma h_s_92 : sliceSum4 2 1 1 (-2) 2 1 0 (-1) (-1414920960) = (-1415288592) := by decide
private lemma h_s_93 : sliceSum4 2 1 1 (-2) 2 1 1 3 (-1415288592) = (-1408313520) := by decide
private lemma h_s_94 : sliceSum4 2 1 1 (-2) 2 1 2 (-3) (-1408313520) = (-1660143168) := by decide
private lemma h_s_95 : sliceSum4 2 1 1 (-2) 2 1 3 1 (-1660143168) = (-499115520) := by decide
private lemma h_s_96 : sliceSum4 2 1 2 1 0 1 0 (-1) (-499115520) = (-499115520) := by decide
private lemma h_s_97 : sliceSum4 2 1 2 1 0 1 1 3 (-499115520) = (-247603608) := by decide
private lemma h_s_98 : sliceSum4 2 1 2 1 0 1 2 (-3) (-247603608) = (-795261672) := by decide
private lemma h_s_99 : sliceSum4 2 1 2 1 0 1 3 1 (-795261672) = 957744000 := by decide
private lemma h_s_100 : sliceSum4 2 1 2 1 1 (-2) 0 (-1) 957744000 = 957744000 := by decide
private lemma h_s_101 : sliceSum4 2 1 2 1 1 (-2) 1 3 957744000 = 931751856 := by decide
private lemma h_s_102 : sliceSum4 2 1 2 1 1 (-2) 2 (-3) 931751856 = 1252163664 := by decide
private lemma h_s_103 : sliceSum4 2 1 2 1 1 (-2) 3 1 1252163664 = 541054080 := by decide
private lemma h_s_104 : sliceSum4 2 1 2 1 2 1 0 (-1) 541054080 = 541054080 := by decide
private lemma h_s_105 : sliceSum4 2 1 2 1 2 1 1 3 541054080 = 538117992 := by decide
private lemma h_s_106 : sliceSum4 2 1 2 1 2 1 2 (-3) 538117992 = 661096728 := by decide
private lemma h_s_107 : sliceSum4 2 1 2 1 2 1 3 1 661096728 = (-31104000) := by decide

private lemma sliceSum3_eq (x0 k0 x1 k1 x2 k2 init : ℤ) :
    sliceSum3 x0 k0 x1 k1 x2 k2 init =
      sliceSum4 x0 k0 x1 k1 x2 k2 3 1 (sliceSum4 x0 k0 x1 k1 x2 k2 2 (-3)
        (sliceSum4 x0 k0 x1 k1 x2 k2 1 3 (sliceSum4 x0 k0 x1 k1 x2 k2 0 (-1) init))) := rfl

private lemma foldl_w2_eq (f : ℤ → ℤ × ℤ → ℤ) (init : ℤ) :
    ([(0, 1), (1, -2), (2, 1)] : List (ℤ × ℤ)).foldl f init =
      f (f (f init (0, 1)) (1, -2)) (2, 1) := rfl

private lemma sliceSum2_eq (x0 k0 x1 k1 init : ℤ) :
    sliceSum2 x0 k0 x1 k1 init =
      sliceSum3 x0 k0 x1 k1 2 1 (sliceSum3 x0 k0 x1 k1 1 (-2) (sliceSum3 x0 k0 x1 k1 0 1 init)) := by
  unfold sliceSum2
  exact foldl_w2_eq (fun a2 p2 => sliceSum3 x0 k0 x1 k1 p2.1 p2.2 a2) init

private lemma sliceSum1_eq (x0 k0 init : ℤ) :
    sliceSum1 x0 k0 init =
      sliceSum2 x0 k0 2 1 (sliceSum2 x0 k0 1 (-2) (sliceSum2 x0 k0 0 1 init)) := by
  unfold sliceSum1
  exact foldl_w2_eq (fun a1 p1 => sliceSum2 x0 k0 p1.1 p1.2 a1) init

private lemma h_m_0 : sliceSum3 0 1 0 1 0 1 0 = (-572158080) := by
  rw [sliceSum3_eq, h_s_0, h_s_1, h_s_2, h_s_3]
private lemma h_m_1 : sliceSum3 0 1 0 1 1 (-2) (-572158080) = 1284232320 := by
  rw [sliceSum3_eq, h_s_4, h_s_5, h_s_6, h_s_7]
private lemma h_m_2 : sliceSum3 0 1 0 1 2 1 1284232320 = 356037120 := by
  rw [sliceSum3_eq, h_s_8, h_s_9, h_s_10, h_s_11]
private lemma h_m_3 : sliceSum3 0 1 1 (-2) 0 1 356037120 = 1271842560 := by
  rw [sliceSum3_eq, h_s_12, h_s_13, h_s_14, h_s_15]
private lemma h_m_4 : sliceSum3 0 1 1 (-2) 1 (-2) 1271842560 = (-2440938240) := by
  rw [sliceSum3_eq, h_s_16, h_s_17, h_s_18, h_s_19]
private lemma h_m_5 : sliceSum3 0 1 1 (-2) 2 1 (-2440938240) = (-258577920) := by
  rw [sliceSum3_eq, h_s_20, h_s_21, h_s_22, h_s_23]
private lemma h_m_6 : sliceSum3 0 1 2 1 0 1 (-258577920) = (-498130560) := by
  rw [sliceSum3_eq, h_s_24, h_s_25, h_s_26, h_s_27]
private lemma h_m_7 : sliceSum3 0 1 2 1 1 (-2) (-498130560) = 793411200 := by
  rw [sliceSum3_eq, h_s_28, h_s_29, h_s_30, h_s_31]
private lemma h_m_8 : sliceSum3 0 1 2 1 2 1 793411200 = (-134784000) := by
  rw [sliceSum3_eq, h_s_32, h_s_33, h_s_34, h_s_35]
private lemma h_m_9 : sliceSum3 1 (-2) 0 1 0 1 (-134784000) = (-551473920) := by
  rw [sliceSum3_eq, h_s_36, h_s_37, h_s_38, h_s_39]
private lemma h_m_10 : sliceSum3 1 (-2) 0 1 1 (-2) (-551473920) = (-2383084800) := by
  rw [sliceSum3_eq, h_s_40, h_s_41, h_s_42, h_s_43]
private lemma h_m_11 : sliceSum3 1 (-2) 0 1 2 1 (-2383084800) = (-1091543040) := by
  rw [sliceSum3_eq, h_s_44, h_s_45, h_s_46, h_s_47]
private lemma h_m_12 : sliceSum3 1 (-2) 1 (-2) 0 1 (-1091543040) = (-258163200) := by
  rw [sliceSum3_eq, h_s_48, h_s_49, h_s_50, h_s_51]
private lemma h_m_13 : sliceSum3 1 (-2) 1 (-2) 1 (-2) (-258163200) = 4319101440 := by
  rw [sliceSum3_eq, h_s_52, h_s_53, h_s_54, h_s_55]
private lemma h_m_14 : sliceSum3 1 (-2) 1 (-2) 2 1 4319101440 = 606320640 := by
  rw [sliceSum3_eq, h_s_56, h_s_57, h_s_58, h_s_59]
private lemma h_m_15 : sliceSum3 1 (-2) 2 1 0 1 606320640 = 172212480 := by
  rw [sliceSum3_eq, h_s_60, h_s_61, h_s_62, h_s_63]
private lemma h_m_16 : sliceSum3 1 (-2) 2 1 1 (-2) 172212480 = (-1659398400) := by
  rw [sliceSum3_eq, h_s_64, h_s_65, h_s_66, h_s_67]
private lemma h_m_17 : sliceSum3 1 (-2) 2 1 2 1 (-1659398400) = 196992000 := by
  rw [sliceSum3_eq, h_s_68, h_s_69, h_s_70, h_s_71]
private lemma h_m_18 : sliceSum3 2 1 0 1 0 1 196992000 = 1653851520 := by
  rw [sliceSum3_eq, h_s_72, h_s_73, h_s_74, h_s_75]
private lemma h_m_19 : sliceSum3 2 1 0 1 1 (-2) 1653851520 = 1219743360 := by
  rw [sliceSum3_eq, h_s_76, h_s_77, h_s_78, h_s_79]
private lemma h_m_20 : sliceSum3 2 1 0 1 2 1 1219743360 = 980190720 := by
  rw [sliceSum3_eq, h_s_80, h_s_81, h_s_82, h_s_83]
private lemma h_m_21 : sliceSum3 2 1 1 (-2) 0 1 980190720 = (-2248300800) := by
  rw [sliceSum3_eq, h_s_84, h_s_85, h_s_86, h_s_87]
private lemma h_m_22 : sliceSum3 2 1 1 (-2) 1 (-2) (-2248300800) = (-1414920960) := by
  rw [sliceSum3_eq, h_s_88, h_s_89, h_s_90, h_s_91]
private lemma h_m_23 : sliceSum3 2 1 1 (-2) 2 1 (-1414920960) = (-499115520) := by
  rw [sliceSum3_eq, h_s_92, h_s_93, h_s_94, h_s_95]
private lemma h_m_24 : sliceSum3 2 1 2 1 0 1 (-499115520) = 957744000 := by
  rw [sliceSum3_eq, h_s_96, h_s_97, h_s_98, h_s_99]
private lemma h_m_25 : sliceSum3 2 1 2 1 1 (-2) 957744000 = 541054080 := by
  rw [sliceSum3_eq, h_s_100, h_s_101, h_s_102, h_s_103]
private lemma h_m_26 : sliceSum3 2 1 2 1 2 1 541054080 = (-31104000) := by
  rw [sliceSum3_eq, h_s_104, h_s_105, h_s_106, h_s_107]
private lemma h_t_0 : sliceSum2 0 1 0 1 0 = 356037120 := by
  rw [sliceSum2_eq, h_m_0, h_m_1, h_m_2]
private lemma h_t_1 : sliceSum2 0 1 1 (-2) 356037120 = (-258577920) := by
  rw [sliceSum2_eq, h_m_3, h_m_4, h_m_5]
private lemma h_t_2 : sliceSum2 0 1 2 1 (-258577920) = (-134784000) := by
  rw [sliceSum2_eq, h_m_6, h_m_7, h_m_8]
private lemma h_t_3 : sliceSum2 1 (-2) 0 1 (-134784000) = (-1091543040) := by
  rw [sliceSum2_eq, h_m_9, h_m_10, h_m_11]
private lemma h_t_4 : sliceSum2 1 (-2) 1 (-2) (-1091543040) = 606320640 := by
  rw [sliceSum2_eq, h_m_12, h_m_13, h_m_14]
private lemma h_t_5 : sliceSum2 1 (-2) 2 1 606320640 = 196992000 := by
  rw [sliceSum2_eq, h_m_15, h_m_16, h_m_17]
private lemma h_t_6 : sliceSum2 2 1 0 1 196992000 = 980190720 := by
  rw [sliceSum2_eq, h_m_18, h_m_19, h_m_20]
private lemma h_t_7 : sliceSum2 2 1 1 (-2) 980190720 = (-499115520) := by
  rw [sliceSum2_eq, h_m_21, h_m_22, h_m_23]
private lemma h_t_8 : sliceSum2 2 1 2 1 (-499115520) = (-31104000) := by
  rw [sliceSum2_eq, h_m_24, h_m_25, h_m_26]
private lemma h_u_0 : sliceSum1 0 1 0 = (-134784000) := by
  rw [sliceSum1_eq, h_t_0, h_t_1, h_t_2]
private lemma h_u_1 : sliceSum1 1 (-2) (-134784000) = 196992000 := by
  rw [sliceSum1_eq, h_t_3, h_t_4, h_t_5]
private lemma h_u_2 : sliceSum1 2 1 196992000 = (-31104000) := by
  rw [sliceSum1_eq, h_t_6, h_t_7, h_t_8]

private lemma inner_eq_sliceSum1 (x0 k0 init : ℤ) :
    ([(0, 1), (1, -2), (2, 1)] : List (ℤ × ℤ)).foldl (fun a1 p1 =>
      ([(0, 1), (1, -2), (2, 1)] : List (ℤ × ℤ)).foldl (fun a2 p2 =>
        ([(0, -1), (1, 3), (2, -3), (3, 1)] : List (ℤ × ℤ)).foldl (fun a3 p3 =>
          ([(0, -1), (1, 3), (2, -3), (3, 1)] : List (ℤ × ℤ)).foldl (fun a4 p4 =>
            ([(0, -1), (1, 3), (2, -3), (3, 1)] : List (ℤ × ℤ)).foldl (fun a5 p5 =>
              a5 + k0 * p1.2 * p2.2 * p3.2 * p4.2 * p5.2 *
                (fun x0 x1 x2 x3 x4 x5 =>
                  (fun c0 c1 c2 c3 c4 c5 c6 =>
                    (fun p s0 s1 s2 s3 s4 s5 s6 =>
                      if p == 0 then 0
                      else -(p * (s0 * s1 * s2 * s3 + s0 * s1 * s2 * s4 + s0 * s1 * s2 * s5 + s0 * s1 * s2 * s6 +
                        s0 * s1 * s3 * s4 + s0 * s1 * s3 * s5 + s0 * s1 * s3 * s6 + s0 * s1 * s4 * s5 +
                        s0 * s1 * s4 * s6 + s0 * s1 * s5 * s6 + s0 * s2 * s3 * s4 + s0 * s2 * s3 * s5 +
                        s0 * s2 * s3 * s6 + s0 * s2 * s4 * s5 + s0 * s2 * s4 * s6 + s0 * s2 * s5 * s6 +
                        s0 * s3 * s4 * s5 + s0 * s3 * s4 * s6 + s0 * s3 * s5 * s6 + s0 * s4 * s5 * s6 +
                        s1 * s2 * s3 * s4 + s1 * s2 * s3 * s5 + s1 * s2 * s3 * s6 + s1 * s2 * s4 * s5 +
                        s1 * s2 * s4 * s6 + s1 * s2 * s5 * s6 + s1 * s3 * s4 * s5 + s1 * s3 * s4 * s6 +
                        s1 * s3 * s5 * s6 + s1 * s4 * s5 * s6 + s2 * s3 * s4 * s5 + s2 * s3 * s4 * s6 +
                        s2 * s3 * s5 * s6 + s2 * s4 * s5 * s6 + s3 * s4 * s5 * s6)))
                      (c0 * c1 * c2 * c3 * c4 * c5 * c6)
                      (c0 * c0) (c1 * c1) (c2 * c2) (c3 * c3) (c4 * c4) (c5 * c5) (c6 * c6))
                    (x0 + x3 - x1) (x0 + x4 - x2) (x1 + x5 - x2) (x3 + x5 - x4)
                    (x0 + x3 + x5 - x2) (x0 + x4 - x5 - x1) (x1 - x3 + x4 - x2))
                x0 p1.1 p2.1 p3.1 p4.1 p5.1) a4) a3) a2) a1) init =
    sliceSum1 x0 k0 init := rfl

lemma k4_cycle_poly_a6_finite_diff :
    ((fun (w2 w3 : List (ℤ × ℤ)) (qVal : ℤ → ℤ → ℤ → ℤ → ℤ → ℤ → ℤ) =>
      (w2.foldl (fun a0 p0 =>
        w2.foldl (fun a1 p1 =>
          w2.foldl (fun a2 p2 =>
            w3.foldl (fun a3 p3 =>
              w3.foldl (fun a4 p4 =>
                w3.foldl (fun a5 p5 =>
                  a5 + p0.2 * p1.2 * p2.2 * p3.2 * p4.2 * p5.2 *
                    qVal p0.1 p1.1 p2.1 p3.1 p4.1 p5.1) a4) a3) a2) a1) a0) (0 : ℤ))
      = (-18000 : ℤ) * 1728)
      [(0, 1), (1, -2), (2, 1)]
      [(0, -1), (1, 3), (2, -3), (3, 1)]
      (fun x0 x1 x2 x3 x4 x5 =>
        (fun c0 c1 c2 c3 c4 c5 c6 =>
          (fun p s0 s1 s2 s3 s4 s5 s6 =>
            if p == 0 then 0
            else -(p * (s0 * s1 * s2 * s3 + s0 * s1 * s2 * s4 + s0 * s1 * s2 * s5 + s0 * s1 * s2 * s6 +
              s0 * s1 * s3 * s4 + s0 * s1 * s3 * s5 + s0 * s1 * s3 * s6 + s0 * s1 * s4 * s5 +
              s0 * s1 * s4 * s6 + s0 * s1 * s5 * s6 + s0 * s2 * s3 * s4 + s0 * s2 * s3 * s5 +
              s0 * s2 * s3 * s6 + s0 * s2 * s4 * s5 + s0 * s2 * s4 * s6 + s0 * s2 * s5 * s6 +
              s0 * s3 * s4 * s5 + s0 * s3 * s4 * s6 + s0 * s3 * s5 * s6 + s0 * s4 * s5 * s6 +
              s1 * s2 * s3 * s4 + s1 * s2 * s3 * s5 + s1 * s2 * s3 * s6 + s1 * s2 * s4 * s5 +
              s1 * s2 * s4 * s6 + s1 * s2 * s5 * s6 + s1 * s3 * s4 * s5 + s1 * s3 * s4 * s6 +
              s1 * s3 * s5 * s6 + s1 * s4 * s5 * s6 + s2 * s3 * s4 * s5 + s2 * s3 * s4 * s6 +
              s2 * s3 * s5 * s6 + s2 * s4 * s5 * s6 + s3 * s4 * s5 * s6)))
            (c0 * c1 * c2 * c3 * c4 * c5 * c6)
            (c0 * c0) (c1 * c1) (c2 * c2) (c3 * c3) (c4 * c4) (c5 * c5) (c6 * c6))
          (x0 + x3 - x1) (x0 + x4 - x2) (x1 + x5 - x2) (x3 + x5 - x4)
          (x0 + x3 + x5 - x2) (x0 + x4 - x5 - x1) (x1 - x3 + x4 - x2))) := by
  dsimp only
  rw [foldl_w2_eq]
  dsimp only
  rw [inner_eq_sliceSum1, inner_eq_sliceSum1, inner_eq_sliceSum1, h_u_0, h_u_1, h_u_2]
  decide

theorem main :
    (∀ (K : Type) [Field K] (d : ℕ) (a : Fin (d + 1) → K),
      Function.Injective a → ∀ k : ℕ, k ≤ d →
      Finset.univ.sum (fun i : Fin (d + 1) =>
        (a i) ^ k / (Finset.univ.erase i).prod (fun j => a i - a j)) =
        if k = d then 1 else 0) ∧
    (∀ (K : Type) [Field K]
      (d0 d1 d2 d3 d4 d5 d6 : ℕ)
      (A0 : Fin (d0 + 1) → K) (A1 : Fin (d1 + 1) → K) (A2 : Fin (d2 + 1) → K)
      (A3 : Fin (d3 + 1) → K) (A4 : Fin (d4 + 1) → K) (A5 : Fin (d5 + 1) → K)
      (A6 : Fin (d6 + 1) → K),
      Function.Injective A0 → Function.Injective A1 → Function.Injective A2 →
      Function.Injective A3 → Function.Injective A4 → Function.Injective A5 →
      Function.Injective A6 →
      ∀ (terms : List (K × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ)),
        (∀ t ∈ terms,
          t.2.1 + t.2.2.1 + t.2.2.2.1 + t.2.2.2.2.1 + t.2.2.2.2.2.1 + t.2.2.2.2.2.2.1 + t.2.2.2.2.2.2.2 ≤
          d0 + d1 + d2 + d3 + d4 + d5 + d6) →
        (terms.map (fun t =>
          if t.2 = (d0, d1, d2, d3, d4, d5, d6) then t.1 else 0)).sum ≠ 0 →
        ∃ (i0 : Fin (d0 + 1)) (i1 : Fin (d1 + 1)) (i2 : Fin (d2 + 1))
          (i3 : Fin (d3 + 1)) (i4 : Fin (d4 + 1)) (i5 : Fin (d5 + 1))
          (i6 : Fin (d6 + 1)),
          (terms.map (fun t =>
            t.1 * (A0 i0) ^ t.2.1 * (A1 i1) ^ t.2.2.1 * (A2 i2) ^ t.2.2.2.1 *
              (A3 i3) ^ t.2.2.2.2.1 * (A4 i4) ^ t.2.2.2.2.2.1 *
              (A5 i5) ^ t.2.2.2.2.2.2.1 * (A6 i6) ^ t.2.2.2.2.2.2.2)).sum ≠ 0) ∧
    ((fun (w2 w3 : List (ℤ × ℤ)) (qVal : ℤ → ℤ → ℤ → ℤ → ℤ → ℤ → ℤ) =>
      (w2.foldl (fun a0 p0 =>
        w2.foldl (fun a1 p1 =>
          w2.foldl (fun a2 p2 =>
            w3.foldl (fun a3 p3 =>
              w3.foldl (fun a4 p4 =>
                w3.foldl (fun a5 p5 =>
                  a5 + p0.2 * p1.2 * p2.2 * p3.2 * p4.2 * p5.2 *
                    qVal p0.1 p1.1 p2.1 p3.1 p4.1 p5.1) a4) a3) a2) a1) a0) (0 : ℤ))
      = (-18000 : ℤ) * 1728)
      [(0, 1), (1, -2), (2, 1)]
      [(0, -1), (1, 3), (2, -3), (3, 1)]
      (fun x0 x1 x2 x3 x4 x5 =>
        (fun c0 c1 c2 c3 c4 c5 c6 =>
          (fun p s0 s1 s2 s3 s4 s5 s6 =>
            if p == 0 then 0
            else -(p * (s0 * s1 * s2 * s3 + s0 * s1 * s2 * s4 + s0 * s1 * s2 * s5 + s0 * s1 * s2 * s6 +
              s0 * s1 * s3 * s4 + s0 * s1 * s3 * s5 + s0 * s1 * s3 * s6 + s0 * s1 * s4 * s5 +
              s0 * s1 * s4 * s6 + s0 * s1 * s5 * s6 + s0 * s2 * s3 * s4 + s0 * s2 * s3 * s5 +
              s0 * s2 * s3 * s6 + s0 * s2 * s4 * s5 + s0 * s2 * s4 * s6 + s0 * s2 * s5 * s6 +
              s0 * s3 * s4 * s5 + s0 * s3 * s4 * s6 + s0 * s3 * s5 * s6 + s0 * s4 * s5 * s6 +
              s1 * s2 * s3 * s4 + s1 * s2 * s3 * s5 + s1 * s2 * s3 * s6 + s1 * s2 * s4 * s5 +
              s1 * s2 * s4 * s6 + s1 * s2 * s5 * s6 + s1 * s3 * s4 * s5 + s1 * s3 * s4 * s6 +
              s1 * s3 * s5 * s6 + s1 * s4 * s5 * s6 + s2 * s3 * s4 * s5 + s2 * s3 * s4 * s6 +
              s2 * s3 * s5 * s6 + s2 * s4 * s5 * s6 + s3 * s4 * s5 * s6)))
            (c0 * c1 * c2 * c3 * c4 * c5 * c6)
            (c0 * c0) (c1 * c1) (c2 * c2) (c3 * c3) (c4 * c4) (c5 * c5) (c6 * c6))
          (x0 + x3 - x1) (x0 + x4 - x2) (x1 + x5 - x2) (x3 + x5 - x4)
          (x0 + x3 + x5 - x2) (x0 + x4 - x5 - x1) (x1 - x3 + x4 - x2))) := by
  exact ⟨fun K _ d a hinj k hk => euler_lagrange_divided_diff d a hinj k hk,
    fun K _ d0 d1 d2 d3 d4 d5 d6 A0 A1 A2 A3 A4 A5 A6 h0 h1 h2 h3 h4 h5 h6 terms hdeg hcoeff =>
      comb_nullstellensatz_7 d0 d1 d2 d3 d4 d5 d6 A0 A1 A2 A3 A4 A5 A6
        h0 h1 h2 h3 h4 h5 h6 terms hdeg hcoeff,
    k4_cycle_poly_a6_finite_diff⟩

end K4CyclePolynomialCore
