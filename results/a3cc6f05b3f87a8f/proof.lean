import Mathlib.Data.Finset.Sort
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Algebra.Algebra.Rat
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Algebra.Ring.Rat
import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Tactic.NormNum
import Std
import Mathlib.Data.Finset.Max
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Finset.Prod
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Push
import Mathlib.Tactic.ByContra

namespace A2MixedLayer

open Finset
open scoped BigOperators

def Tern (a : ℤ) : Prop := a = -1 ∨ a = 0 ∨ a = 1
def Sign (a : ℤ) : Prop := a = -1 ∨ a = 1
def Coeff (S : Finset ℤ) (c : ℤ → ℤ) : Prop := ∀ z ∈ S, Tern (c z)
def Dot (S : Finset ℤ) (x c : ℤ → ℤ) : ℤ := ∑ z ∈ S, c z * x z
def Diss (S : Finset ℤ) : Prop :=
  ∀ c : ℤ → ℤ, Coeff S c → Dot S id c = 0 → ∀ z ∈ S, c z = 0
def Aff (x : ℤ → ℤ) (S : Finset ℤ) : Prop :=
  ∀ c : ℤ → ℤ, Coeff S c → (∑ z ∈ S, c z) = 0 → Dot S x c = 0 →
    ∀ z ∈ S, c z = 0
def NoDiss (A : Finset ℤ) (k : ℕ) : Prop :=
  ∀ U ⊆ A, U.card = k → ¬ Diss U
def Pos (S : Finset ℤ) : Prop := ∀ z ∈ S, 0 < z
def Layer (A : Finset ℤ) (m : ℤ) : Finset ℤ := A.filter (fun z => m ∣ z)
def Outside (A : Finset ℤ) (m : ℤ) : Finset ℤ := A.filter (fun z => ¬ m ∣ z)
def OrderGT (m r : ℤ) (k : ℕ) : Prop :=
  ∀ t : ℤ, -(k : ℤ) ≤ t → t ≤ (k : ℤ) → t ≠ 0 → ¬ m ∣ t * r

lemma tern_sign (a : ℤ) (h : Tern a) (hn : a ≠ 0) : Sign a := by
  rcases h with h|h|h
  · exact Or.inl h
  · exact (hn h).elim
  · exact Or.inr h

lemma tern_mul_sign (a b : ℤ) (ha : Tern a) (hb : Sign b) : Tern (a * b) := by
  rcases ha with rfl|rfl|rfl <;> rcases hb with rfl|rfl <;> norm_num [Tern]

lemma sign_sq (a : ℤ) (ha : Sign a) : a * a = 1 := by
  rcases ha with rfl|rfl <;> norm_num

lemma dot_insert (S : Finset ℤ) (x c : ℤ → ℤ) (z : ℤ) (hz : z ∉ S) :
    Dot (insert z S) x c = c z * x z + Dot S x c := by
  simp [Dot, Finset.sum_insert hz]

lemma coeff_mono {S T : Finset ℤ} (h : S ⊆ T) {c : ℤ → ℤ} (hc : Coeff T c) :
    Coeff S c := fun z hz => hc z (h hz)

lemma dot_dvd {m : ℤ} {S : Finset ℤ} {x c : ℤ → ℤ}
    (h : ∀ z ∈ S, m ∣ x z) : m ∣ Dot S x c := by
  unfold Dot
  apply Finset.dvd_sum
  intro z hz
  exact dvd_mul_of_dvd_right (h z hz) _

lemma dot_eq_zero_of_coeff_zero {S : Finset ℤ} {x c : ℤ → ℤ}
    (h : ∀ z ∈ S, c z = 0) : Dot S x c = 0 := by
  unfold Dot
  exact Finset.sum_eq_zero (by intro z hz; rw [h z hz, zero_mul])

lemma coeff_sum_bounds {S : Finset ℤ} {c : ℤ → ℤ} (h : Coeff S c) :
    -(S.card : ℤ) ≤ (∑ z ∈ S, c z) ∧ (∑ z ∈ S, c z) ≤ (S.card : ℤ) := by
  constructor
  · calc
      -(S.card : ℤ) = ∑ _z ∈ S, (-1 : ℤ) := by simp
      _ ≤ ∑ z ∈ S, c z := Finset.sum_le_sum (by intro z hz; rcases h z hz with h|h|h <;> omega)
  · calc
      (∑ z ∈ S, c z) ≤ ∑ _z ∈ S, (1 : ℤ) := Finset.sum_le_sum (by intro z hz; rcases h z hz with h|h|h <;> omega)
      _ = (S.card : ℤ) := by simp

lemma split_coordinate (S : Finset ℤ) (x : ℤ → ℤ)
    (i j : ℤ) (hi : i ∈ S) (hj : j ∈ S) (hd : x i ≠ x j) :
    ∃ y : ℤ → ℤ, (∃ u ∈ S, ∃ v ∈ S, y u % 2 ≠ y v % 2) ∧
      ∀ U ⊆ S, ∀ c : ℤ → ℤ, (∑ z ∈ U, c z) = 0 → Dot U x c = 0 → Dot U y c = 0 := by
  classical
  suffices H : ∀ n : ℕ, ∀ w : ℤ → ℤ, w i ≠ w j →
      (w i - w j).natAbs = n →
      ∃ y : ℤ → ℤ, (∃ u ∈ S, ∃ v ∈ S, y u % 2 ≠ y v % 2) ∧
        ∀ U ⊆ S, ∀ c : ℤ → ℤ, (∑ z ∈ U, c z) = 0 → Dot U w c = 0 → Dot U y c = 0 by
    exact H _ x hd rfl
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro w hne hn
    by_cases h : ∃ u ∈ S, ∃ v ∈ S, w u % 2 ≠ w v % 2
    · exact ⟨w, h, by intros; assumption⟩
    let w' : ℤ → ℤ := fun z => w z / 2
    have hc : ∀ z ∈ S, w z % 2 = w i % 2 := by
      intro z hz
      by_contra hz'
      exact h ⟨z, hz, i, hi, hz'⟩
    have he : ∀ z ∈ S, w z = 2 * w' z + w i % 2 := by
      intro z hz
      have := hc z hz
      dsimp [w']
      omega
    have hdiff : 2 * (w' i - w' j) = w i - w j := by
      rw [he i hi, he j hj]
      ring
    have hne' : w' i ≠ w' j := by
      intro hh
      rw [hh, sub_self, mul_zero] at hdiff
      exact hne (by omega)
    have hab : 2 * (w' i - w' j).natAbs = n := by
      have := congrArg Int.natAbs hdiff
      simpa [Int.natAbs_mul, hn] using this
    have hn0 : n ≠ 0 := by
      intro h0
      have hh : (w i - w j).natAbs = 0 := hn.trans h0
      exact hne (sub_eq_zero.mp (Int.natAbs_eq_zero.mp hh))
    have hlt : (w' i - w' j).natAbs < n := by omega
    obtain ⟨y, hy, hpres⟩ := ih _ hlt w' hne' rfl
    refine ⟨y, hy, ?_⟩
    intro U hUS c hsum hd0
    apply hpres U hUS c hsum
    have e : Dot U w c = 2 * Dot U w' c + (w i % 2) * (∑ z ∈ U, c z) := by
      unfold Dot
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro z hz
      rw [he z (hUS hz)]
      ring
    rw [hsum, mul_zero, add_zero, hd0] at e
    omega

lemma dot_mod_constant (S : Finset ℤ) (y c : ℤ → ℤ) (a : ℤ)
    (ha : ∀ z ∈ S, y z % 2 = a) :
    Dot S y c % 2 = (a * (∑ z ∈ S, c z)) % 2 := by
  have eq : Dot S y c = a * (∑ z ∈ S, c z) + 2 * (∑ z ∈ S, c z * (y z / 2)) := by
    unfold Dot
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro z hz
    have he : y z = 2 * (y z / 2) + a := by have := ha z hz; omega
    calc
      c z * y z = c z * (2 * (y z / 2) + a) := congrArg (fun t : ℤ => c z * t) he
      _ = a * c z + 2 * (c z * (y z / 2)) := by ring
  rw [eq]
  omega

lemma aff_pair {x : ℤ → ℤ} {u v : ℤ} (huv : u ≠ v) (hx : x u ≠ x v) :
    Aff x {u, v} := by
  intro c hc hsum hd z hz
  have h1 : c u + c v = 0 := by simpa [Finset.sum_pair huv] using hsum
  have h2 : c u * x u + c v * x v = 0 := by simpa [Dot, Finset.sum_pair huv] using hd
  have h3 : c v = -c u := by omega
  have h4 : c u * (x u - x v) = 0 := by rw [h3] at h2; linear_combination h2
  have hu : c u = 0 := (mul_eq_zero.mp h4).resolve_right (sub_ne_zero.mpr hx)
  have hv : c v = 0 := by omega
  simp only [Finset.mem_insert, Finset.mem_singleton] at hz
  rcases hz with rfl|rfl <;> assumption

lemma aff_extend_color {S U : Finset ℤ} {x y : ℤ → ℤ} {w a : ℤ}
    (hUS : U ⊆ S) (hwS : w ∈ S) (hwU : w ∉ U)
    (hU : Aff x U) (ha : a = 0 ∨ a = 1)
    (hcol : ∀ z ∈ U, y z % 2 = a) (hwcol : y w % 2 = 1 - a)
    (hpres : ∀ V ⊆ S, ∀ c : ℤ → ℤ, (∑ z ∈ V, c z) = 0 → Dot V x c = 0 → Dot V y c = 0) :
    Aff x (insert w U) := by
  intro c hc hs hd z hz
  have hsub : insert w U ⊆ S := Finset.insert_subset_iff.mpr ⟨hwS, hUS⟩
  have hy := hpres _ hsub c hs hd
  rw [Finset.sum_insert hwU] at hs
  rw [dot_insert _ _ _ _ hwU] at hd hy
  have hm := dot_mod_constant U y c a hcol
  have hwp := Int.mul_emod (c w) (y w) 2
  rw [hwcol] at hwp
  have hcw : c w = 0 := by
    have ht := hc w (Finset.mem_insert_self _ _)
    rcases ha with rfl|rfl
    · simp at hm hwp
      rcases ht with ht|ht|ht <;> omega
    · simp at hm hwp
      rcases ht with ht|ht|ht <;> omega
  have hsum0 : (∑ z ∈ U, c z) = 0 := by omega
  have hd0 : Dot U x c = 0 := by rw [hcw, zero_mul, zero_add] at hd; exact hd
  rcases Finset.mem_insert.mp hz with rfl|hz
  · exact hcw
  · exact hU c (coeff_mono (Finset.subset_insert _ _) hc) hsum0 hd0 z hz

theorem affine_bound (d : ℕ) :
    ∀ (S : Finset ℤ) (x : ℤ → ℤ), Set.InjOn x (S : Set ℤ) →
      (∀ U ⊆ S, U.card = d + 2 → ¬ Aff x U) → S.card ≤ 2 ^ d := by
  induction d with
  | zero =>
    intro S x hix hno
    by_contra h
    have hh : 1 < S.card := by simpa using (Nat.lt_of_not_ge h)
    obtain ⟨u, hu, v, hv, huv⟩ := Finset.one_lt_card.mp hh
    have hx : x u ≠ x v := fun he => huv (hix hu hv he)
    have hsub : ({u, v} : Finset ℤ) ⊆ S := by
      intro z hz
      simp only [Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with rfl|rfl <;> assumption
    exact hno _ hsub (by simp [huv]) (aff_pair huv hx)
  | succ d ih =>
    intro S x hix hno
    by_cases hsmall : S.card ≤ 1
    · exact hsmall.trans (Nat.succ_le_of_lt (Nat.pow_pos (by decide)))
    obtain ⟨u, hu, v, hv, huv⟩ := Finset.one_lt_card.mp (Nat.lt_of_not_ge hsmall)
    obtain ⟨y, ⟨p, hp, q, hq, hpq⟩, hpres⟩ :=
      split_coordinate S x u v hu hv (fun he => huv (hix hu hv he))
    let S0 := S.filter (fun z => y z % 2 = 0)
    let S1 := S.filter (fun z => y z % 2 = 1)
    have hz0 : ∃ z ∈ S, y z % 2 = 0 := by
      by_cases hp0 : y p % 2 = 0
      · exact ⟨p, hp, hp0⟩
      · exact ⟨q, hq, by omega⟩
    have hz1 : ∃ z ∈ S, y z % 2 = 1 := by
      by_cases hp1 : y p % 2 = 1
      · exact ⟨p, hp, hp1⟩
      · exact ⟨q, hq, by omega⟩
    have bound (a : ℤ) (ha : a = 0 ∨ a = 1) (w : ℤ) (hw : w ∈ S)
        (hwp : y w % 2 = 1 - a) : (S.filter (fun z => y z % 2 = a)).card ≤ 2 ^ d := by
      apply ih _ x
      · intro i hi j hj he
        exact hix (Finset.mem_filter.mp hi).1 (Finset.mem_filter.mp hj).1 he
      · intro V hV hcard hA
        have hVS : V ⊆ S := fun z hz => (Finset.mem_filter.mp (hV hz)).1
        have hcol : ∀ z ∈ V, y z % 2 = a := fun z hz => (Finset.mem_filter.mp (hV hz)).2
        have hwV : w ∉ V := by intro hh; have := hcol w hh; rcases ha with h|h <;> omega
        have hbig := aff_extend_color hVS hw hwV hA ha hcol hwp hpres
        exact hno (insert w V) (Finset.insert_subset_iff.mpr ⟨hw, hVS⟩)
          (by rw [Finset.card_insert_of_notMem hwV, hcard]) hbig
    obtain ⟨w0, hw0, hc0⟩ := hz0
    obtain ⟨w1, hw1, hc1⟩ := hz1
    have b0 : S0.card ≤ 2 ^ d := bound 0 (Or.inl rfl) w1 hw1 (by omega)
    have b1 : S1.card ≤ 2 ^ d := bound 1 (Or.inr rfl) w0 hw0 (by omega)
    have hdj : Disjoint S0 S1 := by
      apply Finset.disjoint_left.mpr
      intro z h0 h1
      have h0' := (Finset.mem_filter.mp h0).2
      have h1' := (Finset.mem_filter.mp h1).2
      omega
    have hu01 : S0 ∪ S1 = S := by
      ext z
      simp only [Finset.mem_union, Finset.mem_filter, S0, S1]
      constructor
      · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
      · intro hz
        by_cases h0 : y z % 2 = 0
        · exact Or.inl ⟨hz, h0⟩
        · exact Or.inr ⟨hz, by omega⟩
    have hcard := Finset.card_union_of_disjoint hdj
    rw [hu01] at hcard
    rw [pow_succ]
    omega

lemma layer_subset (A : Finset ℤ) (m : ℤ) : Layer A m ⊆ A := Finset.filter_subset _ _
lemma outside_subset (A : Finset ℤ) (m : ℤ) : Outside A m ⊆ A := Finset.filter_subset _ _
lemma layer_dvd {A : Finset ℤ} {m z : ℤ} (hz : z ∈ Layer A m) : m ∣ z :=
  (Finset.mem_filter.mp hz).2
lemma outside_ndvd {A : Finset ℤ} {m z : ℤ} (hz : z ∈ Outside A m) : ¬ m ∣ z :=
  (Finset.mem_filter.mp hz).2
lemma outside_not_layer {A : Finset ℤ} {m z : ℤ} (hz : z ∈ Outside A m) :
    z ∉ Layer A m := fun h => outside_ndvd hz (layer_dvd h)
lemma layer_outside_card (A : Finset ℤ) (m : ℤ) :
    (Layer A m).card + (Outside A m).card = A.card := by
  classical
  have hd : Disjoint (Layer A m) (Outside A m) := by
    apply Finset.disjoint_left.mpr
    intro x hx hy
    exact outside_ndvd hy (layer_dvd hx)
  have hu : Layer A m ∪ Outside A m = A := by
    ext z
    simp [Layer, Outside] <;> tauto
  have hc := Finset.card_union_of_disjoint hd
  rw [hu] at hc
  exact hc.symm

lemma no_extension {A D : Finset ℤ} {m u : ℤ} {k : ℕ}
    (hn : NoDiss A k) (hD : D ⊆ Layer A m) (hcard : D.card + 1 = k)
    (hu : u ∈ Outside A m) (hfree : Diss D) : False := by
  have huD : u ∉ D := fun hz => outside_not_layer hu (hD hz)
  apply hn (insert u D) (Finset.insert_subset_iff.mpr ⟨outside_subset A m hu, hD.trans (layer_subset A m)⟩)
    (by rw [Finset.card_insert_of_notMem huD, hcard])
  intro c hc hdot z hz
  rw [dot_insert _ _ _ _ huD] at hdot
  have hdiv : m ∣ Dot D id c := dot_dvd (by intro w hw; exact layer_dvd (hD hw))
  have hc0 : c u = 0 := by
    rcases hc u (Finset.mem_insert_self _ _) with he|he|he
    · exfalso
      apply outside_ndvd hu
      obtain ⟨t, ht⟩ := hdiv
      refine ⟨t, ?_⟩
      simp only [id_eq, he, neg_one_mul] at hdot
      omega
    · exact he
    · exfalso
      apply outside_ndvd hu
      obtain ⟨t, ht⟩ := hdiv
      refine ⟨-t, ?_⟩
      simp only [id_eq, he, one_mul] at hdot
      rw [mul_neg]
      omega
  have hd0 : Dot D id c = 0 := by rw [hc0, zero_mul, zero_add] at hdot; exact hdot
  rcases Finset.mem_insert.mp hz with rfl|hz
  · exact hc0
  · exact hfree c (coeff_mono (Finset.subset_insert _ _) hc) hd0 z hz

lemma pair_relation {A D : Finset ℤ} {m u v : ℤ} {k : ℕ}
    (hn : NoDiss A k) (hD : D ⊆ Layer A m) (hcard : D.card + 2 = k)
    (hf : Diss D) (hu : u ∈ Outside A m) (hv : v ∈ Outside A m) (huv : u ≠ v) :
    ∃ c : ℤ → ℤ, Coeff D c ∧ Sign (c u) ∧ Sign (c v) ∧
      Dot D id c + c u * u + c v * v = 0 := by
  classical
  have huD : u ∉ D := fun h => outside_not_layer hu (hD h)
  have hvD : v ∉ D := fun h => outside_not_layer hv (hD h)
  have huV : u ∉ insert v D := by simp [huv, huD]
  have hsub : insert u (insert v D) ⊆ A :=
    Finset.insert_subset_iff.mpr ⟨outside_subset A m hu,
      Finset.insert_subset_iff.mpr ⟨outside_subset A m hv, hD.trans (layer_subset A m)⟩⟩
  have hbad := hn (insert u (insert v D)) hsub (by
    rw [Finset.card_insert_of_notMem huV, Finset.card_insert_of_notMem hvD]; omega)
  unfold Diss at hbad
  push Not at hbad
  obtain ⟨c, hc, hdot, z, hz, hz0⟩ := hbad
  have hcD : Coeff D c := coeff_mono ((Finset.subset_insert _ _).trans (Finset.subset_insert _ _)) hc
  have hcu := hc u (Finset.mem_insert_self _ _)
  have hcv := hc v (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))
  rw [dot_insert _ _ _ _ huV, dot_insert _ _ _ _ hvD] at hdot
  simp only [id_eq] at hdot
  have hdvd : m ∣ Dot D id c := dot_dvd (by intro w hw; exact layer_dvd (hD hw))
  have hnotboth : ¬(c u = 0 ∧ c v = 0) := by
    rintro ⟨h0, h1⟩
    have hD0 : Dot D id c = 0 := by simpa [h0, h1] using hdot
    rcases Finset.mem_insert.mp hz with rfl|hz
    · exact hz0 h0
    rcases Finset.mem_insert.mp hz with rfl|hz
    · exact hz0 h1
    · exact hz0 (hf c hcD hD0 z hz)
  have eq : Dot D id c + c u * u + c v * v = 0 := by linarith
  have hu0 : c u ≠ 0 := by
    intro hh
    have hv0 : c v ≠ 0 := fun he => hnotboth ⟨hh, he⟩
    obtain ⟨t, ht⟩ := hdvd
    apply outside_ndvd hv
    rcases tern_sign (c v) hcv hv0 with he|he
    · refine ⟨t, ?_⟩
      rw [hh, zero_mul, he, neg_one_mul] at eq
      omega
    · refine ⟨-t, ?_⟩
      rw [hh, zero_mul, he, one_mul] at eq
      rw [mul_neg]
      omega
  have hv0 : c v ≠ 0 := by
    intro hh
    obtain ⟨t, ht⟩ := hdvd
    apply outside_ndvd hu
    rcases tern_sign (c u) hcu hu0 with he|he
    · refine ⟨t, ?_⟩
      rw [hh, zero_mul, he, neg_one_mul] at eq
      omega
    · refine ⟨-t, ?_⟩
      rw [hh, zero_mul, he, one_mul] at eq
      rw [mul_neg]
      omega
  exact ⟨c, hcD, tern_sign _ hcu hu0, tern_sign _ hcv hv0, eq⟩

lemma signed_class {A D : Finset ℤ} {m r : ℤ} {k : ℕ}
    (hn : NoDiss A k) (hD : D ⊆ Layer A m) (hc : D.card + 2 = k)
    (hf : Diss D) (hr : r ∈ Outside A m) :
    ∀ v ∈ Outside A m, m ∣ v - r ∨ m ∣ v + r := by
  intro v hv
  by_cases hvEq : v = r
  · subst v; exact Or.inl (by simp)
  obtain ⟨c, hcoeff, hrsign, hvsign, heq⟩ := pair_relation hn hD hc hf hr hv (Ne.symm hvEq)
  obtain ⟨t, ht⟩ := dot_dvd (S := D) (x := id) (c := c) (by intro z hz; exact layer_dvd (hD hz))
  rcases hrsign with hs|hs <;> rcases hvsign with ht'|ht'
  · right; refine ⟨t, ?_⟩; simp only [hs, ht', neg_one_mul] at heq; omega
  · left; refine ⟨-t, ?_⟩; rw [hs, ht', neg_one_mul, one_mul] at heq; rw [mul_neg]; omega
  · left; refine ⟨t, ?_⟩; rw [hs, ht', one_mul, neg_one_mul] at heq; omega
  · right; refine ⟨-t, ?_⟩; simp only [hs, ht', one_mul] at heq; rw [mul_neg]; omega

def orientSign (m r z : ℤ) : ℤ := if m ∣ z - r then 1 else -1
def oriented (m r z : ℤ) : ℤ := orientSign m r z * z

lemma orient_sign (m r z : ℤ) : Sign (orientSign m r z) := by
  unfold orientSign
  split <;> norm_num [Sign]

lemma orient_residue {m r z : ℤ} (h : m ∣ z - r ∨ m ∣ z + r) :
    m ∣ oriented m r z - r := by
  unfold oriented orientSign
  by_cases h1 : m ∣ z - r
  · rw [if_pos h1]; simpa using h1
  · rw [if_neg h1]
    obtain ⟨t, ht⟩ := h.resolve_left h1
    refine ⟨-t, ?_⟩
    rw [neg_one_mul, mul_neg]
    omega

lemma oriented_inj {R : Finset ℤ} (m r : ℤ) (hp : Pos R) :
    Set.InjOn (oriented m r) (R : Set ℤ) := by
  intro u hu v hv he
  have hu0 := hp u hu
  have hv0 := hp v hv
  unfold oriented at he
  rcases orient_sign m r u with hu'|hu' <;> rcases orient_sign m r v with hv'|hv' <;>
    rw [hu', hv'] at he <;> omega

lemma congruence_sum {S : Finset ℤ} {m r : ℤ} {x c : ℤ → ℤ}
    (hr : ∀ z ∈ S, m ∣ x z - r) (hd : Dot S x c = 0) :
    m ∣ (∑ z ∈ S, c z) * r := by
  have hdiv := dot_dvd (S := S) (x := fun z => x z - r) (c := c) hr
  have heq : Dot S (fun z => x z - r) c =
      Dot S x c - (∑ z ∈ S, c z) * r := by
    unfold Dot
    rw [Finset.sum_mul, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro z hz
    ring
  obtain ⟨t, ht⟩ := hdiv
  refine ⟨-t, ?_⟩
  rw [heq, hd, zero_sub] at ht
  rw [mul_neg]
  omega

lemma aff_orientation_to_diss {U : Finset ℤ} {m r : ℤ} {k : ℕ}
    (hc : U.card = k) (hord : OrderGT m r k)
    (hres : ∀ z ∈ U, m ∣ oriented m r z - r) (hf : Aff (oriented m r) U) :
    Diss U := by
  intro c hcoeff hdot z hz
  let c' : ℤ → ℤ := fun w => c w * orientSign m r w
  have hc' : Coeff U c' := fun w hw => tern_mul_sign _ _ (hcoeff w hw) (orient_sign m r w)
  have hdot' : Dot U (oriented m r) c' = 0 := by
    calc
      Dot U (oriented m r) c' = Dot U id c := by
        unfold Dot
        apply Finset.sum_congr rfl
        intro w hw
        dsimp [c', oriented]
        have hsq := sign_sq _ (orient_sign m r w)
        calc
          c w * orientSign m r w * (orientSign m r w * w) =
              c w * w * (orientSign m r w * orientSign m r w) := by ring
          _ = c w * w := by rw [hsq, mul_one]
      _ = 0 := hdot
  have hdiv := congruence_sum (c := c') hres hdot'
  have ⟨hl, hh⟩ := coeff_sum_bounds hc'
  rw [hc] at hl hh
  have hs : (∑ w ∈ U, c' w) = 0 := by
    by_contra hn
    exact hord _ hl hh hn hdiv
  have hz' := hf c' hc' hs hdot' z hz
  dsimp [c'] at hz'
  have hsign := orient_sign m r z
  rcases hsign with h|h <;> rw [h] at hz' <;> omega

theorem mixed_quotient_core {A D : Finset ℤ} {m r : ℤ} {k : ℕ}
    (hk : 3 ≤ k) (hm : 2 ≤ m) (hp : Pos A) (hn : NoDiss A k)
    (hD : D ⊆ Layer A m) (hc : D.card = k - 2) (hf : Diss D)
    (hr : r ∈ Outside A m) (hord : OrderGT m r k) :
    (∀ v ∈ Outside A m, m ∣ v - r ∨ m ∣ v + r) ∧
    (Outside A m).card ≤ 2 ^ (k - 2) ∧
    NoDiss (Layer A m) (k - 1) := by
  have hclass := signed_class hn hD (by omega) hf hr
  refine ⟨hclass, ?_, ?_⟩
  · apply affine_bound (k - 2) (Outside A m) (oriented m r)
    · exact oriented_inj m r (fun v hv => hp v (outside_subset A m hv))
    · intro U hU hcard hAff
      have hcard' : U.card = k := by omega
      have hres : ∀ z ∈ U, m ∣ oriented m r z - r :=
        fun z hz => orient_residue (hclass z (hU hz))
      exact hn U (hU.trans (outside_subset A m)) hcard'
        (aff_orientation_to_diss hcard' hord hres hAff)
  · intro U hU hUc hUf
    exact no_extension hn hU (by omega) hr hUf

def Span (D : Finset ℤ) (z : ℤ) : Prop :=
  0 < z ∧ ∃ c : ℤ → ℤ, Coeff D c ∧ (Dot D id c = z ∨ Dot D id c = -z)

lemma span_abs_of_dot {D : Finset ℤ} {c : ℤ → ℤ} {z : ℤ}
    (hc : Coeff D c) (hn : z ≠ 0) (he : Dot D id c = z ∨ Dot D id c = -z) :
    Span D |z| := by
  refine ⟨abs_pos.mpr hn, c, hc, ?_⟩
  by_cases hz : 0 ≤ z
  · simpa [abs_of_nonneg hz] using he
  · rw [abs_of_neg (lt_of_not_ge hz)]
    rcases he with h|h
    · right; omega
    · left; exact h

lemma span_le_sum {D : Finset ℤ} {z : ℤ} (hp : Pos D) (h : Span D z) :
    z ≤ ∑ d ∈ D, d := by
  obtain ⟨hz, c, hc, he⟩ := h
  have hupper : Dot D id c ≤ ∑ d ∈ D, d := by
    unfold Dot
    apply Finset.sum_le_sum
    intro d hd
    have hd0 := hp d hd
    rcases hc d hd with h|h|h <;> simp [h] <;> omega
  have hlower : -(∑ d ∈ D, d) ≤ Dot D id c := by
    rw [← Finset.sum_neg_distrib]
    unfold Dot
    apply Finset.sum_le_sum
    intro d hd
    have hd0 := hp d hd
    rcases hc d hd with h|h|h <;> simp [h] <;> omega
  rcases he with h|h <;> omega

lemma mul_sign_is_sign (a b : ℤ) (ha : Sign a) (hb : Sign b) : Sign (a * b) := by
  rcases ha with rfl|rfl <;> rcases hb with rfl|rfl <;> norm_num [Sign]

lemma oriented_pair_span {A D : Finset ℤ} {m r u v : ℤ} {k : ℕ}
    (hk : 3 ≤ k) (hp : Pos A) (hn : NoDiss A k)
    (hD : D ⊆ Layer A m) (hc : D.card = k - 2) (hf : Diss D)
    (hr : r ∈ Outside A m) (hord : OrderGT m r 2)
    (hu : u ∈ Outside A m) (hv : v ∈ Outside A m) (hne : u ≠ v) :
    Span D |oriented m r u - oriented m r v| := by
  have hclass := signed_class hn hD (by omega) hf hr
  have hru := orient_residue (hclass u hu)
  have hrv := orient_residue (hclass v hv)
  have hdiff : oriented m r u - oriented m r v ≠ 0 := by
    intro he
    exact hne (oriented_inj m r (R := Outside A m)
      (fun z hz => hp z (outside_subset A m hz)) hu hv (sub_eq_zero.mp he))
  obtain ⟨c, hcD, hsu, hsv, he⟩ := pair_relation hn hD (by omega) hf hu hv hne
  let a := c u * orientSign m r u
  let b := c v * orientSign m r v
  have ha : Sign a := mul_sign_is_sign _ _ hsu (orient_sign m r u)
  have hb : Sign b := mul_sign_is_sign _ _ hsv (orient_sign m r v)
  have hau : a * oriented m r u = c u * u := by
    dsimp [a, oriented]
    calc
      c u * orientSign m r u * (orientSign m r u * u) =
        c u * u * (orientSign m r u * orientSign m r u) := by ring
      _ = c u * u := by rw [sign_sq _ (orient_sign m r u), mul_one]
  have hbv : b * oriented m r v = c v * v := by
    dsimp [b, oriented]
    calc
      c v * orientSign m r v * (orientSign m r v * v) =
        c v * v * (orientSign m r v * orientSign m r v) := by ring
      _ = c v * v := by rw [sign_sq _ (orient_sign m r v), mul_one]
  have he' : Dot D id c + a * oriented m r u + b * oriented m r v = 0 := by
    rw [hau, hbv]; exact he
  have hdivD : m ∣ Dot D id c := dot_dvd (by intro z hz; exact layer_dvd (hD hz))
  have hdivu : m ∣ a * (oriented m r u - r) := dvd_mul_of_dvd_right hru _
  have hdivv : m ∣ b * (oriented m r v - r) := dvd_mul_of_dvd_right hrv _
  have hdiv : m ∣ (a + b) * r := by
    obtain ⟨d, hd⟩ := hdivD
    obtain ⟨e, he0⟩ := hdivu
    obtain ⟨f, hf0⟩ := hdivv
    refine ⟨-(d + e + f), ?_⟩
    have heq : -(Dot D id c + a * (oriented m r u - r) + b * (oriented m r v - r)) = (a + b) * r := by
      linear_combination -he'
    rw [← heq, hd, he0, hf0]
    ring
  have hsum : a + b = 0 := by
    by_contra hnz
    have hl : -(2 : ℤ) ≤ a + b := by rcases ha with h|h <;> rcases hb with h'|h' <;> omega
    have hh : a + b ≤ (2 : ℤ) := by rcases ha with h|h <;> rcases hb with h'|h' <;> omega
    exact hord _ hl hh hnz hdiv
  apply span_abs_of_dot hcD hdiff
  rcases ha with ha|ha
  · left
    have hb : b = 1 := by omega
    rw [ha, hb, neg_one_mul, one_mul] at he'
    omega
  · right
    have hb : b = -1 := by omega
    rw [ha, hb, one_mul, neg_one_mul] at he'
    omega

def GoodBases (A : Finset ℤ) (m : ℤ) (k : ℕ) (F : Finset (Finset ℤ)) : Prop :=
  ∀ D ∈ F, D ⊆ Layer A m ∧ D.card = k - 2 ∧ Diss D

noncomputable def Common (F : Finset (Finset ℤ)) (M : ℤ) : Finset ℤ := by
  classical
  exact ((Finset.range (M.natAbs + 1)).image (fun q : ℕ => (q : ℤ))).filter
    (fun z => 1 ≤ z ∧ z ≤ M ∧ ∀ D ∈ F, Span D z)

lemma mem_common {F : Finset (Finset ℤ)} {M z : ℤ} :
    z ∈ Common F M ↔ 1 ≤ z ∧ z ≤ M ∧ ∀ D ∈ F, Span D z := by
  classical
  rw [Common, Finset.mem_filter]
  constructor
  · exact fun h => h.2
  · intro h
    exact ⟨Finset.mem_image.mpr ⟨z.toNat, Finset.mem_range.mpr (by omega), by omega⟩, h⟩

lemma common_of_spans {A : Finset ℤ} {F : Finset (Finset ℤ)} {M z : ℤ}
    {m : ℤ} {k : ℕ} (hp : Pos A) (hF : GoodBases A m k F)
    (hne : F.Nonempty) (hM : ∀ D ∈ F, (∑ d ∈ D, d) ≤ M)
    (hs : ∀ D ∈ F, Span D z) : z ∈ Common F M := by
  obtain ⟨D, hD⟩ := hne
  have hz := (hs D hD).1
  have hdpos : Pos D := fun d hd => hp d (layer_subset A m ((hF D hD).1 hd))
  have hbound := (span_le_sum hdpos (hs D hD)).trans (hM D hD)
  exact mem_common.mpr ⟨by omega, hbound, hs⟩

theorem oriented_intersection {A D : Finset ℤ} {F : Finset (Finset ℤ)}
    {m r M : ℤ} {k : ℕ}
    (hk : 3 ≤ k) (hp : Pos A) (hn : NoDiss A k)
    (hD : D ⊆ Layer A m) (hc : D.card = k - 2) (hf : Diss D)
    (hr : r ∈ Outside A m) (hord : OrderGT m r 2)
    (hF : GoodBases A m k F) (hne : F.Nonempty)
    (hM : ∀ T ∈ F, (∑ d ∈ T, d) ≤ M) :
    (∀ u ∈ Outside A m, ∀ v ∈ Outside A m, u ≠ v →
       |oriented m r u - oriented m r v| ∈ Common F M) ∧
    (Outside A m).card ≤ (Common F M).card + 1 := by
  classical
  have hpairs : ∀ u ∈ Outside A m, ∀ v ∈ Outside A m, u ≠ v →
      |oriented m r u - oriented m r v| ∈ Common F M := by
    intro u hu v hv huv
    apply common_of_spans hp hF hne hM
    intro T hT
    obtain ⟨hsub, hcard, hfree⟩ := hF T hT
    exact oriented_pair_span hk hp hn hsub hcard hfree hr hord hu hv huv
  refine ⟨hpairs, ?_⟩
  let R := Outside A m
  let X := R.image (oriented m r)
  have hix := oriented_inj m r (R := R) (fun z hz => hp z (outside_subset A m hz))
  have hXcard : X.card = R.card := Finset.card_image_of_injOn hix
  have hXne : X.Nonempty := ⟨oriented m r r, Finset.mem_image.mpr ⟨r, hr, rfl⟩⟩
  let a := X.min' hXne
  have ha : a ∈ X := Finset.min'_mem X hXne
  let Y := (X.erase a).image (fun z => z - a)
  have hYcard : Y.card = X.card - 1 := by
    dsimp [Y]
    rw [Finset.card_image_of_injective _ (by intro x y h; linarith), Finset.card_erase_of_mem ha]
  have hYsub : Y ⊆ Common F M := by
    intro z hz
    obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hz
    have hwX := (Finset.mem_erase.mp hw).2
    have hlt : a < w := lt_of_le_of_ne (Finset.min'_le X w hwX) (Ne.symm (Finset.mem_erase.mp hw).1)
    obtain ⟨u, hu, huEq⟩ := Finset.mem_image.mp hwX
    obtain ⟨v, hv, hvEq⟩ := Finset.mem_image.mp ha
    have huv : u ≠ v := by intro he; subst v; omega
    have hpair := hpairs u hu v hv huv
    rw [huEq, hvEq, abs_of_nonneg (show 0 ≤ w - a by omega)] at hpair
    exact hpair
  have hle := Finset.card_le_card hYsub
  rw [hYcard, hXcard] at hle
  change R.card ≤ _
  omega

def PairCover (F : Finset (Finset ℤ)) (O : Finset ℤ) : Prop :=
  ∀ u ∈ O, ∀ v ∈ O, u ≠ v → ∀ D ∈ F, Span D (u + v) ∨ Span D |u - v|

theorem even_odd_pair_cover {A O : Finset ℤ} {F : Finset (Finset ℤ)}
    {k : ℕ} (hk : 3 ≤ k) (hp : Pos A) (hn : NoDiss A k)
    (hO : O ⊆ Outside A 2) (hF : GoodBases A 2 k F) :
    PairCover F O := by
  intro u hu v hv huv D hD
  obtain ⟨hsub, hcard, hfree⟩ := hF D hD
  obtain ⟨c, hc, hsu, hsv, he⟩ := pair_relation hn hsub (by omega) hfree (hO hu) (hO hv) huv
  have hu0 := hp u (outside_subset A 2 (hO hu))
  have hv0 := hp v (outside_subset A 2 (hO hv))
  rcases hsu with hs|hs <;> rcases hsv with ht|ht
  · left
    exact ⟨by omega, c, hc, Or.inl (by simp only [hs, ht, neg_one_mul] at he; omega)⟩
  · right
    apply span_abs_of_dot hc (sub_ne_zero.mpr huv)
    left
    rw [hs, ht, neg_one_mul, one_mul] at he
    omega
  · right
    apply span_abs_of_dot hc (sub_ne_zero.mpr huv)
    right
    rw [hs, ht, one_mul, neg_one_mul] at he
    omega
  · left
    exact ⟨by omega, c, hc, Or.inr (by simp only [hs, ht, one_mul] at he; omega)⟩

theorem even_odd_height {A O : Finset ℤ} {F : Finset (Finset ℤ)} {M : ℤ}
    {k : ℕ} (hk : 3 ≤ k) (hp : Pos A) (hn : NoDiss A k)
    (hO : O ⊆ Outside A 2) (hF : GoodBases A 2 k F)
    (hne : F.Nonempty) (hM : ∀ D ∈ F, (∑ d ∈ D, d) ≤ M)
    (hlarge : (Common F M).card + 1 < O.card) :
    (∀ u ∈ O, 1 ≤ u ∧ u ≤ M ∧ u % 2 = 1) ∧ PairCover F O := by
  classical
  have hcover := even_odd_pair_cover hk hp hn hO hF
  refine ⟨?_, hcover⟩
  have hOne : O.Nonempty := Finset.card_pos.mp (by omega)
  let a := O.max' hOne
  have ha : a ∈ O := Finset.max'_mem _ _
  have haM : a ≤ M := by
    by_contra hnot
    let Y := (O.erase a).image (fun v => a - v)
    have hYcard : Y.card = O.card - 1 := by
      dsimp [Y]
      rw [Finset.card_image_of_injective _ (by intro x y h; linarith), Finset.card_erase_of_mem ha]
    have hYsub : Y ⊆ Common F M := by
      intro z hz
      obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hz
      have hvO := (Finset.mem_erase.mp hv).2
      have hva : v < a := lt_of_le_of_ne (Finset.le_max' O v hvO) (Finset.mem_erase.mp hv).1
      have hvpos := hp v (outside_subset A 2 (hO hvO))
      apply common_of_spans hp hF hne hM
      intro D hD
      have hpD : Pos D := fun d hd => hp d (layer_subset A 2 ((hF D hD).1 hd))
      have hpair := hcover a ha v hvO (Ne.symm (Finset.mem_erase.mp hv).1) D hD
      rcases hpair with hsum|hdiff
      · have hle := (span_le_sum hpD hsum).trans (hM D hD)
        omega
      · rwa [abs_of_nonneg (show 0 ≤ a - v by omega)] at hdiff
    have hle := Finset.card_le_card hYsub
    rw [hYcard] at hle
    omega
  intro u hu
  have hu0 := hp u (outside_subset A 2 (hO hu))
  have hnd := outside_ndvd (hO hu)
  have hp2 : u % 2 = 1 := by
    by_contra hh
    apply hnd
    refine ⟨u / 2, ?_⟩
    omega
  exact ⟨by omega, (Finset.le_max' O u hu).trans haM, hp2⟩

noncomputable def AllBases (A : Finset ℤ) (m : ℤ) (k : ℕ) : Finset (Finset ℤ) := by
  classical
  exact (Layer A m).powerset.filter (fun D => D.card = k - 2 ∧ Diss D)

lemma allBases_good (A : Finset ℤ) (m : ℤ) (k : ℕ) :
    GoodBases A m k (AllBases A m k) := by
  classical
  intro D hD
  have h := Finset.mem_filter.mp hD
  exact ⟨Finset.mem_powerset.mp h.1, h.2.1, h.2.2⟩

lemma allBases_nonempty {A D : Finset ℤ} {m : ℤ} {k : ℕ}
    (hD : D ⊆ Layer A m) (hc : D.card = k - 2) (hf : Diss D) :
    (AllBases A m k).Nonempty := by
  classical
  exact ⟨D, Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hD, hc, hf⟩⟩

theorem all_basis_differences {A D : Finset ℤ} {m r M : ℤ} {k : ℕ}
    (hk : 3 ≤ k) (hp : Pos A) (hn : NoDiss A k)
    (hD : D ⊆ Layer A m) (hc : D.card = k - 2) (hf : Diss D)
    (hr : r ∈ Outside A m) (hord : OrderGT m r 2)
    (hM : ∀ T ∈ AllBases A m k, (∑ d ∈ T, d) ≤ M) :
    (∀ u ∈ Outside A m, ∀ v ∈ Outside A m, u ≠ v →
       |oriented m r u - oriented m r v| ∈ Common (AllBases A m k) M) ∧
    (Outside A m).card ≤ (Common (AllBases A m k) M).card + 1 :=
  oriented_intersection hk hp hn hD hc hf hr hord (allBases_good A m k)
    (allBases_nonempty hD hc hf) hM

lemma odd_order8 (r : ℤ) (hr : r % 2 = 1) : OrderGT 8 r 7 := by
  intro t hl hh hn hd
  obtain ⟨a, ha⟩ := hd
  norm_num at hl hh
  interval_cases t <;> omega

theorem layer8_bound {A D : Finset ℤ} {r : ℤ}
    (hp : Pos A) (hn : NoDiss A 7) (hrA : r ∈ A) (hr : r % 2 = 1)
    (hD : D ⊆ Layer A 8) (hc : D.card = 5) (hf : Diss D) :
    (Outside A 8).card ≤ 32 ∧ NoDiss (Layer A 8) 6 ∧
    (∀ v ∈ Outside A 8, v % 2 = 1) := by
  have hrout : r ∈ Outside A 8 := by
    apply Finset.mem_filter.mpr
    refine ⟨hrA, ?_⟩
    rintro ⟨z, hz⟩
    omega
  obtain ⟨hclass, hbound, hno⟩ :=
    mixed_quotient_core (k := 7) (m := 8) (r := r) (by norm_num) (by norm_num) hp hn hD
      (by simpa using hc) hf hrout (odd_order8 r hr)
  refine ⟨by simpa using hbound, by simpa using hno, ?_⟩
  intro v hv
  rcases hclass v hv with ⟨z, hz⟩|⟨z, hz⟩ <;> omega

def Positive32Six : Prop := ∀ S : Finset ℤ, Pos S → 32 ≤ S.card →
  ∃ D ⊆ S, D.card = 6 ∧ Diss D

theorem layer8_exclusion {A D : Finset ℤ} {r : ℤ}
    (hp : Pos A) (hn : NoDiss A 7) (hA : 64 ≤ A.card)
    (hrA : r ∈ A) (hr : r % 2 = 1)
    (hD : D ⊆ Layer A 8) (hc : D.card = 5) (hf : Diss D)
    (h32 : Positive32Six) : False := by
  obtain ⟨hbound, hno, _⟩ := layer8_bound hp hn hrA hr hD hc hf
  have hsum := layer_outside_card A 8
  have hH : 32 ≤ (Layer A 8).card := by omega
  obtain ⟨T, hT, hcT, hfT⟩ := h32 _ (fun z hz => hp z (layer_subset A 8 hz)) hH
  exact hno T hT hcT hfT

theorem list_upper_bound (f : ℝ → ℝ) (xs : List ℝ) :
    ∃ C : ℝ, 0≤C ∧ ∀ x∈xs, f x≤C := by
  induction xs with
  | nil => exact ⟨0, le_rfl, by simp⟩
  | cons a xs ih =>
    obtain ⟨C,hC,h⟩ := ih
    refine ⟨max C (f a), le_trans hC (le_max_left _ _), ?_⟩
    intro x hx
    rcases List.mem_cons.mp hx with hx | hx
    · subst x
      exact le_max_right _ _
    · exact le_trans (h x hx) (le_max_left _ _)

theorem list_positive_margin (xs : List ℝ) (hp : ∀ x∈xs, 0<x) :
    ∃ m : ℝ, 0<m ∧ ∀ x∈xs, m≤x := by
  induction xs with
  | nil => exact ⟨1, by norm_num, by simp⟩
  | cons a xs ih =>
    have ha := hp a (by simp)
    obtain ⟨m,hm,h⟩ := ih (fun x hx => hp x (by simp [hx]))
    refine ⟨min m a, lt_min hm ha, ?_⟩
    intro x hx
    rcases List.mem_cons.mp hx with hx | hx
    · subst x
      exact min_le_right _ _
    · exact le_trans (min_le_left _ _) (h x hx)

theorem positive_rational_linear_map (xs : List ℝ) (hp : ∀ x∈xs, 0<x) :
    ∃ f : ℝ →ₗ[ℚ] ℚ, ∀ x∈xs, 0<f x := by
  classical
  let b := Module.Basis.ofVectorSpace ℚ ℝ
  let Cx : ℝ → ℝ := fun x => (b.repr x).support.sum (fun i => |((b.repr x i : ℚ) : ℝ)|)
  obtain ⟨C,hC,hCx⟩ := list_upper_bound Cx xs
  obtain ⟨m,hm,hmin⟩ := list_positive_margin xs hp
  let δ := m/(C+1)
  have hδ : 0<δ := div_pos hm (by linarith)
  have hδeq : δ*(C+1)=m := by
    dsimp [δ]
    exact div_mul_cancel₀ m (by linarith)
  have hδC : C*δ < m := by nlinarith
  have hrat : ∀ i : Module.Basis.ofVectorSpaceIndex ℚ ℝ,
      ∃ q : ℚ, b i-δ < (q:ℝ) ∧ (q:ℝ)< b i+δ := by
    intro i
    exact exists_rat_btwn (by linarith)
  let q : Module.Basis.ofVectorSpaceIndex ℚ ℝ → ℚ := fun i => Classical.choose (hrat i)
  have hq : ∀ i, |(q i : ℝ)-b i| ≤ δ := by
    intro i
    have hi := Classical.choose_spec (hrat i)
    change b i-δ < (q i:ℝ) ∧ (q i:ℝ)<b i+δ at hi
    exact abs_le.mpr ⟨by linarith [hi.1], by linarith [hi.2]⟩
  let f : ℝ →ₗ[ℚ] ℚ := b.constr ℚ q
  refine ⟨f, ?_⟩
  intro x hx
  have hmap : (f x : ℝ) = (b.repr x).support.sum
      (fun i => ((b.repr x i : ℚ) : ℝ) * (q i : ℝ)) := by
    dsimp [f]
    rw [Module.Basis.constr_apply]
    simp [Finsupp.sum, Rat.smul_def]
  have hxsum : x = (b.repr x).support.sum
      (fun i => ((b.repr x i : ℚ) : ℝ) * b i) := by
    have hr := b.linearCombination_repr x
    simpa [Finsupp.linearCombination_apply, Finsupp.sum, Rat.smul_def] using hr.symm
  have hdif : (f x : ℝ)-x = (b.repr x).support.sum
      (fun i => ((b.repr x i : ℚ) : ℝ)*((q i : ℝ)-b i)) := by
    calc
      (f x : ℝ)-x = (b.repr x).support.sum (fun i => ((b.repr x i : ℚ) : ℝ) * (q i : ℝ)) -
          (b.repr x).support.sum (fun i => ((b.repr x i : ℚ) : ℝ) * b i) :=
        congrArg₂ (fun a c : ℝ => a-c) hmap hxsum
      _ = _ := by simp [Finset.sum_sub_distrib, mul_sub]
  have habs : |(f x : ℝ)-x| ≤ C*δ := by
    rw [hdif]
    calc
      |(b.repr x).support.sum (fun i => ((b.repr x i : ℚ) : ℝ)*((q i : ℝ)-b i))| ≤
          (b.repr x).support.sum (fun i => |((b.repr x i : ℚ) : ℝ)*((q i : ℝ)-b i)|) :=
        Finset.abs_sum_le_sum_abs _ _
      _ ≤ (b.repr x).support.sum (fun i => |((b.repr x i : ℚ) : ℝ)| * δ) := by
        apply Finset.sum_le_sum
        intro i hi
        rw [abs_mul]
        exact mul_le_mul_of_nonneg_left (hq i) (abs_nonneg _)
      _ = Cx x * δ := by simp [Cx, Finset.sum_mul]
      _ ≤ C * δ := mul_le_mul_of_nonneg_right (hCx x hx) hδ.le
  have hh := (abs_lt.mp (lt_of_le_of_lt habs hδC)).1
  have hxm := hmin x hx
  have hfpos : 0 < (f x : ℝ) := by linarith
  exact_mod_cast hfpos


theorem clear_finite_denominators (xs : List ℚ) :
    ∃ D : Nat, 0<D ∧ ∀ q ∈ xs, ∃ z : Int, (z:ℚ) = (D:ℚ)*q := by
  induction xs with
  | nil => exact ⟨1, by decide, by simp⟩
  | cons a xs ih =>
    obtain ⟨D,hD,h⟩ := ih
    refine ⟨D*a.den, Nat.mul_pos hD a.pos, ?_⟩
    intro q hq
    rcases List.mem_cons.mp hq with hq | hq
    · subst q
      refine ⟨(D:Int)*a.num, ?_⟩
      push_cast
      rw [mul_assoc, Rat.den_mul_eq_num]
    · obtain ⟨z,hz⟩ := h q hq
      refine ⟨(a.den:Int)*z,?_⟩
      push_cast
      rw [hz]
      ring


theorem affine_real : (∀ (d : ℕ) (X : Finset ℝ),
    (∀ Y ⊆ X, Y.card = d + 2 →
      ¬ (∀ c : ℝ → ℤ, (∀ z ∈ Y, c z = -1 ∨ c z = 0 ∨ c z = 1) →
        (∑ z ∈ Y, c z) = 0 → (∑ z ∈ Y, (c z : ℝ) * z) = 0 → ∀ z ∈ Y, c z = 0)) →
    X.card ≤ 2 ^ d) := by
  classical
  intro d X hno
  let xs := X.toList
  let diffs := (xs.flatMap (fun x => xs.map (fun y => y-x))).filter (fun z => decide (0<z))
  have hpos : ∀ z∈diffs, 0<z := fun z hz => of_decide_eq_true (List.mem_filter.mp hz).2
  obtain ⟨f,hf⟩ := positive_rational_linear_map diffs hpos
  have hfmono : ∀ x∈xs, ∀ y∈xs, x<y → f x<f y := by
    intro x hx y hy hxy
    have hmem : y-x∈xs.flatMap (fun x => xs.map (fun y => y-x)) :=
      List.mem_flatMap.mpr ⟨x,hx,List.mem_map.mpr ⟨y,hy,rfl⟩⟩
    have hmem2 : y-x∈diffs :=
      List.mem_filter.mpr ⟨hmem,decide_eq_true (sub_pos.mpr hxy)⟩
    have hlt := hf (y-x) hmem2
    have he : 0 < f y - f x := by simpa only [map_sub] using hlt
    exact sub_pos.mp he
  obtain ⟨D,hD,hden⟩ := clear_finite_denominators (xs.map f)
  have hDq : 0<(D:ℚ) := by exact_mod_cast hD
  have hex : ∀ x∈xs, ∃ z:Int, (z:ℚ) = (D:ℚ)*f x := by
    intro x hx
    exact hden (f x) (List.mem_map.mpr ⟨x,hx,rfl⟩)
  let g : ℝ → Int := fun x => if hx:x∈xs then Classical.choose (hex x hx) else 0
  have hg : ∀ x∈xs, (g x:ℚ) = (D:ℚ)*f x := by
    intro x hx
    simp only [g,dif_pos hx]
    exact Classical.choose_spec (hex x hx)
  have hgm : ∀ x∈xs, ∀ y∈xs, x<y → g x<g y := by
    intro x hx y hy hxy
    have hh : (g x:ℚ) < (g y:ℚ) := by
      rw [hg x hx,hg y hy]
      exact mul_lt_mul_of_pos_left (hfmono x hx y hy hxy) hDq
    exact_mod_cast hh
  have hgX (z : ℝ) (hz : z ∈ X) : (g z : ℚ) = (D:ℚ) * f z :=
    hg z (by simpa [xs] using hz)
  have hgi : Set.InjOn g (X : Set ℝ) := by
    intro x hx y hy he
    have hx' : x ∈ xs := by simpa [xs] using hx
    have hy' : y ∈ xs := by simpa [xs] using hy
    rcases lt_trichotomy x y with h | h | h
    · exact False.elim ((ne_of_lt (hgm x hx' y hy' h)) he)
    · exact h
    · exact False.elim ((ne_of_lt (hgm y hy' x hx' h)) he.symm)
  rw [← Finset.card_image_of_injOn hgi]
  apply affine_bound d _ id (by intro x hx y hy h; exact h)
  intro T ht hcard haff
  have pre : ∀ j ∈ T, ∃ x ∈ X, g x = j := fun j hj => Finset.mem_image.mp (ht hj)
  let p : ℤ → ℝ := fun j => if h : j ∈ T then Classical.choose (pre j h) else 0
  have hp (j : ℤ) (hj : j ∈ T) : p j ∈ X ∧ g (p j) = j := by
    simp only [p, dif_pos hj]
    exact Classical.choose_spec (pre j hj)
  have hpi : Set.InjOn p (T : Set ℤ) := by
    intro i hi j hj he
    exact (hp i hi).2.symm.trans ((congrArg g he).trans (hp j hj).2)
  apply hno (T.image p) (by
    intro z hz
    obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp hz
    exact (hp j hj).1) (by rw [Finset.card_image_of_injOn hpi,hcard])
  intro c hc hsum hdot z hz
  obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp hz
  have htern : Coeff T (fun i => c (p i)) := by
    intro i hi
    exact hc _ (Finset.mem_image.mpr ⟨i,hi,rfl⟩)
  rw [Finset.sum_image hpi] at hsum hdot
  refine haff (fun i => c (p i)) htern hsum ?_ j hj
  change (∑ i ∈ T, c (p i) * i) = 0
  have hq : (∑ i ∈ T, (c (p i) : ℚ) * (i : ℚ)) = 0 := by
    calc
      _ = (D : ℚ) * f (∑ i ∈ T, (c (p i) : ℝ) * p i) := by
        rw [map_sum, Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro i hi
        have eq : (i : ℚ) = (D : ℚ) * f (p i) := by
          exact (congrArg (fun z : ℤ => (z : ℚ)) (hp i hi).2.symm).trans (hgX _ (hp i hi).1)
        rw [eq]
        have hlin : f ((c (p i) : ℝ) * p i) = (c (p i) : ℚ) * f (p i) := by
          simpa only [Rat.smul_def, Rat.cast_intCast, Rat.cast_id] using
            f.map_smul (c (p i) : ℚ) (p i)
        rw [hlin]; ring
      _ = 0 := by rw [hdot,map_zero,mul_zero]
  exact_mod_cast hq

lemma first_prefix (O : Finset ℤ) (b : ℕ) (hb : b ≤ O.card) :
    ∃ X ⊆ O, X.card = b ∧ ∀ x ∈ O, ∀ y ∈ X, x < y → x ∈ X := by
  classical
  induction b with
  | zero => exact ⟨∅, Finset.empty_subset _, rfl, by simp⟩
  | succ b ih =>
    obtain ⟨X,hX,hc,hd⟩ := ih (by omega)
    have hc' := Finset.card_sdiff_of_subset hX
    have hn : (O \ X).Nonempty := Finset.card_pos.mp (by omega)
    let t := (O \ X).min' hn
    have ht : t ∈ O \ X := Finset.min'_mem _ _
    obtain ⟨hto,htx⟩ := Finset.mem_sdiff.mp ht
    refine ⟨insert t X, Finset.insert_subset_iff.mpr ⟨hto,hX⟩, ?_, ?_⟩
    · rw [Finset.card_insert_of_notMem htx, hc]
    · intro x hx y hy hxy
      apply Finset.mem_insert.mpr
      right
      rcases Finset.mem_insert.mp hy with rfl|hy
      · by_contra hnot
        have hh : t ≤ x := Finset.min'_le _ x (Finset.mem_sdiff.mpr ⟨hx,hnot⟩)
        omega
      · exact hd x hx y hy hxy

theorem palette_budget : (∀ (O C : Finset ℤ) (P : Finset (ℤ × ℤ)),
    (∀ z ∈ O, 0 < z) →
    (∀ x ∈ O, ∀ y ∈ O, x ≠ y →
      x + y ∈ C ∨ |x-y| ∈ C ∨
      (∃ a b : ℤ, (a,b) ∈ P ∧ a + b = x+y+|x-y| ∧ |a-b| = x+y-|x-y|)) →
    (O.card - C.card) * (O.card - C.card - 1) / 2 ≤ P.card) := by
  classical
  intro O C P hp he
  by_cases hn : O.card < C.card
  · have h0 : O.card - C.card = 0 := Nat.sub_eq_zero_of_le hn.le
    rw [h0]; simp
  obtain ⟨X,hX,hxcard,down⟩ := first_prefix O C.card (by omega)
  let Y := O \ X
  let B := Y ×ˢ C
  let Z := (X ×ˢ X) ∪ Y.image (fun u => (u,u))
  let L := B.image (fun p => (p.1, |p.1 - p.2|))
  let R := L.image (fun p => (p.2,p.1))
  let U := P.image (fun p => ((p.1 + p.2)/2, |p.1-p.2|/2))
  let V := P.image (fun p => (|p.1-p.2|/2, (p.1+p.2)/2))
  have cm (x y : ℤ) (hx : x ∈ O) (hy : y ∈ O) (hlt : y < x)
      (hnx : ¬(x ∈ X ∧ y ∈ X)) (hlabel : x + y ∈ C ∨ x-y ∈ C) : (x,y) ∈ L := by
    have hy' : 0 < y := hp y hy
    have hR : x ∈ Y := Finset.mem_sdiff.mpr ⟨hx,fun h => hnx ⟨h,down y hy x h hlt⟩⟩
    apply Finset.mem_image.mpr
    rcases hlabel with hs|hd
    · refine ⟨(x,x+y),Finset.mem_product.mpr ⟨hR,hs⟩,?_⟩
      change (x, |x - (x+y)|) = (x,y)
      rw [abs_of_nonpos (show x - (x+y) ≤ 0 by omega)]
      exact Prod.ext rfl (show -(x-(x+y)) = y by omega)
    · refine ⟨(x,x-y),Finset.mem_product.mpr ⟨hR,hd⟩,?_⟩
      change (x, |x - (x-y)|) = (x,y)
      rw [abs_of_nonneg (show 0 ≤ x - (x-y) by omega)]
      exact Prod.ext rfl (show x-(x-y) = y by omega)
  have sub : O ×ˢ O ⊆ Z ∪ L ∪ R ∪ U ∪ V := by
    rintro ⟨x,y⟩ hxy
    obtain ⟨hx,hy⟩ := Finset.mem_product.mp hxy
    have px := hp x hx
    have py := hp y hy
    rw [Finset.mem_union,Finset.mem_union,Finset.mem_union,Finset.mem_union]
    by_cases hxx : x ∈ X ∧ y ∈ X
    · exact Or.inl (Or.inl (Or.inl (Or.inl (Finset.mem_union.mpr (Or.inl (Finset.mem_product.mpr hxx))))))
    by_cases e : x = y
    · subst y
      have hx' : x ∈ Y := Finset.mem_sdiff.mpr ⟨hx,fun h => hxx ⟨h,h⟩⟩
      exact Or.inl (Or.inl (Or.inl (Or.inl (Finset.mem_union.mpr (Or.inr (Finset.mem_image.mpr ⟨x,hx',rfl⟩))))))
    by_cases hlabel : x+y ∈ C ∨ |x-y| ∈ C
    · rcases lt_or_gt_of_ne e with h|h
      · rw [abs_of_nonpos (show x-y ≤ 0 by omega),neg_sub,add_comm x y] at hlabel
        have hr : (y,x) ∈ L := cm y x hy hx h (fun hh => hxx ⟨hh.2,hh.1⟩) hlabel
        exact Or.inl (Or.inl (Or.inr (Finset.mem_image.mpr ⟨(y,x),hr,rfl⟩)))
      · rw [abs_of_nonneg (show 0 ≤ x-y by omega)] at hlabel
        exact Or.inl (Or.inl (Or.inl (Or.inr (cm x y hx hy h hxx hlabel))))
    have s : x+y ∉ C := fun h => hlabel (Or.inl h)
    have d : |x-y| ∉ C := fun h => hlabel (Or.inr h)
    have ex := ((he x hx y hy e).resolve_left s).resolve_left d
    obtain ⟨a,b,hab,hsum,hdiff⟩ := ex
    rcases lt_or_gt_of_ne e with h|h
    · right
      apply Finset.mem_image.mpr
      refine ⟨(a,b),hab,?_⟩
      change (|a-b|/2,(a+b)/2) = (x,y)
      rw [hdiff,hsum,abs_of_nonpos (show x-y ≤ 0 by omega)]
      apply Prod.ext <;> dsimp <;> omega
    · left; right
      apply Finset.mem_image.mpr
      refine ⟨(a,b),hab,?_⟩
      change ((a+b)/2,|a-b|/2) = (x,y)
      rw [hdiff,hsum,abs_of_nonneg (show 0 ≤ x-y by omega)]
      apply Prod.ext <;> dsimp <;> omega
  have h0 : Z.card ≤ X.card * X.card + Y.card := by
    refine (Finset.card_union_le _ _).trans ?_
    rw [Finset.card_product]
    exact Nat.add_le_add (Nat.le_refl _) Finset.card_image_le
  have h1 : L.card ≤ B.card := Finset.card_image_le
  have h2 : R.card ≤ L.card := Finset.card_image_le
  have h3 : U.card ≤ P.card := Finset.card_image_le
  have h4 : V.card ≤ P.card := Finset.card_image_le
  have bcard : B.card = Y.card * C.card := Finset.card_product _ _
  have h5 := Finset.card_le_card sub
  rw [Finset.card_product] at h5
  have h6 := Finset.card_union_le (Z ∪ L ∪ R ∪ U) V
  have h7 := Finset.card_union_le (Z ∪ L ∪ R) U
  have h8 := Finset.card_union_le (Z ∪ L) R
  have h9 := Finset.card_union_le Z L
  have hy : Y.card = O.card - C.card := by
    dsimp [Y]; rw [Finset.card_sdiff_of_subset hX,hxcard]
  have hs : O.card = C.card + Y.card := by omega
  have hpw : O.card * O.card = X.card * X.card + 2 * (Y.card * C.card) + Y.card * Y.card := by
    rw [hs,hxcard]; ring
  change (O.card - C.card) * (O.card - C.card - 1) / 2 ≤ _
  rw [← hy,Nat.mul_sub_left_distrib,Nat.mul_one]
  omega

theorem sharp_two_spans : (∀ (O S T : Finset ℤ), (∀ z ∈ O, 0 < z) →
    (∀ u ∈ O, ∀ v ∈ O, u ≠ v →
      (u + v ∈ S ∨ |u - v| ∈ S) ∧ (u + v ∈ T ∨ |u - v| ∈ T)) →
    (O.card - (S ∩ T).card) * (O.card - (S ∩ T).card - 1) / 2 ≤ (S \ T).card * (T \ S).card) := by
  classical
  intro O S T hp he
  let P := (S \ T) ×ˢ (T \ S)
  have hP : P.card = (S \ T).card * (T \ S).card := Finset.card_product _ _
  rw [← hP]
  apply palette_budget O (S ∩ T) P hp
  intro x hx y hy e
  have px := hp x hx
  have py := hp y hy
  by_cases s : x+y ∈ S ∩ T
  · exact Or.inl s
  by_cases d : |x-y| ∈ S ∩ T
  · exact Or.inr (Or.inl d)
  right; right
  have sm : |x-y| ≤ x+y := abs_le.mpr ⟨by omega,by omega⟩
  rcases he x hx y hy e with ⟨hs|hs,ht|ht⟩
  · exact (s (Finset.mem_inter.mpr ⟨hs,ht⟩)).elim
  · exact ⟨x+y,|x-y|,Finset.mem_product.mpr ⟨Finset.mem_sdiff.mpr ⟨hs,fun h => s (Finset.mem_inter.mpr ⟨hs,h⟩)⟩,Finset.mem_sdiff.mpr ⟨ht,fun h => d (Finset.mem_inter.mpr ⟨h,ht⟩)⟩⟩,rfl,abs_of_nonneg (show 0 ≤ x+y-|x-y| by omega)⟩
  · refine ⟨|x-y|,x+y,Finset.mem_product.mpr ⟨Finset.mem_sdiff.mpr ⟨hs,fun h => d (Finset.mem_inter.mpr ⟨hs,h⟩)⟩,Finset.mem_sdiff.mpr ⟨ht,fun h => s (Finset.mem_inter.mpr ⟨h,ht⟩)⟩⟩,by omega,?_⟩
    rw [abs_of_nonpos (show |x-y|-(x+y) ≤ 0 by omega)]
    omega
  · exact (d (Finset.mem_inter.mpr ⟨hs,ht⟩)).elim


theorem all_palette_cover : (∀ (O L C : Finset ℤ) (F : Finset (Finset ℤ)),
    (∀ x ∈ O, 0 < x) → (∀ T ∈ F, T ⊆ L) →
    (∀ z : ℤ, z ∈ C ↔ ∀ T ∈ F, z ∈ T) →
    (∀ x ∈ O, ∀ y ∈ O, x ≠ y → ∀ T ∈ F, x+y ∈ T ∨ |x-y| ∈ T) →
    (O.card - C.card) * (O.card - C.card - 1) / 2 ≤
     (((L \ C) ×ˢ (L \ C)).filter (fun p => p.2 < p.1 ∧ ∀ T ∈ F, p.1 ∈ T ∨ p.2 ∈ T)).card) := by
  classical
  intro O L C F hp hL hC hh
  apply palette_budget O C _ hp
  intro x hx y hy he
  have px := hp x hx
  have py := hp y hy
  have h := hh x hx y hy he
  by_cases hs : x+y ∈ C
  · exact Or.inl hs
  by_cases hd : |x-y| ∈ C
  · exact Or.inr (Or.inl hd)
  have ha : x+y ∈ L := by
    by_contra hn
    apply hd
    exact (hC _).mpr (fun T ht => (h T ht).resolve_left (fun e => hn (hL T ht e)))
  have hb : |x-y| ∈ L := by
    by_contra hn
    apply hs
    exact (hC _).mpr (fun T ht => (h T ht).resolve_right (fun e => hn (hL T ht e)))
  have hlt : |x-y| < x+y := abs_lt.mpr ⟨by omega,by omega⟩
  refine Or.inr (Or.inr ⟨x+y, |x-y|,?_,rfl,abs_of_nonneg (show 0 ≤ x+y-|x-y| by omega)⟩)
  exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
    ⟨Finset.mem_sdiff.mpr ⟨ha,hs⟩,Finset.mem_sdiff.mpr ⟨hb,hd⟩⟩,hlt,h⟩

end A2MixedLayer

open A2MixedLayer

theorem mixed_quotient_complete :
  (∀ (A D : Finset ℤ) (m r : ℤ) (k : ℕ),
    3 ≤ k → 2 ≤ m → (∀ z ∈ A, 0 < z) → (∀ U ⊆ A, U.card = k → ¬ (∀ c : ℤ → ℤ, (∀ z ∈ U, c z = -1 ∨ c z = 0 ∨ c z = 1) → (∑ z ∈ U, c z * z) = 0 → ∀ z ∈ U, c z = 0)) →
    D ⊆ (A.filter (fun z => m ∣ z)) → D.card = k - 2 → (∀ c : ℤ → ℤ, (∀ z ∈ D, c z = -1 ∨ c z = 0 ∨ c z = 1) → (∑ z ∈ D, c z * z) = 0 → ∀ z ∈ D, c z = 0) → r ∈ (A.filter (fun z => ¬ m ∣ z)) → (∀ t : ℤ, -(k : ℤ) ≤ t → t ≤ (k : ℤ) → t ≠ 0 → ¬ m ∣ t * r) →
    (∀ v ∈ (A.filter (fun z => ¬ m ∣ z)), m ∣ v - r ∨ m ∣ v + r) ∧
    (A.filter (fun z => ¬ m ∣ z)).card ≤ 2 ^ (k - 2) ∧ (∀ U ⊆ (A.filter (fun z => m ∣ z)), U.card = k - 1 → ¬ (∀ c : ℤ → ℤ, (∀ z ∈ U, c z = -1 ∨ c z = 0 ∨ c z = 1) → (∑ z ∈ U, c z * z) = 0 → ∀ z ∈ U, c z = 0))) ∧
  (∀ (A D : Finset ℤ) (m r : ℤ) (k : ℕ),
    3 ≤ k → (∀ z ∈ A, 0 < z) → (∀ U ⊆ A, U.card = k → ¬ (∀ c : ℤ → ℤ, (∀ z ∈ U, c z = -1 ∨ c z = 0 ∨ c z = 1) → (∑ z ∈ U, c z * z) = 0 → ∀ z ∈ U, c z = 0)) →
    D ⊆ (A.filter (fun z => m ∣ z)) → D.card = k - 2 → (∀ c : ℤ → ℤ, (∀ z ∈ D, c z = -1 ∨ c z = 0 ∨ c z = 1) → (∑ z ∈ D, c z * z) = 0 → ∀ z ∈ D, c z = 0) → r ∈ (A.filter (fun z => ¬ m ∣ z)) → (∀ t : ℤ, -(2 : ℤ) ≤ t → t ≤ (2 : ℤ) → t ≠ 0 → ¬ m ∣ t * r) →
    ∃ C : Finset ℤ,
      (∀ y : ℤ, y ∈ C ↔ ∀ T ⊆ (A.filter (fun z => m ∣ z)), T.card = k - 2 → (∀ c : ℤ → ℤ, (∀ z ∈ T, c z = -1 ∨ c z = 0 ∨ c z = 1) → (∑ z ∈ T, c z * z) = 0 → ∀ z ∈ T, c z = 0) → (0 < y ∧ ∃ c : ℤ → ℤ, (∀ z ∈ T, c z = -1 ∨ c z = 0 ∨ c z = 1) ∧ ((∑ z ∈ T, c z * z) = y ∨ (∑ z ∈ T, c z * z) = -y))) ∧
      (∀ u ∈ (A.filter (fun z => ¬ m ∣ z)), ∀ v ∈ (A.filter (fun z => ¬ m ∣ z)), u ≠ v → |((if m ∣ u - r then (1 : ℤ) else -1) * u) - ((if m ∣ v - r then (1 : ℤ) else -1) * v)| ∈ C) ∧
      (A.filter (fun z => ¬ m ∣ z)).card ≤ C.card + 1) ∧
  (∀ (A O : Finset ℤ) (F : Finset (Finset ℤ)) (M : ℤ) (k : ℕ),
    3 ≤ k → (∀ z ∈ A, 0 < z) → (∀ U ⊆ A, U.card = k → ¬ (∀ c : ℤ → ℤ, (∀ z ∈ U, c z = -1 ∨ c z = 0 ∨ c z = 1) → (∑ z ∈ U, c z * z) = 0 → ∀ z ∈ U, c z = 0)) →
    O ⊆ (A.filter (fun z => ¬ 2 ∣ z)) → (∀ D ∈ F, D ⊆ (A.filter (fun z => 2 ∣ z)) ∧ D.card = k - 2 ∧ (∀ c : ℤ → ℤ, (∀ z ∈ D, c z = -1 ∨ c z = 0 ∨ c z = 1) → (∑ z ∈ D, c z * z) = 0 → ∀ z ∈ D, c z = 0)) →
    F.Nonempty → (∀ D ∈ F, (∑ d ∈ D, d) ≤ M) →
    (∀ u ∈ O, ∀ v ∈ O, u ≠ v → ∀ D ∈ F, (0 < (u + v) ∧ ∃ c : ℤ → ℤ, (∀ z ∈ D, c z = -1 ∨ c z = 0 ∨ c z = 1) ∧ ((∑ z ∈ D, c z * z) = (u + v) ∨ (∑ z ∈ D, c z * z) = -(u + v))) ∨ (0 < |u - v| ∧ ∃ c : ℤ → ℤ, (∀ z ∈ D, c z = -1 ∨ c z = 0 ∨ c z = 1) ∧ ((∑ z ∈ D, c z * z) = |u - v| ∨ (∑ z ∈ D, c z * z) = -|u - v|))) ∧
    ∃ C : Finset ℤ, (∀ y : ℤ, y ∈ C ↔ ∀ D ∈ F, (0 < y ∧ ∃ c : ℤ → ℤ, (∀ z ∈ D, c z = -1 ∨ c z = 0 ∨ c z = 1) ∧ ((∑ z ∈ D, c z * z) = y ∨ (∑ z ∈ D, c z * z) = -y))) ∧
      (C.card + 1 < O.card → ∀ u ∈ O, 1 ≤ u ∧ u ≤ M ∧ u % 2 = 1)) ∧
  (∀ (A D : Finset ℤ) (r : ℤ),
    (∀ z ∈ A, 0 < z) → (∀ U ⊆ A, U.card = 7 → ¬ (∀ c : ℤ → ℤ, (∀ z ∈ U, c z = -1 ∨ c z = 0 ∨ c z = 1) → (∑ z ∈ U, c z * z) = 0 → ∀ z ∈ U, c z = 0)) → r ∈ A → r % 2 = 1 →
    D ⊆ (A.filter (fun z => 8 ∣ z)) → D.card = 5 → (∀ c : ℤ → ℤ, (∀ z ∈ D, c z = -1 ∨ c z = 0 ∨ c z = 1) → (∑ z ∈ D, c z * z) = 0 → ∀ z ∈ D, c z = 0) →
    (A.filter (fun z => ¬ 8 ∣ z)).card ≤ 32 ∧ (∀ U ⊆ (A.filter (fun z => 8 ∣ z)), U.card = 6 → ¬ (∀ c : ℤ → ℤ, (∀ z ∈ U, c z = -1 ∨ c z = 0 ∨ c z = 1) → (∑ z ∈ U, c z * z) = 0 → ∀ z ∈ U, c z = 0)) ∧
    (∀ v ∈ (A.filter (fun z => ¬ 8 ∣ z)), v % 2 = 1) ∧
    (64 ≤ A.card → 32 ≤ (A.filter (fun z => 8 ∣ z)).card ∧
      ((∀ S : Finset ℤ, (∀ z ∈ S, 0 < z) → 32 ≤ S.card → ∃ T ⊆ S, T.card = 6 ∧ (∀ c : ℤ → ℤ, (∀ z ∈ T, c z = -1 ∨ c z = 0 ∨ c z = 1) → (∑ z ∈ T, c z * z) = 0 → ∀ z ∈ T, c z = 0)) → False))) ∧
  (∀ (d : ℕ) (X : Finset ℝ),
    (∀ Y ⊆ X, Y.card = d + 2 →
      ¬ (∀ c : ℝ → ℤ, (∀ z ∈ Y, c z = -1 ∨ c z = 0 ∨ c z = 1) →
        (∑ z ∈ Y, c z) = 0 → (∑ z ∈ Y, (c z : ℝ) * z) = 0 → ∀ z ∈ Y, c z = 0)) →
    X.card ≤ 2 ^ d) ∧
  (∀ (O C : Finset ℤ) (P : Finset (ℤ × ℤ)),
    (∀ z ∈ O, 0 < z) →
    (∀ x ∈ O, ∀ y ∈ O, x ≠ y →
      x + y ∈ C ∨ |x-y| ∈ C ∨
      (∃ a b : ℤ, (a,b) ∈ P ∧ a + b = x+y+|x-y| ∧ |a-b| = x+y-|x-y|)) →
    (O.card - C.card) * (O.card - C.card - 1) / 2 ≤ P.card) ∧
  (∀ (O S T : Finset ℤ), (∀ z ∈ O, 0 < z) →
    (∀ u ∈ O, ∀ v ∈ O, u ≠ v →
      (u + v ∈ S ∨ |u - v| ∈ S) ∧ (u + v ∈ T ∨ |u - v| ∈ T)) →
    (O.card - (S ∩ T).card) * (O.card - (S ∩ T).card - 1) / 2 ≤ (S \ T).card * (T \ S).card) ∧
  (∀ (O L C : Finset ℤ) (F : Finset (Finset ℤ)),
    (∀ x ∈ O, 0 < x) → (∀ T ∈ F, T ⊆ L) →
    (∀ z : ℤ, z ∈ C ↔ ∀ T ∈ F, z ∈ T) →
    (∀ x ∈ O, ∀ y ∈ O, x ≠ y → ∀ T ∈ F, x+y ∈ T ∨ |x-y| ∈ T) →
    (O.card - C.card) * (O.card - C.card - 1) / 2 ≤
     (((L \ C) ×ˢ (L \ C)).filter (fun p => p.2 < p.1 ∧ ∀ T ∈ F, p.1 ∈ T ∨ p.2 ∈ T)).card) ∧
  (∀ (A D : Finset ℤ) (r : ℤ),
    (∀ U ⊆ A, U.card = 7 → ¬ (∀ c : ℤ → ℤ, (∀ z ∈ U, c z = -1 ∨ c z = 0 ∨ c z = 1) → (∑ z ∈ U, c z * z) = 0 → ∀ z ∈ U, c z = 0)) → r ∈ A → r % 2 = 1 →
    D ⊆ (A.filter (fun z => 4 ∣ z)) → D.card = 5 → (∀ c : ℤ → ℤ, (∀ z ∈ D, c z = -1 ∨ c z = 0 ∨ c z = 1) → (∑ z ∈ D, c z * z) = 0 → ∀ z ∈ D, c z = 0) → ∀ v ∈ (A.filter (fun z => ¬ 4 ∣ z)), v % 2 = 1) ∧
  (∀ (A : Finset ℤ) (r v w : ℤ),
    (∀ U ⊆ A, U.card = 7 → ¬ (∀ c : ℤ → ℤ, (∀ z ∈ U, c z = -1 ∨ c z = 0 ∨ c z = 1) → (∑ z ∈ U, c z * z) = 0 → ∀ z ∈ U, c z = 0)) → r ∈ A → ¬ 2 ∣ r → v ∈ A → 2 ∣ v → ¬ 4 ∣ v →
    w ∈ A → 4 ∣ w → ¬ 8 ∣ w → (∀ U ⊆ (A.filter (fun z => 8 ∣ z)), U.card = 4 → ¬ (∀ c : ℤ → ℤ, (∀ z ∈ U, c z = -1 ∨ c z = 0 ∨ c z = 1) → (∑ z ∈ U, c z * z) = 0 → ∀ z ∈ U, c z = 0))) := by
  classical
  refine ⟨?_, ?_, ?_, ?_, affine_real, palette_budget, sharp_two_spans, all_palette_cover, ?_, ?_⟩
  · intro A D m r k hk hm hp hn hD hc hf hr hord
    exact mixed_quotient_core (A := A) (D := D) (m := m) (k := k) (r := r)
      hk hm hp hn hD hc hf hr hord
  · intro A D m r k hk hp hn hD hc hf hr hord
    let F := AllBases A m k
    have he : F.Nonempty := allBases_nonempty (A := A) (D := D) (m := m) (k := k) hD hc hf
    have hF : GoodBases A m k F := allBases_good A m k
    let M := ∑ z ∈ A, z
    have hM : ∀ T ∈ F, (∑ d ∈ T, d) ≤ M := by
      intro T hT
      have ht : T ⊆ A := (hF T hT).1.trans (layer_subset A m)
      exact Finset.sum_le_sum_of_subset_of_nonneg ht (fun i hi _ => (hp i hi).le)
    obtain ⟨hd,hcard⟩ := all_basis_differences (A:=A) (D:=D) (m:=m) (r:=r) (k:=k) (M:=M)
      hk hp hn hD hc hf hr hord hM
    refine ⟨Common F M, ?_, hd, hcard⟩
    intro y
    constructor
    · intro hy T hT hTc ht
      have hm : T ∈ F := Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hT,hTc,ht⟩
      exact (mem_common.mp hy).2.2 T hm
    · intro hy
      apply common_of_spans (A:=A) (m:=m) (k:=k) hp hF he hM
      intro T ht
      obtain ⟨hT,hcT,hfT⟩ := hF T ht
      exact hy T hT hcT hfT
  · intro A O F M k hk hp hn hO hF he hM
    refine ⟨even_odd_pair_cover (A:=A) (O:=O) (F:=F) (k:=k) hk hp hn hO hF,
      Common F M, ?_, ?_⟩
    · intro y
      exact ⟨fun hy => (mem_common.mp hy).2.2,
        fun hy => common_of_spans (A:=A) (m:=2) (k:=k) hp hF he hM hy⟩
    · intro hl
      exact (even_odd_height (A:=A) (O:=O) (F:=F) (k:=k) (M:=M) hk hp hn hO hF he hM hl).1
  · intro A D r hp hn hrA hr hD hc hf
    obtain ⟨hb,hno,ho⟩ := layer8_bound (A:=A) (D:=D) (r:=r) hp hn hrA hr hD hc hf
    refine ⟨hb,hno,ho,?_⟩
    intro hA
    have hsum := layer_outside_card A 8
    have hcard : 32 ≤ (Layer A 8).card := by omega
    exact ⟨hcard,fun h32 => layer8_exclusion (A:=A) (D:=D) (r:=r) hp hn hA hrA hr hD hc hf h32⟩
  · intro A D r hn hr ho hD hc hf v hv
    have hr' : r ∈ Outside A 4 := by
      apply Finset.mem_filter.mpr
      refine ⟨hr,?_⟩
      rintro ⟨u,hu⟩
      omega
    have hs := signed_class (A:=A) (D:=D) (m:=4) (r:=r) (k:=7) hn hD (by omega) hf hr' v hv
    rcases hs with ⟨u,hu⟩|⟨u,hu⟩ <;> omega
  · intro A r v w hn hr hor hv hv2 hv4 hw hw4 hw8
    have h2 : r ∈ Outside A 2 := Finset.mem_filter.mpr ⟨hr,hor⟩
    have h4 : v ∈ Outside (Layer A 2) 4 :=
      Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨hv,hv2⟩,hv4⟩
    have h8 : w ∈ Outside (Layer A 4) 8 :=
      Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨hw,hw4⟩,hw8⟩
    have hno6 : NoDiss (Layer A 2) 6 := by
      intro T hT hc hf
      exact no_extension (A:=A) (D:=T) (m:=2) (k:=7) hn hT (by omega) h2 hf
    have nested {m n : ℤ} (hm : m ∣ n) : Layer A n ⊆ Layer (Layer A m) n := by
      intro z hz
      have hz' := Finset.mem_filter.mp hz
      exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨hz'.1,dvd_trans hm hz'.2⟩,hz'.2⟩
    have hno5 : NoDiss (Layer A 4) 5 := by
      intro T hT hc hf
      exact no_extension (D:=T) (m:=4) (k:=6) hno6
        (hT.trans (nested (show (2 : ℤ) ∣ 4 by decide))) (by omega) h4 hf
    intro T hT hc hf
    exact no_extension (D:=T) (m:=8) (k:=5) hno5
      (hT.trans (nested (show (4 : ℤ) ∣ 8 by decide))) (by omega) h8 hf
