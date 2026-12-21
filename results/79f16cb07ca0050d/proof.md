import Mathlib.Data.Finset.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Image
import Mathlib.Data.Fintype.Fin
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset

namespace Odd50EnvelopeConeCore

lemma cone_inv_pos (t0 t1 t2 t3 t4 t5 : ℤ)
    (_h0 : 0 < t0) (h1 : 0 < t1) (h2 : 0 < t2) (h3 : 0 < t3) (_h4 : 0 < t4) (_h5 : 0 < t5)
    (hs11 : 2 * t1 + t2 - t4 < 0)
    (hs45 : 2 * t1 + 2 * t2 + t3 - t5 < 0)
    (hs36 : -2 * t0 + t2 + 2 * t3 + 2 * t4 + t5 < 0) :
    ∃ l0 l1 l2 l3 l4 l5 : ℤ,
      0 < l0 ∧ 0 < l1 ∧ 0 < l2 ∧ 0 < l3 ∧ 0 < l4 ∧ 0 < l5 ∧
      2 * t0 = l0 + l1 + 3 * l2 + 5 * l3 + l4 + 3 * l5 ∧
      2 * t1 = l5 ∧
      2 * t2 = 2 * l3 ∧
      2 * t3 = 2 * l2 ∧
      2 * t4 = 2 * l3 + l4 + 2 * l5 ∧
      2 * t5 = 2 * l0 + 2 * l2 + 4 * l3 + 2 * l5 := by
  refine ⟨-2 * t1 - 2 * t2 - t3 + t5, 2 * t0 - t2 - 2 * t3 - 2 * t4 - t5,
    t3, t2, -4 * t1 - 2 * t2 + 2 * t4, 2 * t1,
    by omega, by omega, by omega, by omega, by omega, by omega,
    by omega, by omega, by omega, by omega, by omega, by omega⟩

private lemma sum_mul_odd_mod2 {m : ℕ} (B v : Fin m → ℤ)
    (hodd : ∀ i, B i % 2 = 1) (s : Finset (Fin m)) :
    (s.sum (fun i => v i * B i)) % 2 = (s.sum v) % 2 := by
  classical
  refine Finset.induction_on s ?_ ?_
  · simp
  · intro a s ha ih
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    have hBa : ∃ q : ℤ, B a = 2 * q + 1 := ⟨B a / 2, by have h1 := hodd a; omega⟩
    rcases hBa with ⟨q, hBa⟩
    have hmul : v a * B a = 2 * (v a * q) + v a := by
      rw [hBa, mul_add, mul_one, ← mul_assoc, mul_comm (v a) 2, mul_assoc]
    rw [hmul]
    have h1 : (s.sum (fun i => v i * B i)) % 2 = (s.sum v) % 2 := ih
    change (2 * (v a * q) + v a + s.sum (fun i => v i * B i)) % 2 = (v a + s.sum v) % 2
    omega

lemma odd_sum_nonzero_on_odd (m : ℕ) (B v : Fin m → ℤ)
    (hodd : ∀ i, B i % 2 = 1)
    (hv : (Finset.univ.sum v) % 2 = 1) :
    Finset.univ.sum (fun i => v i * B i) ≠ 0 := by
  intro hz
  have hmod := sum_mul_odd_mod2 B v hodd Finset.univ
  rw [hz, hv] at hmod
  omega

lemma pivot_elim_equiv (m : ℕ) (B q v : Fin m → ℤ) (p : Fin m)
    (hqp : q p ≠ 0) (hqB : Finset.univ.sum (fun i => q i * B i) = 0) :
    Finset.univ.sum (fun i => (q p * v i - v p * q i) * B i) =
      q p * Finset.univ.sum (fun i => v i * B i) ∧
    ((Finset.univ.sum (fun i => (q p * v i - v p * q i) * B i) = 0) ↔
      (Finset.univ.sum (fun i => v i * B i) = 0)) ∧
    (∀ (d : ℤ) (u : Fin m → ℤ), d ≠ 0 →
      (∀ i, q p * v i - v p * q i = d * u i) →
      ((Finset.univ.sum (fun i => u i * B i) = 0) ↔
        (Finset.univ.sum (fun i => v i * B i) = 0))) := by
  have hid : Finset.univ.sum (fun i => (q p * v i - v p * q i) * B i) =
      q p * Finset.univ.sum (fun i => v i * B i) := by
    have hrew : ∀ i ∈ (Finset.univ : Finset (Fin m)),
        (q p * v i - v p * q i) * B i =
        q p * (v i * B i) - v p * (q i * B i) := by
      intro i _
      rw [sub_mul, mul_assoc, mul_assoc]
    rw [Finset.sum_congr rfl hrew, Finset.sum_sub_distrib,
      ← Finset.mul_sum, ← Finset.mul_sum, hqB, mul_zero, sub_zero]
  refine ⟨hid, ?_, ?_⟩
  · rw [hid]
    constructor
    · intro h
      exact (mul_eq_zero.mp h).resolve_left hqp
    · intro h
      rw [h, mul_zero]
  · intro d u hd hdu
    have hduSum : Finset.univ.sum (fun i => (q p * v i - v p * q i) * B i) =
        d * Finset.univ.sum (fun i => u i * B i) := by
      have hrew : ∀ i ∈ (Finset.univ : Finset (Fin m)),
          (q p * v i - v p * q i) * B i = d * (u i * B i) := by
        intro i _
        rw [hdu i, mul_assoc]
      rw [Finset.sum_congr rfl hrew, ← Finset.mul_sum]
    rw [hid] at hduSum
    constructor
    · intro hu
      rw [hu, mul_zero] at hduSum
      exact (mul_eq_zero.mp hduSum).resolve_left hqp
    · intro hv
      rw [hv, mul_zero] at hduSum
      exact (mul_eq_zero.mp hduSum.symm).resolve_left hd

lemma cone_sign_exclusion (k : ℕ) (r : Fin k → Fin 6 → ℤ) (lam : Fin k → ℤ)
    (t g : Fin 6 → ℤ) (c : ℤ)
    (hc : 0 < c) (hlam : ∀ j, 0 < lam j)
    (ht : ∀ i, c * t i = Finset.univ.sum (fun j => lam j * r j i))
    (hsign :
      ((∀ j, 0 ≤ Finset.univ.sum (fun i => g i * r j i)) ∧
        (∃ j, 0 < Finset.univ.sum (fun i => g i * r j i))) ∨
      ((∀ j, Finset.univ.sum (fun i => g i * r j i) ≤ 0) ∧
        (∃ j, Finset.univ.sum (fun i => g i * r j i) < 0))) :
    Finset.univ.sum (fun i => g i * t i) ≠ 0 := by
  have hct : c * Finset.univ.sum (fun i => g i * t i) =
      Finset.univ.sum (fun j : Fin k =>
        lam j * Finset.univ.sum (fun i : Fin 6 => g i * r j i)) := by
    rw [Finset.mul_sum]
    have h1 : ∀ i ∈ (Finset.univ : Finset (Fin 6)),
        c * (g i * t i) = Finset.univ.sum (fun j : Fin k => lam j * (g i * r j i)) := by
      intro i _
      have hcomm : c * (g i * t i) = g i * (c * t i) := by ac_rfl
      rw [hcomm, ht i, Finset.mul_sum]
      refine Finset.sum_congr rfl ?_
      intro j _
      ac_rfl
    rw [Finset.sum_congr rfl h1, Finset.sum_comm]
    refine Finset.sum_congr rfl ?_
    intro j _
    rw [← Finset.mul_sum]
  rcases hsign with ⟨hge, ⟨j0, hgt⟩⟩ | ⟨hle, ⟨j0, hlt⟩⟩
  · have hpos : 0 < Finset.univ.sum (fun j : Fin k =>
        lam j * Finset.univ.sum (fun i : Fin 6 => g i * r j i)) := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j0)]
      have hterm0 : 0 < lam j0 * Finset.univ.sum (fun i : Fin 6 => g i * r j0 i) :=
        Int.mul_pos (hlam j0) hgt
      have hrest : 0 ≤ (Finset.univ.erase j0).sum (fun j : Fin k =>
          lam j * Finset.univ.sum (fun i : Fin 6 => g i * r j i)) :=
        Finset.sum_nonneg (fun j _ => Int.mul_nonneg (le_of_lt (hlam j)) (hge j))
      omega
    intro hz
    rw [hz, mul_zero] at hct
    omega
  · have hneg : Finset.univ.sum (fun j : Fin k =>
        lam j * Finset.univ.sum (fun i : Fin 6 => g i * r j i)) < 0 := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j0)]
      have hterm0 : lam j0 * Finset.univ.sum (fun i : Fin 6 => g i * r j0 i) < 0 := by
        have hp := Int.mul_pos (hlam j0) (show 0 < -(Finset.univ.sum (fun i : Fin 6 => g i * r j0 i)) by omega)
        rw [mul_neg] at hp
        omega
      have hrest : (Finset.univ.erase j0).sum (fun j : Fin k =>
          lam j * Finset.univ.sum (fun i : Fin 6 => g i * r j i)) ≤ 0 := by
        refine Finset.sum_nonpos (fun j _ => ?_)
        have hn := Int.mul_nonneg (le_of_lt (hlam j))
          (show 0 ≤ -(Finset.univ.sum (fun i : Fin 6 => g i * r j i)) by have := hle j; omega)
        rw [mul_neg] at hn
        omega
      omega
    intro hz
    rw [hz, mul_zero] at hct
    omega

lemma unique_saturation_of_pairs_and_forcing (N k : ℕ) (a b : Fin k → Fin N)
    (hab : ∀ i, a i ≠ b i)
    (ha_inj : Function.Injective a)
    (hb_inj : Function.Injective b)
    (hab_disj : ∀ i j, a i ≠ b j)
    (S : Finset (Fin N))
    (hincomp : ∀ i, ¬ (a i ∈ S ∧ b i ∈ S)) :
    S.card + k ≤ N ∧
    (S.card + k = N →
      (∀ x : Fin N, (∀ i, x ≠ a i) → (∀ i, x ≠ b i) → x ∈ S) ∧
      (∀ i, a i ∈ S ∨ b i ∈ S) ∧
      (∀ (w : Fin k → Fin N),
        (∀ i, ¬ (a i ∈ S ∧ w i ∈ S)) →
        (∀ i, ((∀ j, w i ≠ a j) ∧ (∀ j, w i ≠ b j)) ∨
          ∃ j : Fin k, j.val < i.val ∧ w i = b j) →
        ∀ i, a i ∉ S ∧ b i ∈ S)) := by
  classical
  let badSet : Finset (Fin N) := Finset.univ.filter (fun x => x ∉ S)
  have hpart : S.card + badSet.card = N := by
    have hdisj : Disjoint S badSet := by
      refine Finset.disjoint_left.mpr ?_
      intro x hxS hxB
      exact (Finset.mem_filter.mp hxB).2 hxS
    have hunion : S ∪ badSet = Finset.univ := by
      ext x
      simp only [badSet, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
      exact Classical.em (x ∈ S)
    have hcard := Finset.card_union_of_disjoint hdisj
    rw [hunion, Finset.card_univ, Fintype.card_fin] at hcard
    exact hcard.symm
  let pick : Fin k → Fin N := fun i => if a i ∈ S then b i else a i
  have hpick_mem : ∀ i : Fin k, pick i ∈ badSet := by
    intro i
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    by_cases ha : a i ∈ S
    · simp only [pick, ha, ↓reduceIte]
      intro hb
      exact hincomp i ⟨ha, hb⟩
    · change pick i ∉ S
      dsimp only [pick]
      rw [if_neg ha]
      exact ha
  have hpick_inj : Function.Injective pick := by
    intro i j hij
    by_cases hi : a i ∈ S <;> by_cases hj : a j ∈ S
    · simp only [pick, hi, hj, ↓reduceIte] at hij
      exact hb_inj hij
    · simp only [pick, hi, hj, ↓reduceIte] at hij
      exact absurd hij.symm (hab_disj j i)
    · simp only [pick, hi, hj, ↓reduceIte] at hij
      exact absurd hij (hab_disj i j)
    · simp only [pick, hi, hj, ↓reduceIte] at hij
      exact ha_inj hij
  have hsub : (Finset.univ.image pick) ⊆ badSet := by
    intro x hx
    rcases Finset.mem_image.mp hx with ⟨i, _, rfl⟩
    exact hpick_mem i
  have hcard_img : (Finset.univ.image pick).card = k := by
    rw [Finset.card_image_of_injective _ hpick_inj, Finset.card_univ, Fintype.card_fin]
  have hk_le : k ≤ badSet.card := by
    rw [← hcard_img]
    exact Finset.card_le_card hsub
  refine ⟨by omega, ?_⟩
  intro hsat
  have hbad_eq : Finset.univ.image pick = badSet := by
    refine Finset.eq_of_subset_of_card_le hsub ?_
    rw [hcard_img]
    omega
  have houtside : ∀ x : Fin N, (∀ i, x ≠ a i) → (∀ i, x ≠ b i) → x ∈ S := by
    intro x hxa hxb
    refine Classical.byContradiction fun hx => ?_
    have hxm : x ∈ badSet := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx⟩
    rw [← hbad_eq] at hxm
    rcases Finset.mem_image.mp hxm with ⟨i, _, hi⟩
    by_cases hai : a i ∈ S
    · simp only [pick, hai, ↓reduceIte] at hi
      exact hxb i hi.symm
    · simp only [pick, hai, ↓reduceIte] at hi
      exact hxa i hi.symm
  have heither : ∀ i : Fin k, a i ∈ S ∨ b i ∈ S := by
    intro i
    by_cases hai : a i ∈ S
    · exact Or.inl hai
    · refine Or.inr (Classical.byContradiction fun hbi => ?_)
      have hbm : b i ∈ badSet := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hbi⟩
      rw [← hbad_eq] at hbm
      rcases Finset.mem_image.mp hbm with ⟨j, _, hj⟩
      by_cases haj : a j ∈ S
      · simp only [pick, haj, ↓reduceIte] at hj
        have hji : j = i := hb_inj hj
        subst hji
        exact hai haj
      · simp only [pick, haj, ↓reduceIte] at hj
        exact hab_disj j i hj
  refine ⟨houtside, heither, ?_⟩
  intro w hw_incomp hw_src
  have hstep : ∀ (n : ℕ) (i : Fin k), i.val < n → a i ∉ S ∧ b i ∈ S := by
    intro n
    induction n with
    | zero =>
      intro i hi
      omega
    | succ m ih =>
      intro i hi
      have hwi_in : w i ∈ S := by
        rcases hw_src i with ⟨hwa, hwb⟩ | ⟨j, hji, hwj⟩
        · exact houtside (w i) hwa hwb
        · rw [hwj]
          exact (ih j (by omega)).2
      have ha_out : a i ∉ S := fun ha => hw_incomp i ⟨ha, hwi_in⟩
      have hb_in : b i ∈ S := (heither i).resolve_left ha_out
      exact ⟨ha_out, hb_in⟩
  intro i
  exact hstep k i i.isLt

theorem main :
    (∀ t0 t1 t2 t3 t4 t5 : ℤ,
      0 < t0 → 0 < t1 → 0 < t2 → 0 < t3 → 0 < t4 → 0 < t5 →
      2 * t1 + t2 - t4 < 0 →
      2 * t1 + 2 * t2 + t3 - t5 < 0 →
      -2 * t0 + t2 + 2 * t3 + 2 * t4 + t5 < 0 →
      ∃ l0 l1 l2 l3 l4 l5 : ℤ,
        0 < l0 ∧ 0 < l1 ∧ 0 < l2 ∧ 0 < l3 ∧ 0 < l4 ∧ 0 < l5 ∧
        2 * t0 = l0 + l1 + 3 * l2 + 5 * l3 + l4 + 3 * l5 ∧
        2 * t1 = l5 ∧
        2 * t2 = 2 * l3 ∧
        2 * t3 = 2 * l2 ∧
        2 * t4 = 2 * l3 + l4 + 2 * l5 ∧
        2 * t5 = 2 * l0 + 2 * l2 + 4 * l3 + 2 * l5) ∧
    (∀ (m : ℕ) (B v : Fin m → ℤ),
      (∀ i, B i % 2 = 1) →
      (Finset.univ.sum v) % 2 = 1 →
      Finset.univ.sum (fun i => v i * B i) ≠ 0) ∧
    (∀ (m : ℕ) (B q v : Fin m → ℤ) (p : Fin m),
      q p ≠ 0 → Finset.univ.sum (fun i => q i * B i) = 0 →
      Finset.univ.sum (fun i => (q p * v i - v p * q i) * B i) =
        q p * Finset.univ.sum (fun i => v i * B i) ∧
      ((Finset.univ.sum (fun i => (q p * v i - v p * q i) * B i) = 0) ↔
        (Finset.univ.sum (fun i => v i * B i) = 0)) ∧
      (∀ (d : ℤ) (u : Fin m → ℤ), d ≠ 0 →
        (∀ i, q p * v i - v p * q i = d * u i) →
        ((Finset.univ.sum (fun i => u i * B i) = 0) ↔
          (Finset.univ.sum (fun i => v i * B i) = 0)))) ∧
    (∀ (k : ℕ) (r : Fin k → Fin 6 → ℤ) (lam : Fin k → ℤ)
      (t g : Fin 6 → ℤ) (c : ℤ),
      0 < c → (∀ j, 0 < lam j) →
      (∀ i, c * t i = Finset.univ.sum (fun j => lam j * r j i)) →
      (((∀ j, 0 ≤ Finset.univ.sum (fun i => g i * r j i)) ∧
          (∃ j, 0 < Finset.univ.sum (fun i => g i * r j i))) ∨
        ((∀ j, Finset.univ.sum (fun i => g i * r j i) ≤ 0) ∧
          (∃ j, Finset.univ.sum (fun i => g i * r j i) < 0))) →
      Finset.univ.sum (fun i => g i * t i) ≠ 0) ∧
    (∀ (N k : ℕ) (a b : Fin k → Fin N),
      (∀ i, a i ≠ b i) → Function.Injective a → Function.Injective b →
      (∀ i j, a i ≠ b j) → ∀ (S : Finset (Fin N)),
      (∀ i, ¬ (a i ∈ S ∧ b i ∈ S)) →
      S.card + k ≤ N ∧
      (S.card + k = N →
        (∀ x : Fin N, (∀ i, x ≠ a i) → (∀ i, x ≠ b i) → x ∈ S) ∧
        (∀ i, a i ∈ S ∨ b i ∈ S) ∧
        (∀ (w : Fin k → Fin N),
          (∀ i, ¬ (a i ∈ S ∧ w i ∈ S)) →
          (∀ i, ((∀ j, w i ≠ a j) ∧ (∀ j, w i ≠ b j)) ∨
            ∃ j : Fin k, j.val < i.val ∧ w i = b j) →
          ∀ i, a i ∉ S ∧ b i ∈ S))) := by
  exact ⟨cone_inv_pos, odd_sum_nonzero_on_odd, pivot_elim_equiv,
    cone_sign_exclusion, unique_saturation_of_pairs_and_forcing⟩

end Odd50EnvelopeConeCore
