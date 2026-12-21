import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.Ring
import Mathlib.Data.Int.Basic
import Std

namespace SaturatedOdd

variable {ι : Type} [Fintype ι] [DecidableEq ι]
def Closed (W : Set (ι → ℤ)) : Prop :=
  ∀ (u v : ι → ℤ), u ∈ W → v ∈ W → ∀ a b : ℤ, (fun i => a * u i + b * v i) ∈ W
def HalfClosed (W : Set (ι → ℤ)) : Prop :=
  ∀ u : ι → ℤ, (fun i => 2 * u i) ∈ W → u ∈ W
def EvenRows (W : Set (ι → ℤ)) : Prop := ∀ w ∈ W, (∑ i, w i) % 2 = 0
def Supported (S : Finset ι) (W : Set (ι → ℤ)) : Prop :=
  ∀ w ∈ W, ∀ i, i ∉ S → w i = 0

private theorem odd_dot_mod (w y : ι → ℤ) (hy : ∀ i, y i % 2 = 1) :
    (∑ i, w i * y i) % 2 = (∑ i, w i) % 2 := by
  have hy' (i : ι) : y i = 2 * (y i / 2) + 1 := by
    have h := hy i
    omega
  have heq : (∑ i, w i * y i) = 2 * (∑ i, w i * (y i / 2)) + ∑ i, w i := by
    calc
      (∑ i, w i * y i) = ∑ i, (2 * (w i * (y i / 2)) + w i) := by
        apply Finset.sum_congr rfl
        intro i _
        conv_lhs => rw [hy' i]
        ring
      _ = _ := by rw [Finset.sum_add_distrib, Finset.mul_sum]
  omega

private theorem odd_row (W : Set (ι → ℤ)) (hh : HalfClosed W)
    (j : ι) (r : ι → ℤ) (hr : r ∈ W) (hn : r j ≠ 0) :
    ∃ w ∈ W, ∃ i, w i % 2 = 1 := by
  have go : ∀ k : ℕ, ∀ r : ι → ℤ, r ∈ W → r j ≠ 0 →
      (r j).natAbs = k → ∃ w ∈ W, ∃ i, w i % 2 = 1 := by
    intro k
    induction k using Nat.strong_induction_on with
    | ind k ih =>
      intro r hr hn hk
      by_cases H : ∃ i, r i % 2 = 1
      · exact ⟨r, hr, H⟩
      have hEven : ∀ i, r i % 2 = 0 := by
        intro i
        have hi : r i % 2 ≠ 1 := fun hi => H ⟨i, hi⟩
        omega
      let u : ι → ℤ := fun i => r i / 2
      have he (i : ι) : r i = 2 * u i := by
        change r i = 2 * (r i / 2)
        have hi := hEven i
        omega
      have hu : u ∈ W := by
        apply hh
        have hfun : (fun i => 2 * u i) = r := funext fun i => (he i).symm
        rw [hfun]
        exact hr
      have huj : u j ≠ 0 := by
        intro hz
        have hh := he j
        rw [hz] at hh
        omega
      have hlt : (u j).natAbs < k := by
        have heq : (r j).natAbs = 2 * (u j).natAbs := by
          rw [he j, Int.natAbs_mul] <;> rfl
        have hp : (u j).natAbs ≠ 0 := by
          simpa using huj
        omega
      exact ih (u j).natAbs hlt u hu huj rfl
  exact go (r j).natAbs r hr hn rfl

private theorem exists_odd_annihilator (W : Set (ι → ℤ)) (hc : Closed W)
    (hh : HalfClosed W) (he : EvenRows W) :
    ∃ x : ι → ℤ, (∀ i, x i % 2 = 1) ∧ ∀ w ∈ W, (∑ i, w i * x i) = 0 := by
  have go : ∀ k : ℕ, ∀ S : Finset ι, S.card = k →
      ∀ W : Set (ι → ℤ), Closed W → HalfClosed W → EvenRows W → Supported S W →
      ∃ x : ι → ℤ, (∀ i, x i % 2 = 1) ∧ ∀ w ∈ W, (∑ i, w i * x i) = 0 := by
    intro k
    induction k using Nat.strong_induction_on with
    | ind k ih =>
      intro S hk W hc hh he hs
      by_cases H : ∀ w ∈ W, ∀ i, w i = 0
      · refine ⟨fun _ => 1, ?_, ?_⟩
        · intro i
          change (1 : ℤ) % 2 = 1
          decide
        · intro w hw
          simp [H w hw]
      have Hex : ∃ r ∈ W, ∃ j, r j ≠ 0 := by
        by_contra hn
        apply H
        intro w hw i
        by_contra hi
        exact hn ⟨w, hw, i, hi⟩
      obtain ⟨r, hr, j, hrj⟩ := Hex
      obtain ⟨p, hp, j, hpj⟩ := odd_row W hh j r hr hrj
      have hjS : j ∈ S := by
        by_contra h
        have hz := hs p hp j h
        rw [hz] at hpj
        omega
      let V : Set (ι → ℤ) := {w | w ∈ W ∧ w j = 0}
      have vc : Closed V := by
        intro u v hu hv a b
        exact ⟨hc u v hu.1 hv.1 a b, by simp [hu.2,hv.2]⟩
      have vh : HalfClosed V := by
        intro u hu
        refine ⟨hh u hu.1, ?_⟩
        have h := hu.2
        change 2 * u j = 0 at h
        omega
      have ve : EvenRows V := fun w hw => he w hw.1
      have vs : Supported (S.erase j) V := by
        intro w hw i hi
        by_cases h : i = j
        · simpa [h] using hw.2
        · apply hs w hw.1 i
          intro hiS
          exact hi (Finset.mem_erase.mpr ⟨h,hiS⟩)
      have hlt : (S.erase j).card < k := by
        rw [← hk]
        exact Finset.card_erase_lt_of_mem hjS
      obtain ⟨y, hy, hv⟩ := ih _ hlt (S.erase j) rfl V vc vh ve vs
      let t : ℤ := ∑ i, p i * y i
      have ht : t % 2 = 0 := by
        change (∑ i, p i * y i) % 2 = 0
        rw [odd_dot_mod p y hy, he p hp]
      let x : ι → ℤ := fun i => p j * y i - (if i = j then t else 0)
      refine ⟨x, ?_, ?_⟩
      · intro i
        have hm : (p j * y i) % 2 = 1 := by rw [Int.mul_emod, hpj, hy i] <;> decide
        change (p j * y i - (if i = j then t else 0)) % 2 = 1
        by_cases hi : i = j
        · rw [if_pos hi]
          omega
        · rw [if_neg hi]
          simpa using hm
      · intro w hw
        let q : ι → ℤ := fun i => p j * w i - w j * p i
        have hq : q ∈ V := by
          constructor
          · have hf : q = (fun i => p j * w i + (-w j) * p i) := by
              funext i
              dsimp [q]
              ring
            rw [hf]
            exact hc w p hw hp (p j) (-w j)
          · change p j * w j - w j * p j = 0
            ring
        have hz := hv q hq
        have heq : (∑ i, w i * x i) = (∑ i, q i * y i) := by
          calc
            (∑ i, w i * x i) =
                ∑ i, (p j * (w i * y i) - (if i = j then w i * t else 0)) := by
                  apply Finset.sum_congr rfl
                  intro i _
                  by_cases hi : i = j <;> simp [x,hi] <;> ring
            _ = p j * (∑ i, w i * y i) - w j * t := by
                  rw [Finset.sum_sub_distrib, ← Finset.mul_sum] <;> simp
            _ = ∑ i, q i * y i := by
                  symm
                  calc
                    (∑ i, q i * y i) = ∑ i, (p j * (w i * y i) - w j * (p i * y i)) := by
                      apply Finset.sum_congr rfl
                      intro i _
                      simp [q]
                      ring
                    _ = _ := by rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
        rw [heq,hz]
  exact go Finset.univ.card Finset.univ rfl W hc hh he (by simp [Supported])

theorem saturated_even_iff_odd_kernel (W : Set (ι → ℤ)) (hc : Closed W)
    (hh : HalfClosed W) :
    EvenRows W ↔ ∃ x : ι → ℤ, (∀ i, x i % 2 = 1) ∧ ∀ w ∈ W, (∑ i, w i * x i) = 0 := by
  constructor
  · exact exists_odd_annihilator W hc hh
  · rintro ⟨x,hx,ha⟩ w hw
    have h := odd_dot_mod w x hx
    rw [ha w hw] at h
    simpa using h.symm

end SaturatedOdd
