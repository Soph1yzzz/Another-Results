import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Std

def TFree (D : Finset ℝ) : Prop :=
  ∀ w : ℝ → ℤ, (∀ x ∈ D, w x = -1 ∨ w x = 0 ∨ w x = 1) →
    (∑ x ∈ D, (w x : ℝ) * x) = 0 → ∀ x ∈ D, w x = 0


private lemma dissociated_abs_lift (S : Finset ℝ) (D : Finset ℝ)
    (hD_sub : D ⊆ (S.erase 0).image abs) (hD_diss : TFree D) :
    ∃ D_lift ⊆ S, D_lift.card = D.card ∧ TFree D_lift := by
  classical
  have hpre : ∀ y ∈ D, ∃ x ∈ S.erase 0, |x| = y := fun y hy => Finset.mem_image.mp (hD_sub hy)
  let g : ℝ → ℝ := fun y => if hy : y ∈ D then Classical.choose (hpre y hy) else 0
  have hg_mem : ∀ y ∈ D, g y ∈ S.erase 0 ∧ |g y| = y := by
    intro y hy; simp only [g, dif_pos hy]; exact Classical.choose_spec (hpre y hy)
  have hg_inj : Set.InjOn g (D : Set ℝ) := by
    intro y1 hy1 y2 hy2 heq
    have h1 := (hg_mem y1 hy1).2
    have h2 := (hg_mem y2 hy2).2
    rw [← h1, ← h2, heq]
  refine ⟨D.image g, ?_, Finset.card_image_of_injOn hg_inj, ?_⟩
  · intro x hx
    rcases Finset.mem_image.mp hx with ⟨y, hy, rfl⟩
    exact Finset.mem_of_mem_erase (hg_mem y hy).1
  · unfold TFree at hD_diss ⊢
    intro f hf hsum x hx
    rcases Finset.mem_image.mp hx with ⟨y, hy, rfl⟩
    let sgn : ℝ → ℤ := fun z => if 0 ≤ g z then 1 else -1
    have hsgn_mul : ∀ z ∈ D, (sgn z : ℝ) * z = g z := by
      intro z hz
      have habs := (hg_mem z hz).2
      dsimp only [sgn]
      split_ifs with h0
      · rw [Int.cast_one, one_mul]
        exact habs.symm.trans (abs_of_nonneg h0)
      · push Not at h0
        rw [Int.cast_neg, Int.cast_one, neg_one_mul]
        have h := habs.symm.trans (abs_of_neg h0)
        linarith
    let f_lift : ℝ → ℤ := fun z => f (g z) * sgn z
    have hf_lift : ∀ z ∈ D, f_lift z = -1 ∨ f_lift z = 0 ∨ f_lift z = 1 := by
      intro z hz
      have hfz := hf (g z) (Finset.mem_image_of_mem g hz)
      dsimp only [f_lift, sgn]
      split_ifs <;> rcases hfz with h | h | h <;> simp [h]
    have hsum_p : ∑ z ∈ D, (f_lift z : ℝ) * z = 0 := by
      rw [Finset.sum_image hg_inj] at hsum
      calc ∑ z ∈ D, (f_lift z : ℝ) * z
          = ∑ z ∈ D, (f (g z) : ℝ) * ((sgn z : ℝ) * z) := by
              refine Finset.sum_congr rfl fun z _ => by dsimp only [f_lift]; push_cast; ring
        _ = ∑ z ∈ D, (f (g z) : ℝ) * g z :=
              Finset.sum_congr rfl fun z hz => by rw [hsgn_mul z hz]
        _ = 0 := hsum
    have h0 := hD_diss f_lift hf_lift hsum_p y hy
    dsimp only [f_lift, sgn] at h0
    split_ifs at h0 <;> omega

theorem positive_to_all_real_dissociation (n k : ℕ)
    (H : ∀ P : Finset ℝ, (∀ x ∈ P, 0 < x) → n ≤ P.card →
      ∃ D ⊆ P, D.card = k ∧
        ∀ w : ℝ → ℤ, (∀ x ∈ D, w x = -1 ∨ w x = 0 ∨ w x = 1) →
          (∑ x ∈ D, (w x : ℝ) * x) = 0 → ∀ x ∈ D, w x = 0)
    (S : Finset ℝ) (hcard : 2*n ≤ S.card) :
    ∃ D ⊆ S, D.card = k ∧
        ∀ w : ℝ → ℤ, (∀ x ∈ D, w x = -1 ∨ w x = 0 ∨ w x = 1) →
          (∑ x ∈ D, (w x : ℝ) * x) = 0 → ∀ x ∈ D, w x = 0 := by
  let S0 := S.erase 0
  have hS0_card : 2*n-1 ≤ S0.card := by
    have : S.card - 1 ≤ S0.card := Finset.pred_card_le_card_erase
    omega
  let P := S0.image abs
  have hP_pos : ∀ y ∈ P, 0 < y := by
    intro y hy
    rcases Finset.mem_image.mp hy with ⟨x, hx, rfl⟩
    exact abs_pos.mpr (Finset.mem_erase.mp hx).1
  have hP_card : n ≤ P.card := by
    have hfiber : ∀ y ∈ P, (S0.filter (fun x => |x| = y)).card ≤ 2 := by
      intro y _
      have hsub : S0.filter (fun x => |x| = y) ⊆ ({y, -y} : Finset ℝ) := by
        intro x hx
        have habs : |x| = y := (Finset.mem_filter.mp hx).2
        simp only [Finset.mem_insert, Finset.mem_singleton]
        rcases abs_cases x with ⟨h, _⟩ | ⟨h, _⟩
        · left; linarith
        · right; linarith
      calc (S0.filter (fun x => |x| = y)).card
          ≤ ({y, -y} : Finset ℝ).card := Finset.card_le_card hsub
        _ ≤ 1 + ({-y} : Finset ℝ).card := Finset.card_insert_le _ _
        _ = 2 := by simp
    have hsum_card : S0.card = ∑ y ∈ P, (S0.filter (fun x => |x| = y)).card := by
      rw [← Finset.card_biUnion]
      · congr 1; ext x
        simp only [Finset.mem_biUnion, Finset.mem_filter, P, Finset.mem_image]
        constructor
        · intro hx; exact ⟨|x|, ⟨x, hx, rfl⟩, hx, rfl⟩
        · rintro ⟨_, _, hx, _⟩; exact hx
      · intro y1 _ y2 _ hne
        dsimp [Function.onFun]
        rw [Finset.disjoint_left]
        intro x hx1 hx2
        have h1 := (Finset.mem_filter.mp hx1).2
        have h2 := (Finset.mem_filter.mp hx2).2
        exact hne (h1.symm.trans h2)
    have hle : S0.card ≤ 2 * P.card := by
      rw [hsum_card]
      calc ∑ y ∈ P, (S0.filter (fun x => |x| = y)).card
          ≤ ∑ _y ∈ P, 2 := Finset.sum_le_sum hfiber
        _ = P.card * 2 := by simp
        _ = 2 * P.card := by ring
    omega
  rcases H P hP_pos hP_card with ⟨D, hDP, hDc, hDd⟩
  rcases dissociated_abs_lift S D hDP hDd with ⟨D_lift, hD_lift_S, hD_lift_c, hD_lift_d⟩
  exact ⟨D_lift, hD_lift_S, by omega, hD_lift_d⟩
