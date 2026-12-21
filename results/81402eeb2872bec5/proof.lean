import HubDep_a7cc48b27717b97562c1531befd8dc905c89a62325976978da313596b01b322b
import HubDep_c19db8ee24f7aa41cdde6291d7b83dfffdd19ff312bf7bc8f451ff9b825bb0ad

-- A parity proof of the full threshold and the stated finite dyadic corollary.
-- Both imported modules are independently checked and have no Hub dependencies.
theorem archive28_sharp_and_dyadic5 : (∀ A : Finset ℝ, (∀ x∈A, 0<x) → 14≤A.card → ∃ B : Finset ℝ, B⊆A ∧ B.card=5 ∧ ∀ U V : Finset ℝ, U⊆B → V⊆B → U.sum id = V.sum id → U=V) ∧ (∀ A : Finset ℝ, 28≤A.card → ∃ B : Finset ℝ, B⊆A ∧ B.card=5 ∧ ∀ U V : Finset ℝ, U⊆B → V⊆B → U.sum id = V.sum id → U=V) ∧ (∃ A : Finset ℝ, A.card=27 ∧ ∀ B : Finset ℝ, B⊆A → B.card=5 → ¬ (∀ U V : Finset ℝ, U⊆B → V⊆B → U.sum id=V.sum id → U=V)) ∧
    (∀ A : Finset ℝ, 32 ≤ A.card → A.card ≤ 63 →
      ∃ B : Finset ℝ, B ⊆ A ∧ B.card = 5 ∧
        2 ^ B.card ≤ A.card ∧ A.card < 2 ^ (B.card + 1) ∧
        ∀ U V : Finset ℝ, U ⊆ B → V ⊆ B → U.sum id = V.sum id → U = V) := by
  have h := exact28_threshold_conditional positive_odd8_dissociated5
  refine ⟨h.1,h.2.1,h.2.2,?_⟩
  intro A lo hi
  obtain ⟨B,bs,bc,dis⟩ := h.2.1 A (Nat.le_trans (by decide : 28 ≤ 32) lo)
  refine ⟨B,bs,bc,?_,?_,dis⟩
  · rw [bc]
    exact lo
  · rw [bc]
    exact Nat.lt_succ_of_le hi
