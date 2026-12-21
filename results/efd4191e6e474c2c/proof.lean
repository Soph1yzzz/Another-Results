import HubDep_a7cc48b27717b97562c1531befd8dc905c89a62325976978da313596b01b322b
import HubDep_c19db8ee24f7aa41cdde6291d7b83dfffdd19ff312bf7bc8f451ff9b825bb0ad

theorem exact28_threshold_unconditional :
    (∀ A : Finset ℝ, (∀ x ∈ A, 0 < x) → 14 ≤ A.card →
      ∃ B : Finset ℝ, B ⊆ A ∧ B.card = 5 ∧ ∀ U V : Finset ℝ, U ⊆ B → V ⊆ B → U.sum id = V.sum id → U = V) ∧
    (∀ A : Finset ℝ, 28 ≤ A.card →
      ∃ B : Finset ℝ, B ⊆ A ∧ B.card = 5 ∧ ∀ U V : Finset ℝ, U ⊆ B → V ⊆ B → U.sum id = V.sum id → U = V) ∧
    (∃ A : Finset ℝ, A.card = 27 ∧
      ∀ B : Finset ℝ, B ⊆ A → B.card = 5 → ¬ (∀ U V : Finset ℝ, U ⊆ B → V ⊆ B → U.sum id = V.sum id → U = V)) :=
  exact28_threshold_conditional positive_odd8_dissociated5
