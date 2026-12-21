import HubDep_75c915168cf2f33764c5d36f14e001ec31573d6be6528b41c89f32dbb4098020

theorem real32_distinct_subset_sums_formal (A : Finset ℝ) (hA : 32≤A.card) :
    ∃ B : Finset ℝ, B ⊆ A ∧ B.card=5 ∧
      ∀ U V : Finset ℝ, U⊆B → V⊆B → U.sum id = V.sum id → U=V := by
  exact real32_distinct_subset_sums A hA
