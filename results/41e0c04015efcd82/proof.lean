import HubDep_c19db8ee24f7aa41cdde6291d7b83dfffdd19ff312bf7bc8f451ff9b825bb0ad

theorem exact28_threshold_conditional_formal (hodd8 : ∀ xs : List Int, xs.Pairwise (fun x y => x<y) → (∀ x∈xs, 0<x) → (∀ x∈xs, x%2=1) → 8≤xs.length → ∃ a b c d e : Int, a∈xs ∧ b∈xs ∧ c∈xs ∧ d∈xs ∧ e∈xs ∧
      (∀ k1 k2 k3 k4 k5 : Int, (k1=-1 ∨ k1=0 ∨ k1=1) → (k2=-1 ∨ k2=0 ∨ k2=1) → (k3=-1 ∨ k3=0 ∨ k3=1) → (k4=-1 ∨ k4=0 ∨ k4=1) → (k5=-1 ∨ k5=0 ∨ k5=1) → k1*a+k2*b+k3*c+k4*d+k5*e=0 → k1=0 ∧ k2=0 ∧ k3=0 ∧ k4=0 ∧ k5=0)) : (∀ A : Finset ℝ, (∀ x∈A, 0<x) → 14≤A.card → ∃ B : Finset ℝ, B⊆A ∧ B.card=5 ∧ ∀ U V : Finset ℝ, U⊆B → V⊆B → U.sum id = V.sum id → U=V) ∧ (∀ A : Finset ℝ, 28≤A.card → ∃ B : Finset ℝ, B⊆A ∧ B.card=5 ∧ ∀ U V : Finset ℝ, U⊆B → V⊆B → U.sum id = V.sum id → U=V) ∧ (∃ A : Finset ℝ, A.card=27 ∧ ∀ B : Finset ℝ, B⊆A → B.card=5 → ¬ (∀ U V : Finset ℝ, U⊆B → V⊆B → U.sum id=V.sum id → U=V)) :=
  exact28_threshold_conditional hodd8
