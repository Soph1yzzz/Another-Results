import HubDep_91b593b6002153275102c6463aa6a73f3d23c9686a01c391ed3a09be9d972af0

theorem real64_distinct_subset_sums_conditional_formal (hodd6 : ∀ xs : List Int, xs.Pairwise (fun x y => x<y) → (∀ x∈xs, 0<x) → (∀ x∈xs, x%2=1) → 17≤xs.length → ∃ a b c d e f : Int, a∈xs ∧ b∈xs ∧ c∈xs ∧ d∈xs ∧ e∈xs ∧ f∈xs ∧ (∀ k1 k2 k3 k4 k5 k6 : Int, (k1=-1 ∨ k1=0 ∨ k1=1) → (k2=-1 ∨ k2=0 ∨ k2=1) → (k3=-1 ∨ k3=0 ∨ k3=1) → (k4=-1 ∨ k4=0 ∨ k4=1) → (k5=-1 ∨ k5=0 ∨ k5=1) → (k6=-1 ∨ k6=0 ∨ k6=1) → k1*a+k2*b+k3*c+k4*d+k5*e+k6*f=0 → k1=0 ∧ k2=0 ∧ k3=0 ∧ k4=0 ∧ k5=0 ∧ k6=0)) (A : Finset ℝ) (hA : 64≤A.card) :
    ∃ B : Finset ℝ, B ⊆ A ∧ B.card=6 ∧ ∀ U V : Finset ℝ, U⊆B → V⊆B → U.sum id = V.sum id → U=V :=
  real64_distinct_subset_sums_conditional hodd6 A hA
