import HubDep_061521ace4885e953cb8ca5e4858168c765355a68a479c7fc9486b097727f24e

theorem positive7_dissociated4_formal (xs : List Int)
    (hs : xs.Pairwise (fun x y => x<y)) (hp : ∀ x∈xs, 0<x)
    (hn : 7≤xs.length) :
    ∃ a b c d : Int, a∈xs ∧ b∈xs ∧ c∈xs ∧ d∈xs ∧
      (∀ k1 k2 k3 k4 : Int, (k1=-1 ∨ k1=0 ∨ k1=1) → (k2=-1 ∨ k2=0 ∨ k2=1) → (k3=-1 ∨ k3=0 ∨ k3=1) → (k4=-1 ∨ k4=0 ∨ k4=1) → k1*a+k2*b+k3*c+k4*d=0 → k1=0 ∧ k2=0 ∧ k3=0 ∧ k4=0) :=
  positive7_dissociated4 xs hs hp hn
