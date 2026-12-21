import HubDep_a7cc48b27717b97562c1531befd8dc905c89a62325976978da313596b01b322b

theorem positive_odd8_dissociated5_formal (xs : List Int) (hs : xs.Pairwise (fun x y => x<y)) (hp : ∀ x∈xs, 0<x) (ho : ∀ x∈xs, x%2=1) (hn : 8≤xs.length) :
    ∃ a b c d e : Int, a∈xs ∧ b∈xs ∧ c∈xs ∧ d∈xs ∧ e∈xs ∧
      (∀ k1 k2 k3 k4 k5 : Int, (k1=-1 ∨ k1=0 ∨ k1=1) → (k2=-1 ∨ k2=0 ∨ k2=1) → (k3=-1 ∨ k3=0 ∨ k3=1) → (k4=-1 ∨ k4=0 ∨ k4=1) → (k5=-1 ∨ k5=0 ∨ k5=1) → k1*a+k2*b+k3*c+k4*d+k5*e=0 → k1=0 ∧ k2=0 ∧ k3=0 ∧ k4=0 ∧ k5=0) :=
  positive_odd8_dissociated5 xs hs hp ho hn
