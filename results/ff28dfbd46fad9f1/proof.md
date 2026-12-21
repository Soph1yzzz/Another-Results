import Mathlib.Data.Int.Basic
import Lean.Elab.Tactic.Omega

private theorem triple_even_support (k l m : ℤ)
    (hk : k= -1 ∨ k=0 ∨ k=1) (hl : l= -1 ∨ l=0 ∨ l=1) (hm : m= -1 ∨ m=0 ∨ m=1)
    (hp : (k+l+m)%2=0) :
    (k=0 ∧ l=0 ∧ m=0) ∨
    (k=0 ∧ (l= -1 ∨ l=1) ∧ (m= -1 ∨ m=1)) ∨
    (l=0 ∧ (k= -1 ∨ k=1) ∧ (m= -1 ∨ m=1)) ∨
    (m=0 ∧ (k= -1 ∨ k=1) ∧ (l= -1 ∨ l=1)) := by
  rcases hk with h|h|h <;> rcases hl with h'|h'|h' <;> rcases hm with h''|h''|h'' <;> omega

theorem compatible_parity_triples_affine_free (a b c d e f : ℤ)
    (hab : a<b) (hbc : b<c) (hde : d<e) (hef : e<f)
    (ha : a%2=0) (hb : b%2=0) (hc : c%2=0)
    (hd : d%2=1) (he : e%2=1) (hf : f%2=1)
    (hS : ∀ x y : ℤ, (x=a+b ∨ x=a+c ∨ x=b+c) →
      (y=d+e ∨ y=d+f ∨ y=e+f) → x≠y)
    (hD : ∀ x y : ℤ, (x=b-a ∨ x=c-a ∨ x=c-b) →
      (y=e-d ∨ y=f-d ∨ y=f-e) → x≠y) :
    ∀ k1 k2 k3 k4 k5 k6 : ℤ,
      (k1= -1 ∨ k1=0 ∨ k1=1) → (k2= -1 ∨ k2=0 ∨ k2=1) →
      (k3= -1 ∨ k3=0 ∨ k3=1) → (k4= -1 ∨ k4=0 ∨ k4=1) →
      (k5= -1 ∨ k5=0 ∨ k5=1) → (k6= -1 ∨ k6=0 ∨ k6=1) →
      k1+k2+k3+k4+k5+k6=0 →
      k1*a+k2*b+k3*c+k4*d+k5*e+k6*f=0 →
      k1=0 ∧ k2=0 ∧ k3=0 ∧ k4=0 ∧ k5=0 ∧ k6=0 := by
  intro k1 k2 k3 k4 k5 k6 ht1 ht2 ht3 ht4 ht5 ht6 hbalance hsum
  have hm1 : (k1*a)%2=0 := by rw [Int.mul_emod,ha]; simp
  have hm2 : (k2*b)%2=0 := by rw [Int.mul_emod,hb]; simp
  have hm3 : (k3*c)%2=0 := by rw [Int.mul_emod,hc]; simp
  have hm4 : (k4*d)%2=k4%2 := by rw [Int.mul_emod,hd]; simp
  have hm5 : (k5*e)%2=k5%2 := by rw [Int.mul_emod,he]; simp
  have hm6 : (k6*f)%2=k6%2 := by rw [Int.mul_emod,hf]; simp
  have hR : (k4+k5+k6)%2=0 := by omega
  have hL : (k1+k2+k3)%2=0 := by omega
  have hleft := triple_even_support k1 k2 k3 ht1 ht2 ht3 hL
  have hright := triple_even_support k4 k5 k6 ht4 ht5 ht6 hR
  clear ht1 ht2 ht3 ht4 ht5 ht6 hm1 hm2 hm3 hm4 hm5 hm6 hR hL ha hb hc hd he hf
  rcases hleft with ⟨l1,l2,l3⟩|⟨lz,l1,l2⟩|⟨lz,l1,l2⟩|⟨lz,l1,l2⟩ <;>
    rcases hright with ⟨r1,r2,r3⟩|⟨rz,r1,r2⟩|⟨rz,r1,r2⟩|⟨rz,r1,r2⟩
  · exact ⟨l1,l2,l3,r1,r2,r3⟩
  · rcases r1 with h1|h1 <;> rcases r2 with h2|h2 <;>
      simp [l1,l2,l3,rz,h1,h2] at hbalance hsum <;> omega
  · rcases r1 with h1|h1 <;> rcases r2 with h2|h2 <;>
      simp [l1,l2,l3,rz,h1,h2] at hbalance hsum <;> omega
  · rcases r1 with h1|h1 <;> rcases r2 with h2|h2 <;>
      simp [l1,l2,l3,rz,h1,h2] at hbalance hsum <;> omega
  · rcases l1 with h1|h1 <;> rcases l2 with h2|h2 <;>
      simp [lz,h1,h2,r1,r2,r3] at hbalance hsum <;> omega
  · have hs := hS (b+c) (e+f) (Or.inr (Or.inr rfl)) (Or.inr (Or.inr rfl))
    have hd := hD (c-b) (f-e) (Or.inr (Or.inr rfl)) (Or.inr (Or.inr rfl))
    rcases l1 with h1|h1 <;> rcases l2 with h2|h2 <;> rcases r1 with h3|h3 <;> rcases r2 with h4|h4 <;>
      simp [lz,rz,h1,h2,h3,h4] at hbalance hsum <;> omega
  · have hs := hS (b+c) (d+f) (Or.inr (Or.inr rfl)) (Or.inr (Or.inl rfl))
    have hd := hD (c-b) (f-d) (Or.inr (Or.inr rfl)) (Or.inr (Or.inl rfl))
    rcases l1 with h1|h1 <;> rcases l2 with h2|h2 <;> rcases r1 with h3|h3 <;> rcases r2 with h4|h4 <;>
      simp [lz,rz,h1,h2,h3,h4] at hbalance hsum <;> omega
  · have hs := hS (b+c) (d+e) (Or.inr (Or.inr rfl)) (Or.inl rfl)
    have hd := hD (c-b) (e-d) (Or.inr (Or.inr rfl)) (Or.inl rfl)
    rcases l1 with h1|h1 <;> rcases l2 with h2|h2 <;> rcases r1 with h3|h3 <;> rcases r2 with h4|h4 <;>
      simp [lz,rz,h1,h2,h3,h4] at hbalance hsum <;> omega
  · rcases l1 with h1|h1 <;> rcases l2 with h2|h2 <;>
      simp [lz,h1,h2,r1,r2,r3] at hbalance hsum <;> omega
  · have hs := hS (a+c) (e+f) (Or.inr (Or.inl rfl)) (Or.inr (Or.inr rfl))
    have hd := hD (c-a) (f-e) (Or.inr (Or.inl rfl)) (Or.inr (Or.inr rfl))
    rcases l1 with h1|h1 <;> rcases l2 with h2|h2 <;> rcases r1 with h3|h3 <;> rcases r2 with h4|h4 <;>
      simp [lz,rz,h1,h2,h3,h4] at hbalance hsum <;> omega
  · have hs := hS (a+c) (d+f) (Or.inr (Or.inl rfl)) (Or.inr (Or.inl rfl))
    have hd := hD (c-a) (f-d) (Or.inr (Or.inl rfl)) (Or.inr (Or.inl rfl))
    rcases l1 with h1|h1 <;> rcases l2 with h2|h2 <;> rcases r1 with h3|h3 <;> rcases r2 with h4|h4 <;>
      simp [lz,rz,h1,h2,h3,h4] at hbalance hsum <;> omega
  · have hs := hS (a+c) (d+e) (Or.inr (Or.inl rfl)) (Or.inl rfl)
    have hd := hD (c-a) (e-d) (Or.inr (Or.inl rfl)) (Or.inl rfl)
    rcases l1 with h1|h1 <;> rcases l2 with h2|h2 <;> rcases r1 with h3|h3 <;> rcases r2 with h4|h4 <;>
      simp [lz,rz,h1,h2,h3,h4] at hbalance hsum <;> omega
  · rcases l1 with h1|h1 <;> rcases l2 with h2|h2 <;>
      simp [lz,h1,h2,r1,r2,r3] at hbalance hsum <;> omega
  · have hs := hS (a+b) (e+f) (Or.inl rfl) (Or.inr (Or.inr rfl))
    have hd := hD (b-a) (f-e) (Or.inl rfl) (Or.inr (Or.inr rfl))
    rcases l1 with h1|h1 <;> rcases l2 with h2|h2 <;> rcases r1 with h3|h3 <;> rcases r2 with h4|h4 <;>
      simp [lz,rz,h1,h2,h3,h4] at hbalance hsum <;> omega
  · have hs := hS (a+b) (d+f) (Or.inl rfl) (Or.inr (Or.inl rfl))
    have hd := hD (b-a) (f-d) (Or.inl rfl) (Or.inr (Or.inl rfl))
    rcases l1 with h1|h1 <;> rcases l2 with h2|h2 <;> rcases r1 with h3|h3 <;> rcases r2 with h4|h4 <;>
      simp [lz,rz,h1,h2,h3,h4] at hbalance hsum <;> omega
  · have hs := hS (a+b) (d+e) (Or.inl rfl) (Or.inl rfl)
    have hd := hD (b-a) (e-d) (Or.inl rfl) (Or.inl rfl)
    rcases l1 with h1|h1 <;> rcases l2 with h2|h2 <;> rcases r1 with h3|h3 <;> rcases r2 with h4|h4 <;>
      simp [lz,rz,h1,h2,h3,h4] at hbalance hsum <;> omega
