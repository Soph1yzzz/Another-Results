import Std
import Mathlib.Data.Finset.Card
import Mathlib.Data.Int.Basic
import Mathlib.Tactic.NormNum
namespace Odd19StarNat
private theorem flag_star (f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 : Bool)
  (z0 : f0 = false)
  (z6 : f6 = false)
  (z7 : f7 = false)
  (z8 : f8 = false)
  (h0_1 : ¬ (f0 = true ∧ f1 = true))
  (h0_2 : ¬ (f0 = true ∧ f2 = true))
  (h0_3 : ¬ (f0 = true ∧ f3 = true))
  (h0_4 : ¬ (f0 = true ∧ f4 = true))
  (h0_5 : ¬ (f0 = true ∧ f5 = true))
  (h0_6 : ¬ (f0 = true ∧ f6 = true))
  (h0_7 : ¬ (f0 = true ∧ f7 = true))
  (h0_8 : ¬ (f0 = true ∧ f8 = true))
  (h0_9 : ¬ (f0 = true ∧ f9 = true))
  (h0_10 : ¬ (f0 = true ∧ f10 = true))
  (h0_11 : ¬ (f0 = true ∧ f11 = true))
  (h0_12 : ¬ (f0 = true ∧ f12 = true))
  (h0_13 : ¬ (f0 = true ∧ f13 = true))
  (h0_14 : ¬ (f0 = true ∧ f14 = true))
  (h0_15 : ¬ (f0 = true ∧ f15 = true))
  (h1_2 : ¬ (f1 = true ∧ f2 = true))
  (h1_3 : ¬ (f1 = true ∧ f3 = true))
  (h1_4 : ¬ (f1 = true ∧ f4 = true))
  (h1_5 : ¬ (f1 = true ∧ f5 = true))
  (h1_6 : ¬ (f1 = true ∧ f6 = true))
  (h1_7 : ¬ (f1 = true ∧ f7 = true))
  (h1_8 : ¬ (f1 = true ∧ f8 = true))
  (h1_9 : ¬ (f1 = true ∧ f9 = true))
  (h1_10 : ¬ (f1 = true ∧ f10 = true))
  (h1_11 : ¬ (f1 = true ∧ f11 = true))
  (h1_12 : ¬ (f1 = true ∧ f12 = true))
  (h1_13 : ¬ (f1 = true ∧ f13 = true))
  (h1_14 : ¬ (f1 = true ∧ f14 = true))
  (h1_15 : ¬ (f1 = true ∧ f15 = true))
  (h2_3 : ¬ (f2 = true ∧ f3 = true))
  (h2_4 : ¬ (f2 = true ∧ f4 = true))
  (h2_5 : ¬ (f2 = true ∧ f5 = true))
  (h2_6 : ¬ (f2 = true ∧ f6 = true))
  (h2_7 : ¬ (f2 = true ∧ f7 = true))
  (h2_8 : ¬ (f2 = true ∧ f8 = true))
  (h2_9 : ¬ (f2 = true ∧ f9 = true))
  (h2_10 : ¬ (f2 = true ∧ f10 = true))
  (h2_11 : ¬ (f2 = true ∧ f11 = true))
  (h2_12 : ¬ (f2 = true ∧ f12 = true))
  (h2_13 : ¬ (f2 = true ∧ f13 = true))
  (h2_14 : ¬ (f2 = true ∧ f14 = true))
  (h2_15 : ¬ (f2 = true ∧ f15 = true))
  (h3_4 : ¬ (f3 = true ∧ f4 = true))
  (h3_5 : ¬ (f3 = true ∧ f5 = true))
  (h3_6 : ¬ (f3 = true ∧ f6 = true))
  (h3_7 : ¬ (f3 = true ∧ f7 = true))
  (h3_8 : ¬ (f3 = true ∧ f8 = true))
  (h3_9 : ¬ (f3 = true ∧ f9 = true))
  (h3_10 : ¬ (f3 = true ∧ f10 = true))
  (h3_11 : ¬ (f3 = true ∧ f11 = true))
  (h3_12 : ¬ (f3 = true ∧ f12 = true))
  (h3_13 : ¬ (f3 = true ∧ f13 = true))
  (h3_14 : ¬ (f3 = true ∧ f14 = true))
  (h3_15 : ¬ (f3 = true ∧ f15 = true))
  (h4_5 : ¬ (f4 = true ∧ f5 = true))
  (h4_6 : ¬ (f4 = true ∧ f6 = true))
  (h4_7 : ¬ (f4 = true ∧ f7 = true))
  (h4_8 : ¬ (f4 = true ∧ f8 = true))
  (h4_9 : ¬ (f4 = true ∧ f9 = true))
  (h4_10 : ¬ (f4 = true ∧ f10 = true))
  (h4_11 : ¬ (f4 = true ∧ f11 = true))
  (h4_12 : ¬ (f4 = true ∧ f12 = true))
  (h4_13 : ¬ (f4 = true ∧ f13 = true))
  (h4_14 : ¬ (f4 = true ∧ f14 = true))
  (h4_15 : ¬ (f4 = true ∧ f15 = true))
  (h5_6 : ¬ (f5 = true ∧ f6 = true))
  (h5_7 : ¬ (f5 = true ∧ f7 = true))
  (h5_8 : ¬ (f5 = true ∧ f8 = true))
  (h5_9 : ¬ (f5 = true ∧ f9 = true))
  (h5_10 : ¬ (f5 = true ∧ f10 = true))
  (h5_11 : ¬ (f5 = true ∧ f11 = true))
  (h5_12 : ¬ (f5 = true ∧ f12 = true))
  (h5_13 : ¬ (f5 = true ∧ f13 = true))
  (h5_14 : ¬ (f5 = true ∧ f14 = true))
  (h5_15 : ¬ (f5 = true ∧ f15 = true))
  (h6_13 : ¬ (f6 = true ∧ f13 = true))
  (h6_14 : ¬ (f6 = true ∧ f14 = true))
  (h6_15 : ¬ (f6 = true ∧ f15 = true))
  (h7_11 : ¬ (f7 = true ∧ f11 = true))
  (h7_12 : ¬ (f7 = true ∧ f12 = true))
  (h7_15 : ¬ (f7 = true ∧ f15 = true))
  (h8_10 : ¬ (f8 = true ∧ f10 = true))
  (h8_12 : ¬ (f8 = true ∧ f12 = true))
  (h8_14 : ¬ (f8 = true ∧ f14 = true))
  (h9_10 : ¬ (f9 = true ∧ f10 = true))
  (h9_11 : ¬ (f9 = true ∧ f11 = true))
  (h9_13 : ¬ (f9 = true ∧ f13 = true))
  (h10_15 : ¬ (f10 = true ∧ f15 = true))
  (h11_14 : ¬ (f11 = true ∧ f14 = true))
  (h12_13 : ¬ (f12 = true ∧ f13 = true))
  : ((if f0 then (1 : Nat) else 0) + (if f1 then (1 : Nat) else 0) + (if f2 then (1 : Nat) else 0) + (if f3 then (1 : Nat) else 0) + (if f4 then (1 : Nat) else 0) + (if f5 then (1 : Nat) else 0) + (if f6 then (1 : Nat) else 0) + (if f7 then (1 : Nat) else 0) + (if f8 then (1 : Nat) else 0) + (if f9 then (1 : Nat) else 0) + (if f10 then (1 : Nat) else 0) + (if f11 then (1 : Nat) else 0) + (if f12 then (1 : Nat) else 0) + (if f13 then (1 : Nat) else 0) + (if f14 then (1 : Nat) else 0) + (if f15 then (1 : Nat) else 0)) ≤ (4 : Nat) ∧
    (((if f0 then (1 : Nat) else 0) + (if f1 then (1 : Nat) else 0) + (if f2 then (1 : Nat) else 0) + (if f3 then (1 : Nat) else 0) + (if f4 then (1 : Nat) else 0) + (if f5 then (1 : Nat) else 0) + (if f6 then (1 : Nat) else 0) + (if f7 then (1 : Nat) else 0) + (if f8 then (1 : Nat) else 0) + (if f9 then (1 : Nat) else 0) + (if f10 then (1 : Nat) else 0) + (if f11 then (1 : Nat) else 0) + (if f12 then (1 : Nat) else 0) + (if f13 then (1 : Nat) else 0) + (if f14 then (1 : Nat) else 0) + (if f15 then (1 : Nat) else 0)) = (4 : Nat) → f9 = true ∧ f12 = true ∧ f14 = true ∧ f15 = true) := by
  cases f0
  · cases f1
    · cases f2
      · cases f3
        · cases f4
          · cases f5
            · cases f6
              · cases f7
                · cases f8
                  · cases f9
                    · cases f10
                      · cases f11
                        · cases f12
                          · cases f13
                            · cases f14
                              · cases f15
                                · simp_all
                                · simp_all
                              · cases f15
                                · simp_all
                                · simp_all
                            · cases f14
                              · cases f15
                                · simp_all
                                · simp_all
                              · cases f15
                                · simp_all
                                · simp_all
                          · cases f13
                            · cases f14
                              · cases f15
                                · simp_all
                                · simp_all
                              · cases f15
                                · simp_all
                                · simp_all
                            · simp_all
                        · cases f12
                          · cases f13
                            · cases f14
                              · cases f15
                                · simp_all
                                · simp_all
                              · simp_all
                            · cases f14
                              · cases f15
                                · simp_all
                                · simp_all
                              · simp_all
                          · cases f13
                            · cases f14
                              · cases f15
                                · simp_all
                                · simp_all
                              · simp_all
                            · simp_all
                      · cases f11
                        · cases f12
                          · cases f13
                            · cases f14
                              · cases f15
                                · simp_all
                                · simp_all
                              · cases f15
                                · simp_all
                                · simp_all
                            · cases f14
                              · cases f15
                                · simp_all
                                · simp_all
                              · cases f15
                                · simp_all
                                · simp_all
                          · cases f13
                            · cases f14
                              · cases f15
                                · simp_all
                                · simp_all
                              · cases f15
                                · simp_all
                                · simp_all
                            · simp_all
                        · cases f12
                          · cases f13
                            · cases f14
                              · cases f15
                                · simp_all
                                · simp_all
                              · simp_all
                            · cases f14
                              · cases f15
                                · simp_all
                                · simp_all
                              · simp_all
                          · cases f13
                            · cases f14
                              · cases f15
                                · simp_all
                                · simp_all
                              · simp_all
                            · simp_all
                    · cases f10
                      · cases f11
                        · cases f12
                          · cases f13
                            · cases f14
                              · cases f15
                                · simp_all
                                · simp_all
                              · cases f15
                                · simp_all
                                · simp_all
                            · simp_all
                          · cases f13
                            · cases f14
                              · cases f15
                                · simp_all
                                · simp_all
                              · cases f15
                                · simp_all
                                · simp_all
                            · simp_all
                        · simp_all
                      · simp_all
                  · simp_all
                · simp_all
              · simp_all
            · cases f6
              · cases f7
                · cases f8
                  · cases f9
                    · cases f10
                      · cases f11
                        · cases f12
                          · cases f13
                            · cases f14
                              · cases f15
                                · simp_all
                                · simp_all
                              · simp_all
                            · simp_all
                          · simp_all
                        · simp_all
                      · simp_all
                    · simp_all
                  · simp_all
                · simp_all
              · simp_all
          · cases f5
            · cases f6
              · cases f7
                · cases f8
                  · cases f9
                    · cases f10
                      · cases f11
                        · cases f12
                          · cases f13
                            · cases f14
                              · cases f15
                                · simp_all
                                · simp_all
                              · simp_all
                            · simp_all
                          · simp_all
                        · simp_all
                      · simp_all
                    · simp_all
                  · simp_all
                · simp_all
              · simp_all
            · simp_all
        · cases f4
          · cases f5
            · cases f6
              · cases f7
                · cases f8
                  · cases f9
                    · cases f10
                      · cases f11
                        · cases f12
                          · cases f13
                            · cases f14
                              · cases f15
                                · simp_all
                                · simp_all
                              · simp_all
                            · simp_all
                          · simp_all
                        · simp_all
                      · simp_all
                    · simp_all
                  · simp_all
                · simp_all
              · simp_all
            · simp_all
          · simp_all
      · cases f3
        · cases f4
          · cases f5
            · cases f6
              · cases f7
                · cases f8
                  · cases f9
                    · cases f10
                      · cases f11
                        · cases f12
                          · cases f13
                            · cases f14
                              · cases f15
                                · simp_all
                                · simp_all
                              · simp_all
                            · simp_all
                          · simp_all
                        · simp_all
                      · simp_all
                    · simp_all
                  · simp_all
                · simp_all
              · simp_all
            · simp_all
          · simp_all
        · simp_all
    · cases f2
      · cases f3
        · cases f4
          · cases f5
            · cases f6
              · cases f7
                · cases f8
                  · cases f9
                    · cases f10
                      · cases f11
                        · cases f12
                          · cases f13
                            · cases f14
                              · cases f15
                                · simp_all
                                · simp_all
                              · simp_all
                            · simp_all
                          · simp_all
                        · simp_all
                      · simp_all
                    · simp_all
                  · simp_all
                · simp_all
              · simp_all
            · simp_all
          · simp_all
        · simp_all
      · simp_all
  · simp_all
def near (a w : Int) : Bool := decide (-a < w ∧ w < a)
theorem near_star (a b c d e : Int) (ha : 0 < a) (hab : a < b) (hbc : b < c) (hcd : c < d) (hde : d < e) :
  ((if near a ((-a) + (-b) + (-c) + (-d) + (-e)) then (1 : Nat) else 0) + (if near a (a + (-b) + (-c) + (-d) + (-e)) then (1 : Nat) else 0) + (if near a ((-a) + b + (-c) + (-d) + (-e)) then (1 : Nat) else 0) + (if near a ((-a) + (-b) + c + (-d) + (-e)) then (1 : Nat) else 0) + (if near a ((-a) + (-b) + (-c) + d + (-e)) then (1 : Nat) else 0) + (if near a ((-a) + (-b) + (-c) + (-d) + e) then (1 : Nat) else 0) + (if near a (a + b + (-c) + (-d) + (-e)) then (1 : Nat) else 0) + (if near a (a + (-b) + c + (-d) + (-e)) then (1 : Nat) else 0) + (if near a (a + (-b) + (-c) + d + (-e)) then (1 : Nat) else 0) + (if near a (a + (-b) + (-c) + (-d) + e) then (1 : Nat) else 0) + (if near a ((-a) + b + c + (-d) + (-e)) then (1 : Nat) else 0) + (if near a ((-a) + b + (-c) + d + (-e)) then (1 : Nat) else 0) + (if near a ((-a) + b + (-c) + (-d) + e) then (1 : Nat) else 0) + (if near a ((-a) + (-b) + c + d + (-e)) then (1 : Nat) else 0) + (if near a ((-a) + (-b) + c + (-d) + e) then (1 : Nat) else 0) + (if near a ((-a) + (-b) + (-c) + d + e) then (1 : Nat) else 0)) ≤ (4 : Nat) ∧
    (((if near a ((-a) + (-b) + (-c) + (-d) + (-e)) then (1 : Nat) else 0) + (if near a (a + (-b) + (-c) + (-d) + (-e)) then (1 : Nat) else 0) + (if near a ((-a) + b + (-c) + (-d) + (-e)) then (1 : Nat) else 0) + (if near a ((-a) + (-b) + c + (-d) + (-e)) then (1 : Nat) else 0) + (if near a ((-a) + (-b) + (-c) + d + (-e)) then (1 : Nat) else 0) + (if near a ((-a) + (-b) + (-c) + (-d) + e) then (1 : Nat) else 0) + (if near a (a + b + (-c) + (-d) + (-e)) then (1 : Nat) else 0) + (if near a (a + (-b) + c + (-d) + (-e)) then (1 : Nat) else 0) + (if near a (a + (-b) + (-c) + d + (-e)) then (1 : Nat) else 0) + (if near a (a + (-b) + (-c) + (-d) + e) then (1 : Nat) else 0) + (if near a ((-a) + b + c + (-d) + (-e)) then (1 : Nat) else 0) + (if near a ((-a) + b + (-c) + d + (-e)) then (1 : Nat) else 0) + (if near a ((-a) + b + (-c) + (-d) + e) then (1 : Nat) else 0) + (if near a ((-a) + (-b) + c + d + (-e)) then (1 : Nat) else 0) + (if near a ((-a) + (-b) + c + (-d) + e) then (1 : Nat) else 0) + (if near a ((-a) + (-b) + (-c) + d + e) then (1 : Nat) else 0)) = (4 : Nat) → near a (a + (-b) + (-c) + (-d) + e) = true ∧ near a ((-a) + b + (-c) + (-d) + e) = true ∧ near a ((-a) + (-b) + c + (-d) + e) = true ∧ near a ((-a) + (-b) + (-c) + d + e) = true) := by
  apply flag_star
  · unfold near; simp; omega
  · unfold near; simp; omega
  · unfold near; simp; omega
  · unfold near; simp; omega
  · intro h; rcases h with ⟨h1,h2⟩; unfold near at h1 h2; simp at h1 h2; omega
  · intro h; rcases h with ⟨h1,h2⟩; unfold near at h1 h2; simp at h1 h2; omega
  · intro h; rcases h with ⟨h1,h2⟩; unfold near at h1 h2; simp at h1 h2; omega
  · intro h; rcases h with ⟨h1,h2⟩; unfold near at h1 h2; simp at h1 h2; omega
  · intro h; rcases h with ⟨h1,h2⟩; unfold near at h1 h2; simp at h1 h2; omega
  · intro h; rcases h with ⟨h1,h2⟩; unfold near at h1 h2; simp at h1 h2; omega
  · intro h; rcases h with ⟨h1,h2⟩; unfold near at h1 h2; simp at h1 h2; omega
  · intro h; rcases h with ⟨h1,h2⟩; unfold near at h1 h2; simp at h1 h2; omega
  · intro h; rcases h with ⟨h1,h2⟩; unfold near at h1 h2; simp at h1 h2; omega
  · intro h; rcases h with ⟨h1,h2⟩; unfold near at h1 h2; simp at h1 h2; omega
  · intro h; rcases h with ⟨h1,h2⟩; unfold near at h1 h2; simp at h1 h2; omega
  · intro h; rcases h with ⟨h1,h2⟩; unfold near at h1 h2; simp at h1 h2; omega
  · intro h; rcases h with ⟨h1,h2⟩; unfold near at h1 h2; simp at h1 h2; omega
  · intro h; rcases h with ⟨h1,h2⟩; unfold near at h1 h2; simp at h1 h2; omega
  · intro h; rcases h with ⟨h1,h2⟩; unfold near at h1 h2; simp at h1 h2; omega
  · intro h; rcases h with ⟨h1,h2⟩; unfold near at h1 h2; simp at h1 h2; omega
  · intro h; rcases h with ⟨h1,h2⟩; unfold near at h1 h2; simp at h1 h2; omega
  · intro h; rcases h with ⟨h1,h2⟩; unfold near at h1 h2; simp at h1 h2; omega
  · intro h; rcases h with ⟨h1,h2⟩; unfold near at h1 h2; simp at h1 h2; omega
  · intro h; rcases h with ⟨h1,h2⟩; unfold near at h1 h2; simp at h1 h2; omega
  · intro h; rcases h with ⟨h1,h2⟩; unfold near at h1 h2; simp at h1 h2; omega
  · intro h; rcases h with ⟨h1,h2⟩; unfold near at h1 h2; simp at h1 h2; omega
  · intro h; rcases h with ⟨h1,h2⟩; unfold near at h1 h2; simp at h1 h2; omega
  · intro h; rcases h with ⟨h1,h2⟩; unfold near at h1 h2; simp at h1 h2; omega
  · intro h; rcases h with ⟨h1,h2⟩; unfold near at h1 h2; simp at h1 h2; omega
  · intro h; rcases h with ⟨h1,h2⟩; unfold near at h1 h2; simp at h1 h2; omega
  · intro h; rcases h with ⟨h1,h2⟩; unfold near at h1 h2; simp at h1 h2; omega
  · intro h; rcases h with ⟨h1,h2⟩; unfold near at h1 h2; simp at h1 h2; omega
  · intro h; rcases h with ⟨h1,h2⟩; unfold near at h1 h2; simp at h1 h2; omega
  · intro h; rcases h with ⟨h1,h2⟩; unfold near at h1 h2; simp at h1 h2; omega
  · intro h; rcases h with ⟨h1,h2⟩; unfold near at h1 h2; simp at h1 h2; omega
  · intro h; rcases h with ⟨h1,h2⟩; unfold near at h1 h2; simp at h1 h2; omega
  · intro h; rcases h with ⟨h1,h2⟩; unfold near at h1 h2; simp at h1 h2; omega
  · intro h; rcases h with ⟨h1,h2⟩; unfold near at h1 h2; simp at h1 h2; omega
  · intro h; rcases h with ⟨h1,h2⟩; unfold near at h1 h2; simp at h1 h2; omega
  · intro h; rcases h with ⟨h1,h2⟩; unfold near at h1 h2; simp at h1 h2; omega
  · intro h; rcases h with ⟨h1,h2⟩; unfold near at h1 h2; simp at h1 h2; omega
  · intro h; rcases h with ⟨h1,h2⟩; unfold near at h1 h2; simp at h1 h2; omega
  · intro h; rcases h with ⟨h1,h2⟩; unfold near at h1 h2; simp at h1 h2; omega
  · intro h; rcases h with ⟨h1,h2⟩; unfold near at h1 h2; simp at h1 h2; omega
  · intro h; rcases h with ⟨h1,h2⟩; unfold near at h1 h2; simp at h1 h2; omega
  · intro h; rcases h with ⟨h1,h2⟩; unfold near at h1 h2; simp at h1 h2; omega
  · intro h; rcases h with ⟨h1,h2⟩; unfold near at h1 h2; simp at h1 h2; omega
  · intro h; rcases h with ⟨h1,h2⟩; unfold near at h1 h2; simp at h1 h2; omega
  · intro h; rcases h with ⟨h1,h2⟩; unfold near at h1 h2; simp at h1 h2; omega
  · intro h; rcases h with ⟨h1,h2⟩; unfold near at h1 h2; simp at h1 h2; omega
  · intro h; rcases h with ⟨h1,h2⟩; unfold near at h1 h2; simp at h1 h2; omega
  · intro h; rcases h with ⟨h1,h2⟩; unfold near at h1 h2; simp at h1 h2; omega
  · intro h; rcases h with ⟨h1,h2⟩; unfold near at h1 h2; simp at h1 h2; omega
  · intro h; rcases h with ⟨h1,h2⟩; unfold near at h1 h2; simp at h1 h2; omega
  · intro h; rcases h with ⟨h1,h2⟩; unfold near at h1 h2; simp at h1 h2; omega
  · intro h; rcases h with ⟨h1,h2⟩; unfold near at h1 h2; simp at h1 h2; omega
  · intro h; rcases h with ⟨h1,h2⟩; unfold near at h1 h2; simp at h1 h2; omega
  · intro h; rcases h with ⟨h1,h2⟩; unfold near at h1 h2; simp at h1 h2; omega
  · intro h; rcases h with ⟨h1,h2⟩; unfold near at h1 h2; simp at h1 h2; omega
  · intro h; rcases h with ⟨h1,h2⟩; unfold near at h1 h2; simp at h1 h2; omega
  · intro h; rcases h with ⟨h1,h2⟩; unfold near at h1 h2; simp at h1 h2; omega
  · intro h; rcases h with ⟨h1,h2⟩; unfold near at h1 h2; simp at h1 h2; omega
  · intro h; rcases h with ⟨h1,h2⟩; unfold near at h1 h2; simp at h1 h2; omega
  · intro h; rcases h with ⟨h1,h2⟩; unfold near at h1 h2; simp at h1 h2; omega
  · intro h; rcases h with ⟨h1,h2⟩; unfold near at h1 h2; simp at h1 h2; omega
  · intro h; rcases h with ⟨h1,h2⟩; unfold near at h1 h2; simp at h1 h2; omega
  · intro h; rcases h with ⟨h1,h2⟩; unfold near at h1 h2; simp at h1 h2; omega
  · intro h; rcases h with ⟨h1,h2⟩; unfold near at h1 h2; simp at h1 h2; omega
  · intro h; rcases h with ⟨h1,h2⟩; unfold near at h1 h2; simp at h1 h2; omega
  · intro h; rcases h with ⟨h1,h2⟩; unfold near at h1 h2; simp at h1 h2; omega
  · intro h; rcases h with ⟨h1,h2⟩; unfold near at h1 h2; simp at h1 h2; omega
  · intro h; rcases h with ⟨h1,h2⟩; unfold near at h1 h2; simp at h1 h2; omega
  · intro h; rcases h with ⟨h1,h2⟩; unfold near at h1 h2; simp at h1 h2; omega
  · intro h; rcases h with ⟨h1,h2⟩; unfold near at h1 h2; simp at h1 h2; omega
  · intro h; rcases h with ⟨h1,h2⟩; unfold near at h1 h2; simp at h1 h2; omega
  · intro h; rcases h with ⟨h1,h2⟩; unfold near at h1 h2; simp at h1 h2; omega
  · intro h; rcases h with ⟨h1,h2⟩; unfold near at h1 h2; simp at h1 h2; omega
  · intro h; rcases h with ⟨h1,h2⟩; unfold near at h1 h2; simp at h1 h2; omega
  · intro h; rcases h with ⟨h1,h2⟩; unfold near at h1 h2; simp at h1 h2; omega
  · intro h; rcases h with ⟨h1,h2⟩; unfold near at h1 h2; simp at h1 h2; omega
  · intro h; rcases h with ⟨h1,h2⟩; unfold near at h1 h2; simp at h1 h2; omega
  · intro h; rcases h with ⟨h1,h2⟩; unfold near at h1 h2; simp at h1 h2; omega
  · intro h; rcases h with ⟨h1,h2⟩; unfold near at h1 h2; simp at h1 h2; omega
  · intro h; rcases h with ⟨h1,h2⟩; unfold near at h1 h2; simp at h1 h2; omega
  · intro h; rcases h with ⟨h1,h2⟩; unfold near at h1 h2; simp at h1 h2; omega
  · intro h; rcases h with ⟨h1,h2⟩; unfold near at h1 h2; simp at h1 h2; omega
  · intro h; rcases h with ⟨h1,h2⟩; unfold near at h1 h2; simp at h1 h2; omega
  · intro h; rcases h with ⟨h1,h2⟩; unfold near at h1 h2; simp at h1 h2; omega
  · intro h; rcases h with ⟨h1,h2⟩; unfold near at h1 h2; simp at h1 h2; omega
  · intro h; rcases h with ⟨h1,h2⟩; unfold near at h1 h2; simp at h1 h2; omega
  · intro h; rcases h with ⟨h1,h2⟩; unfold near at h1 h2; simp at h1 h2; omega
  · intro h; rcases h with ⟨h1,h2⟩; unfold near at h1 h2; simp at h1 h2; omega
  · intro h; rcases h with ⟨h1,h2⟩; unfold near at h1 h2; simp at h1 h2; omega
  · intro h; rcases h with ⟨h1,h2⟩; unfold near at h1 h2; simp at h1 h2; omega
end Odd19StarNat

private theorem filter_length_count (l : List ℤ) (a : ℤ) :
    (l.filter (Odd19StarNat.near a)).length =
      (l.map (fun z => if Odd19StarNat.near a z then (1 : Nat) else 0)).sum := by
  induction l with
  | nil => simp
  | cons z l ih =>
    cases h : Odd19StarNat.near a z <;> simp [h,ih,Nat.add_comm]

theorem small_signed_five_saturation (a b c d e : ℤ) (X : Finset ℤ)
    (ha : 0 < a) (hab : a < b) (hbc : b < c) (hcd : c < d) (hde : d < e)
    (h : ∀ x ∈ X, ∃ z ∈ ([(-a) + (-b) + (-c) + (-d) + (-e), a + (-b) + (-c) + (-d) + (-e), (-a) + b + (-c) + (-d) + (-e), (-a) + (-b) + c + (-d) + (-e), (-a) + (-b) + (-c) + d + (-e), (-a) + (-b) + (-c) + (-d) + e, a + b + (-c) + (-d) + (-e), a + (-b) + c + (-d) + (-e), a + (-b) + (-c) + d + (-e), a + (-b) + (-c) + (-d) + e, (-a) + b + c + (-d) + (-e), (-a) + b + (-c) + d + (-e), (-a) + b + (-c) + (-d) + e, (-a) + (-b) + c + d + (-e), (-a) + (-b) + c + (-d) + e, (-a) + (-b) + (-c) + d + e] : List ℤ), -a < z ∧ z < a ∧ x = |z|) :
    X.card ≤ 4 ∧ (4 ≤ X.card → X = ({|a + (-b) + (-c) + (-d) + e|,|(-a) + b + (-c) + (-d) + e|,|(-a) + (-b) + c + (-d) + e|,|(-a) + (-b) + (-c) + d + e|} : Finset ℤ)) := by
  classical
  let L : List ℤ := [(-a) + (-b) + (-c) + (-d) + (-e), a + (-b) + (-c) + (-d) + (-e), (-a) + b + (-c) + (-d) + (-e), (-a) + (-b) + c + (-d) + (-e), (-a) + (-b) + (-c) + d + (-e), (-a) + (-b) + (-c) + (-d) + e, a + b + (-c) + (-d) + (-e), a + (-b) + c + (-d) + (-e), a + (-b) + (-c) + d + (-e), a + (-b) + (-c) + (-d) + e, (-a) + b + c + (-d) + (-e), (-a) + b + (-c) + d + (-e), (-a) + b + (-c) + (-d) + e, (-a) + (-b) + c + d + (-e), (-a) + (-b) + c + (-d) + e, (-a) + (-b) + (-c) + d + e]
  let C := (L.filter (Odd19StarNat.near a)).map (fun z => |z|)
  have hX : X ⊆ C.toFinset := by
    intro x hx
    obtain ⟨z,hz,hz1,hz2,rfl⟩ := h x hx
    apply List.mem_toFinset.mpr
    apply List.mem_map.mpr
    refine ⟨z, List.mem_filter.mpr ⟨hz,?_⟩,rfl⟩
    simp [Odd19StarNat.near,hz1,hz2]
  have hlen : C.length = (if Odd19StarNat.near a ((-a) + (-b) + (-c) + (-d) + (-e)) then (1 : Nat) else 0) + (if Odd19StarNat.near a (a + (-b) + (-c) + (-d) + (-e)) then (1 : Nat) else 0) + (if Odd19StarNat.near a ((-a) + b + (-c) + (-d) + (-e)) then (1 : Nat) else 0) + (if Odd19StarNat.near a ((-a) + (-b) + c + (-d) + (-e)) then (1 : Nat) else 0) + (if Odd19StarNat.near a ((-a) + (-b) + (-c) + d + (-e)) then (1 : Nat) else 0) + (if Odd19StarNat.near a ((-a) + (-b) + (-c) + (-d) + e) then (1 : Nat) else 0) + (if Odd19StarNat.near a (a + b + (-c) + (-d) + (-e)) then (1 : Nat) else 0) + (if Odd19StarNat.near a (a + (-b) + c + (-d) + (-e)) then (1 : Nat) else 0) + (if Odd19StarNat.near a (a + (-b) + (-c) + d + (-e)) then (1 : Nat) else 0) + (if Odd19StarNat.near a (a + (-b) + (-c) + (-d) + e) then (1 : Nat) else 0) + (if Odd19StarNat.near a ((-a) + b + c + (-d) + (-e)) then (1 : Nat) else 0) + (if Odd19StarNat.near a ((-a) + b + (-c) + d + (-e)) then (1 : Nat) else 0) + (if Odd19StarNat.near a ((-a) + b + (-c) + (-d) + e) then (1 : Nat) else 0) + (if Odd19StarNat.near a ((-a) + (-b) + c + d + (-e)) then (1 : Nat) else 0) + (if Odd19StarNat.near a ((-a) + (-b) + c + (-d) + e) then (1 : Nat) else 0) + (if Odd19StarNat.near a ((-a) + (-b) + (-c) + d + e) then (1 : Nat) else 0) := by
    simp only [C,List.length_map,filter_length_count,L,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Nat.add_zero]
    omega
  have hr := Odd19StarNat.near_star a b c d e ha hab hbc hcd hde
  have hmax := hr.1
  have hlen4 : C.length ≤ 4 := by omega
  have hcard := Finset.card_le_card hX
  have hcardC : C.toFinset.card ≤ C.length := List.toFinset_card_le C
  refine ⟨by omega,?_⟩
  intro h4
  have hClen : C.length = 4 := by omega
  have hsum : (if Odd19StarNat.near a ((-a) + (-b) + (-c) + (-d) + (-e)) then (1 : Nat) else 0) + (if Odd19StarNat.near a (a + (-b) + (-c) + (-d) + (-e)) then (1 : Nat) else 0) + (if Odd19StarNat.near a ((-a) + b + (-c) + (-d) + (-e)) then (1 : Nat) else 0) + (if Odd19StarNat.near a ((-a) + (-b) + c + (-d) + (-e)) then (1 : Nat) else 0) + (if Odd19StarNat.near a ((-a) + (-b) + (-c) + d + (-e)) then (1 : Nat) else 0) + (if Odd19StarNat.near a ((-a) + (-b) + (-c) + (-d) + e) then (1 : Nat) else 0) + (if Odd19StarNat.near a (a + b + (-c) + (-d) + (-e)) then (1 : Nat) else 0) + (if Odd19StarNat.near a (a + (-b) + c + (-d) + (-e)) then (1 : Nat) else 0) + (if Odd19StarNat.near a (a + (-b) + (-c) + d + (-e)) then (1 : Nat) else 0) + (if Odd19StarNat.near a (a + (-b) + (-c) + (-d) + e) then (1 : Nat) else 0) + (if Odd19StarNat.near a ((-a) + b + c + (-d) + (-e)) then (1 : Nat) else 0) + (if Odd19StarNat.near a ((-a) + b + (-c) + d + (-e)) then (1 : Nat) else 0) + (if Odd19StarNat.near a ((-a) + b + (-c) + (-d) + e) then (1 : Nat) else 0) + (if Odd19StarNat.near a ((-a) + (-b) + c + d + (-e)) then (1 : Nat) else 0) + (if Odd19StarNat.near a ((-a) + (-b) + c + (-d) + e) then (1 : Nat) else 0) + (if Odd19StarNat.near a ((-a) + (-b) + (-c) + d + e) then (1 : Nat) else 0) = 4 := by omega
  obtain ⟨h9,h12,h14,h15⟩ := hr.2 hsum
  have hsum' := hsum
  simp only [h9,h12,h14,h15,ite_true] at hsum'
  have h0 : Odd19StarNat.near a ((-a) + (-b) + (-c) + (-d) + (-e)) = false := by
    cases hv : Odd19StarNat.near a ((-a) + (-b) + (-c) + (-d) + (-e))
    · rfl
    · simp only [hv,ite_true] at hsum'
      omega
  have h1 : Odd19StarNat.near a (a + (-b) + (-c) + (-d) + (-e)) = false := by
    cases hv : Odd19StarNat.near a (a + (-b) + (-c) + (-d) + (-e))
    · rfl
    · simp only [hv,ite_true] at hsum'
      omega
  have h2 : Odd19StarNat.near a ((-a) + b + (-c) + (-d) + (-e)) = false := by
    cases hv : Odd19StarNat.near a ((-a) + b + (-c) + (-d) + (-e))
    · rfl
    · simp only [hv,ite_true] at hsum'
      omega
  have h3 : Odd19StarNat.near a ((-a) + (-b) + c + (-d) + (-e)) = false := by
    cases hv : Odd19StarNat.near a ((-a) + (-b) + c + (-d) + (-e))
    · rfl
    · simp only [hv,ite_true] at hsum'
      omega
  have h4 : Odd19StarNat.near a ((-a) + (-b) + (-c) + d + (-e)) = false := by
    cases hv : Odd19StarNat.near a ((-a) + (-b) + (-c) + d + (-e))
    · rfl
    · simp only [hv,ite_true] at hsum'
      omega
  have h5 : Odd19StarNat.near a ((-a) + (-b) + (-c) + (-d) + e) = false := by
    cases hv : Odd19StarNat.near a ((-a) + (-b) + (-c) + (-d) + e)
    · rfl
    · simp only [hv,ite_true] at hsum'
      omega
  have h6 : Odd19StarNat.near a (a + b + (-c) + (-d) + (-e)) = false := by
    cases hv : Odd19StarNat.near a (a + b + (-c) + (-d) + (-e))
    · rfl
    · simp only [hv,ite_true] at hsum'
      omega
  have h7 : Odd19StarNat.near a (a + (-b) + c + (-d) + (-e)) = false := by
    cases hv : Odd19StarNat.near a (a + (-b) + c + (-d) + (-e))
    · rfl
    · simp only [hv,ite_true] at hsum'
      omega
  have h8 : Odd19StarNat.near a (a + (-b) + (-c) + d + (-e)) = false := by
    cases hv : Odd19StarNat.near a (a + (-b) + (-c) + d + (-e))
    · rfl
    · simp only [hv,ite_true] at hsum'
      omega
  have h10 : Odd19StarNat.near a ((-a) + b + c + (-d) + (-e)) = false := by
    cases hv : Odd19StarNat.near a ((-a) + b + c + (-d) + (-e))
    · rfl
    · simp only [hv,ite_true] at hsum'
      omega
  have h11 : Odd19StarNat.near a ((-a) + b + (-c) + d + (-e)) = false := by
    cases hv : Odd19StarNat.near a ((-a) + b + (-c) + d + (-e))
    · rfl
    · simp only [hv,ite_true] at hsum'
      omega
  have h13 : Odd19StarNat.near a ((-a) + (-b) + c + d + (-e)) = false := by
    cases hv : Odd19StarNat.near a ((-a) + (-b) + c + d + (-e))
    · rfl
    · simp only [hv,ite_true] at hsum'
      omega
  have hC : C = [|a + (-b) + (-c) + (-d) + e|,|(-a) + b + (-c) + (-d) + e|,|(-a) + (-b) + c + (-d) + e|,|(-a) + (-b) + (-c) + d + e|] := by
    simp [C,L,h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13,h14,h15]
  have hEq : X = C.toFinset := Finset.eq_of_subset_of_card_le hX (by omega)
  rw [hEq,hC]
  ext z
  simp

private theorem signed_triple_abs (x u v w s t r : ℤ)
    (hx : 0<x) (hxu : x<u) (huv : u<v) (hvw : v<w)
    (hs : s = -1 ∨ s = 1) (ht : t = -1 ∨ t = 1) (hr : r = -1 ∨ r = 1)
    (he : x = s*u+t*v+r*w) : x = |u+v-w| := by
  rcases hs with rfl|rfl <;> rcases ht with rfl|rfl <;> rcases hr with rfl|rfl <;>
    simp only [neg_one_mul,one_mul] at he <;> rw [abs_eq_max_neg] <;> omega

theorem odd19_explicit_envelope (a b c d e : ℤ) (P X3 X5 : Finset ℤ)
    (ha : 0<a) (hab : a<b) (hbc : b<c) (hcd : c<d) (hde : d<e)
    (hc : 19 ≤ P.card)
    (hcover : P ⊆ ({a,b,c,d,e} : Finset ℤ) ∪ X3 ∪ X5)
    (h3 : ∀ x∈X3, ∃ u v w s t r : ℤ, u∈({a,b,c,d,e} : Finset ℤ) ∧ v∈({a,b,c,d,e} : Finset ℤ) ∧ w∈({a,b,c,d,e} : Finset ℤ) ∧
        0<x ∧ x<u ∧ u<v ∧ v<w ∧ (s = -1 ∨ s = 1) ∧ (t = -1 ∨ t = 1) ∧ (r = -1 ∨ r = 1) ∧ x=s*u+t*v+r*w)
    (h5 : ∀ x∈X5, ∃ z ∈ ([(-a) + (-b) + (-c) + (-d) + (-e), a + (-b) + (-c) + (-d) + (-e), (-a) + b + (-c) + (-d) + (-e), (-a) + (-b) + c + (-d) + (-e), (-a) + (-b) + (-c) + d + (-e), (-a) + (-b) + (-c) + (-d) + e, a + b + (-c) + (-d) + (-e), a + (-b) + c + (-d) + (-e), a + (-b) + (-c) + d + (-e), a + (-b) + (-c) + (-d) + e, (-a) + b + c + (-d) + (-e), (-a) + b + (-c) + d + (-e), (-a) + b + (-c) + (-d) + e, (-a) + (-b) + c + d + (-e), (-a) + (-b) + c + (-d) + e, (-a) + (-b) + (-c) + d + e] : List ℤ), -a < z ∧ z < a ∧ x = |z|) :
    P = (({a,b,c,d,e} : Finset ℤ) ∪ ([|a+b-c|,|a+b-d|,|a+b-e|,|a+c-d|,|a+c-e|,|a+d-e|,|b+c-d|,|b+c-e|,|b+d-e|,|c+d-e|] : List ℤ).toFinset ∪ ({|a + (-b) + (-c) + (-d) + e|,|(-a) + b + (-c) + (-d) + e|,|(-a) + (-b) + c + (-d) + e|,|(-a) + (-b) + (-c) + d + e|} : Finset ℤ)) ∧
      P.card = 19 ∧ X3.card = 10 ∧ X5.card = 4 := by
  classical
  let B : Finset ℤ := {a,b,c,d,e}
  let T : Finset ℤ := ([|a+b-c|,|a+b-d|,|a+b-e|,|a+c-d|,|a+c-e|,|a+d-e|,|b+c-d|,|b+c-e|,|b+d-e|,|c+d-e|] : List ℤ).toFinset
  let F : Finset ℤ := ({|a + (-b) + (-c) + (-d) + e|,|(-a) + b + (-c) + (-d) + e|,|(-a) + (-b) + c + (-d) + e|,|(-a) + (-b) + (-c) + d + e|} : Finset ℤ)
  have hB : B.card ≤ 5 := by
    have h : B = ([a,b,c,d,e] : List ℤ).toFinset := by
      ext x
      simp [B]
    rw [h]
    exact List.toFinset_card_le _
  have hT : T.card ≤ 10 := List.toFinset_card_le _
  have hF : F.card ≤ 4 := by
    have h : F = ([|a + (-b) + (-c) + (-d) + e|,|(-a) + b + (-c) + (-d) + e|,|(-a) + (-b) + c + (-d) + e|,|(-a) + (-b) + (-c) + d + e|] : List ℤ).toFinset := by
      ext x
      simp [F]
    rw [h]
    exact List.toFinset_card_le _
  have hsub3 : X3 ⊆ T := by
    intro x hx
    obtain ⟨u,v,w,s,t,r,hu,hv,hw,hx0,hxu,huv,hvw,hs,ht,hr,hxval⟩ := h3 x hx
    have he := signed_triple_abs x u v w s t r hx0 hxu huv hvw hs ht hr hxval
    simp only [Finset.mem_insert,Finset.mem_singleton] at hu hv hw
    rcases hu with rfl|rfl|rfl|rfl|rfl <;> rcases hv with rfl|rfl|rfl|rfl|rfl <;> rcases hw with rfl|rfl|rfl|rfl|rfl <;>
      first | omega | simp [T,he]
  have hcard3 := Finset.card_le_card hsub3
  have hfive := small_signed_five_saturation a b c d e X5 ha hab hbc hcd hde h5
  have h45 := hfive.1
  have hcu := Finset.card_le_card hcover
  have hcu1 := Finset.card_union_le B X3
  have hcu2 := Finset.card_union_le (B ∪ X3) X5
  change P.card ≤ (B ∪ X3 ∪ X5).card at hcu
  have hc3 : X3.card = 10 := by omega
  have hc5 : X5.card = 4 := by omega
  have hP : P.card = 19 := by omega
  have hX3 : X3 = T := Finset.eq_of_subset_of_card_le hsub3 (by omega)
  have hX5 : X5 = F := hfive.2 (by omega)
  change P ⊆ B ∪ X3 ∪ X5 at hcover
  rw [hX3,hX5] at hcover
  have hU1 := Finset.card_union_le B T
  have hU2 := Finset.card_union_le (B ∪ T) F
  have hEq : P = B ∪ T ∪ F := Finset.eq_of_subset_of_card_le hcover (by omega)
  exact ⟨hEq,hP,hc3,hc5⟩

private theorem card_max_nodup {α : Type} [DecidableEq α] (l : List α)
    (h : l.toFinset.card = l.length) : l.Nodup := by
  induction l with
  | nil => simp
  | cons a l ih =>
    rw [List.toFinset_cons, List.length_cons] at h
    by_cases ha : a ∈ l
    · have hm : a ∈ l.toFinset := List.mem_toFinset.mpr ha
      rw [Finset.insert_eq_of_mem hm] at h
      have hh := List.toFinset_card_le l
      omega
    · have hm : a ∉ l.toFinset := fun hm => ha (List.mem_toFinset.mp hm)
      rw [Finset.card_insert_of_notMem hm] at h
      exact List.nodup_cons.mpr ⟨ha,ih (by omega)⟩

theorem odd19_distinct_explicit_labels (a b c d e : ℤ) (P X3 X5 : Finset ℤ)
    (ha : 0<a) (hab : a<b) (hbc : b<c) (hcd : c<d) (hde : d<e)
    (hc : 19 ≤ P.card)
    (hcover : P ⊆ ({a,b,c,d,e} : Finset ℤ) ∪ X3 ∪ X5)
    (h3 : ∀ x∈X3, ∃ u v w s t r : ℤ, u∈({a,b,c,d,e} : Finset ℤ) ∧ v∈({a,b,c,d,e} : Finset ℤ) ∧ w∈({a,b,c,d,e} : Finset ℤ) ∧
        0<x ∧ x<u ∧ u<v ∧ v<w ∧ (s = -1 ∨ s = 1) ∧ (t = -1 ∨ t = 1) ∧ (r = -1 ∨ r = 1) ∧ x=s*u+t*v+r*w)
    (h5 : ∀ x∈X5, ∃ z ∈ ([(-a) + (-b) + (-c) + (-d) + (-e), a + (-b) + (-c) + (-d) + (-e), (-a) + b + (-c) + (-d) + (-e), (-a) + (-b) + c + (-d) + (-e), (-a) + (-b) + (-c) + d + (-e), (-a) + (-b) + (-c) + (-d) + e, a + b + (-c) + (-d) + (-e), a + (-b) + c + (-d) + (-e), a + (-b) + (-c) + d + (-e), a + (-b) + (-c) + (-d) + e, (-a) + b + c + (-d) + (-e), (-a) + b + (-c) + d + (-e), (-a) + b + (-c) + (-d) + e, (-a) + (-b) + c + d + (-e), (-a) + (-b) + c + (-d) + e, (-a) + (-b) + (-c) + d + e] : List ℤ), -a < z ∧ z < a ∧ x = |z|) :
    P = ([a,b,c,d,e,|a+b-c|,|a+b-d|,|a+b-e|,|a+c-d|,|a+c-e|,|a+d-e|,|b+c-d|,|b+c-e|,|b+d-e|,|c+d-e|,|a-b-c-d+e|,|-a+b-c-d+e|,|-a-b+c-d+e|,|-a-b-c+d+e|] : List ℤ).toFinset ∧ ([a,b,c,d,e,|a+b-c|,|a+b-d|,|a+b-e|,|a+c-d|,|a+c-e|,|a+d-e|,|b+c-d|,|b+c-e|,|b+d-e|,|c+d-e|,|a-b-c-d+e|,|-a+b-c-d+e|,|-a-b+c-d+e|,|-a-b-c+d+e|] : List ℤ).Nodup ∧
    (∀ x ∈ ({|a + (-b) + (-c) + (-d) + e|,|(-a) + b + (-c) + (-d) + e|,|(-a) + (-b) + c + (-d) + e|,|(-a) + (-b) + (-c) + d + e|} : Finset ℤ), x < a) := by
  obtain ⟨hP,hcard,h3card,h5card⟩ := odd19_explicit_envelope a b c d e P X3 X5 ha hab hbc hcd hde hc hcover h3 h5
  have he : P = ([a,b,c,d,e,|a+b-c|,|a+b-d|,|a+b-e|,|a+c-d|,|a+c-e|,|a+d-e|,|b+c-d|,|b+c-e|,|b+d-e|,|c+d-e|,|a-b-c-d+e|,|-a+b-c-d+e|,|-a-b+c-d+e|,|-a-b-c+d+e|] : List ℤ).toFinset := by
    rw [hP]
    ext x
    simp only [Finset.mem_union,Finset.mem_insert,Finset.mem_singleton,List.mem_toFinset,List.mem_cons,List.not_mem_nil,or_false, sub_eq_add_neg] <;> tauto
  have hlen : ([a,b,c,d,e,|a+b-c|,|a+b-d|,|a+b-e|,|a+c-d|,|a+c-e|,|a+d-e|,|b+c-d|,|b+c-e|,|b+d-e|,|c+d-e|,|a-b-c-d+e|,|-a+b-c-d+e|,|-a-b+c-d+e|,|-a-b-c+d+e|] : List ℤ).toFinset.card = ([a,b,c,d,e,|a+b-c|,|a+b-d|,|a+b-e|,|a+c-d|,|a+c-e|,|a+d-e|,|b+c-d|,|b+c-e|,|b+d-e|,|c+d-e|,|a-b-c-d+e|,|-a+b-c-d+e|,|-a-b+c-d+e|,|-a-b-c+d+e|] : List ℤ).length := by
    rw [←he,hcard]
    rfl
  have hnd := card_max_nodup _ hlen
  have hf := small_signed_five_saturation a b c d e X5 ha hab hbc hcd hde h5
  have hX5 := hf.2 (by omega)
  refine ⟨he,hnd,?_⟩
  intro x hx
  obtain ⟨z,hz,hlo,hhi,hxz⟩ := h5 x (by rwa [hX5])
  rw [hxz,abs_eq_max_neg]
  omega
