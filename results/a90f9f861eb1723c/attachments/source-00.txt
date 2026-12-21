import Std
import Std.Tactic.BVDecide
namespace Odd19Star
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
  : ((if f0 then (1 : BitVec 5) else 0) + (if f1 then (1 : BitVec 5) else 0) + (if f2 then (1 : BitVec 5) else 0) + (if f3 then (1 : BitVec 5) else 0) + (if f4 then (1 : BitVec 5) else 0) + (if f5 then (1 : BitVec 5) else 0) + (if f6 then (1 : BitVec 5) else 0) + (if f7 then (1 : BitVec 5) else 0) + (if f8 then (1 : BitVec 5) else 0) + (if f9 then (1 : BitVec 5) else 0) + (if f10 then (1 : BitVec 5) else 0) + (if f11 then (1 : BitVec 5) else 0) + (if f12 then (1 : BitVec 5) else 0) + (if f13 then (1 : BitVec 5) else 0) + (if f14 then (1 : BitVec 5) else 0) + (if f15 then (1 : BitVec 5) else 0)) ≤ (4 : BitVec 5) ∧
    (((if f0 then (1 : BitVec 5) else 0) + (if f1 then (1 : BitVec 5) else 0) + (if f2 then (1 : BitVec 5) else 0) + (if f3 then (1 : BitVec 5) else 0) + (if f4 then (1 : BitVec 5) else 0) + (if f5 then (1 : BitVec 5) else 0) + (if f6 then (1 : BitVec 5) else 0) + (if f7 then (1 : BitVec 5) else 0) + (if f8 then (1 : BitVec 5) else 0) + (if f9 then (1 : BitVec 5) else 0) + (if f10 then (1 : BitVec 5) else 0) + (if f11 then (1 : BitVec 5) else 0) + (if f12 then (1 : BitVec 5) else 0) + (if f13 then (1 : BitVec 5) else 0) + (if f14 then (1 : BitVec 5) else 0) + (if f15 then (1 : BitVec 5) else 0)) = (4 : BitVec 5) → f9 = true ∧ f12 = true ∧ f14 = true ∧ f15 = true) := by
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
                                · simp_all <;> decide
                                · simp_all <;> decide
                              · cases f15
                                · simp_all <;> decide
                                · simp_all <;> decide
                            · cases f14
                              · cases f15
                                · simp_all <;> decide
                                · simp_all <;> decide
                              · cases f15
                                · simp_all <;> decide
                                · simp_all <;> decide
                          · cases f13
                            · cases f14
                              · cases f15
                                · simp_all <;> decide
                                · simp_all <;> decide
                              · cases f15
                                · simp_all <;> decide
                                · simp_all <;> decide
                            · simp_all
                        · cases f12
                          · cases f13
                            · cases f14
                              · cases f15
                                · simp_all <;> decide
                                · simp_all <;> decide
                              · simp_all
                            · cases f14
                              · cases f15
                                · simp_all <;> decide
                                · simp_all <;> decide
                              · simp_all
                          · cases f13
                            · cases f14
                              · cases f15
                                · simp_all <;> decide
                                · simp_all <;> decide
                              · simp_all
                            · simp_all
                      · cases f11
                        · cases f12
                          · cases f13
                            · cases f14
                              · cases f15
                                · simp_all <;> decide
                                · simp_all
                              · cases f15
                                · simp_all <;> decide
                                · simp_all
                            · cases f14
                              · cases f15
                                · simp_all <;> decide
                                · simp_all
                              · cases f15
                                · simp_all <;> decide
                                · simp_all
                          · cases f13
                            · cases f14
                              · cases f15
                                · simp_all <;> decide
                                · simp_all
                              · cases f15
                                · simp_all <;> decide
                                · simp_all
                            · simp_all
                        · cases f12
                          · cases f13
                            · cases f14
                              · cases f15
                                · simp_all <;> decide
                                · simp_all
                              · simp_all
                            · cases f14
                              · cases f15
                                · simp_all <;> decide
                                · simp_all
                              · simp_all
                          · cases f13
                            · cases f14
                              · cases f15
                                · simp_all <;> decide
                                · simp_all
                              · simp_all
                            · simp_all
                    · cases f10
                      · cases f11
                        · cases f12
                          · cases f13
                            · cases f14
                              · cases f15
                                · simp_all <;> decide
                                · simp_all <;> decide
                              · cases f15
                                · simp_all <;> decide
                                · simp_all <;> decide
                            · simp_all
                          · cases f13
                            · cases f14
                              · cases f15
                                · simp_all <;> decide
                                · simp_all <;> decide
                              · cases f15
                                · simp_all <;> decide
                                · simp_all <;> decide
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
                                · simp_all <;> decide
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
                                · simp_all <;> decide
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
                                · simp_all <;> decide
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
                                · simp_all <;> decide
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
                                · simp_all <;> decide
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
  ((if near a ((-a) + (-b) + (-c) + (-d) + (-e)) then (1 : BitVec 5) else 0) + (if near a (a + (-b) + (-c) + (-d) + (-e)) then (1 : BitVec 5) else 0) + (if near a ((-a) + b + (-c) + (-d) + (-e)) then (1 : BitVec 5) else 0) + (if near a ((-a) + (-b) + c + (-d) + (-e)) then (1 : BitVec 5) else 0) + (if near a ((-a) + (-b) + (-c) + d + (-e)) then (1 : BitVec 5) else 0) + (if near a ((-a) + (-b) + (-c) + (-d) + e) then (1 : BitVec 5) else 0) + (if near a (a + b + (-c) + (-d) + (-e)) then (1 : BitVec 5) else 0) + (if near a (a + (-b) + c + (-d) + (-e)) then (1 : BitVec 5) else 0) + (if near a (a + (-b) + (-c) + d + (-e)) then (1 : BitVec 5) else 0) + (if near a (a + (-b) + (-c) + (-d) + e) then (1 : BitVec 5) else 0) + (if near a ((-a) + b + c + (-d) + (-e)) then (1 : BitVec 5) else 0) + (if near a ((-a) + b + (-c) + d + (-e)) then (1 : BitVec 5) else 0) + (if near a ((-a) + b + (-c) + (-d) + e) then (1 : BitVec 5) else 0) + (if near a ((-a) + (-b) + c + d + (-e)) then (1 : BitVec 5) else 0) + (if near a ((-a) + (-b) + c + (-d) + e) then (1 : BitVec 5) else 0) + (if near a ((-a) + (-b) + (-c) + d + e) then (1 : BitVec 5) else 0)) ≤ (4 : BitVec 5) ∧
    (((if near a ((-a) + (-b) + (-c) + (-d) + (-e)) then (1 : BitVec 5) else 0) + (if near a (a + (-b) + (-c) + (-d) + (-e)) then (1 : BitVec 5) else 0) + (if near a ((-a) + b + (-c) + (-d) + (-e)) then (1 : BitVec 5) else 0) + (if near a ((-a) + (-b) + c + (-d) + (-e)) then (1 : BitVec 5) else 0) + (if near a ((-a) + (-b) + (-c) + d + (-e)) then (1 : BitVec 5) else 0) + (if near a ((-a) + (-b) + (-c) + (-d) + e) then (1 : BitVec 5) else 0) + (if near a (a + b + (-c) + (-d) + (-e)) then (1 : BitVec 5) else 0) + (if near a (a + (-b) + c + (-d) + (-e)) then (1 : BitVec 5) else 0) + (if near a (a + (-b) + (-c) + d + (-e)) then (1 : BitVec 5) else 0) + (if near a (a + (-b) + (-c) + (-d) + e) then (1 : BitVec 5) else 0) + (if near a ((-a) + b + c + (-d) + (-e)) then (1 : BitVec 5) else 0) + (if near a ((-a) + b + (-c) + d + (-e)) then (1 : BitVec 5) else 0) + (if near a ((-a) + b + (-c) + (-d) + e) then (1 : BitVec 5) else 0) + (if near a ((-a) + (-b) + c + d + (-e)) then (1 : BitVec 5) else 0) + (if near a ((-a) + (-b) + c + (-d) + e) then (1 : BitVec 5) else 0) + (if near a ((-a) + (-b) + (-c) + d + e) then (1 : BitVec 5) else 0)) = (4 : BitVec 5) → near a (a + (-b) + (-c) + (-d) + e) = true ∧ near a ((-a) + b + (-c) + (-d) + e) = true ∧ near a ((-a) + (-b) + c + (-d) + e) = true ∧ near a ((-a) + (-b) + (-c) + d + e) = true) := by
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
end Odd19Star
