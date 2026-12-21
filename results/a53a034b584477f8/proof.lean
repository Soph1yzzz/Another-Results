import Std

namespace OddSupport6

private theorem mod_term (k z : Int) (hk : k = -1 ∨ k = 0 ∨ k = 1) (hz : z % 2 = 1) :
    (k*z) % 2 = if k = 0 then 0 else 1 := by
  rcases hk with rfl | rfl | rfl <;> simp_all <;> omega

private theorem pair_impossible (x y k l : Int)
    (hk : k = -1 ∨ k = 0 ∨ k = 1)
    (hl : l = -1 ∨ l = 0 ∨ l = 1)
    (hnk : k ≠ 0) (hnl : l ≠ 0)
    (hsub : x ≠ y) (hadd : x+y ≠ 0)
    (he : k*x+l*y=0) : False := by
  rcases hk with rfl | rfl | rfl <;>
    rcases hl with rfl | rfl | rfl <;> simp_all <;> omega

theorem support_four_or_six (z0 z1 z2 z3 z4 z5 k0 k1 k2 k3 k4 k5 : Int)
    (hk0 : k0 = -1 ∨ k0 = 0 ∨ k0 = 1) (hz0 : z0 % 2 = 1)
    (hk1 : k1 = -1 ∨ k1 = 0 ∨ k1 = 1) (hz1 : z1 % 2 = 1)
    (hk2 : k2 = -1 ∨ k2 = 0 ∨ k2 = 1) (hz2 : z2 % 2 = 1)
    (hk3 : k3 = -1 ∨ k3 = 0 ∨ k3 = 1) (hz3 : z3 % 2 = 1)
    (hk4 : k4 = -1 ∨ k4 = 0 ∨ k4 = 1) (hz4 : z4 % 2 = 1)
    (hk5 : k5 = -1 ∨ k5 = 0 ∨ k5 = 1) (hz5 : z5 % 2 = 1)
    (hd01 : z0 ≠ z1) (ha01 : z0+z1 ≠ 0)
    (hd02 : z0 ≠ z2) (ha02 : z0+z2 ≠ 0)
    (hd03 : z0 ≠ z3) (ha03 : z0+z3 ≠ 0)
    (hd04 : z0 ≠ z4) (ha04 : z0+z4 ≠ 0)
    (hd05 : z0 ≠ z5) (ha05 : z0+z5 ≠ 0)
    (hd12 : z1 ≠ z2) (ha12 : z1+z2 ≠ 0)
    (hd13 : z1 ≠ z3) (ha13 : z1+z3 ≠ 0)
    (hd14 : z1 ≠ z4) (ha14 : z1+z4 ≠ 0)
    (hd15 : z1 ≠ z5) (ha15 : z1+z5 ≠ 0)
    (hd23 : z2 ≠ z3) (ha23 : z2+z3 ≠ 0)
    (hd24 : z2 ≠ z4) (ha24 : z2+z4 ≠ 0)
    (hd25 : z2 ≠ z5) (ha25 : z2+z5 ≠ 0)
    (hd34 : z3 ≠ z4) (ha34 : z3+z4 ≠ 0)
    (hd35 : z3 ≠ z5) (ha35 : z3+z5 ≠ 0)
    (hd45 : z4 ≠ z5) (ha45 : z4+z5 ≠ 0)
    (hn : 0 < (if k0 = 0 then (0 : Nat) else 1) + (if k1 = 0 then (0 : Nat) else 1) + (if k2 = 0 then (0 : Nat) else 1) + (if k3 = 0 then (0 : Nat) else 1) + (if k4 = 0 then (0 : Nat) else 1) + (if k5 = 0 then (0 : Nat) else 1)) (he : k0*z0 + k1*z1 + k2*z2 + k3*z3 + k4*z4 + k5*z5 = 0) :
    (if k0 = 0 then (0 : Nat) else 1) + (if k1 = 0 then (0 : Nat) else 1) + (if k2 = 0 then (0 : Nat) else 1) + (if k3 = 0 then (0 : Nat) else 1) + (if k4 = 0 then (0 : Nat) else 1) + (if k5 = 0 then (0 : Nat) else 1) = 4 ∨ (if k0 = 0 then (0 : Nat) else 1) + (if k1 = 0 then (0 : Nat) else 1) + (if k2 = 0 then (0 : Nat) else 1) + (if k3 = 0 then (0 : Nat) else 1) + (if k4 = 0 then (0 : Nat) else 1) + (if k5 = 0 then (0 : Nat) else 1) = 6 := by
  have hm0 := mod_term k0 z0 hk0 hz0
  have hm1 := mod_term k1 z1 hk1 hz1
  have hm2 := mod_term k2 z2 hk2 hz2
  have hm3 := mod_term k3 z3 hk3 hz3
  have hm4 := mod_term k4 z4 hk4 hz4
  have hm5 := mod_term k5 z5 hk5 hz5
  have ht : (if k0 = 0 then (0 : Nat) else 1) + (if k1 = 0 then (0 : Nat) else 1) + (if k2 = 0 then (0 : Nat) else 1) + (if k3 = 0 then (0 : Nat) else 1) + (if k4 = 0 then (0 : Nat) else 1) + (if k5 = 0 then (0 : Nat) else 1) = 2 ∨ (if k0 = 0 then (0 : Nat) else 1) + (if k1 = 0 then (0 : Nat) else 1) + (if k2 = 0 then (0 : Nat) else 1) + (if k3 = 0 then (0 : Nat) else 1) + (if k4 = 0 then (0 : Nat) else 1) + (if k5 = 0 then (0 : Nat) else 1) = 4 ∨ (if k0 = 0 then (0 : Nat) else 1) + (if k1 = 0 then (0 : Nat) else 1) + (if k2 = 0 then (0 : Nat) else 1) + (if k3 = 0 then (0 : Nat) else 1) + (if k4 = 0 then (0 : Nat) else 1) + (if k5 = 0 then (0 : Nat) else 1) = 6 := by
    clear hk0 hk1 hk2 hk3 hk4 hk5 hz0 hz1 hz2 hz3 hz4 hz5 hd01 hd02 hd03 hd04 hd05 hd12 hd13 hd14 hd15 hd23 hd24 hd25 hd34 hd35 hd45 ha01 ha02 ha03 ha04 ha05 ha12 ha13 ha14 ha15 ha23 ha24 ha25 ha34 ha35 ha45
    by_cases hq0 : k0 = 0 <;>
      by_cases hq1 : k1 = 0 <;>
      by_cases hq2 : k2 = 0 <;>
      by_cases hq3 : k3 = 0 <;>
      by_cases hq4 : k4 = 0 <;>
      by_cases hq5 : k5 = 0 <;>
      simp_all <;> omega
  rcases ht with htwo | hfour | hsix
  · exfalso
    by_cases hb0 : k0 = 0
    · by_cases hb1 : k1 = 0
      · by_cases hb2 : k2 = 0
        · by_cases hb3 : k3 = 0
          · by_cases hb4 : k4 = 0
            · by_cases hb5 : k5 = 0
              · simp_all
              · simp_all
            · by_cases hb5 : k5 = 0
              · simp_all
              · have he' : k4*z4+k5*z5=0 := by simpa [hb0, hb1, hb2, hb3] using he
                exact pair_impossible z4 z5 k4 k5 hk4 hk5 hb4 hb5 hd45 ha45 he'
          · by_cases hb4 : k4 = 0
            · by_cases hb5 : k5 = 0
              · simp_all
              · have he' : k3*z3+k5*z5=0 := by simpa [hb0, hb1, hb2, hb4] using he
                exact pair_impossible z3 z5 k3 k5 hk3 hk5 hb3 hb5 hd35 ha35 he'
            · by_cases hb5 : k5 = 0
              · have he' : k3*z3+k4*z4=0 := by simpa [hb0, hb1, hb2, hb5] using he
                exact pair_impossible z3 z4 k3 k4 hk3 hk4 hb3 hb4 hd34 ha34 he'
              · simp_all
        · by_cases hb3 : k3 = 0
          · by_cases hb4 : k4 = 0
            · by_cases hb5 : k5 = 0
              · simp_all
              · have he' : k2*z2+k5*z5=0 := by simpa [hb0, hb1, hb3, hb4] using he
                exact pair_impossible z2 z5 k2 k5 hk2 hk5 hb2 hb5 hd25 ha25 he'
            · by_cases hb5 : k5 = 0
              · have he' : k2*z2+k4*z4=0 := by simpa [hb0, hb1, hb3, hb5] using he
                exact pair_impossible z2 z4 k2 k4 hk2 hk4 hb2 hb4 hd24 ha24 he'
              · simp_all
          · by_cases hb4 : k4 = 0
            · by_cases hb5 : k5 = 0
              · have he' : k2*z2+k3*z3=0 := by simpa [hb0, hb1, hb4, hb5] using he
                exact pair_impossible z2 z3 k2 k3 hk2 hk3 hb2 hb3 hd23 ha23 he'
              · simp_all
            · by_cases hb5 : k5 = 0
              · simp_all
              · simp_all
      · by_cases hb2 : k2 = 0
        · by_cases hb3 : k3 = 0
          · by_cases hb4 : k4 = 0
            · by_cases hb5 : k5 = 0
              · simp_all
              · have he' : k1*z1+k5*z5=0 := by simpa [hb0, hb2, hb3, hb4] using he
                exact pair_impossible z1 z5 k1 k5 hk1 hk5 hb1 hb5 hd15 ha15 he'
            · by_cases hb5 : k5 = 0
              · have he' : k1*z1+k4*z4=0 := by simpa [hb0, hb2, hb3, hb5] using he
                exact pair_impossible z1 z4 k1 k4 hk1 hk4 hb1 hb4 hd14 ha14 he'
              · simp_all
          · by_cases hb4 : k4 = 0
            · by_cases hb5 : k5 = 0
              · have he' : k1*z1+k3*z3=0 := by simpa [hb0, hb2, hb4, hb5] using he
                exact pair_impossible z1 z3 k1 k3 hk1 hk3 hb1 hb3 hd13 ha13 he'
              · simp_all
            · by_cases hb5 : k5 = 0
              · simp_all
              · simp_all
        · by_cases hb3 : k3 = 0
          · by_cases hb4 : k4 = 0
            · by_cases hb5 : k5 = 0
              · have he' : k1*z1+k2*z2=0 := by simpa [hb0, hb3, hb4, hb5] using he
                exact pair_impossible z1 z2 k1 k2 hk1 hk2 hb1 hb2 hd12 ha12 he'
              · simp_all
            · by_cases hb5 : k5 = 0
              · simp_all
              · simp_all
          · by_cases hb4 : k4 = 0
            · by_cases hb5 : k5 = 0
              · simp_all
              · simp_all
            · by_cases hb5 : k5 = 0
              · simp_all
              · simp_all
    · by_cases hb1 : k1 = 0
      · by_cases hb2 : k2 = 0
        · by_cases hb3 : k3 = 0
          · by_cases hb4 : k4 = 0
            · by_cases hb5 : k5 = 0
              · simp_all
              · have he' : k0*z0+k5*z5=0 := by simpa [hb1, hb2, hb3, hb4] using he
                exact pair_impossible z0 z5 k0 k5 hk0 hk5 hb0 hb5 hd05 ha05 he'
            · by_cases hb5 : k5 = 0
              · have he' : k0*z0+k4*z4=0 := by simpa [hb1, hb2, hb3, hb5] using he
                exact pair_impossible z0 z4 k0 k4 hk0 hk4 hb0 hb4 hd04 ha04 he'
              · simp_all
          · by_cases hb4 : k4 = 0
            · by_cases hb5 : k5 = 0
              · have he' : k0*z0+k3*z3=0 := by simpa [hb1, hb2, hb4, hb5] using he
                exact pair_impossible z0 z3 k0 k3 hk0 hk3 hb0 hb3 hd03 ha03 he'
              · simp_all
            · by_cases hb5 : k5 = 0
              · simp_all
              · simp_all
        · by_cases hb3 : k3 = 0
          · by_cases hb4 : k4 = 0
            · by_cases hb5 : k5 = 0
              · have he' : k0*z0+k2*z2=0 := by simpa [hb1, hb3, hb4, hb5] using he
                exact pair_impossible z0 z2 k0 k2 hk0 hk2 hb0 hb2 hd02 ha02 he'
              · simp_all
            · by_cases hb5 : k5 = 0
              · simp_all
              · simp_all
          · by_cases hb4 : k4 = 0
            · by_cases hb5 : k5 = 0
              · simp_all
              · simp_all
            · by_cases hb5 : k5 = 0
              · simp_all
              · simp_all
      · by_cases hb2 : k2 = 0
        · by_cases hb3 : k3 = 0
          · by_cases hb4 : k4 = 0
            · by_cases hb5 : k5 = 0
              · have he' : k0*z0+k1*z1=0 := by simpa [hb2, hb3, hb4, hb5] using he
                exact pair_impossible z0 z1 k0 k1 hk0 hk1 hb0 hb1 hd01 ha01 he'
              · simp_all
            · by_cases hb5 : k5 = 0
              · simp_all
              · simp_all
          · by_cases hb4 : k4 = 0
            · by_cases hb5 : k5 = 0
              · simp_all
              · simp_all
            · by_cases hb5 : k5 = 0
              · simp_all
              · simp_all
        · by_cases hb3 : k3 = 0
          · by_cases hb4 : k4 = 0
            · by_cases hb5 : k5 = 0
              · simp_all
              · simp_all
            · by_cases hb5 : k5 = 0
              · simp_all
              · simp_all
          · by_cases hb4 : k4 = 0
            · by_cases hb5 : k5 = 0
              · simp_all
              · simp_all
            · by_cases hb5 : k5 = 0
              · simp_all
              · simp_all
  · exact Or.inl hfour
  · exact Or.inr hsix

end OddSupport6
