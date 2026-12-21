theorem mixed_repair_coefficient_cases (c h q s t e : Int)
    (hc3 : c % 3 ≠ 0) (hc2 : c % 2 = 1) (hh : h % 2 = 0) (hq : q % 2 = 1)
    (hslo : -6 ≤ s) (hshi : s ≤ 6) (helo : -1 ≤ e) (hehi : e ≤ 1)
    (hr : c * s + 3 * h * t + 3 * q * e = 0) :
    (s = 0 ∧ e = 0) ∨
    ((s = 3 ∨ s = -3) ∧ (e = 1 ∨ e = -1)) ∨
    ((s = 6 ∨ s = -6) ∧ e = 0) := by
  have hcs3 : (c * s) % 3 = 0 := by
    have hlin : c * s + 3 * (h * t) + 3 * (q * e) = 0 := by
      rw [← Int.mul_assoc, ← Int.mul_assoc]
      exact hr
    omega
  have hs3 : s % 3 = 0 := by
    have h1 : (c * s) % 3 = ((c % 3) * (s % 3)) % 3 := Int.mul_emod c s 3
    rw [hcs3] at h1
    have hc12 : c % 3 = 1 ∨ c % 3 = 2 := by omega
    rcases hc12 with hc | hc <;> rw [hc] at h1 <;> omega
  have hcs2 : (c * s) % 2 = s % 2 := by
    have h1 : (c * s) % 2 = ((c % 2) * (s % 2)) % 2 := Int.mul_emod c s 2
    rw [hc2] at h1
    omega
  have hht2 : (3 * h * t) % 2 = 0 := by
    have h1 : (3 * h * t) % 2 = (((3 * h) % 2) * (t % 2)) % 2 := Int.mul_emod (3 * h) t 2
    have h2 : (3 * h) % 2 = 0 := by omega
    rw [h2] at h1
    omega
  have hqe2 : (3 * q * e) % 2 = e % 2 := by
    have h1 : (3 * q * e) % 2 = (((3 * q) % 2) * (e % 2)) % 2 := Int.mul_emod (3 * q) e 2
    have h2 : (3 * q) % 2 = 1 := by omega
    rw [h2] at h1
    omega
  omega
