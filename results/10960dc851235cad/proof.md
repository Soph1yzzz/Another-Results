import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Divisibility.Basic
import Mathlib.Tactic.Ring
import Std

namespace MixedResidue

private theorem pair_zero (m u v p q : ℤ)
    (hp : p = -1 ∨ p = 0 ∨ p = 1)
    (hq : q = -1 ∨ q = 0 ∨ q = 1)
    (hu : ¬ m ∣ u) (hv : ¬ m ∣ v)
    (hs : ¬ m ∣ u+v) (hd : ¬ m ∣ u-v)
    (h : m ∣ p*u+q*v) : p=0 ∧ q=0 := by
  rcases hp with rfl | rfl | rfl
  · rcases hq with rfl | rfl | rfl
    · exfalso
      have he : (-1)*u+(-1)*v = -(u+v) := by ring
      rw [he] at h
      exact hs (dvd_neg.mp h)
    · exfalso
      have he : (-1)*u+0*v = -u := by ring
      rw [he] at h
      exact hu (dvd_neg.mp h)
    · exfalso
      have he : (-1)*u+1*v = -(u-v) := by ring
      rw [he] at h
      exact hd (dvd_neg.mp h)
  · rcases hq with rfl | rfl | rfl
    · exfalso
      have he : 0*u+(-1)*v = -v := by ring
      rw [he] at h
      exact hv (dvd_neg.mp h)
    · exact ⟨rfl,rfl⟩
    · exfalso
      exact hv (by simpa using h)
  · rcases hq with rfl | rfl | rfl
    · exfalso
      have he : 1*u+(-1)*v = u-v := by ring
      rw [he] at h
      exact hd h
    · exfalso
      exact hu (by simpa using h)
    · exfalso
      exact hs (by simpa using h)

theorem disjoint_signed_residue_extension (D : Finset ℤ) (m u v p q : ℤ)
    (w : ℤ → ℤ)
    (hD : ∀ x ∈ D, m ∣ x)
    (hp : p = -1 ∨ p = 0 ∨ p = 1)
    (hq : q = -1 ∨ q = 0 ∨ q = 1)
    (hu : ¬ m ∣ u) (hv : ¬ m ∣ v)
    (hs : ¬ m ∣ u+v) (hd : ¬ m ∣ u-v)
    (he : (∑ x ∈ D, w x * x) + p*u+q*v=0) :
    p=0 ∧ q=0 := by
  have hsum : m ∣ ∑ x ∈ D, w x * x := by
    apply Finset.dvd_sum
    intro x hx
    exact dvd_mul_of_dvd_right (hD x hx) (w x)
  have hneg : -(∑ x ∈ D, w x * x) = p*u+q*v := by
    omega
  have hpq : m ∣ p*u+q*v := by rw [← hneg]; exact dvd_neg.mpr hsum
  exact pair_zero m u v p q hp hq hu hv hs hd hpq

end MixedResidue
