import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Int.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.NormNum
import Std

theorem five_support_canonical_magnitude (a b c d e x : ℤ) (f : ℤ → ℤ)
    (hx : 0<x) (hab : a<b) (hbc : b<c) (hcd : c<d) (hde : d<e)
    (hf : ∀ z ∈ ({a,b,c,d,e} : Finset ℤ), f z = -1 ∨ f z = 1)
    (hl : x<a)
    (heq : x = ∑ z ∈ ({a,b,c,d,e} : Finset ℤ), f z*z) :
    ∃ z ∈ ([(-a) + (-b) + (-c) + (-d) + (-e), a + (-b) + (-c) + (-d) + (-e), (-a) + b + (-c) + (-d) + (-e), (-a) + (-b) + c + (-d) + (-e), (-a) + (-b) + (-c) + d + (-e), (-a) + (-b) + (-c) + (-d) + e, a + b + (-c) + (-d) + (-e), a + (-b) + c + (-d) + (-e), a + (-b) + (-c) + d + (-e), a + (-b) + (-c) + (-d) + e, (-a) + b + c + (-d) + (-e), (-a) + b + (-c) + d + (-e), (-a) + b + (-c) + (-d) + e, (-a) + (-b) + c + d + (-e), (-a) + (-b) + c + (-d) + e, (-a) + (-b) + (-c) + d + e] : List ℤ), -a < z ∧ z < a ∧ x = |z| := by
  classical
  have ha := hf a (by simp)
  have hb := hf b (by simp)
  have hc := hf c (by simp)
  have hd := hf d (by simp)
  have he := hf e (by simp)
  rw [Finset.sum_insert (by simp; omega),Finset.sum_insert (by simp; omega),Finset.sum_insert (by simp; omega),Finset.sum_insert (by simp; omega),Finset.sum_singleton] at heq
  rcases ha with ha|ha <;> rcases hb with hb|hb <;> rcases hc with hc|hc <;> rcases hd with hd|hd <;> rcases he with he|he <;>
    simp only [ha,hb,hc,hd,he,neg_one_mul,one_mul] at heq
  · refine ⟨(-a) + (-b) + (-c) + (-d) + (-e),by simp,by omega,by omega,?_⟩
    rw [abs_eq_max_neg]
    omega
  · refine ⟨(-a) + (-b) + (-c) + (-d) + e,by simp,by omega,by omega,?_⟩
    rw [abs_eq_max_neg]
    omega
  · refine ⟨(-a) + (-b) + (-c) + d + (-e),by simp,by omega,by omega,?_⟩
    rw [abs_eq_max_neg]
    omega
  · refine ⟨(-a) + (-b) + (-c) + d + e,by simp,by omega,by omega,?_⟩
    rw [abs_eq_max_neg]
    omega
  · refine ⟨(-a) + (-b) + c + (-d) + (-e),by simp,by omega,by omega,?_⟩
    rw [abs_eq_max_neg]
    omega
  · refine ⟨(-a) + (-b) + c + (-d) + e,by simp,by omega,by omega,?_⟩
    rw [abs_eq_max_neg]
    omega
  · refine ⟨(-a) + (-b) + c + d + (-e),by simp,by omega,by omega,?_⟩
    rw [abs_eq_max_neg]
    omega
  · refine ⟨a + b + (-c) + (-d) + (-e),by simp,by omega,by omega,?_⟩
    rw [abs_eq_max_neg]
    omega
  · refine ⟨(-a) + b + (-c) + (-d) + (-e),by simp,by omega,by omega,?_⟩
    rw [abs_eq_max_neg]
    omega
  · refine ⟨(-a) + b + (-c) + (-d) + e,by simp,by omega,by omega,?_⟩
    rw [abs_eq_max_neg]
    omega
  · refine ⟨(-a) + b + (-c) + d + (-e),by simp,by omega,by omega,?_⟩
    rw [abs_eq_max_neg]
    omega
  · refine ⟨a + (-b) + c + (-d) + (-e),by simp,by omega,by omega,?_⟩
    rw [abs_eq_max_neg]
    omega
  · refine ⟨(-a) + b + c + (-d) + (-e),by simp,by omega,by omega,?_⟩
    rw [abs_eq_max_neg]
    omega
  · refine ⟨a + (-b) + (-c) + d + (-e),by simp,by omega,by omega,?_⟩
    rw [abs_eq_max_neg]
    omega
  · refine ⟨a + (-b) + (-c) + (-d) + e,by simp,by omega,by omega,?_⟩
    rw [abs_eq_max_neg]
    omega
  · refine ⟨a + (-b) + (-c) + (-d) + (-e),by simp,by omega,by omega,?_⟩
    rw [abs_eq_max_neg]
    omega
  · refine ⟨a + (-b) + (-c) + (-d) + (-e),by simp,by omega,by omega,?_⟩
    rw [abs_eq_max_neg]
    omega
  · refine ⟨a + (-b) + (-c) + (-d) + e,by simp,by omega,by omega,?_⟩
    rw [abs_eq_max_neg]
    omega
  · refine ⟨a + (-b) + (-c) + d + (-e),by simp,by omega,by omega,?_⟩
    rw [abs_eq_max_neg]
    omega
  · refine ⟨(-a) + b + c + (-d) + (-e),by simp,by omega,by omega,?_⟩
    rw [abs_eq_max_neg]
    omega
  · refine ⟨a + (-b) + c + (-d) + (-e),by simp,by omega,by omega,?_⟩
    rw [abs_eq_max_neg]
    omega
  · refine ⟨(-a) + b + (-c) + d + (-e),by simp,by omega,by omega,?_⟩
    rw [abs_eq_max_neg]
    omega
  · refine ⟨(-a) + b + (-c) + (-d) + e,by simp,by omega,by omega,?_⟩
    rw [abs_eq_max_neg]
    omega
  · refine ⟨(-a) + b + (-c) + (-d) + (-e),by simp,by omega,by omega,?_⟩
    rw [abs_eq_max_neg]
    omega
  · refine ⟨a + b + (-c) + (-d) + (-e),by simp,by omega,by omega,?_⟩
    rw [abs_eq_max_neg]
    omega
  · refine ⟨(-a) + (-b) + c + d + (-e),by simp,by omega,by omega,?_⟩
    rw [abs_eq_max_neg]
    omega
  · refine ⟨(-a) + (-b) + c + (-d) + e,by simp,by omega,by omega,?_⟩
    rw [abs_eq_max_neg]
    omega
  · refine ⟨(-a) + (-b) + c + (-d) + (-e),by simp,by omega,by omega,?_⟩
    rw [abs_eq_max_neg]
    omega
  · refine ⟨(-a) + (-b) + (-c) + d + e,by simp,by omega,by omega,?_⟩
    rw [abs_eq_max_neg]
    omega
  · refine ⟨(-a) + (-b) + (-c) + d + (-e),by simp,by omega,by omega,?_⟩
    rw [abs_eq_max_neg]
    omega
  · refine ⟨(-a) + (-b) + (-c) + (-d) + e,by simp,by omega,by omega,?_⟩
    rw [abs_eq_max_neg]
    omega
  · refine ⟨(-a) + (-b) + (-c) + (-d) + (-e),by simp,by omega,by omega,?_⟩
    rw [abs_eq_max_neg]
    omega
