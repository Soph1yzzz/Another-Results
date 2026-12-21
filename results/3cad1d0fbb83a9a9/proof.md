import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Lean.Elab.Tactic.Omega

private theorem sin_gap_identity (u v : ℝ) :
    Real.sin (2*u)+Real.sin (2*v)-Real.sin (2*(u+v)) =
      4*Real.sin u*Real.sin v*Real.sin (u+v) := by
  rw [Real.sin_two_mul,Real.sin_two_mul,Real.sin_two_mul,Real.sin_add,Real.cos_add]
  linear_combination -(2*Real.sin u*Real.cos u)*(Real.sin_sq_add_cos_sq v) -
    (2*Real.sin v*Real.cos v)*(Real.sin_sq_add_cos_sq u)

private theorem circle_orient_positive (A B C : ℝ) (hAB : A<B) (hBC : B<C)
    (hspan : C-A<2*Real.pi) :
    0<(Real.cos B-Real.cos A)*(Real.sin C-Real.sin A)-
      (Real.sin B-Real.sin A)*(Real.cos C-Real.cos A) := by
  let u := (B-A)/2
  let v := (C-B)/2
  have h1 : 0<u := by dsimp [u]; linarith
  have h2 : 0<v := by dsimp [v]; linarith
  have h3 : u+v<Real.pi := by dsimp [u,v]; linarith
  have hu := Real.sin_pos_of_pos_of_lt_pi h1 (by linarith)
  have hv := Real.sin_pos_of_pos_of_lt_pi h2 (by linarith)
  have huv := Real.sin_pos_of_pos_of_lt_pi (show 0<u+v by linarith) h3
  have he : (Real.cos B-Real.cos A)*(Real.sin C-Real.sin A)-
      (Real.sin B-Real.sin A)*(Real.cos C-Real.cos A) =
      Real.sin (B-A)+Real.sin (C-B)-Real.sin (C-A) := by
    rw [Real.sin_sub,Real.sin_sub,Real.sin_sub]
    ring
  rw [he,show B-A=2*u by dsimp [u]; ring,show C-B=2*v by dsimp [v]; ring,
      show C-A=2*(u+v) by dsimp [u,v]; ring,sin_gap_identity]
  exact mul_pos (mul_pos (mul_pos (by norm_num) hu) hv) huv

private theorem circle_chord_sq (A B : ℝ) :
    (Real.cos B-Real.cos A)^2+(Real.sin B-Real.sin A)^2=2-2*Real.cos (B-A) := by
  rw [Real.cos_sub]
  linear_combination Real.sin_sq_add_cos_sq A + Real.sin_sq_add_cos_sq B

theorem regular_decagon_coordinate_witness :
    ∃ x y : Fin 10 → ℝ,
      (∀ i j k : Fin 10, i < j → j < k →
        0<(x j-x i)*(y k-y i)-(y j-y i)*(x k-x i)) ∧
      (∀ i j : Fin 10, i ≠ j → ∃ k : Fin 5,
        (x j-x i)^2+(y j-y i)^2 = 2-2*Real.cos ((k.val+1:ℕ)*(Real.pi/5))) := by
  let θ (i : Fin 10) : ℝ := (i.val:ℝ)*(Real.pi/5)
  refine ⟨fun i => Real.cos (θ i),fun i => Real.sin (θ i),?_,?_⟩
  · intro i j k hij hjk
    have hp : 0<Real.pi/5 := by linarith [Real.pi_pos]
    have h1 : (i.val:ℝ)<(j.val:ℝ) := by
      have hh : i.val < j.val := hij
      exact_mod_cast hh
    have h2 : (j.val:ℝ)<(k.val:ℝ) := by
      have hh : j.val < k.val := hjk
      exact_mod_cast hh
    have h3 : (k.val:ℝ)<10 := by exact_mod_cast k.isLt
    have h4 : 0≤(i.val:ℝ) := by positivity
    apply circle_orient_positive
    · exact mul_lt_mul_of_pos_right h1 hp
    · exact mul_lt_mul_of_pos_right h2 hp
    · have hh := mul_lt_mul_of_pos_right (show (k.val:ℝ)-(i.val:ℝ)<10 by linarith) hp
      dsimp [θ]
      linarith only [hh]
  · intro i j hij
    rw [circle_chord_sq]
    let n : Int := (j.val:Int)-(i.val:Int)
    have hn : -9≤n ∧ n≤9 ∧ n≠0 := by
      have hi := i.isLt
      have hj := j.isLt
      have hne : i.val≠j.val := fun he => hij (Fin.ext he)
      dsimp [n]
      omega
    have hθ : θ j-θ i = (n:ℝ)*(Real.pi/5) := by
      dsimp [θ,n]
      push_cast
      ring
    rw [hθ]
    have hc : n = -9 ∨ n = -8 ∨ n = -7 ∨ n = -6 ∨ n = -5 ∨ n = -4 ∨ n = -3 ∨ n = -2 ∨ n = -1 ∨ n = 1 ∨ n = 2 ∨ n = 3 ∨ n = 4 ∨ n = 5 ∨ n = 6 ∨ n = 7 ∨ n = 8 ∨ n = 9 := by omega
    rcases hc with h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h
    · refine ⟨0,?_⟩
      rw [h]
      norm_num
      try rw [show (-9:ℝ)*(Real.pi/5) = -(9*(Real.pi/5)) by ring,Real.cos_neg]
      rw [show (9:ℝ)*(Real.pi/5) = 2*Real.pi-1*(Real.pi/5) by ring,Real.cos_sub,Real.cos_two_pi,Real.sin_two_pi]
      first | (ring; done) | (ring_nf; rw [show Real.pi*(1/5)=Real.pi/5 by ring]; norm_num <;> ring)
    · refine ⟨1,?_⟩
      rw [h]
      norm_num
      try rw [show (-8:ℝ)*(Real.pi/5) = -(8*(Real.pi/5)) by ring,Real.cos_neg]
      rw [show (8:ℝ)*(Real.pi/5) = 2*Real.pi-2*(Real.pi/5) by ring,Real.cos_sub,Real.cos_two_pi,Real.sin_two_pi]
      first | (ring; done) | (ring_nf; rw [show Real.pi*(1/5)=Real.pi/5 by ring]; norm_num <;> ring)
    · refine ⟨2,?_⟩
      rw [h]
      norm_num
      try rw [show (-7:ℝ)*(Real.pi/5) = -(7*(Real.pi/5)) by ring,Real.cos_neg]
      rw [show (7:ℝ)*(Real.pi/5) = 2*Real.pi-3*(Real.pi/5) by ring,Real.cos_sub,Real.cos_two_pi,Real.sin_two_pi]
      first | (ring; done) | (ring_nf; rw [show Real.pi*(1/5)=Real.pi/5 by ring]; norm_num <;> ring)
    · refine ⟨3,?_⟩
      rw [h]
      norm_num
      try rw [show (-6:ℝ)*(Real.pi/5) = -(6*(Real.pi/5)) by ring,Real.cos_neg]
      rw [show (6:ℝ)*(Real.pi/5) = 2*Real.pi-4*(Real.pi/5) by ring,Real.cos_sub,Real.cos_two_pi,Real.sin_two_pi]
      first | (ring; done) | (ring_nf; rw [show Real.pi*(1/5)=Real.pi/5 by ring]; norm_num <;> ring)
    · refine ⟨4,?_⟩
      rw [h]
      norm_num
      try rw [show (-5:ℝ)*(Real.pi/5) = -(5*(Real.pi/5)) by ring,Real.cos_neg]
      try rw [Real.cos_neg]
      all_goals congr 2 <;> ring
    · refine ⟨3,?_⟩
      rw [h]
      norm_num
      try rw [show (-4:ℝ)*(Real.pi/5) = -(4*(Real.pi/5)) by ring,Real.cos_neg]
      try rw [Real.cos_neg]
      all_goals congr 2 <;> ring
    · refine ⟨2,?_⟩
      rw [h]
      norm_num
      try rw [show (-3:ℝ)*(Real.pi/5) = -(3*(Real.pi/5)) by ring,Real.cos_neg]
      try rw [Real.cos_neg]
      all_goals congr 2 <;> ring
    · refine ⟨1,?_⟩
      rw [h]
      norm_num
      try rw [show (-2:ℝ)*(Real.pi/5) = -(2*(Real.pi/5)) by ring,Real.cos_neg]
      try rw [Real.cos_neg]
      all_goals congr 2 <;> ring
    · refine ⟨0,?_⟩
      rw [h]
      norm_num
      try rw [show (-1:ℝ)*(Real.pi/5) = -(1*(Real.pi/5)) by ring,Real.cos_neg]
      try rw [Real.cos_neg]
      all_goals congr 2 <;> ring
    · refine ⟨0,?_⟩
      rw [h]
      norm_num <;> congr 2 <;> ring
    · refine ⟨1,?_⟩
      rw [h]
      norm_num <;> congr 2 <;> ring
    · refine ⟨2,?_⟩
      rw [h]
      norm_num <;> congr 2 <;> ring
    · refine ⟨3,?_⟩
      rw [h]
      norm_num <;> congr 2 <;> ring
    · refine ⟨4,?_⟩
      rw [h]
      norm_num <;> congr 2 <;> ring
    · refine ⟨3,?_⟩
      rw [h]
      norm_num
      try rw [show (6:ℝ)*(Real.pi/5) = 2*Real.pi-4*(Real.pi/5) by ring,Real.cos_sub,Real.cos_two_pi,Real.sin_two_pi]
      first | (ring; done) | (ring_nf; rw [show Real.pi*(1/5)=Real.pi/5 by ring]; norm_num <;> ring)
    · refine ⟨2,?_⟩
      rw [h]
      norm_num
      try rw [show (7:ℝ)*(Real.pi/5) = 2*Real.pi-3*(Real.pi/5) by ring,Real.cos_sub,Real.cos_two_pi,Real.sin_two_pi]
      first | (ring; done) | (ring_nf; rw [show Real.pi*(1/5)=Real.pi/5 by ring]; norm_num <;> ring)
    · refine ⟨1,?_⟩
      rw [h]
      norm_num
      try rw [show (8:ℝ)*(Real.pi/5) = 2*Real.pi-2*(Real.pi/5) by ring,Real.cos_sub,Real.cos_two_pi,Real.sin_two_pi]
      first | (ring; done) | (ring_nf; rw [show Real.pi*(1/5)=Real.pi/5 by ring]; norm_num <;> ring)
    · refine ⟨0,?_⟩
      rw [h]
      norm_num
      try rw [show (9:ℝ)*(Real.pi/5) = 2*Real.pi-1*(Real.pi/5) by ring,Real.cos_sub,Real.cos_two_pi,Real.sin_two_pi]
      first | (ring; done) | (ring_nf; rw [show Real.pi*(1/5)=Real.pi/5 by ring]; norm_num <;> ring)
