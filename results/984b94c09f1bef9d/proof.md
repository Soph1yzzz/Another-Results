import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

theorem strict_cyclic_quad_diagonal_intersection (ax ay bx bY cx cy dx dy : ℝ)
    (hABC : 0 < (bx-ax)*(cy-ay)-(bY-ay)*(cx-ax))
    (hABD : 0 < (bx-ax)*(dy-ay)-(bY-ay)*(dx-ax))
    (hACD : 0 < (cx-ax)*(dy-ay)-(cy-ay)*(dx-ax))
    (hBCD : 0 < (cx-bx)*(dy-bY)-(cy-bY)*(dx-bx)) :
    ∃ t u : ℝ, 0<t ∧ t<1 ∧ 0<u ∧ u<1 ∧
      ax+t*(cx-ax)=bx+u*(dx-bx) ∧
      ay+t*(cy-ay)=bY+u*(dy-bY) := by
  let den : ℝ := (cx-ax)*(dy-bY)-(cy-ay)*(dx-bx)
  let nt : ℝ := (bx-ax)*(dy-bY)-(bY-ay)*(dx-bx)
  let nu : ℝ := (bx-ax)*(cy-ay)-(bY-ay)*(cx-ax)
  have hnt : 0<nt := by
    dsimp [nt]
    nlinarith only [hABD]
  have hnu : 0<nu := hABC
  have ht : nt<den := by
    dsimp [nt,den]
    nlinarith only [hBCD]
  have hu : nu<den := by
    dsimp [nu,den]
    nlinarith only [hACD]
  have hd : 0<den := lt_trans hnt ht
  refine ⟨nt/den,nu/den,div_pos hnt hd,?_,div_pos hnu hd,?_,?_,?_⟩
  · exact (div_lt_iff₀ hd).2 (by simpa using ht)
  · exact (div_lt_iff₀ hd).2 (by simpa using hu)
  · field_simp [ne_of_gt hd]
    dsimp [den,nt,nu]
    ring
  · field_simp [ne_of_gt hd]
    dsimp [den,nt,nu]
    ring
