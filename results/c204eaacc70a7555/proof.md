import Mathlib.Tactic.Linarith
import Mathlib.Data.Real.Basic
namespace Odd19Chambers
theorem chamber0 (a b c d e : ℝ)
  (h5 : ((-1) * a + (1) * b + (-1) * c + (-1) * d + (1) * e) > 0)
  (h6 : ((-1) * a + (1) * b) > 0)
  (h8 : ((-1) * b + (1) * d) > 0)
  (h9 : ((-1) * b + (1) * c) > 0)
  (h11 : ((-1) * c + (1) * d) > 0)
  (h21 : ((1) * b + (-1) * c + (-1) * d + (-1) * e) ≠ 0)
  (h22 : ((1) * b + (-1) * c + (-1) * d + (1) * e) ≠ 0)
  (h24 : ((1) * b + (-1) * c + (1) * d + (-1) * e) ≠ 0)
  (h25 : ((1) * b + (-1) * c + (1) * d + (1) * e) ≠ 0)
  (h26 : ((1) * b + (-2) * d + (1) * e) ≠ 0)
  (h32 : ((1) * b + (1) * c + (-2) * d) ≠ 0)
  (h33 : ((1) * b + (1) * c + (-1) * d + (-1) * e) ≠ 0)
  (h35 : ((1) * b + (1) * c + (-1) * d + (1) * e) ≠ 0)
  (h37 : ((1) * b + (1) * c + (-1) * e) > 0)
  (h39 : ((1) * b + (1) * c + (1) * d + (-1) * e) ≠ 0)
  (h40 : ((1) * b + (1) * c + (1) * d + (1) * e) ≠ 0)
  (h43 : ((2) * b + (-1) * c + (-1) * d) ≠ 0)
  (h62 : ((1) * a + (-1) * b + (2) * c + (2) * d + (-2) * e) ≠ 0)
  (h71 : ((1) * a + (-1) * d) ≠ 0)
  (h72 : ((1) * a + (-1) * e) ≠ 0)
  (h74 : ((1) * a + (1) * d) ≠ 0)
  (h75 : ((1) * a + (2) * d + (-1) * e) ≠ 0)
  (h76 : ((1) * a + (1) * c + (-2) * d) ≠ 0)
  (h80 : ((1) * a + (1) * c) ≠ 0)
  (h83 : ((1) * a + (1) * c + (2) * d + (-2) * e) ≠ 0)
  (h84 : ((1) * a + (2) * c + (-1) * e) ≠ 0)
  (h85 : ((1) * a + (2) * c + (1) * d + (-2) * e) ≠ 0)
  (h95 : ((1) * a + (1) * b + (-2) * d) ≠ 0)
  (h99 : ((1) * a + (1) * b) ≠ 0)
  (h109 : ((1) * a + (1) * b + (2) * c + (-2) * e) ≠ 0)
  (h112 : ((1) * a + (2) * b + (-1) * e) ≠ 0)
  (h115 : ((1) * a + (2) * b + (1) * c + (-2) * e) ≠ 0)
  (h116 : ((1) * a + (2) * b + (2) * c + (-2) * d + (-1) * e) ≠ 0)
  (h117 : ((1) * a + (2) * b + (2) * c + (-1) * d + (-2) * e) ≠ 0)
  (h118 : ((2) * a + (-1) * b + (-1) * c + (-1) * d + (1) * e) > 0)
  (h121 : ((2) * a + (-1) * b + (1) * c + (1) * d + (-1) * e) > 0)
  (h123 : ((2) * a + (-1) * b + (2) * c + (-1) * e) ≠ 0)
  (h128 : ((2) * a + (1) * c + (-1) * e) > 0)
  (h130 : ((2) * a + (2) * c + (-1) * d + (-1) * e) ≠ 0)
  (h135 : ((2) * a + (1) * b + (1) * c + (-1) * d + (-1) * e) > 0)
  (hrel : ((1) * b + (-1) * c + (-3) * d + (-1) * e) = 0 ∨ ((1) * b + (-1) * c + (-3) * d + (1) * e) = 0 ∨ ((1) * b + (-1) * c + (-2) * d) = 0 ∨ ((1) * b + (-1) * c + (-1) * d + (-1) * e) = 0 ∨ ((1) * b + (-1) * c + (-1) * d + (1) * e) = 0 ∨ ((1) * b + (-1) * c + (1) * d + (-1) * e) = 0 ∨ ((1) * b + (-1) * c + (1) * d + (1) * e) = 0 ∨ ((1) * b + (-3) * d) = 0 ∨ ((1) * b + (-2) * d + (-1) * e) = 0 ∨ ((1) * b + (-2) * d + (1) * e) = 0 ∨ ((1) * b + (-1) * d) = 0 ∨ ((1) * b + (1) * c + (-3) * d + (-1) * e) = 0 ∨ ((1) * b + (1) * c + (-3) * d + (1) * e) = 0 ∨ ((1) * b + (1) * c + (-2) * d) = 0 ∨ ((1) * b + (1) * c + (-1) * d + (-1) * e) = 0 ∨ ((1) * b + (1) * c + (-1) * d + (1) * e) = 0 ∨ ((1) * b + (1) * c + (1) * d + (-1) * e) = 0 ∨ ((1) * b + (1) * c + (1) * d + (1) * e) = 0 ∨ ((2) * b + (-1) * c + (-3) * d) = 0 ∨ ((2) * b + (-1) * c + (-2) * d + (-1) * e) = 0 ∨ ((2) * b + (-1) * c + (-2) * d + (1) * e) = 0 ∨ ((2) * b + (-1) * c + (-1) * d) = 0 ∨ ((2) * b + (-3) * d + (-1) * e) = 0 ∨ ((2) * b + (-3) * d + (1) * e) = 0 ∨ ((2) * b + (-1) * d + (-1) * e) = 0 ∨ ((2) * b + (-1) * d + (1) * e) = 0 ∨ ((2) * b + (1) * c + (-3) * d) = 0 ∨ ((2) * b + (1) * c + (-2) * d + (-1) * e) = 0 ∨ ((2) * b + (1) * c + (-2) * d + (1) * e) = 0 ∨ ((2) * b + (1) * c + (-1) * d) = 0 ∨ ((3) * b + (-1) * c + (-3) * d + (-1) * e) = 0 ∨ ((3) * b + (-1) * c + (-3) * d + (1) * e) = 0 ∨ ((3) * b + (-1) * c + (-2) * d) = 0 ∨ ((3) * b + (-1) * c + (-1) * d + (-1) * e) = 0 ∨ ((3) * b + (-1) * c + (-1) * d + (1) * e) = 0 ∨ ((3) * b + (-2) * d + (-1) * e) = 0 ∨ ((3) * b + (-2) * d + (1) * e) = 0 ∨ ((3) * b + (-1) * d) = 0 ∨ ((3) * b + (1) * c + (-3) * d + (-1) * e) = 0 ∨ ((3) * b + (1) * c + (-3) * d + (1) * e) = 0 ∨ ((3) * b + (1) * c + (-2) * d) = 0 ∨ ((3) * b + (1) * c + (-1) * d + (-1) * e) = 0 ∨ ((3) * b + (1) * c + (-1) * d + (1) * e) = 0 ∨ ((1) * a + (-2) * b + (-1) * e) = 0 ∨ ((1) * a + (-2) * b + (1) * d + (-2) * e) = 0 ∨ ((1) * a + (-2) * b + (1) * d) = 0 ∨ ((1) * a + (-2) * b + (2) * d + (-1) * e) = 0 ∨ ((1) * a + (-2) * b + (1) * c + (-2) * e) = 0 ∨ ((1) * a + (-2) * b + (1) * c) = 0 ∨ ((1) * a + (-2) * b + (1) * c + (2) * d + (-2) * e) = 0 ∨ ((1) * a + (-2) * b + (1) * c + (2) * d) = 0 ∨ ((1) * a + (-2) * b + (2) * c + (-1) * e) = 0 ∨ ((1) * a + (-2) * b + (2) * c + (1) * d + (-2) * e) = 0 ∨ ((1) * a + (-2) * b + (2) * c + (1) * d) = 0 ∨ ((1) * a + (-2) * b + (2) * c + (2) * d + (-1) * e) = 0 ∨ ((1) * a + (-1) * b + (-2) * e) = 0 ∨ ((1) * a + (-1) * b) = 0 ∨ ((1) * a + (-1) * b + (2) * d + (-2) * e) = 0 ∨ ((1) * a + (-1) * b + (2) * d) = 0 ∨ ((1) * a + (-1) * b + (2) * c + (-2) * e) = 0 ∨ ((1) * a + (-1) * b + (2) * c) = 0 ∨ ((1) * a + (-1) * b + (2) * c + (2) * d + (-2) * e) = 0 ∨ ((1) * a + (-1) * b + (2) * c + (2) * d) = 0 ∨ ((1) * a + (-2) * d + (-1) * e) = 0 ∨ ((1) * a + (-1) * d + (-2) * e) = 0 ∨ ((1) * a + (-1) * d) = 0 ∨ ((1) * a + (-1) * e) = 0 ∨ ((1) * a + (1) * d + (-2) * e) = 0 ∨ ((1) * a + (1) * d) = 0 ∨ ((1) * a + (2) * d + (-1) * e) = 0 ∨ ((1) * a + (1) * c + (-2) * d + (-2) * e) = 0 ∨ ((1) * a + (1) * c + (-2) * d) = 0 ∨ ((1) * a + (1) * c + (-2) * e) = 0 ∨ ((1) * a + (1) * c) = 0 ∨ ((1) * a + (1) * c + (2) * d + (-2) * e) = 0 ∨ ((1) * a + (1) * c + (2) * d) = 0 ∨ ((1) * a + (2) * c + (-2) * d + (-1) * e) = 0 ∨ ((1) * a + (2) * c + (-1) * d + (-2) * e) = 0 ∨ ((1) * a + (2) * c + (-1) * d) = 0 ∨ ((1) * a + (2) * c + (-1) * e) = 0 ∨ ((1) * a + (2) * c + (1) * d + (-2) * e) = 0 ∨ ((1) * a + (2) * c + (1) * d) = 0 ∨ ((1) * a + (2) * c + (2) * d + (-1) * e) = 0 ∨ ((1) * a + (1) * b + (-2) * d + (-2) * e) = 0 ∨ ((1) * a + (1) * b + (-2) * d) = 0 ∨ ((1) * a + (1) * b + (-2) * e) = 0 ∨ ((1) * a + (1) * b) = 0 ∨ ((1) * a + (1) * b + (2) * c + (-2) * d + (-2) * e) = 0 ∨ ((1) * a + (1) * b + (2) * c + (-2) * d) = 0 ∨ ((1) * a + (1) * b + (2) * c + (-2) * e) = 0 ∨ ((1) * a + (1) * b + (2) * c) = 0 ∨ ((1) * a + (2) * b + (-2) * d + (-1) * e) = 0 ∨ ((1) * a + (2) * b + (-1) * d + (-2) * e) = 0 ∨ ((1) * a + (2) * b + (-1) * d) = 0 ∨ ((1) * a + (2) * b + (-1) * e) = 0 ∨ ((1) * a + (2) * b + (1) * c + (-2) * d + (-2) * e) = 0 ∨ ((1) * a + (2) * b + (1) * c + (-2) * d) = 0 ∨ ((1) * a + (2) * b + (1) * c + (-2) * e) = 0 ∨ ((1) * a + (2) * b + (1) * c) = 0 ∨ ((1) * a + (2) * b + (2) * c + (-2) * d + (-1) * e) = 0 ∨ ((1) * a + (2) * b + (2) * c + (-1) * d + (-2) * e) = 0 ∨ ((1) * a + (2) * b + (2) * c + (-1) * d) = 0 ∨ ((1) * a + (2) * b + (2) * c + (-1) * e) = 0 ∨ ((2) * a + (-1) * b + (1) * c + (-1) * d + (-3) * e) = 0 ∨ ((2) * a + (-1) * b + (1) * c + (-1) * d + (-1) * e) = 0 ∨ ((2) * a + (-1) * b + (1) * c + (-2) * e) = 0 ∨ ((2) * a + (-1) * b + (1) * c + (1) * d + (-3) * e) = 0 ∨ ((2) * a + (-1) * b + (1) * c + (1) * d + (-1) * e) = 0 ∨ ((2) * a + (-1) * b + (2) * c + (-1) * d + (-2) * e) = 0 ∨ ((2) * a + (-1) * b + (2) * c + (-3) * e) = 0 ∨ ((2) * a + (-1) * b + (2) * c + (-1) * e) = 0 ∨ ((2) * a + (-1) * b + (2) * c + (1) * d + (-2) * e) = 0 ∨ ((2) * a + (-1) * b + (3) * c + (-1) * d + (-3) * e) = 0 ∨ ((2) * a + (-1) * b + (3) * c + (-1) * d + (-1) * e) = 0 ∨ ((2) * a + (-1) * b + (3) * c + (-2) * e) = 0 ∨ ((2) * a + (-1) * b + (3) * c + (1) * d + (-3) * e) = 0 ∨ ((2) * a + (-1) * b + (3) * c + (1) * d + (-1) * e) = 0 ∨ ((2) * a + (1) * c + (-1) * d + (-2) * e) = 0 ∨ ((2) * a + (1) * c + (-3) * e) = 0 ∨ ((2) * a + (1) * c + (-1) * e) = 0 ∨ ((2) * a + (1) * c + (1) * d + (-2) * e) = 0 ∨ ((2) * a + (2) * c + (-1) * d + (-3) * e) = 0 ∨ ((2) * a + (2) * c + (-1) * d + (-1) * e) = 0 ∨ ((2) * a + (2) * c + (1) * d + (-3) * e) = 0 ∨ ((2) * a + (2) * c + (1) * d + (-1) * e) = 0 ∨ ((2) * a + (3) * c + (-1) * d + (-2) * e) = 0 ∨ ((2) * a + (3) * c + (-3) * e) = 0 ∨ ((2) * a + (3) * c + (-1) * e) = 0 ∨ ((2) * a + (3) * c + (1) * d + (-2) * e) = 0 ∨ ((2) * a + (1) * b + (1) * c + (-1) * d + (-3) * e) = 0 ∨ ((2) * a + (1) * b + (1) * c + (-1) * d + (-1) * e) = 0 ∨ ((2) * a + (1) * b + (1) * c + (-2) * e) = 0 ∨ ((2) * a + (1) * b + (1) * c + (1) * d + (-3) * e) = 0 ∨ ((2) * a + (1) * b + (1) * c + (1) * d + (-1) * e) = 0 ∨ ((2) * a + (1) * b + (2) * c + (-1) * d + (-2) * e) = 0 ∨ ((2) * a + (1) * b + (2) * c + (-3) * e) = 0 ∨ ((2) * a + (1) * b + (2) * c + (-1) * e) = 0 ∨ ((2) * a + (1) * b + (2) * c + (1) * d + (-2) * e) = 0 ∨ ((2) * a + (1) * b + (3) * c + (-1) * d + (-3) * e) = 0 ∨ ((2) * a + (1) * b + (3) * c + (-1) * d + (-1) * e) = 0 ∨ ((2) * a + (1) * b + (3) * c + (-2) * e) = 0 ∨ ((2) * a + (1) * b + (3) * c + (1) * d + (-3) * e) = 0 ∨ ((2) * a + (1) * b + (3) * c + (1) * d + (-1) * e) = 0) : False := by
  rcases hrel with hr | hr | hr | hr | hr | hr | hr | hr | hr | hr | hr | hr | hr | hr | hr | hr | hr | hr | hr | hr | hr | hr | hr | hr | hr | hr | hr | hr | hr | hr | hr | hr | hr | hr | hr | hr | hr | hr | hr | hr | hr | hr | hr | hr | hr | hr | hr | hr | hr | hr | hr | hr | hr | hr | hr | hr | hr | hr | hr | hr | hr | hr | hr | hr | hr | hr | hr | hr | hr | hr | hr | hr | hr | hr | hr | hr | hr | hr | hr | hr | hr | hr | hr | hr | hr | hr | hr | hr | hr | hr | hr | hr | hr | hr | hr | hr | hr | hr | hr | hr | hr | hr | hr | hr | hr | hr | hr | hr | hr | hr | hr | hr | hr | hr | hr | hr | hr | hr | hr | hr | hr | hr | hr | hr | hr | hr | hr | hr | hr | hr | hr | hr | hr | hr | hr | hr | hr | hr | hr | hr | hr | hr | hr
  · linarith only [hr, h5, h9, h11, h37, h118]
  · linarith only [hr, h5, h9, h11, h37, h118]
  · linarith only [hr, h5, h9, h11, h37, h118]
  · apply h21
    linarith only [hr]
  · apply h22
    linarith only [hr]
  · apply h24
    linarith only [hr]
  · apply h25
    linarith only [hr]
  · linarith only [hr, h5, h9, h11, h37, h118]
  · linarith only [hr, h5, h9, h11, h37, h118]
  · apply h26
    linarith only [hr]
  · linarith only [hr, h8]
  · linarith only [hr, h5, h9, h11, h37, h118]
  · linarith only [hr, h5, h9, h37, h118]
  · apply h32
    linarith only [hr]
  · apply h33
    linarith only [hr]
  · apply h35
    linarith only [hr]
  · apply h39
    linarith only [hr]
  · apply h40
    linarith only [hr]
  · linarith only [hr, h5, h9, h11, h37, h118]
  · linarith only [hr, h5, h9, h11, h37, h118]
  · linarith only [hr, h5, h9, h11, h37, h118]
  · apply h43
    linarith only [hr]
  · linarith only [hr, h5, h9, h11, h37, h118]
  · linarith only [hr, h5, h9, h37, h118]
  · linarith only [hr, h5, h9, h11, h37, h118]
  · linarith only [hr, h5, h9, h11, h37, h118]
  · linarith only [hr, h9, h11]
  · linarith only [hr, h5, h9, h11, h37, h118]
  · linarith only [hr, h5, h9, h11, h37, h118]
  · linarith only [hr, h5, h9, h11, h37, h118]
  · linarith only [hr, h5, h9, h11, h37, h118]
  · linarith only [hr, h5, h37, h118]
  · linarith only [hr, h9, h11]
  · linarith only [hr, h5, h9, h11, h37, h118]
  · linarith only [hr, h5, h9, h11, h37, h118]
  · linarith only [hr, h5, h9, h11, h37, h118]
  · linarith only [hr, h5, h9, h11, h37, h118]
  · linarith only [hr, h5, h9, h11, h37, h118]
  · linarith only [hr, h5, h9, h11, h37, h118]
  · linarith only [hr, h5, h9, h11, h37, h118]
  · linarith only [hr, h5, h9, h11, h37, h118]
  · linarith only [hr, h5, h9, h11, h37, h118]
  · linarith only [hr, h5, h9, h11, h37, h118]
  · linarith only [hr, h5, h9, h11, h37, h118]
  · linarith only [hr, h5, h9, h11, h37, h118]
  · linarith only [hr, h5, h37]
  · linarith only [hr, h5, h9, h11, h37, h118]
  · linarith only [hr, h5, h9, h11, h37, h118]
  · linarith only [hr, h5, h11, h37]
  · linarith only [hr, h5, h9, h11, h37, h118]
  · linarith only [hr, h5, h9, h11, h37, h118]
  · linarith only [hr, h5, h9, h11, h37, h118]
  · linarith only [hr, h5, h9, h11, h37, h118]
  · linarith only [hr, h5, h9, h11, h37, h118]
  · linarith only [hr, h5, h9, h11, h37, h118]
  · linarith only [hr, h5, h9, h11, h37, h118]
  · linarith only [hr, h6]
  · linarith only [hr, h5, h9, h11, h37, h118]
  · linarith only [hr, h5, h9, h11, h37, h118]
  · linarith only [hr, h5, h9, h11, h37, h118]
  · linarith only [hr, h5, h9, h11, h37, h118]
  · apply h62
    linarith only [hr]
  · linarith only [hr, h5, h9, h11, h37, h118]
  · linarith only [hr, h5, h9, h11, h37, h118]
  · linarith only [hr, h5, h9, h11, h37, h118]
  · apply h71
    linarith only [hr]
  · apply h72
    linarith only [hr]
  · linarith only [hr, h5, h9, h11, h37, h118]
  · apply h74
    linarith only [hr]
  · apply h75
    linarith only [hr]
  · linarith only [hr, h5, h9, h11, h37, h118]
  · apply h76
    linarith only [hr]
  · linarith only [hr, h5, h9, h11, h37, h118]
  · apply h80
    linarith only [hr]
  · apply h83
    linarith only [hr]
  · linarith only [hr, h5, h9, h11, h37, h118]
  · linarith only [hr, h5, h9, h11, h37, h118]
  · linarith only [hr, h5, h9, h11, h37, h118]
  · linarith only [hr, h5, h9, h11, h37, h118]
  · apply h84
    linarith only [hr]
  · apply h85
    linarith only [hr]
  · linarith only [hr, h5, h9, h11, h37, h118]
  · linarith only [hr, h5, h9, h11, h37, h118]
  · linarith only [hr, h5, h9, h11, h37, h118]
  · apply h95
    linarith only [hr]
  · linarith only [hr, h5, h9, h11, h37, h118]
  · apply h99
    linarith only [hr]
  · linarith only [hr, h5, h9, h11, h37, h118]
  · linarith only [hr, h5, h9, h11, h37, h118]
  · apply h109
    linarith only [hr]
  · linarith only [hr, h5, h9, h11, h37, h118]
  · linarith only [hr, h5, h9, h11, h37, h118]
  · linarith only [hr, h5, h9, h11, h37, h118]
  · linarith only [hr, h5, h9, h11, h37, h118]
  · apply h112
    linarith only [hr]
  · linarith only [hr, h5, h9, h11, h37, h118]
  · linarith only [hr, h5, h9, h11, h37, h118]
  · apply h115
    linarith only [hr]
  · linarith only [hr, h5, h9, h11, h37, h118]
  · apply h116
    linarith only [hr]
  · apply h117
    linarith only [hr]
  · linarith only [hr, h5, h9, h11, h37, h118]
  · linarith only [hr, h5, h9, h11, h37, h118]
  · linarith only [hr, h5, h9, h11, h37, h118]
  · linarith only [hr, h5, h9, h11, h37, h118]
  · linarith only [hr, h5, h9, h11, h37, h118]
  · linarith only [hr, h5, h9, h11, h37, h118]
  · linarith only [hr, h121]
  · linarith only [hr, h5, h9, h11, h37, h118]
  · linarith only [hr, h5, h9, h11, h37, h118]
  · apply h123
    linarith only [hr]
  · linarith only [hr, h5, h9, h11]
  · linarith only [hr, h5, h9, h11, h37, h118]
  · linarith only [hr, h9, h37, h118]
  · linarith only [hr, h5, h9, h11]
  · linarith only [hr, h5, h9, h11, h37, h118]
  · linarith only [hr, h5, h9, h11, h37, h118]
  · linarith only [hr, h5, h9, h11, h37, h118]
  · linarith only [hr, h5, h9, h11, h37, h118]
  · linarith only [hr, h128]
  · linarith only [hr, h5, h9, h11]
  · linarith only [hr, h5, h9, h11, h37, h118]
  · apply h130
    linarith only [hr]
  · linarith only [hr, h5, h9, h11, h37, h118]
  · linarith only [hr, h5, h9, h11, h37, h118]
  · linarith only [hr, h5, h9, h11]
  · linarith only [hr, h5, h9, h11, h37, h118]
  · linarith only [hr, h5, h9, h11, h37, h118]
  · linarith only [hr, h5, h9, h11, h37, h118]
  · linarith only [hr, h5, h9, h11, h37, h118]
  · linarith only [hr, h135]
  · linarith only [hr, h5, h9, h11]
  · linarith only [hr, h5, h9, h11, h37, h118]
  · linarith only [hr, h5, h9, h11, h37, h118]
  · linarith only [hr, h5, h9, h11]
  · linarith only [hr, h5, h9, h11, h37, h118]
  · linarith only [hr, h5, h9, h11, h37, h118]
  · linarith only [hr, h5, h9, h11, h37, h118]
  · linarith only [hr, h5, h9, h11, h37, h118]
  · linarith only [hr, h5, h9, h11, h37, h118]
  · linarith only [hr, h5, h9, h11, h37, h118]
  · linarith only [hr, h9, h11, h37, h118]
  · linarith only [hr, h5, h9, h11, h37, h118]
end Odd19Chambers
