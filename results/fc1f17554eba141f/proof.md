import Std


namespace Odd19Branch0

def Constraints (a b c d e : Int) : Prop :=
  (0 < ((-1)*b + (1)*c + (-1)*d + (1)*e)) ∧ (0 < ((2)*b + (1)*c + (-1)*d))

private theorem node0 (a b c d e : Int) (hC : Constraints a b c d e) (h0 : ((1)*b + (2)*c + (-2)*d + (1)*e) = 0) : False := by
  have hp0 : 0 < ((-1)*b + (1)*c + (-1)*d + (1)*e) := hC.1
  have hp1 : 0 < ((2)*b + (1)*c + (-1)*d) := hC.2
  clear hC
  omega

theorem odd19_branch_0 (a b c d e : Int)
    (hc0 : 0 < ((-1)*b + (1)*c + (-1)*d + (1)*e))
    (hc1 : 0 < ((2)*b + (1)*c + (-1)*d))
    (hr : ((1)*b + (2)*c + (-2)*d + (1)*e) = 0) : False := by
  have hC : Constraints a b c d e := ⟨hc0, hc1⟩
  exact node0 a b c d e hC hr
end Odd19Branch0


namespace Odd19Branch5

def Constraints (a b c d e : Int) : Prop :=
  (0 < ((-1)*b + (1)*c)) ∧ (0 < ((2)*a + (1)*b + (-1)*d))

private theorem node0 (a b c d e : Int) (hC : Constraints a b c d e) (h0 : ((2)*a + (-1)*b + (2)*c + (-1)*d) = 0) : False := by
  have hp0 : 0 < ((2)*a + (1)*b + (-1)*d) := hC.2
  have hp1 : 0 < ((-1)*b + (1)*c) := hC.1
  clear hC
  omega

theorem odd19_branch_5 (a b c d e : Int)
    (hc0 : 0 < ((-1)*b + (1)*c))
    (hc1 : 0 < ((2)*a + (1)*b + (-1)*d))
    (hr : ((2)*a + (-1)*b + (2)*c + (-1)*d) = 0) : False := by
  have hC : Constraints a b c d e := ⟨hc0, hc1⟩
  exact node0 a b c d e hC hr
end Odd19Branch5


namespace Odd19Branch6

def Constraints (a b c d e : Int) : Prop :=
  (0 < ((2)*c + (1)*d + (-1)*e)) ∧ (0 < ((2)*a + (1)*b + (-1)*c))

private theorem node0 (a b c d e : Int) (hC : Constraints a b c d e) (h0 : ((2)*a + (1)*b + (1)*c + (1)*d + (-1)*e) = 0) : False := by
  have hp0 : 0 < ((2)*c + (1)*d + (-1)*e) := hC.1
  have hp1 : 0 < ((2)*a + (1)*b + (-1)*c) := hC.2
  clear hC
  omega

theorem odd19_branch_6 (a b c d e : Int)
    (hc0 : 0 < ((2)*c + (1)*d + (-1)*e))
    (hc1 : 0 < ((2)*a + (1)*b + (-1)*c))
    (hr : ((2)*a + (1)*b + (1)*c + (1)*d + (-1)*e) = 0) : False := by
  have hC : Constraints a b c d e := ⟨hc0, hc1⟩
  exact node0 a b c d e hC hr
end Odd19Branch6


namespace Odd19Branch8

def Constraints (a b c d e : Int) : Prop :=
  (0 < ((2)*c + (1)*d + (-1)*e)) ∧ (0 < ((2)*a + (1)*b + (-1)*d))

private theorem node0 (a b c d e : Int) (hC : Constraints a b c d e) (h0 : ((2)*a + (1)*b + (2)*c + (-1)*e) = 0) : False := by
  have hp0 : 0 < ((2)*c + (1)*d + (-1)*e) := hC.1
  have hp1 : 0 < ((2)*a + (1)*b + (-1)*d) := hC.2
  clear hC
  omega

theorem odd19_branch_8 (a b c d e : Int)
    (hc0 : 0 < ((2)*c + (1)*d + (-1)*e))
    (hc1 : 0 < ((2)*a + (1)*b + (-1)*d))
    (hr : ((2)*a + (1)*b + (2)*c + (-1)*e) = 0) : False := by
  have hC : Constraints a b c d e := ⟨hc0, hc1⟩
  exact node0 a b c d e hC hr
end Odd19Branch8


namespace Odd19Branch9

def Constraints (a b c d e : Int) : Prop :=
  ((((1)*b + (-1)*c + (-2)*d + (2)*e) = 0) ∨ (((2)*b + (1)*c + (-2)*d + (1)*e) = 0) ∨ (((1)*a + (-2)*b + (-1)*c + (2)*d) = 0) ∨ (((1)*a + (-2)*b + (1)*c + (2)*d + (-2)*e) = 0) ∨ (((1)*a + (-1)*c + (-2)*d + (2)*e) = 0) ∨ (((1)*a + (1)*b + (1)*c + (-2)*d + (1)*e) = 0) ∨ (((1)*a + (2)*b + (-1)*c + (-2)*d + (2)*e) = 0) ∨ (((1)*a + (2)*b + (-1)*c + (-1)*d + (1)*e) = 0) ∨ (((1)*a + (2)*b + (-2)*d + (1)*e) = 0) ∨ (((2)*a + (1)*b + (-1)*c + (-1)*d + (1)*e) = 0) ∨ (((2)*a + (1)*b + (1)*c + (1)*d + (-1)*e) = 0) ∨ (((2)*a + (2)*b + (1)*c + (-1)*d) = 0) ∨ (((2)*a + (2)*b + (1)*c + (-1)*e) = 0) ∨ (((3)*a + (-1)*c) = 0) ∨ (((3)*a + (-1)*e) = 0) ∨ (((3)*a + (1)*c + (-2)*e) = 0) ∨ (((3)*a + (1)*b + (-1)*c + (-1)*e) = 0) ∨ (((3)*a + (1)*b + (-2)*e) = 0) ∨ (((3)*a + (1)*b + (1)*c + (-1)*e) = 0) ∨ (((3)*a + (2)*b + (-1)*c + (-2)*e) = 0) ∨ (((3)*a + (2)*b + (-1)*c) = 0) ∨ (((3)*a + (2)*b + (-1)*e) = 0) ∨ (((3)*a + (2)*b + (1)*c + (-2)*e) = 0)) ∧ ((((1)*a + (-2)*b + (2)*c + (-2)*d + (1)*e) = 0) ∨ (((1)*a + (-2)*b + (2)*c + (-1)*d) = 0) ∨ (((1)*a + (-2)*b + (2)*c + (-1)*e) = 0) ∨ (((1)*a + (2)*c + (-2)*d + (1)*e) = 0) ∨ (((1)*a + (1)*b + (1)*c + (-2)*d + (1)*e) = 0) ∨ (((1)*a + (2)*b + (-2)*c + (1)*e) = 0) ∨ (((1)*a + (2)*b + (-2)*c + (1)*d) = 0) ∨ (((1)*a + (2)*b + (-2)*c + (2)*d + (-1)*e) = 0) ∨ (((1)*a + (2)*b + (-1)*c + (-1)*d + (1)*e) = 0) ∨ (((1)*a + (2)*b + (-2)*d + (1)*e) = 0) ∨ (((2)*a + (1)*c + (-2)*d + (1)*e) = 0) ∨ (((2)*a + (1)*b + (-1)*c + (-1)*d + (1)*e) = 0) ∨ (((2)*a + (1)*b + (-2)*d + (1)*e) = 0) ∨ (((3)*a + (-2)*d + (1)*e) = 0) ∨ (((3)*a + (-1)*d) = 0) ∨ (((3)*a + (-1)*e) = 0) ∨ (((3)*a + (1)*b + (-2)*d) = 0) ∨ (((3)*a + (1)*b + (-1)*d + (-1)*e) = 0) ∨ (((3)*a + (2)*b + (-2)*d + (-1)*e) = 0) ∨ (((3)*a + (2)*b + (-2)*d + (1)*e) = 0) ∨ (((3)*a + (2)*b + (-1)*d) = 0) ∨ (((3)*a + (2)*b + (-1)*e) = 0)) ∧ ((((3)*c + (-1)*d) = 0) ∨ (((3)*c + (-1)*e) = 0) ∨ (((3)*c + (1)*d + (-2)*e) = 0) ∨ (((1)*b + (-3)*c + (-1)*d + (1)*e) = 0) ∨ (((1)*b + (-3)*c + (2)*e) = 0) ∨ (((1)*b + (-3)*c + (1)*d + (1)*e) = 0) ∨ (((1)*b + (-2)*c + (-1)*d + (2)*e) = 0) ∨ (((2)*b + (-3)*c + (-1)*d + (2)*e) = 0) ∨ (((2)*b + (-3)*c + (1)*e) = 0) ∨ (((2)*b + (-3)*c + (1)*d) = 0) ∨ (((1)*a + (1)*b + (2)*c + (1)*d + (-1)*e) = 0) ∨ (((1)*a + (2)*b + (-2)*c + (1)*e) = 0) ∨ (((1)*a + (2)*b + (-2)*c + (1)*d) = 0) ∨ (((1)*a + (2)*b + (-1)*c + (-1)*d + (1)*e) = 0) ∨ (((2)*a + (1)*b + (1)*c + (1)*d + (-1)*e) = 0) ∨ (((2)*a + (2)*b + (1)*d + (-1)*e) = 0) ∨ (((2)*a + (2)*b + (1)*c + (-1)*d) = 0) ∨ (((2)*a + (2)*b + (1)*c + (-1)*e) = 0) ∨ (((2)*a + (2)*b + (1)*c + (1)*d + (-2)*e) = 0)) ∧ ((((3)*d + (-1)*e) = 0) ∨ (((1)*c + (-3)*d + (2)*e) = 0) ∨ (((2)*c + (-3)*d + (1)*e) = 0) ∨ (((1)*b + (-2)*c + (3)*d + (-2)*e) = 0) ∨ (((1)*b + (-1)*c + (3)*d + (-1)*e) = 0) ∨ (((1)*b + (-3)*d + (2)*e) = 0) ∨ (((1)*b + (3)*d + (-2)*e) = 0) ∨ (((1)*b + (1)*c + (-3)*d + (1)*e) = 0) ∨ (((1)*b + (2)*c + (-3)*d + (2)*e) = 0) ∨ (((1)*b + (2)*c + (-2)*d + (1)*e) = 0) ∨ (((1)*a + (2)*c + (-2)*d + (1)*e) = 0) ∨ (((1)*a + (1)*b + (1)*c + (-2)*d + (1)*e) = 0) ∨ (((1)*a + (1)*b + (1)*c + (2)*d + (-1)*e) = 0) ∨ (((2)*a + (-1)*b + (2)*c + (-1)*d) = 0) ∨ (((2)*a + (2)*c + (1)*d + (-1)*e) = 0) ∨ (((2)*a + (1)*b + (1)*c + (1)*d + (-1)*e) = 0) ∨ (((2)*a + (1)*b + (2)*c + (-1)*d) = 0) ∨ (((2)*a + (1)*b + (2)*c + (-1)*e) = 0) ∨ (((2)*a + (1)*b + (2)*c + (1)*d + (-2)*e) = 0)) ∧ (((1)*d + (1)*e) ≠ 0) ∧ (((1)*c + (-1)*d) ≠ 0) ∧ (((1)*b + (-2)*c + (1)*e) ≠ 0) ∧ (((1)*b + (-2)*c + (2)*d + (-1)*e) ≠ 0) ∧ (((1)*b + (1)*c + (-1)*e) ≠ 0) ∧ (((1)*b + (2)*c + (-1)*e) ≠ 0) ∧ (((2)*b + (-1)*c + (-2)*d + (1)*e) ≠ 0) ∧ (((2)*b + (1)*c + (-1)*e) ≠ 0) ∧ (((1)*a + (-2)*b + (-2)*c + (-1)*d + (2)*e) ≠ 0) ∧ (((1)*a + (-2)*b + (-2)*c + (1)*e) ≠ 0) ∧ (((1)*a + (-2)*b + (-1)*c + (-1)*d + (1)*e) ≠ 0) ∧ (((1)*a + (-2)*b + (1)*c + (1)*d + (-1)*e) ≠ 0) ∧ (((1)*a + (-1)*b + (-2)*c + (-2)*d + (2)*e) ≠ 0) ∧ (((1)*a + (-1)*b + (-2)*c + (-1)*d + (1)*e) ≠ 0) ∧ (((1)*a + (-1)*b + (-1)*c + (2)*d + (-1)*e) ≠ 0) ∧ (((1)*a + (-1)*b + (2)*c + (1)*d + (-1)*e) ≠ 0) ∧ (((1)*a + (-2)*c + (2)*d + (-1)*e) ≠ 0) ∧ (((1)*a + (-1)*c) ≠ 0) ∧ (((1)*a + (1)*c + (-1)*d) ≠ 0) ∧ (((1)*a + (1)*c + (-1)*d + (1)*e) ≠ 0) ∧ (((1)*a + (2)*c + (-1)*d) ≠ 0) ∧ (((1)*a + (1)*b + (1)*d + (-1)*e) ≠ 0) ∧ (((1)*a + (1)*b + (1)*c + (-1)*d) ≠ 0) ∧ (((1)*a + (1)*b + (2)*c + (-2)*d) ≠ 0) ∧ (((1)*a + (1)*b + (2)*c + (-1)*d + (-1)*e) ≠ 0) ∧ (((1)*a + (2)*b + (-1)*c) ≠ 0) ∧ (((1)*a + (2)*b + (-1)*d) ≠ 0) ∧ (((1)*a + (2)*b + (1)*c + (-2)*d) ≠ 0) ∧ (((2)*a + (-1)*b + (1)*c + (2)*d + (-2)*e) ≠ 0) ∧ (((2)*a + (-1)*b + (2)*c + (-1)*e) ≠ 0) ∧ (((2)*a + (1)*b + (1)*c + (-2)*d) ≠ 0) ∧ (0 < ((-1)*a + (1)*b)) ∧ (0 < ((-1)*b + (1)*e)) ∧ (0 < ((-1)*b + (1)*d)) ∧ (0 < ((-1)*b + (1)*c)) ∧ (0 < ((-1)*c + (1)*e)) ∧ (0 < ((-1)*c + (1)*d)) ∧ (0 < ((-1)*d + (1)*e)) ∧ (0 < ((2)*c + (1)*d + (-1)*e)) ∧ (0 < ((1)*b + (-1)*c + (-1)*d + (1)*e)) ∧ (0 < ((1)*b + (1)*c + (1)*d + (-1)*e)) ∧ (0 < ((2)*b + (1)*d + (-1)*e)) ∧ (0 < ((2)*b + (1)*c + (-1)*d)) ∧ (0 < ((2)*b + (1)*c + (-1)*e)) ∧ (0 < ((2)*a + (-1)*b + (-1)*c + (-1)*d + (1)*e)) ∧ (0 < ((2)*a + (-1)*b + (1)*c + (1)*d + (-1)*e)) ∧ (0 < ((2)*a + (1)*d + (-1)*e)) ∧ (0 < ((2)*a + (1)*c + (-1)*d)) ∧ (0 < ((2)*a + (1)*c + (-1)*e)) ∧ (0 < ((2)*a + (1)*b + (-1)*c)) ∧ (0 < ((2)*a + (1)*b + (-1)*d)) ∧ (0 < ((2)*a + (1)*b + (-1)*e))

private theorem node0 (a b c d e : Int) (hC : Constraints a b c d e) (h0 : ((3)*a + (-1)*b) = 0) (h1 : ((3)*c + (-1)*d) = 0) : False := by
  have hp0 : 0 < ((2)*a + (1)*c + (-1)*d) := hC.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hp1 : 0 < ((-1)*b + (1)*d) := hC.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  clear hC
  omega

private theorem node1 (a b c d e : Int) (hC : Constraints a b c d e) (h0 : ((3)*a + (-1)*b) = 0) (h1 : ((3)*c + (-1)*e) = 0) : False := by
  have hp0 : 0 < ((2)*a + (1)*c + (-1)*e) := hC.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hp1 : 0 < ((-1)*b + (1)*e) := hC.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  clear hC
  omega

private theorem node2 (a b c d e : Int) (hC : Constraints a b c d e) (h0 : ((3)*a + (-1)*b) = 0) (h1 : ((3)*c + (1)*d + (-2)*e) = 0) : False := by
  have hp0 : 0 < ((2)*a + (-1)*b + (1)*c + (1)*d + (-1)*e) := hC.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hp1 : 0 < ((2)*a + (1)*c + (-1)*d) := hC.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  clear hC
  omega

private theorem node3 (a b c d e : Int) (hC : Constraints a b c d e) (h0 : ((3)*a + (-3)*c + (-1)*d + (1)*e) = 0) (h1 : ((1)*b + (-3)*c + (-1)*d + (1)*e) = 0) : False := by
  have hp0 : 0 < ((2)*b + (1)*d + (-1)*e) := hC.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hp1 : 0 < ((-1)*b + (1)*c) := hC.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  clear hC
  omega

private theorem node4 (a b c d e : Int) (hC : Constraints a b c d e) (h0 : ((3)*a + (-3)*d + (2)*e) = 0) (h1 : ((1)*b + (-3)*d + (2)*e) = 0) (h2 : ((1)*c + (-1)*d) = 0) : False := by
  have hz : ((1)*c + (-1)*d) ≠ 0 := hC.2.2.2.2.2.1
  clear hC
  omega

private theorem node5 (a b c d e : Int) (hC : Constraints a b c d e) (h0 : ((21)*a + (-6)*d + (5)*e) = 0) (h1 : ((7)*b + (-6)*d + (5)*e) = 0) (h2 : ((7)*c + (-2)*d + (-3)*e) = 0) : False := by
  have hp0 : 0 < ((2)*b + (1)*c + (-1)*d) := hC.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hp1 : 0 < ((-1)*d + (1)*e) := hC.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  clear hC
  omega

private theorem node6 (a b c d e : Int) (hC : Constraints a b c d e) (h0 : ((9)*a + (-3)*d + (1)*e) = 0) (h1 : ((3)*b + (-3)*d + (1)*e) = 0) (h2 : ((9)*c + (-3)*d + (-5)*e) = 0) : False := by
  have hz : ((2)*a + (1)*b + (1)*c + (-2)*d) ≠ 0 := hC.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  clear hC
  omega

private theorem node7 (a b c d e : Int) (hC : Constraints a b c d e) (h0 : ((6)*a + (-3)*d + (2)*e) = 0) (h1 : ((2)*b + (-3)*d + (2)*e) = 0) (h2 : ((6)*c + (-3)*d + (-2)*e) = 0) : False := by
  have hz : ((1)*a + (1)*c + (-1)*d) ≠ 0 := hC.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  clear hC
  omega

private theorem node8 (a b c d e : Int) (hC : Constraints a b c d e) (h0 : ((3)*a + (-3)*c + (2)*e) = 0) (h1 : ((1)*b + (-3)*c + (2)*e) = 0) (h2 : ((3)*d + (-2)*e) = 0) : False := by
  have hz : ((2)*a + (-1)*b + (1)*c + (2)*d + (-2)*e) ≠ 0 := hC.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  clear hC
  omega

private theorem node9 (a b c d e : Int) (hC : Constraints a b c d e) (h0 : ((15)*a + (-6)*d + (5)*e) = 0) (h1 : ((5)*b + (-6)*d + (5)*e) = 0) (h2 : ((15)*c + (-6)*d + (-5)*e) = 0) : False := by
  have hp0 : 0 < ((2)*a + (1)*b + (-1)*d) := hC.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hp1 : 0 < ((-1)*b + (1)*c) := hC.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  clear hC
  omega

private theorem node10 (a b c d e : Int) (hC : Constraints a b c d e) (h0 : ((9)*a + (-3)*d + (2)*e) = 0) (h1 : ((3)*b + (-3)*d + (2)*e) = 0) (h2 : ((9)*c + (-3)*d + (-4)*e) = 0) : False := by
  have hz : ((1)*a + (1)*b + (2)*c + (-2)*d) ≠ 0 := hC.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  clear hC
  omega

private theorem node11 (a b c d e : Int) (hC : Constraints a b c d e) (h0 : ((18)*a + (-3)*d + (1)*e) = 0) (h1 : ((6)*b + (-3)*d + (1)*e) = 0) (h2 : ((18)*c + (-3)*d + (-11)*e) = 0) : False := by
  have hz : ((1)*a + (1)*b + (2)*c + (-1)*d + (-1)*e) ≠ 0 := hC.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  clear hC
  omega

private theorem node12 (a b c d e : Int) (hC : Constraints a b c d e) (h0 : ((7)*a + (-2)*d + (1)*e) = 0) (h1 : ((7)*b + (-6)*d + (3)*e) = 0) (h2 : ((21)*c + (-6)*d + (-11)*e) = 0) : False := by
  have hp0 : 0 < ((2)*a + (1)*b + (-1)*d) := hC.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hp1 : 0 < ((-1)*b + (1)*c) := hC.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  clear hC
  omega

private theorem node13 (a b c d e : Int) (hC : Constraints a b c d e) (h0 : ((12)*a + (-3)*d + (1)*e) = 0) (h1 : ((4)*b + (-3)*d + (1)*e) = 0) (h2 : ((12)*c + (-3)*d + (-7)*e) = 0) : False := by
  have hz : ((1)*a + (2)*b + (1)*c + (-2)*d) ≠ 0 := hC.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  clear hC
  omega

private theorem node14 (a b c d e : Int) (hC : Constraints a b c d e) (h0 : ((18)*a + (3)*d + (-1)*e) = 0) (h1 : ((6)*b + (3)*d + (-1)*e) = 0) (h2 : ((18)*c + (3)*d + (-13)*e) = 0) : False := by
  have hz : ((1)*a + (-2)*b + (-1)*c + (-1)*d + (1)*e) ≠ 0 := hC.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  clear hC
  omega

private theorem node15 (a b c d e : Int) (hC : Constraints a b c d e) (h0 : ((27)*a + (-3)*d + (2)*e) = 0) (h1 : ((9)*b + (-3)*d + (2)*e) = 0) (h2 : ((27)*c + (-3)*d + (-16)*e) = 0) : False := by
  have hp0 : 0 < ((2)*a + (1)*c + (-1)*d) := hC.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hp1 : 0 < ((-1)*c + (1)*d) := hC.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  clear hC
  omega

private theorem node16 (a b c d e : Int) (hC : Constraints a b c d e) (h0 : ((27)*a + (-1)*e) = 0) (h1 : ((9)*b + (-1)*e) = 0) (h2 : ((27)*c + (-19)*e) = 0) : False := by
  have hp0 : 0 < ((2)*a + (1)*b + (-1)*c) := hC.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hp1 : 0 < ((-1)*b + (1)*c) := hC.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  clear hC
  omega

private theorem node17 (a b c d e : Int) (hC : Constraints a b c d e) (h0 : ((3)*a + (-1)*e) = 0) (h1 : ((1)*b + (-1)*e) = 0) (h2 : ((1)*c + (-1)*e) = 0) : False := by
  have hz : ((1)*b + (-2)*c + (1)*e) ≠ 0 := hC.2.2.2.2.2.2.1
  clear hC
  omega

private theorem node18 (a b c d e : Int) (hC : Constraints a b c d e) (h0 : ((21)*a + (-1)*e) = 0) (h1 : ((7)*b + (-1)*e) = 0) (h2 : ((7)*c + (-5)*e) = 0) : False := by
  have hz : ((2)*b + (1)*c + (-1)*e) ≠ 0 := hC.2.2.2.2.2.2.2.2.2.2.2.1
  clear hC
  omega

private theorem node19 (a b c d e : Int) (hC : Constraints a b c d e) (h0 : ((12)*a + (-1)*e) = 0) (h1 : ((4)*b + (-1)*e) = 0) (h2 : ((4)*c + (-3)*e) = 0) : False := by
  have hz : ((1)*b + (1)*c + (-1)*e) ≠ 0 := hC.2.2.2.2.2.2.2.2.1
  clear hC
  omega

private theorem node20 (a b c d e : Int) (hC : Constraints a b c d e) (h0 : ((9)*a + (-1)*e) = 0) (h1 : ((3)*b + (-1)*e) = 0) (h2 : ((9)*c + (-7)*e) = 0) : False := by
  have hz : ((1)*a + (2)*b + (-1)*c) ≠ 0 := hC.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  clear hC
  omega

private theorem node21 (a b c d e : Int) (hC : Constraints a b c d e) (h0 : ((15)*a + (-2)*e) = 0) (h1 : ((5)*b + (-2)*e) = 0) (h2 : ((5)*c + (-4)*e) = 0) : False := by
  have hp0 : 0 < ((2)*a + (1)*b + (-1)*c) := hC.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hp1 : 0 < ((-1)*b + (1)*c) := hC.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  clear hC
  omega

private theorem node22 (a b c d e : Int) (hC : Constraints a b c d e) (h0 : ((3)*a + (-3)*c + (2)*e) = 0) (h1 : ((1)*b + (-3)*c + (2)*e) = 0) : False := by
  have hw : (((1)*b + (-1)*c + (-2)*d + (2)*e) = 0) ∨ (((2)*b + (1)*c + (-2)*d + (1)*e) = 0) ∨ (((1)*a + (-2)*b + (-1)*c + (2)*d) = 0) ∨ (((1)*a + (-2)*b + (1)*c + (2)*d + (-2)*e) = 0) ∨ (((1)*a + (-1)*c + (-2)*d + (2)*e) = 0) ∨ (((1)*a + (1)*b + (1)*c + (-2)*d + (1)*e) = 0) ∨ (((1)*a + (2)*b + (-1)*c + (-2)*d + (2)*e) = 0) ∨ (((1)*a + (2)*b + (-1)*c + (-1)*d + (1)*e) = 0) ∨ (((1)*a + (2)*b + (-2)*d + (1)*e) = 0) ∨ (((2)*a + (1)*b + (-1)*c + (-1)*d + (1)*e) = 0) ∨ (((2)*a + (1)*b + (1)*c + (1)*d + (-1)*e) = 0) ∨ (((2)*a + (2)*b + (1)*c + (-1)*d) = 0) ∨ (((2)*a + (2)*b + (1)*c + (-1)*e) = 0) ∨ (((3)*a + (-1)*c) = 0) ∨ (((3)*a + (-1)*e) = 0) ∨ (((3)*a + (1)*c + (-2)*e) = 0) ∨ (((3)*a + (1)*b + (-1)*c + (-1)*e) = 0) ∨ (((3)*a + (1)*b + (-2)*e) = 0) ∨ (((3)*a + (1)*b + (1)*c + (-1)*e) = 0) ∨ (((3)*a + (2)*b + (-1)*c + (-2)*e) = 0) ∨ (((3)*a + (2)*b + (-1)*c) = 0) ∨ (((3)*a + (2)*b + (-1)*e) = 0) ∨ (((3)*a + (2)*b + (1)*c + (-2)*e) = 0) := hC.1
  rcases hw with hw | hw | hw | hw | hw | hw | hw | hw | hw | hw | hw | hw | hw | hw | hw | hw | hw | hw | hw | hw | hw | hw | hw
  · exact node4 a b c d e hC
      (by clear hC; omega)
      (by clear hC; omega)
      (by clear hC; omega)
  · exact node5 a b c d e hC
      (by clear hC; omega)
      (by clear hC; omega)
      (by clear hC; omega)
  · exact node6 a b c d e hC
      (by clear hC; omega)
      (by clear hC; omega)
      (by clear hC; omega)
  · exact node7 a b c d e hC
      (by clear hC; omega)
      (by clear hC; omega)
      (by clear hC; omega)
  · exact node8 a b c d e hC
      (by clear hC; omega)
      (by clear hC; omega)
      (by clear hC; omega)
  · exact node9 a b c d e hC
      (by clear hC; omega)
      (by clear hC; omega)
      (by clear hC; omega)
  · exact node10 a b c d e hC
      (by clear hC; omega)
      (by clear hC; omega)
      (by clear hC; omega)
  · exact node11 a b c d e hC
      (by clear hC; omega)
      (by clear hC; omega)
      (by clear hC; omega)
  · exact node12 a b c d e hC
      (by clear hC; omega)
      (by clear hC; omega)
      (by clear hC; omega)
  · exact node13 a b c d e hC
      (by clear hC; omega)
      (by clear hC; omega)
      (by clear hC; omega)
  · exact node14 a b c d e hC
      (by clear hC; omega)
      (by clear hC; omega)
      (by clear hC; omega)
  · exact node15 a b c d e hC
      (by clear hC; omega)
      (by clear hC; omega)
      (by clear hC; omega)
  · exact node16 a b c d e hC
      (by clear hC; omega)
      (by clear hC; omega)
      (by clear hC; omega)
  · exact node17 a b c d e hC
      (by clear hC; omega)
      (by clear hC; omega)
      (by clear hC; omega)
  · exact node17 a b c d e hC
      (by clear hC; omega)
      (by clear hC; omega)
      (by clear hC; omega)
  · exact node17 a b c d e hC
      (by clear hC; omega)
      (by clear hC; omega)
      (by clear hC; omega)
  · exact node17 a b c d e hC
      (by clear hC; omega)
      (by clear hC; omega)
      (by clear hC; omega)
  · exact node17 a b c d e hC
      (by clear hC; omega)
      (by clear hC; omega)
      (by clear hC; omega)
  · exact node18 a b c d e hC
      (by clear hC; omega)
      (by clear hC; omega)
      (by clear hC; omega)
  · exact node17 a b c d e hC
      (by clear hC; omega)
      (by clear hC; omega)
      (by clear hC; omega)
  · exact node19 a b c d e hC
      (by clear hC; omega)
      (by clear hC; omega)
      (by clear hC; omega)
  · exact node20 a b c d e hC
      (by clear hC; omega)
      (by clear hC; omega)
      (by clear hC; omega)
  · exact node21 a b c d e hC
      (by clear hC; omega)
      (by clear hC; omega)
      (by clear hC; omega)

private theorem node23 (a b c d e : Int) (hC : Constraints a b c d e) (h0 : ((3)*a + (-3)*c + (1)*d + (1)*e) = 0) (h1 : ((1)*b + (-3)*c + (1)*d + (1)*e) = 0) : False := by
  have hp0 : 0 < ((1)*b + (-1)*c + (-1)*d + (1)*e) := hC.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hp1 : 0 < ((-1)*c + (1)*d) := hC.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  clear hC
  omega

private theorem node24 (a b c d e : Int) (hC : Constraints a b c d e) (h0 : ((3)*a + (-2)*c + (-1)*d + (2)*e) = 0) (h1 : ((1)*b + (-2)*c + (-1)*d + (2)*e) = 0) : False := by
  have hp0 : 0 < ((1)*b + (-1)*c + (-1)*d + (1)*e) := hC.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hp1 : 0 < ((-1)*c + (1)*e) := hC.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  clear hC
  omega

private theorem node25 (a b c d e : Int) (hC : Constraints a b c d e) (h0 : ((6)*a + (-3)*c + (-1)*d + (2)*e) = 0) (h1 : ((2)*b + (-3)*c + (-1)*d + (2)*e) = 0) : False := by
  have hp0 : 0 < ((1)*b + (-1)*c + (-1)*d + (1)*e) := hC.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hp1 : 0 < ((-1)*c + (1)*d) := hC.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  clear hC
  omega

private theorem node26 (a b c d e : Int) (hC : Constraints a b c d e) (h0 : ((3)*a + (-6)*d + (5)*e) = 0) (h1 : ((1)*b + (-6)*d + (5)*e) = 0) (h2 : ((1)*c + (-4)*d + (3)*e) = 0) : False := by
  have hz : ((1)*b + (-2)*c + (2)*d + (-1)*e) ≠ 0 := hC.2.2.2.2.2.2.2.1
  clear hC
  omega

private theorem node27 (a b c d e : Int) (hC : Constraints a b c d e) (h0 : ((12)*a + (-3)*d + (2)*e) = 0) (h1 : ((4)*b + (-3)*d + (2)*e) = 0) (h2 : ((2)*c + (-1)*d) = 0) : False := by
  have hp0 : 0 < ((2)*b + (1)*c + (-1)*d) := hC.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hp1 : 0 < ((-1)*d + (1)*e) := hC.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  clear hC
  omega

private theorem node28 (a b c d e : Int) (hC : Constraints a b c d e) (h0 : ((21)*a + (-6)*d + (1)*e) = 0) (h1 : ((7)*b + (-6)*d + (1)*e) = 0) (h2 : ((21)*c + (-12)*d + (-5)*e) = 0) : False := by
  have hz : ((2)*a + (1)*b + (1)*c + (-2)*d) ≠ 0 := hC.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  clear hC
  omega

private theorem node29 (a b c d e : Int) (hC : Constraints a b c d e) (h0 : ((9)*a + (-6)*d + (5)*e) = 0) (h1 : ((3)*b + (-6)*d + (5)*e) = 0) (h2 : ((9)*c + (-12)*d + (7)*e) = 0) : False := by
  have hz : ((1)*a + (-2)*c + (2)*d + (-1)*e) ≠ 0 := hC.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  clear hC
  omega

private theorem node30 (a b c d e : Int) (hC : Constraints a b c d e) (h0 : ((3)*a + (6)*d + (-5)*e) = 0) (h1 : ((1)*b + (6)*d + (-5)*e) = 0) (h2 : ((3)*c + (12)*d + (-11)*e) = 0) : False := by
  have hz : ((2)*a + (-1)*b + (1)*c + (2)*d + (-2)*e) ≠ 0 := hC.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  clear hC
  omega

private theorem node31 (a b c d e : Int) (hC : Constraints a b c d e) (h0 : ((9)*a + (-3)*d + (2)*e) = 0) (h1 : ((3)*b + (-3)*d + (2)*e) = 0) (h2 : ((9)*c + (-6)*d + (1)*e) = 0) : False := by
  have hz : ((1)*a + (-2)*b + (1)*c + (1)*d + (-1)*e) ≠ 0 := hC.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  clear hC
  omega

private theorem node32 (a b c d e : Int) (hC : Constraints a b c d e) (h0 : ((15)*a + (-6)*d + (5)*e) = 0) (h1 : ((5)*b + (-6)*d + (5)*e) = 0) (h2 : ((15)*c + (-12)*d + (5)*e) = 0) : False := by
  have hp0 : 0 < ((2)*a + (1)*b + (-1)*d) := hC.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hp1 : 0 < ((-1)*b + (1)*c) := hC.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  clear hC
  omega

private theorem node33 (a b c d e : Int) (hC : Constraints a b c d e) (h0 : ((15)*a + (-3)*d + (2)*e) = 0) (h1 : ((5)*b + (-3)*d + (2)*e) = 0) (h2 : ((15)*c + (-6)*d + (-1)*e) = 0) : False := by
  have hz : ((1)*a + (2)*c + (-1)*d) ≠ 0 := hC.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  clear hC
  omega

private theorem node34 (a b c d e : Int) (hC : Constraints a b c d e) (h0 : ((7)*a + (-2)*d + (1)*e) = 0) (h1 : ((7)*b + (-6)*d + (3)*e) = 0) (h2 : ((21)*c + (-12)*d + (-1)*e) = 0) : False := by
  have hp0 : 0 < ((2)*a + (1)*b + (-1)*d) := hC.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hp1 : 0 < ((-1)*b + (1)*c) := hC.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  clear hC
  omega

private theorem node35 (a b c d e : Int) (hC : Constraints a b c d e) (h0 : ((21)*a + (3)*d + (-2)*e) = 0) (h1 : ((7)*b + (3)*d + (-2)*e) = 0) (h2 : ((21)*c + (6)*d + (-11)*e) = 0) : False := by
  have hz : ((1)*a + (-2)*b + (-1)*c + (-1)*d + (1)*e) ≠ 0 := hC.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  clear hC
  omega

private theorem node36 (a b c d e : Int) (hC : Constraints a b c d e) (h0 : ((30)*a + (-3)*d + (1)*e) = 0) (h1 : ((10)*b + (-3)*d + (1)*e) = 0) (h2 : ((15)*c + (-3)*d + (-4)*e) = 0) : False := by
  have hp0 : 0 < ((2)*a + (1)*c + (-1)*d) := hC.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hp1 : 0 < ((-1)*c + (1)*d) := hC.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  clear hC
  omega

private theorem node37 (a b c d e : Int) (hC : Constraints a b c d e) (h0 : ((15)*a + (-1)*e) = 0) (h1 : ((5)*b + (-1)*e) = 0) (h2 : ((15)*c + (-7)*e) = 0) : False := by
  have hz : ((1)*a + (2)*b + (-1)*c) ≠ 0 := hC.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  clear hC
  omega

private theorem node38 (a b c d e : Int) (hC : Constraints a b c d e) (h0 : ((12)*a + (-1)*e) = 0) (h1 : ((4)*b + (-1)*e) = 0) (h2 : ((2)*c + (-1)*e) = 0) : False := by
  have hz : ((2)*b + (1)*c + (-1)*e) ≠ 0 := hC.2.2.2.2.2.2.2.2.2.2.2.1
  clear hC
  omega

private theorem node39 (a b c d e : Int) (hC : Constraints a b c d e) (h0 : ((21)*a + (-1)*e) = 0) (h1 : ((7)*b + (-1)*e) = 0) (h2 : ((7)*c + (-3)*e) = 0) : False := by
  have hz : ((1)*b + (2)*c + (-1)*e) ≠ 0 := hC.2.2.2.2.2.2.2.2.2.1
  clear hC
  omega

private theorem node40 (a b c d e : Int) (hC : Constraints a b c d e) (h0 : ((9)*a + (-1)*e) = 0) (h1 : ((3)*b + (-1)*e) = 0) (h2 : ((9)*c + (-5)*e) = 0) : False := by
  have hz : ((2)*a + (-1)*b + (2)*c + (-1)*e) ≠ 0 := hC.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  clear hC
  omega

private theorem node41 (a b c d e : Int) (hC : Constraints a b c d e) (h0 : ((33)*a + (-5)*e) = 0) (h1 : ((11)*b + (-5)*e) = 0) (h2 : ((11)*c + (-7)*e) = 0) : False := by
  have hp0 : 0 < ((2)*a + (1)*b + (-1)*e) := hC.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  have hp1 : 0 < ((-1)*b + (1)*e) := hC.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  clear hC
  omega

private theorem node42 (a b c d e : Int) (hC : Constraints a b c d e) (h0 : ((6)*a + (-3)*c + (1)*e) = 0) (h1 : ((2)*b + (-3)*c + (1)*e) = 0) : False := by
  have hw : (((1)*b + (-1)*c + (-2)*d + (2)*e) = 0) ∨ (((2)*b + (1)*c + (-2)*d + (1)*e) = 0) ∨ (((1)*a + (-2)*b + (-1)*c + (2)*d) = 0) ∨ (((1)*a + (-2)*b + (1)*c + (2)*d + (-2)*e) = 0) ∨ (((1)*a + (-1)*c + (-2)*d + (2)*e) = 0) ∨ (((1)*a + (1)*b + (1)*c + (-2)*d + (1)*e) = 0) ∨ (((1)*a + (2)*b + (-1)*c + (-2)*d + (2)*e) = 0) ∨ (((1)*a + (2)*b + (-1)*c + (-1)*d + (1)*e) = 0) ∨ (((1)*a + (2)*b + (-2)*d + (1)*e) = 0) ∨ (((2)*a + (1)*b + (-1)*c + (-1)*d + (1)*e) = 0) ∨ (((2)*a + (1)*b + (1)*c + (1)*d + (-1)*e) = 0) ∨ (((2)*a + (2)*b + (1)*c + (-1)*d) = 0) ∨ (((2)*a + (2)*b + (1)*c + (-1)*e) = 0) ∨ (((3)*a + (-1)*c) = 0) ∨ (((3)*a + (-1)*e) = 0) ∨ (((3)*a + (1)*c + (-2)*e) = 0) ∨ (((3)*a + (1)*b + (-1)*c + (-1)*e) = 0) ∨ (((3)*a + (1)*b + (-2)*e) = 0) ∨ (((3)*a + (1)*b + (1)*c + (-1)*e) = 0) ∨ (((3)*a + (2)*b + (-1)*c + (-2)*e) = 0) ∨ (((3)*a + (2)*b + (-1)*c) = 0) ∨ (((3)*a + (2)*b + (-1)*e) = 0) ∨ (((3)*a + (2)*b + (1)*c + (-2)*e) = 0) := hC.1
  rcases hw with hw | hw | hw | hw | hw | hw | hw | hw | hw | hw | hw | hw | hw | hw | hw | hw | hw | hw | hw | hw | hw | hw | hw
  · exact node26 a b c d e hC
      (by clear hC; omega)
      (by clear hC; omega)
      (by clear hC; omega)
  · exact node27 a b c d e hC
      (by clear hC; omega)
      (by clear hC; omega)
      (by clear hC; omega)
  · exact node28 a b c d e hC
      (by clear hC; omega)
      (by clear hC; omega)
      (by clear hC; omega)
  · exact node29 a b c d e hC
      (by clear hC; omega)
      (by clear hC; omega)
      (by clear hC; omega)
  · exact node30 a b c d e hC
      (by clear hC; omega)
      (by clear hC; omega)
      (by clear hC; omega)
  · exact node31 a b c d e hC
      (by clear hC; omega)
      (by clear hC; omega)
      (by clear hC; omega)
  · exact node32 a b c d e hC
      (by clear hC; omega)
      (by clear hC; omega)
      (by clear hC; omega)
  · exact node33 a b c d e hC
      (by clear hC; omega)
      (by clear hC; omega)
      (by clear hC; omega)
  · exact node34 a b c d e hC
      (by clear hC; omega)
      (by clear hC; omega)
      (by clear hC; omega)
  · exact node31 a b c d e hC
      (by clear hC; omega)
      (by clear hC; omega)
      (by clear hC; omega)
  · exact node35 a b c d e hC
      (by clear hC; omega)
      (by clear hC; omega)
      (by clear hC; omega)
  · exact node36 a b c d e hC
      (by clear hC; omega)
      (by clear hC; omega)
      (by clear hC; omega)
  · exact node37 a b c d e hC
      (by clear hC; omega)
      (by clear hC; omega)
      (by clear hC; omega)
  · exact node17 a b c d e hC
      (by clear hC; omega)
      (by clear hC; omega)
      (by clear hC; omega)
  · exact node17 a b c d e hC
      (by clear hC; omega)
      (by clear hC; omega)
      (by clear hC; omega)
  · exact node17 a b c d e hC
      (by clear hC; omega)
      (by clear hC; omega)
      (by clear hC; omega)
  · exact node17 a b c d e hC
      (by clear hC; omega)
      (by clear hC; omega)
      (by clear hC; omega)
  · exact node17 a b c d e hC
      (by clear hC; omega)
      (by clear hC; omega)
      (by clear hC; omega)
  · exact node38 a b c d e hC
      (by clear hC; omega)
      (by clear hC; omega)
      (by clear hC; omega)
  · exact node17 a b c d e hC
      (by clear hC; omega)
      (by clear hC; omega)
      (by clear hC; omega)
  · exact node39 a b c d e hC
      (by clear hC; omega)
      (by clear hC; omega)
      (by clear hC; omega)
  · exact node40 a b c d e hC
      (by clear hC; omega)
      (by clear hC; omega)
      (by clear hC; omega)
  · exact node41 a b c d e hC
      (by clear hC; omega)
      (by clear hC; omega)
      (by clear hC; omega)

private theorem node43 (a b c d e : Int) (hC : Constraints a b c d e) (h0 : ((18)*a + (-9)*c + (1)*e) = 0) (h1 : ((6)*b + (-9)*c + (1)*e) = 0) (h2 : ((3)*d + (-1)*e) = 0) : False := by
  have hp0 : 0 < ((2)*a + (1)*d + (-1)*e) := hC.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hp1 : 0 < ((-1)*b + (1)*e) := hC.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  clear hC
  omega

private theorem node44 (a b c d e : Int) (hC : Constraints a b c d e) (h0 : ((3)*a + (-4)*d + (3)*e) = 0) (h1 : ((1)*b + (-4)*d + (3)*e) = 0) (h2 : ((1)*c + (-3)*d + (2)*e) = 0) : False := by
  have hz : ((1)*b + (-2)*c + (2)*d + (-1)*e) ≠ 0 := hC.2.2.2.2.2.2.2.1
  clear hC
  omega

private theorem node45 (a b c d e : Int) (hC : Constraints a b c d e) (h0 : ((12)*a + (-7)*d + (3)*e) = 0) (h1 : ((4)*b + (-7)*d + (3)*e) = 0) (h2 : ((2)*c + (-3)*d + (1)*e) = 0) : False := by
  have hz : ((2)*b + (-1)*c + (-2)*d + (1)*e) ≠ 0 := hC.2.2.2.2.2.2.2.2.2.2.1
  clear hC
  omega

private theorem node46 (a b c d e : Int) (hC : Constraints a b c d e) (h0 : ((3)*a + (-7)*d + (6)*e) = 0) (h1 : ((1)*b + (-7)*d + (6)*e) = 0) (h2 : ((1)*c + (-5)*d + (4)*e) = 0) : False := by
  have hp0 : 0 < ((1)*b + (-1)*c + (-1)*d + (1)*e) := hC.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hp1 : 0 < ((-1)*d + (1)*e) := hC.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  clear hC
  omega

private theorem node47 (a b c d e : Int) (hC : Constraints a b c d e) (h0 : ((3)*a + (8)*d + (-3)*e) = 0) (h1 : ((1)*b + (8)*d + (-3)*e) = 0) (h2 : ((1)*c + (5)*d + (-2)*e) = 0) : False := by
  have hp0 : 0 < ((2)*b + (1)*c + (-1)*e) := hC.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hp1 : 0 < ((-1)*c + (1)*d) := hC.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  clear hC
  omega

private theorem node48 (a b c d e : Int) (hC : Constraints a b c d e) (h0 : ((21)*a + (-1)*e) = 0) (h1 : ((7)*b + (-1)*e) = 0) (h2 : ((3)*c + (-1)*e) = 0) (h3 : ((7)*d + (-5)*e) = 0) : False := by
  have hz : ((1)*a + (-1)*b + (-1)*c + (2)*d + (-1)*e) ≠ 0 := hC.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  clear hC
  omega

private theorem node49 (a b c d e : Int) (hC : Constraints a b c d e) (h0 : ((6)*a + (1)*e) = 0) (h1 : ((2)*b + (1)*e) = 0) (h2 : ((6)*c + (1)*e) = 0) (h3 : ((2)*d + (-1)*e) = 0) : False := by
  have hz : ((1)*a + (-1)*c) ≠ 0 := hC.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  clear hC
  omega

private theorem node50 (a b c d e : Int) (hC : Constraints a b c d e) (h0 : ((3)*a + (5)*e) = 0) (h1 : ((1)*b + (5)*e) = 0) (h2 : ((3)*c + (11)*e) = 0) (h3 : ((1)*d + (1)*e) = 0) : False := by
  have hz : ((1)*d + (1)*e) ≠ 0 := hC.2.2.2.2.1
  clear hC
  omega

private theorem node51 (a b c d e : Int) (hC : Constraints a b c d e) (h0 : ((33)*a + (1)*e) = 0) (h1 : ((11)*b + (1)*e) = 0) (h2 : ((33)*c + (-5)*e) = 0) (h3 : ((11)*d + (-7)*e) = 0) : False := by
  have hz : ((1)*a + (-1)*b + (2)*c + (1)*d + (-1)*e) ≠ 0 := hC.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  clear hC
  omega

private theorem node52 (a b c d e : Int) (hC : Constraints a b c d e) (h0 : ((39)*a + (-1)*e) = 0) (h1 : ((13)*b + (-1)*e) = 0) (h2 : ((39)*c + (-11)*e) = 0) (h3 : ((13)*d + (-9)*e) = 0) : False := by
  have hz : ((1)*a + (-1)*b + (-2)*c + (-2)*d + (2)*e) ≠ 0 := hC.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  clear hC
  omega

private theorem node53 (a b c d e : Int) (hC : Constraints a b c d e) (h0 : ((21)*a + (5)*e) = 0) (h1 : ((7)*b + (5)*e) = 0) (h2 : ((3)*c + (1)*e) = 0) (h3 : ((7)*d + (-3)*e) = 0) : False := by
  have hz : ((1)*a + (1)*c + (-1)*d + (1)*e) ≠ 0 := hC.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  clear hC
  omega

private theorem node54 (a b c d e : Int) (hC : Constraints a b c d e) (h0 : ((15)*a + (1)*e) = 0) (h1 : ((5)*b + (1)*e) = 0) (h2 : ((15)*c + (-1)*e) = 0) (h3 : ((5)*d + (-3)*e) = 0) : False := by
  have hz : ((1)*a + (-2)*b + (1)*c + (1)*d + (-1)*e) ≠ 0 := hC.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  clear hC
  omega

private theorem node55 (a b c d e : Int) (hC : Constraints a b c d e) (h0 : ((15)*a + (-1)*e) = 0) (h1 : ((5)*b + (-1)*e) = 0) (h2 : ((45)*c + (-17)*e) = 0) (h3 : ((15)*d + (-11)*e) = 0) : False := by
  have hz : ((1)*a + (1)*b + (1)*d + (-1)*e) ≠ 0 := hC.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  clear hC
  omega

private theorem node56 (a b c d e : Int) (hC : Constraints a b c d e) (h0 : ((9)*a + (-1)*e) = 0) (h1 : ((3)*b + (-1)*e) = 0) (h2 : ((27)*c + (-13)*e) = 0) (h3 : ((9)*d + (-7)*e) = 0) : False := by
  have hz : ((1)*a + (2)*b + (-1)*d) ≠ 0 := hC.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  clear hC
  omega

private theorem node57 (a b c d e : Int) (hC : Constraints a b c d e) (h0 : ((3)*a + (-1)*e) = 0) (h1 : ((1)*b + (-1)*e) = 0) (h2 : ((1)*c + (-1)*e) = 0) (h3 : ((1)*d + (-1)*e) = 0) : False := by
  have hz : ((1)*b + (-2)*c + (1)*e) ≠ 0 := hC.2.2.2.2.2.2.1
  clear hC
  omega

private theorem node58 (a b c d e : Int) (hC : Constraints a b c d e) (h0 : ((12)*a + (-1)*e) = 0) (h1 : ((4)*b + (-1)*e) = 0) (h2 : ((12)*c + (-5)*e) = 0) (h3 : ((4)*d + (-3)*e) = 0) : False := by
  have hz : ((1)*a + (1)*b + (1)*c + (-1)*d) ≠ 0 := hC.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  clear hC
  omega

private theorem node59 (a b c d e : Int) (hC : Constraints a b c d e) (h0 : ((3)*a + (-3)*d + (2)*e) = 0) (h1 : ((1)*b + (-3)*d + (2)*e) = 0) (h2 : ((3)*c + (-7)*d + (4)*e) = 0) : False := by
  have hw : (((1)*a + (-2)*b + (2)*c + (-2)*d + (1)*e) = 0) ∨ (((1)*a + (-2)*b + (2)*c + (-1)*d) = 0) ∨ (((1)*a + (-2)*b + (2)*c + (-1)*e) = 0) ∨ (((1)*a + (2)*c + (-2)*d + (1)*e) = 0) ∨ (((1)*a + (1)*b + (1)*c + (-2)*d + (1)*e) = 0) ∨ (((1)*a + (2)*b + (-2)*c + (1)*e) = 0) ∨ (((1)*a + (2)*b + (-2)*c + (1)*d) = 0) ∨ (((1)*a + (2)*b + (-2)*c + (2)*d + (-1)*e) = 0) ∨ (((1)*a + (2)*b + (-1)*c + (-1)*d + (1)*e) = 0) ∨ (((1)*a + (2)*b + (-2)*d + (1)*e) = 0) ∨ (((2)*a + (1)*c + (-2)*d + (1)*e) = 0) ∨ (((2)*a + (1)*b + (-1)*c + (-1)*d + (1)*e) = 0) ∨ (((2)*a + (1)*b + (-2)*d + (1)*e) = 0) ∨ (((3)*a + (-2)*d + (1)*e) = 0) ∨ (((3)*a + (-1)*d) = 0) ∨ (((3)*a + (-1)*e) = 0) ∨ (((3)*a + (1)*b + (-2)*d) = 0) ∨ (((3)*a + (1)*b + (-1)*d + (-1)*e) = 0) ∨ (((3)*a + (2)*b + (-2)*d + (-1)*e) = 0) ∨ (((3)*a + (2)*b + (-2)*d + (1)*e) = 0) ∨ (((3)*a + (2)*b + (-1)*d) = 0) ∨ (((3)*a + (2)*b + (-1)*e) = 0) := hC.2.1
  rcases hw with hw | hw | hw | hw | hw | hw | hw | hw | hw | hw | hw | hw | hw | hw | hw | hw | hw | hw | hw | hw | hw | hw
  · exact node48 a b c d e hC
      (by clear hC; omega)
      (by clear hC; omega)
      (by clear hC; omega)
      (by clear hC; omega)
  · exact node49 a b c d e hC
      (by clear hC; omega)
      (by clear hC; omega)
      (by clear hC; omega)
      (by clear hC; omega)
  · exact node50 a b c d e hC
      (by clear hC; omega)
      (by clear hC; omega)
      (by clear hC; omega)
      (by clear hC; omega)
  · exact node51 a b c d e hC
      (by clear hC; omega)
      (by clear hC; omega)
      (by clear hC; omega)
      (by clear hC; omega)
  · exact node52 a b c d e hC
      (by clear hC; omega)
      (by clear hC; omega)
      (by clear hC; omega)
      (by clear hC; omega)
  · exact node53 a b c d e hC
      (by clear hC; omega)
      (by clear hC; omega)
      (by clear hC; omega)
      (by clear hC; omega)
  · exact node54 a b c d e hC
      (by clear hC; omega)
      (by clear hC; omega)
      (by clear hC; omega)
      (by clear hC; omega)
  · exact node52 a b c d e hC
      (by clear hC; omega)
      (by clear hC; omega)
      (by clear hC; omega)
      (by clear hC; omega)
  · exact node51 a b c d e hC
      (by clear hC; omega)
      (by clear hC; omega)
      (by clear hC; omega)
      (by clear hC; omega)
  · exact node55 a b c d e hC
      (by clear hC; omega)
      (by clear hC; omega)
      (by clear hC; omega)
      (by clear hC; omega)
  · exact node48 a b c d e hC
      (by clear hC; omega)
      (by clear hC; omega)
      (by clear hC; omega)
      (by clear hC; omega)
  · exact node54 a b c d e hC
      (by clear hC; omega)
      (by clear hC; omega)
      (by clear hC; omega)
      (by clear hC; omega)
  · exact node56 a b c d e hC
      (by clear hC; omega)
      (by clear hC; omega)
      (by clear hC; omega)
      (by clear hC; omega)
  · exact node57 a b c d e hC
      (by clear hC; omega)
      (by clear hC; omega)
      (by clear hC; omega)
      (by clear hC; omega)
  · exact node57 a b c d e hC
      (by clear hC; omega)
      (by clear hC; omega)
      (by clear hC; omega)
      (by clear hC; omega)
  · exact node57 a b c d e hC
      (by clear hC; omega)
      (by clear hC; omega)
      (by clear hC; omega)
      (by clear hC; omega)
  · exact node57 a b c d e hC
      (by clear hC; omega)
      (by clear hC; omega)
      (by clear hC; omega)
      (by clear hC; omega)
  · exact node57 a b c d e hC
      (by clear hC; omega)
      (by clear hC; omega)
      (by clear hC; omega)
      (by clear hC; omega)
  · exact node57 a b c d e hC
      (by clear hC; omega)
      (by clear hC; omega)
      (by clear hC; omega)
      (by clear hC; omega)
  · exact node48 a b c d e hC
      (by clear hC; omega)
      (by clear hC; omega)
      (by clear hC; omega)
      (by clear hC; omega)
  · exact node58 a b c d e hC
      (by clear hC; omega)
      (by clear hC; omega)
      (by clear hC; omega)
      (by clear hC; omega)
  · exact node56 a b c d e hC
      (by clear hC; omega)
      (by clear hC; omega)
      (by clear hC; omega)
      (by clear hC; omega)

private theorem node60 (a b c d e : Int) (hC : Constraints a b c d e) (h0 : ((3)*a + (3)*d + (-2)*e) = 0) (h1 : ((1)*b + (3)*d + (-2)*e) = 0) (h2 : ((3)*c + (5)*d + (-4)*e) = 0) : False := by
  have hp0 : 0 < ((2)*a + (1)*d + (-1)*e) := hC.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hp1 : 0 < ((-1)*b + (1)*e) := hC.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  clear hC
  omega

private theorem node61 (a b c d e : Int) (hC : Constraints a b c d e) (h0 : ((15)*a + (-8)*d + (3)*e) = 0) (h1 : ((5)*b + (-8)*d + (3)*e) = 0) (h2 : ((5)*c + (-7)*d + (2)*e) = 0) : False := by
  have hp0 : 0 < ((2)*a + (-1)*b + (-1)*c + (-1)*d + (1)*e) := hC.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hp1 : 0 < ((2)*a + (1)*c + (-1)*d) := hC.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  clear hC
  omega

private theorem node62 (a b c d e : Int) (hC : Constraints a b c d e) (h0 : ((21)*a + (-7)*d + (6)*e) = 0) (h1 : ((7)*b + (-7)*d + (6)*e) = 0) (h2 : ((7)*c + (-7)*d + (4)*e) = 0) : False := by
  have hp0 : 0 < ((1)*b + (-1)*c + (-1)*d + (1)*e) := hC.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hp1 : 0 < ((2)*c + (1)*d + (-1)*e) := hC.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  clear hC
  omega

private theorem node63 (a b c d e : Int) (hC : Constraints a b c d e) (h0 : ((21)*a + (-4)*d + (3)*e) = 0) (h1 : ((7)*b + (-4)*d + (3)*e) = 0) (h2 : ((7)*c + (-5)*d + (2)*e) = 0) : False := by
  have hp0 : 0 < ((-1)*c + (1)*e) := hC.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hp1 : 0 < ((2)*a + (1)*b + (-1)*e) := hC.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  clear hC
  omega

private theorem node64 (a b c d e : Int) (hC : Constraints a b c d e) (h0 : ((15)*a + (-4)*d + (3)*e) = 0) (h1 : ((5)*b + (-4)*d + (3)*e) = 0) (h2 : ((15)*c + (-13)*d + (6)*e) = 0) : False := by
  have hp0 : 0 < ((2)*a + (1)*c + (-1)*d) := hC.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hp1 : 0 < ((-1)*b + (1)*e) := hC.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  clear hC
  omega

private theorem node65 (a b c d e : Int) (hC : Constraints a b c d e) (h0 : ((18)*a + (-5)*d + (3)*e) = 0) (h1 : ((6)*b + (-5)*d + (3)*e) = 0) (h2 : ((9)*c + (-8)*d + (3)*e) = 0) : False := by
  have hp0 : 0 < ((2)*a + (1)*b + (-1)*c) := hC.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hp1 : 0 < ((-1)*d + (1)*e) := hC.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  clear hC
  omega

private theorem node66 (a b c d e : Int) (hC : Constraints a b c d e) (h0 : ((18)*a + (7)*d + (-3)*e) = 0) (h1 : ((6)*b + (7)*d + (-3)*e) = 0) (h2 : ((9)*c + (4)*d + (-3)*e) = 0) : False := by
  have hp0 : 0 < ((2)*a + (-1)*b + (-1)*c + (-1)*d + (1)*e) := hC.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hp1 : 0 < ((2)*c + (1)*d + (-1)*e) := hC.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  clear hC
  omega

private theorem node67 (a b c d e : Int) (hC : Constraints a b c d e) (h0 : ((9)*a + (-1)*d) = 0) (h1 : ((3)*b + (-1)*d) = 0) (h2 : ((9)*c + (-5)*d) = 0) : False := by
  have hz : ((1)*a + (1)*b + (1)*c + (-1)*d) ≠ 0 := hC.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  clear hC
  omega

private theorem node68 (a b c d e : Int) (hC : Constraints a b c d e) (h0 : ((18)*a + (5)*d + (-3)*e) = 0) (h1 : ((6)*b + (5)*d + (-3)*e) = 0) (h2 : ((9)*c + (2)*d + (-3)*e) = 0) : False := by
  have hz : ((1)*a + (-1)*b + (-2)*c + (-1)*d + (1)*e) ≠ 0 := hC.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  clear hC
  omega

private theorem node69 (a b c d e : Int) (hC : Constraints a b c d e) (h0 : ((21)*a + (4)*d + (-3)*e) = 0) (h1 : ((7)*b + (4)*d + (-3)*e) = 0) (h2 : ((21)*c + (1)*d + (-6)*e) = 0) : False := by
  have hz : ((1)*a + (-2)*b + (-1)*c + (-1)*d + (1)*e) ≠ 0 := hC.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  clear hC
  omega

private theorem node70 (a b c d e : Int) (hC : Constraints a b c d e) (h0 : ((27)*a + (-1)*d) = 0) (h1 : ((9)*b + (-1)*d) = 0) (h2 : ((27)*c + (-11)*d) = 0) : False := by
  have hp0 : 0 < ((2)*a + (1)*b + (-1)*c) := hC.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hp1 : 0 < ((-1)*b + (1)*c) := hC.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  clear hC
  omega

private theorem node71 (a b c d e : Int) (hC : Constraints a b c d e) (h0 : ((27)*a + (2)*d + (-3)*e) = 0) (h1 : ((9)*b + (2)*d + (-3)*e) = 0) (h2 : ((27)*c + (-5)*d + (-6)*e) = 0) : False := by
  have hz : ((1)*a + (-2)*b + (-2)*c + (1)*e) ≠ 0 := hC.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  clear hC
  omega

private theorem node72 (a b c d e : Int) (hC : Constraints a b c d e) (h0 : ((27)*a + (5)*d + (-6)*e) = 0) (h1 : ((9)*b + (5)*d + (-6)*e) = 0) (h2 : ((27)*c + (1)*d + (-12)*e) = 0) : False := by
  have hz : ((1)*a + (-2)*b + (-2)*c + (-1)*d + (2)*e) ≠ 0 := hC.2.2.2.2.2.2.2.2.2.2.2.2.1
  clear hC
  omega

private theorem node73 (a b c d e : Int) (hC : Constraints a b c d e) (h0 : ((6)*a + (-3)*c + (1)*d) = 0) (h1 : ((2)*b + (-3)*c + (1)*d) = 0) : False := by
  have hw : (((3)*d + (-1)*e) = 0) ∨ (((1)*c + (-3)*d + (2)*e) = 0) ∨ (((2)*c + (-3)*d + (1)*e) = 0) ∨ (((1)*b + (-2)*c + (3)*d + (-2)*e) = 0) ∨ (((1)*b + (-1)*c + (3)*d + (-1)*e) = 0) ∨ (((1)*b + (-3)*d + (2)*e) = 0) ∨ (((1)*b + (3)*d + (-2)*e) = 0) ∨ (((1)*b + (1)*c + (-3)*d + (1)*e) = 0) ∨ (((1)*b + (2)*c + (-3)*d + (2)*e) = 0) ∨ (((1)*b + (2)*c + (-2)*d + (1)*e) = 0) ∨ (((1)*a + (2)*c + (-2)*d + (1)*e) = 0) ∨ (((1)*a + (1)*b + (1)*c + (-2)*d + (1)*e) = 0) ∨ (((1)*a + (1)*b + (1)*c + (2)*d + (-1)*e) = 0) ∨ (((2)*a + (-1)*b + (2)*c + (-1)*d) = 0) ∨ (((2)*a + (2)*c + (1)*d + (-1)*e) = 0) ∨ (((2)*a + (1)*b + (1)*c + (1)*d + (-1)*e) = 0) ∨ (((2)*a + (1)*b + (2)*c + (-1)*d) = 0) ∨ (((2)*a + (1)*b + (2)*c + (-1)*e) = 0) ∨ (((2)*a + (1)*b + (2)*c + (1)*d + (-2)*e) = 0) := hC.2.2.2.1
  rcases hw with hw | hw | hw | hw | hw | hw | hw | hw | hw | hw | hw | hw | hw | hw | hw | hw | hw | hw | hw
  · exact node43 a b c d e hC
      (by clear hC; omega)
      (by clear hC; omega)
      (by clear hC; omega)
  · exact node44 a b c d e hC
      (by clear hC; omega)
      (by clear hC; omega)
      (by clear hC; omega)
  · exact node45 a b c d e hC
      (by clear hC; omega)
      (by clear hC; omega)
      (by clear hC; omega)
  · exact node46 a b c d e hC
      (by clear hC; omega)
      (by clear hC; omega)
      (by clear hC; omega)
  · exact node47 a b c d e hC
      (by clear hC; omega)
      (by clear hC; omega)
      (by clear hC; omega)
  · exact node59 a b c d e hC
      (by clear hC; omega)
      (by clear hC; omega)
      (by clear hC; omega)
  · exact node60 a b c d e hC
      (by clear hC; omega)
      (by clear hC; omega)
      (by clear hC; omega)
  · exact node61 a b c d e hC
      (by clear hC; omega)
      (by clear hC; omega)
      (by clear hC; omega)
  · exact node62 a b c d e hC
      (by clear hC; omega)
      (by clear hC; omega)
      (by clear hC; omega)
  · exact node63 a b c d e hC
      (by clear hC; omega)
      (by clear hC; omega)
      (by clear hC; omega)
  · exact node64 a b c d e hC
      (by clear hC; omega)
      (by clear hC; omega)
      (by clear hC; omega)
  · exact node65 a b c d e hC
      (by clear hC; omega)
      (by clear hC; omega)
      (by clear hC; omega)
  · exact node66 a b c d e hC
      (by clear hC; omega)
      (by clear hC; omega)
      (by clear hC; omega)
  · exact node67 a b c d e hC
      (by clear hC; omega)
      (by clear hC; omega)
      (by clear hC; omega)
  · exact node68 a b c d e hC
      (by clear hC; omega)
      (by clear hC; omega)
      (by clear hC; omega)
  · exact node69 a b c d e hC
      (by clear hC; omega)
      (by clear hC; omega)
      (by clear hC; omega)
  · exact node70 a b c d e hC
      (by clear hC; omega)
      (by clear hC; omega)
      (by clear hC; omega)
  · exact node71 a b c d e hC
      (by clear hC; omega)
      (by clear hC; omega)
      (by clear hC; omega)
  · exact node72 a b c d e hC
      (by clear hC; omega)
      (by clear hC; omega)
      (by clear hC; omega)

private theorem node74 (a b c d e : Int) (hC : Constraints a b c d e) (h0 : ((4)*a + (2)*c + (1)*d + (-1)*e) = 0) (h1 : ((4)*b + (6)*c + (3)*d + (-3)*e) = 0) : False := by
  have hp0 : 0 < ((2)*c + (1)*d + (-1)*e) := hC.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hp1 : 0 < ((-1)*a + (1)*b) := hC.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  clear hC
  omega

private theorem node75 (a b c d e : Int) (hC : Constraints a b c d e) (h0 : ((7)*a + (-2)*c + (1)*e) = 0) (h1 : ((7)*b + (-6)*c + (3)*e) = 0) : False := by
  have hp0 : 0 < ((-1)*b + (1)*e) := hC.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hp1 : 0 < ((2)*a + (1)*b + (-1)*c) := hC.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  clear hC
  omega

private theorem node76 (a b c d e : Int) (hC : Constraints a b c d e) (h0 : ((7)*a + (-2)*c + (1)*d) = 0) (h1 : ((7)*b + (-6)*c + (3)*d) = 0) : False := by
  have hp0 : 0 < ((-1)*b + (1)*d) := hC.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hp1 : 0 < ((2)*a + (1)*b + (-1)*c) := hC.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  clear hC
  omega

private theorem node77 (a b c d e : Int) (hC : Constraints a b c d e) (h0 : ((7)*a + (-1)*c + (-1)*d + (1)*e) = 0) (h1 : ((7)*b + (-3)*c + (-3)*d + (3)*e) = 0) : False := by
  have hp0 : 0 < ((2)*a + (-1)*b + (-1)*c + (-1)*d + (1)*e) := hC.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hp1 : 0 < ((1)*b + (1)*c + (1)*d + (-1)*e) := hC.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  clear hC
  omega

private theorem node78 (a b c d e : Int) (hC : Constraints a b c d e) (h0 : ((5)*a + (1)*c + (1)*d + (-1)*e) = 0) (h1 : ((5)*b + (3)*c + (3)*d + (-3)*e) = 0) : False := by
  have hz : ((1)*a + (-2)*b + (-1)*c + (-1)*d + (1)*e) ≠ 0 := hC.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  clear hC
  omega

private theorem node79 (a b c d e : Int) (hC : Constraints a b c d e) (h0 : ((8)*a + (1)*d + (-1)*e) = 0) (h1 : ((8)*b + (3)*d + (-3)*e) = 0) : False := by
  have hp0 : 0 < ((2)*a + (1)*d + (-1)*e) := hC.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hp1 : 0 < ((-1)*d + (1)*e) := hC.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  clear hC
  omega

private theorem node80 (a b c d e : Int) (hC : Constraints a b c d e) (h0 : ((8)*a + (1)*c + (-1)*d) = 0) (h1 : ((8)*b + (3)*c + (-3)*d) = 0) : False := by
  have hp0 : 0 < ((2)*a + (1)*c + (-1)*d) := hC.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hp1 : 0 < ((-1)*c + (1)*d) := hC.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  clear hC
  omega

private theorem node81 (a b c d e : Int) (hC : Constraints a b c d e) (h0 : ((8)*a + (1)*c + (-1)*e) = 0) (h1 : ((8)*b + (3)*c + (-3)*e) = 0) : False := by
  have hp0 : 0 < ((2)*a + (1)*c + (-1)*e) := hC.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hp1 : 0 < ((-1)*c + (1)*e) := hC.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  clear hC
  omega

private theorem node82 (a b c d e : Int) (hC : Constraints a b c d e) (h0 : ((8)*a + (1)*c + (1)*d + (-2)*e) = 0) (h1 : ((8)*b + (3)*c + (3)*d + (-6)*e) = 0) : False := by
  have hp0 : 0 < ((2)*b + (1)*c + (-1)*e) := hC.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hp1 : 0 < ((2)*a + (1)*d + (-1)*e) := hC.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  clear hC
  omega

private theorem node83 (a b c d e : Int) (hC : Constraints a b c d e) (h0 : ((3)*a + (-1)*b) = 0) : False := by
  have hw : (((3)*c + (-1)*d) = 0) ∨ (((3)*c + (-1)*e) = 0) ∨ (((3)*c + (1)*d + (-2)*e) = 0) ∨ (((1)*b + (-3)*c + (-1)*d + (1)*e) = 0) ∨ (((1)*b + (-3)*c + (2)*e) = 0) ∨ (((1)*b + (-3)*c + (1)*d + (1)*e) = 0) ∨ (((1)*b + (-2)*c + (-1)*d + (2)*e) = 0) ∨ (((2)*b + (-3)*c + (-1)*d + (2)*e) = 0) ∨ (((2)*b + (-3)*c + (1)*e) = 0) ∨ (((2)*b + (-3)*c + (1)*d) = 0) ∨ (((1)*a + (1)*b + (2)*c + (1)*d + (-1)*e) = 0) ∨ (((1)*a + (2)*b + (-2)*c + (1)*e) = 0) ∨ (((1)*a + (2)*b + (-2)*c + (1)*d) = 0) ∨ (((1)*a + (2)*b + (-1)*c + (-1)*d + (1)*e) = 0) ∨ (((2)*a + (1)*b + (1)*c + (1)*d + (-1)*e) = 0) ∨ (((2)*a + (2)*b + (1)*d + (-1)*e) = 0) ∨ (((2)*a + (2)*b + (1)*c + (-1)*d) = 0) ∨ (((2)*a + (2)*b + (1)*c + (-1)*e) = 0) ∨ (((2)*a + (2)*b + (1)*c + (1)*d + (-2)*e) = 0) := hC.2.2.1
  rcases hw with hw | hw | hw | hw | hw | hw | hw | hw | hw | hw | hw | hw | hw | hw | hw | hw | hw | hw | hw
  · exact node0 a b c d e hC
      (by clear hC; omega)
      (by clear hC; omega)
  · exact node1 a b c d e hC
      (by clear hC; omega)
      (by clear hC; omega)
  · exact node2 a b c d e hC
      (by clear hC; omega)
      (by clear hC; omega)
  · exact node3 a b c d e hC
      (by clear hC; omega)
      (by clear hC; omega)
  · exact node22 a b c d e hC
      (by clear hC; omega)
      (by clear hC; omega)
  · exact node23 a b c d e hC
      (by clear hC; omega)
      (by clear hC; omega)
  · exact node24 a b c d e hC
      (by clear hC; omega)
      (by clear hC; omega)
  · exact node25 a b c d e hC
      (by clear hC; omega)
      (by clear hC; omega)
  · exact node42 a b c d e hC
      (by clear hC; omega)
      (by clear hC; omega)
  · exact node73 a b c d e hC
      (by clear hC; omega)
      (by clear hC; omega)
  · exact node74 a b c d e hC
      (by clear hC; omega)
      (by clear hC; omega)
  · exact node75 a b c d e hC
      (by clear hC; omega)
      (by clear hC; omega)
  · exact node76 a b c d e hC
      (by clear hC; omega)
      (by clear hC; omega)
  · exact node77 a b c d e hC
      (by clear hC; omega)
      (by clear hC; omega)
  · exact node78 a b c d e hC
      (by clear hC; omega)
      (by clear hC; omega)
  · exact node79 a b c d e hC
      (by clear hC; omega)
      (by clear hC; omega)
  · exact node80 a b c d e hC
      (by clear hC; omega)
      (by clear hC; omega)
  · exact node81 a b c d e hC
      (by clear hC; omega)
      (by clear hC; omega)
  · exact node82 a b c d e hC
      (by clear hC; omega)
      (by clear hC; omega)

theorem odd19_branch_9 (a b c d e : Int)
    (hc0 : (((1)*b + (-1)*c + (-2)*d + (2)*e) = 0) ∨ (((2)*b + (1)*c + (-2)*d + (1)*e) = 0) ∨ (((1)*a + (-2)*b + (-1)*c + (2)*d) = 0) ∨ (((1)*a + (-2)*b + (1)*c + (2)*d + (-2)*e) = 0) ∨ (((1)*a + (-1)*c + (-2)*d + (2)*e) = 0) ∨ (((1)*a + (1)*b + (1)*c + (-2)*d + (1)*e) = 0) ∨ (((1)*a + (2)*b + (-1)*c + (-2)*d + (2)*e) = 0) ∨ (((1)*a + (2)*b + (-1)*c + (-1)*d + (1)*e) = 0) ∨ (((1)*a + (2)*b + (-2)*d + (1)*e) = 0) ∨ (((2)*a + (1)*b + (-1)*c + (-1)*d + (1)*e) = 0) ∨ (((2)*a + (1)*b + (1)*c + (1)*d + (-1)*e) = 0) ∨ (((2)*a + (2)*b + (1)*c + (-1)*d) = 0) ∨ (((2)*a + (2)*b + (1)*c + (-1)*e) = 0) ∨ (((3)*a + (-1)*c) = 0) ∨ (((3)*a + (-1)*e) = 0) ∨ (((3)*a + (1)*c + (-2)*e) = 0) ∨ (((3)*a + (1)*b + (-1)*c + (-1)*e) = 0) ∨ (((3)*a + (1)*b + (-2)*e) = 0) ∨ (((3)*a + (1)*b + (1)*c + (-1)*e) = 0) ∨ (((3)*a + (2)*b + (-1)*c + (-2)*e) = 0) ∨ (((3)*a + (2)*b + (-1)*c) = 0) ∨ (((3)*a + (2)*b + (-1)*e) = 0) ∨ (((3)*a + (2)*b + (1)*c + (-2)*e) = 0))
    (hc1 : (((1)*a + (-2)*b + (2)*c + (-2)*d + (1)*e) = 0) ∨ (((1)*a + (-2)*b + (2)*c + (-1)*d) = 0) ∨ (((1)*a + (-2)*b + (2)*c + (-1)*e) = 0) ∨ (((1)*a + (2)*c + (-2)*d + (1)*e) = 0) ∨ (((1)*a + (1)*b + (1)*c + (-2)*d + (1)*e) = 0) ∨ (((1)*a + (2)*b + (-2)*c + (1)*e) = 0) ∨ (((1)*a + (2)*b + (-2)*c + (1)*d) = 0) ∨ (((1)*a + (2)*b + (-2)*c + (2)*d + (-1)*e) = 0) ∨ (((1)*a + (2)*b + (-1)*c + (-1)*d + (1)*e) = 0) ∨ (((1)*a + (2)*b + (-2)*d + (1)*e) = 0) ∨ (((2)*a + (1)*c + (-2)*d + (1)*e) = 0) ∨ (((2)*a + (1)*b + (-1)*c + (-1)*d + (1)*e) = 0) ∨ (((2)*a + (1)*b + (-2)*d + (1)*e) = 0) ∨ (((3)*a + (-2)*d + (1)*e) = 0) ∨ (((3)*a + (-1)*d) = 0) ∨ (((3)*a + (-1)*e) = 0) ∨ (((3)*a + (1)*b + (-2)*d) = 0) ∨ (((3)*a + (1)*b + (-1)*d + (-1)*e) = 0) ∨ (((3)*a + (2)*b + (-2)*d + (-1)*e) = 0) ∨ (((3)*a + (2)*b + (-2)*d + (1)*e) = 0) ∨ (((3)*a + (2)*b + (-1)*d) = 0) ∨ (((3)*a + (2)*b + (-1)*e) = 0))
    (hc2 : (((3)*c + (-1)*d) = 0) ∨ (((3)*c + (-1)*e) = 0) ∨ (((3)*c + (1)*d + (-2)*e) = 0) ∨ (((1)*b + (-3)*c + (-1)*d + (1)*e) = 0) ∨ (((1)*b + (-3)*c + (2)*e) = 0) ∨ (((1)*b + (-3)*c + (1)*d + (1)*e) = 0) ∨ (((1)*b + (-2)*c + (-1)*d + (2)*e) = 0) ∨ (((2)*b + (-3)*c + (-1)*d + (2)*e) = 0) ∨ (((2)*b + (-3)*c + (1)*e) = 0) ∨ (((2)*b + (-3)*c + (1)*d) = 0) ∨ (((1)*a + (1)*b + (2)*c + (1)*d + (-1)*e) = 0) ∨ (((1)*a + (2)*b + (-2)*c + (1)*e) = 0) ∨ (((1)*a + (2)*b + (-2)*c + (1)*d) = 0) ∨ (((1)*a + (2)*b + (-1)*c + (-1)*d + (1)*e) = 0) ∨ (((2)*a + (1)*b + (1)*c + (1)*d + (-1)*e) = 0) ∨ (((2)*a + (2)*b + (1)*d + (-1)*e) = 0) ∨ (((2)*a + (2)*b + (1)*c + (-1)*d) = 0) ∨ (((2)*a + (2)*b + (1)*c + (-1)*e) = 0) ∨ (((2)*a + (2)*b + (1)*c + (1)*d + (-2)*e) = 0))
    (hc3 : (((3)*d + (-1)*e) = 0) ∨ (((1)*c + (-3)*d + (2)*e) = 0) ∨ (((2)*c + (-3)*d + (1)*e) = 0) ∨ (((1)*b + (-2)*c + (3)*d + (-2)*e) = 0) ∨ (((1)*b + (-1)*c + (3)*d + (-1)*e) = 0) ∨ (((1)*b + (-3)*d + (2)*e) = 0) ∨ (((1)*b + (3)*d + (-2)*e) = 0) ∨ (((1)*b + (1)*c + (-3)*d + (1)*e) = 0) ∨ (((1)*b + (2)*c + (-3)*d + (2)*e) = 0) ∨ (((1)*b + (2)*c + (-2)*d + (1)*e) = 0) ∨ (((1)*a + (2)*c + (-2)*d + (1)*e) = 0) ∨ (((1)*a + (1)*b + (1)*c + (-2)*d + (1)*e) = 0) ∨ (((1)*a + (1)*b + (1)*c + (2)*d + (-1)*e) = 0) ∨ (((2)*a + (-1)*b + (2)*c + (-1)*d) = 0) ∨ (((2)*a + (2)*c + (1)*d + (-1)*e) = 0) ∨ (((2)*a + (1)*b + (1)*c + (1)*d + (-1)*e) = 0) ∨ (((2)*a + (1)*b + (2)*c + (-1)*d) = 0) ∨ (((2)*a + (1)*b + (2)*c + (-1)*e) = 0) ∨ (((2)*a + (1)*b + (2)*c + (1)*d + (-2)*e) = 0))
    (hc4 : ((1)*d + (1)*e) ≠ 0)
    (hc5 : ((1)*c + (-1)*d) ≠ 0)
    (hc6 : ((1)*b + (-2)*c + (1)*e) ≠ 0)
    (hc7 : ((1)*b + (-2)*c + (2)*d + (-1)*e) ≠ 0)
    (hc8 : ((1)*b + (1)*c + (-1)*e) ≠ 0)
    (hc9 : ((1)*b + (2)*c + (-1)*e) ≠ 0)
    (hc10 : ((2)*b + (-1)*c + (-2)*d + (1)*e) ≠ 0)
    (hc11 : ((2)*b + (1)*c + (-1)*e) ≠ 0)
    (hc12 : ((1)*a + (-2)*b + (-2)*c + (-1)*d + (2)*e) ≠ 0)
    (hc13 : ((1)*a + (-2)*b + (-2)*c + (1)*e) ≠ 0)
    (hc14 : ((1)*a + (-2)*b + (-1)*c + (-1)*d + (1)*e) ≠ 0)
    (hc15 : ((1)*a + (-2)*b + (1)*c + (1)*d + (-1)*e) ≠ 0)
    (hc16 : ((1)*a + (-1)*b + (-2)*c + (-2)*d + (2)*e) ≠ 0)
    (hc17 : ((1)*a + (-1)*b + (-2)*c + (-1)*d + (1)*e) ≠ 0)
    (hc18 : ((1)*a + (-1)*b + (-1)*c + (2)*d + (-1)*e) ≠ 0)
    (hc19 : ((1)*a + (-1)*b + (2)*c + (1)*d + (-1)*e) ≠ 0)
    (hc20 : ((1)*a + (-2)*c + (2)*d + (-1)*e) ≠ 0)
    (hc21 : ((1)*a + (-1)*c) ≠ 0)
    (hc22 : ((1)*a + (1)*c + (-1)*d) ≠ 0)
    (hc23 : ((1)*a + (1)*c + (-1)*d + (1)*e) ≠ 0)
    (hc24 : ((1)*a + (2)*c + (-1)*d) ≠ 0)
    (hc25 : ((1)*a + (1)*b + (1)*d + (-1)*e) ≠ 0)
    (hc26 : ((1)*a + (1)*b + (1)*c + (-1)*d) ≠ 0)
    (hc27 : ((1)*a + (1)*b + (2)*c + (-2)*d) ≠ 0)
    (hc28 : ((1)*a + (1)*b + (2)*c + (-1)*d + (-1)*e) ≠ 0)
    (hc29 : ((1)*a + (2)*b + (-1)*c) ≠ 0)
    (hc30 : ((1)*a + (2)*b + (-1)*d) ≠ 0)
    (hc31 : ((1)*a + (2)*b + (1)*c + (-2)*d) ≠ 0)
    (hc32 : ((2)*a + (-1)*b + (1)*c + (2)*d + (-2)*e) ≠ 0)
    (hc33 : ((2)*a + (-1)*b + (2)*c + (-1)*e) ≠ 0)
    (hc34 : ((2)*a + (1)*b + (1)*c + (-2)*d) ≠ 0)
    (hc35 : 0 < ((-1)*a + (1)*b))
    (hc36 : 0 < ((-1)*b + (1)*e))
    (hc37 : 0 < ((-1)*b + (1)*d))
    (hc38 : 0 < ((-1)*b + (1)*c))
    (hc39 : 0 < ((-1)*c + (1)*e))
    (hc40 : 0 < ((-1)*c + (1)*d))
    (hc41 : 0 < ((-1)*d + (1)*e))
    (hc42 : 0 < ((2)*c + (1)*d + (-1)*e))
    (hc43 : 0 < ((1)*b + (-1)*c + (-1)*d + (1)*e))
    (hc44 : 0 < ((1)*b + (1)*c + (1)*d + (-1)*e))
    (hc45 : 0 < ((2)*b + (1)*d + (-1)*e))
    (hc46 : 0 < ((2)*b + (1)*c + (-1)*d))
    (hc47 : 0 < ((2)*b + (1)*c + (-1)*e))
    (hc48 : 0 < ((2)*a + (-1)*b + (-1)*c + (-1)*d + (1)*e))
    (hc49 : 0 < ((2)*a + (-1)*b + (1)*c + (1)*d + (-1)*e))
    (hc50 : 0 < ((2)*a + (1)*d + (-1)*e))
    (hc51 : 0 < ((2)*a + (1)*c + (-1)*d))
    (hc52 : 0 < ((2)*a + (1)*c + (-1)*e))
    (hc53 : 0 < ((2)*a + (1)*b + (-1)*c))
    (hc54 : 0 < ((2)*a + (1)*b + (-1)*d))
    (hc55 : 0 < ((2)*a + (1)*b + (-1)*e))
    (hr : ((3)*a + (-1)*b) = 0) : False := by
  have hC : Constraints a b c d e := ⟨hc0, hc1, hc2, hc3, hc4, hc5, hc6, hc7, hc8, hc9, hc10, hc11, hc12, hc13, hc14, hc15, hc16, hc17, hc18, hc19, hc20, hc21, hc22, hc23, hc24, hc25, hc26, hc27, hc28, hc29, hc30, hc31, hc32, hc33, hc34, hc35, hc36, hc37, hc38, hc39, hc40, hc41, hc42, hc43, hc44, hc45, hc46, hc47, hc48, hc49, hc50, hc51, hc52, hc53, hc54, hc55⟩
  exact node83 a b c d e hC hr
end Odd19Branch9


namespace Odd19Branch17

def Constraints (a b c d e : Int) : Prop :=
  (0 < ((-1)*a + (1)*b)) ∧ (0 < ((2)*a + (1)*c + (-1)*e))

private theorem node0 (a b c d e : Int) (hC : Constraints a b c d e) (h0 : ((3)*a + (1)*b + (2)*c + (-2)*e) = 0) : False := by
  have hp0 : 0 < ((2)*a + (1)*c + (-1)*e) := hC.2
  have hp1 : 0 < ((-1)*a + (1)*b) := hC.1
  clear hC
  omega

theorem odd19_branch_17 (a b c d e : Int)
    (hc0 : 0 < ((-1)*a + (1)*b))
    (hc1 : 0 < ((2)*a + (1)*c + (-1)*e))
    (hr : ((3)*a + (1)*b + (2)*c + (-2)*e) = 0) : False := by
  have hC : Constraints a b c d e := ⟨hc0, hc1⟩
  exact node0 a b c d e hC hr
end Odd19Branch17

theorem odd19_six_root_branches :
  (∀ (a b c d e : Int)
    (hc0 : 0 < ((-1)*b + (1)*c + (-1)*d + (1)*e))
    (hc1 : 0 < ((2)*b + (1)*c + (-1)*d))
    (hr : ((1)*b + (2)*c + (-2)*d + (1)*e) = 0), False) ∧
  (∀ (a b c d e : Int)
    (hc0 : 0 < ((-1)*b + (1)*c))
    (hc1 : 0 < ((2)*a + (1)*b + (-1)*d))
    (hr : ((2)*a + (-1)*b + (2)*c + (-1)*d) = 0), False) ∧
  (∀ (a b c d e : Int)
    (hc0 : 0 < ((2)*c + (1)*d + (-1)*e))
    (hc1 : 0 < ((2)*a + (1)*b + (-1)*c))
    (hr : ((2)*a + (1)*b + (1)*c + (1)*d + (-1)*e) = 0), False) ∧
  (∀ (a b c d e : Int)
    (hc0 : 0 < ((2)*c + (1)*d + (-1)*e))
    (hc1 : 0 < ((2)*a + (1)*b + (-1)*d))
    (hr : ((2)*a + (1)*b + (2)*c + (-1)*e) = 0), False) ∧
  (∀ (a b c d e : Int)
    (hc0 : (((1)*b + (-1)*c + (-2)*d + (2)*e) = 0) ∨ (((2)*b + (1)*c + (-2)*d + (1)*e) = 0) ∨ (((1)*a + (-2)*b + (-1)*c + (2)*d) = 0) ∨ (((1)*a + (-2)*b + (1)*c + (2)*d + (-2)*e) = 0) ∨ (((1)*a + (-1)*c + (-2)*d + (2)*e) = 0) ∨ (((1)*a + (1)*b + (1)*c + (-2)*d + (1)*e) = 0) ∨ (((1)*a + (2)*b + (-1)*c + (-2)*d + (2)*e) = 0) ∨ (((1)*a + (2)*b + (-1)*c + (-1)*d + (1)*e) = 0) ∨ (((1)*a + (2)*b + (-2)*d + (1)*e) = 0) ∨ (((2)*a + (1)*b + (-1)*c + (-1)*d + (1)*e) = 0) ∨ (((2)*a + (1)*b + (1)*c + (1)*d + (-1)*e) = 0) ∨ (((2)*a + (2)*b + (1)*c + (-1)*d) = 0) ∨ (((2)*a + (2)*b + (1)*c + (-1)*e) = 0) ∨ (((3)*a + (-1)*c) = 0) ∨ (((3)*a + (-1)*e) = 0) ∨ (((3)*a + (1)*c + (-2)*e) = 0) ∨ (((3)*a + (1)*b + (-1)*c + (-1)*e) = 0) ∨ (((3)*a + (1)*b + (-2)*e) = 0) ∨ (((3)*a + (1)*b + (1)*c + (-1)*e) = 0) ∨ (((3)*a + (2)*b + (-1)*c + (-2)*e) = 0) ∨ (((3)*a + (2)*b + (-1)*c) = 0) ∨ (((3)*a + (2)*b + (-1)*e) = 0) ∨ (((3)*a + (2)*b + (1)*c + (-2)*e) = 0))
    (hc1 : (((1)*a + (-2)*b + (2)*c + (-2)*d + (1)*e) = 0) ∨ (((1)*a + (-2)*b + (2)*c + (-1)*d) = 0) ∨ (((1)*a + (-2)*b + (2)*c + (-1)*e) = 0) ∨ (((1)*a + (2)*c + (-2)*d + (1)*e) = 0) ∨ (((1)*a + (1)*b + (1)*c + (-2)*d + (1)*e) = 0) ∨ (((1)*a + (2)*b + (-2)*c + (1)*e) = 0) ∨ (((1)*a + (2)*b + (-2)*c + (1)*d) = 0) ∨ (((1)*a + (2)*b + (-2)*c + (2)*d + (-1)*e) = 0) ∨ (((1)*a + (2)*b + (-1)*c + (-1)*d + (1)*e) = 0) ∨ (((1)*a + (2)*b + (-2)*d + (1)*e) = 0) ∨ (((2)*a + (1)*c + (-2)*d + (1)*e) = 0) ∨ (((2)*a + (1)*b + (-1)*c + (-1)*d + (1)*e) = 0) ∨ (((2)*a + (1)*b + (-2)*d + (1)*e) = 0) ∨ (((3)*a + (-2)*d + (1)*e) = 0) ∨ (((3)*a + (-1)*d) = 0) ∨ (((3)*a + (-1)*e) = 0) ∨ (((3)*a + (1)*b + (-2)*d) = 0) ∨ (((3)*a + (1)*b + (-1)*d + (-1)*e) = 0) ∨ (((3)*a + (2)*b + (-2)*d + (-1)*e) = 0) ∨ (((3)*a + (2)*b + (-2)*d + (1)*e) = 0) ∨ (((3)*a + (2)*b + (-1)*d) = 0) ∨ (((3)*a + (2)*b + (-1)*e) = 0))
    (hc2 : (((3)*c + (-1)*d) = 0) ∨ (((3)*c + (-1)*e) = 0) ∨ (((3)*c + (1)*d + (-2)*e) = 0) ∨ (((1)*b + (-3)*c + (-1)*d + (1)*e) = 0) ∨ (((1)*b + (-3)*c + (2)*e) = 0) ∨ (((1)*b + (-3)*c + (1)*d + (1)*e) = 0) ∨ (((1)*b + (-2)*c + (-1)*d + (2)*e) = 0) ∨ (((2)*b + (-3)*c + (-1)*d + (2)*e) = 0) ∨ (((2)*b + (-3)*c + (1)*e) = 0) ∨ (((2)*b + (-3)*c + (1)*d) = 0) ∨ (((1)*a + (1)*b + (2)*c + (1)*d + (-1)*e) = 0) ∨ (((1)*a + (2)*b + (-2)*c + (1)*e) = 0) ∨ (((1)*a + (2)*b + (-2)*c + (1)*d) = 0) ∨ (((1)*a + (2)*b + (-1)*c + (-1)*d + (1)*e) = 0) ∨ (((2)*a + (1)*b + (1)*c + (1)*d + (-1)*e) = 0) ∨ (((2)*a + (2)*b + (1)*d + (-1)*e) = 0) ∨ (((2)*a + (2)*b + (1)*c + (-1)*d) = 0) ∨ (((2)*a + (2)*b + (1)*c + (-1)*e) = 0) ∨ (((2)*a + (2)*b + (1)*c + (1)*d + (-2)*e) = 0))
    (hc3 : (((3)*d + (-1)*e) = 0) ∨ (((1)*c + (-3)*d + (2)*e) = 0) ∨ (((2)*c + (-3)*d + (1)*e) = 0) ∨ (((1)*b + (-2)*c + (3)*d + (-2)*e) = 0) ∨ (((1)*b + (-1)*c + (3)*d + (-1)*e) = 0) ∨ (((1)*b + (-3)*d + (2)*e) = 0) ∨ (((1)*b + (3)*d + (-2)*e) = 0) ∨ (((1)*b + (1)*c + (-3)*d + (1)*e) = 0) ∨ (((1)*b + (2)*c + (-3)*d + (2)*e) = 0) ∨ (((1)*b + (2)*c + (-2)*d + (1)*e) = 0) ∨ (((1)*a + (2)*c + (-2)*d + (1)*e) = 0) ∨ (((1)*a + (1)*b + (1)*c + (-2)*d + (1)*e) = 0) ∨ (((1)*a + (1)*b + (1)*c + (2)*d + (-1)*e) = 0) ∨ (((2)*a + (-1)*b + (2)*c + (-1)*d) = 0) ∨ (((2)*a + (2)*c + (1)*d + (-1)*e) = 0) ∨ (((2)*a + (1)*b + (1)*c + (1)*d + (-1)*e) = 0) ∨ (((2)*a + (1)*b + (2)*c + (-1)*d) = 0) ∨ (((2)*a + (1)*b + (2)*c + (-1)*e) = 0) ∨ (((2)*a + (1)*b + (2)*c + (1)*d + (-2)*e) = 0))
    (hc4 : ((1)*d + (1)*e) ≠ 0)
    (hc5 : ((1)*c + (-1)*d) ≠ 0)
    (hc6 : ((1)*b + (-2)*c + (1)*e) ≠ 0)
    (hc7 : ((1)*b + (-2)*c + (2)*d + (-1)*e) ≠ 0)
    (hc8 : ((1)*b + (1)*c + (-1)*e) ≠ 0)
    (hc9 : ((1)*b + (2)*c + (-1)*e) ≠ 0)
    (hc10 : ((2)*b + (-1)*c + (-2)*d + (1)*e) ≠ 0)
    (hc11 : ((2)*b + (1)*c + (-1)*e) ≠ 0)
    (hc12 : ((1)*a + (-2)*b + (-2)*c + (-1)*d + (2)*e) ≠ 0)
    (hc13 : ((1)*a + (-2)*b + (-2)*c + (1)*e) ≠ 0)
    (hc14 : ((1)*a + (-2)*b + (-1)*c + (-1)*d + (1)*e) ≠ 0)
    (hc15 : ((1)*a + (-2)*b + (1)*c + (1)*d + (-1)*e) ≠ 0)
    (hc16 : ((1)*a + (-1)*b + (-2)*c + (-2)*d + (2)*e) ≠ 0)
    (hc17 : ((1)*a + (-1)*b + (-2)*c + (-1)*d + (1)*e) ≠ 0)
    (hc18 : ((1)*a + (-1)*b + (-1)*c + (2)*d + (-1)*e) ≠ 0)
    (hc19 : ((1)*a + (-1)*b + (2)*c + (1)*d + (-1)*e) ≠ 0)
    (hc20 : ((1)*a + (-2)*c + (2)*d + (-1)*e) ≠ 0)
    (hc21 : ((1)*a + (-1)*c) ≠ 0)
    (hc22 : ((1)*a + (1)*c + (-1)*d) ≠ 0)
    (hc23 : ((1)*a + (1)*c + (-1)*d + (1)*e) ≠ 0)
    (hc24 : ((1)*a + (2)*c + (-1)*d) ≠ 0)
    (hc25 : ((1)*a + (1)*b + (1)*d + (-1)*e) ≠ 0)
    (hc26 : ((1)*a + (1)*b + (1)*c + (-1)*d) ≠ 0)
    (hc27 : ((1)*a + (1)*b + (2)*c + (-2)*d) ≠ 0)
    (hc28 : ((1)*a + (1)*b + (2)*c + (-1)*d + (-1)*e) ≠ 0)
    (hc29 : ((1)*a + (2)*b + (-1)*c) ≠ 0)
    (hc30 : ((1)*a + (2)*b + (-1)*d) ≠ 0)
    (hc31 : ((1)*a + (2)*b + (1)*c + (-2)*d) ≠ 0)
    (hc32 : ((2)*a + (-1)*b + (1)*c + (2)*d + (-2)*e) ≠ 0)
    (hc33 : ((2)*a + (-1)*b + (2)*c + (-1)*e) ≠ 0)
    (hc34 : ((2)*a + (1)*b + (1)*c + (-2)*d) ≠ 0)
    (hc35 : 0 < ((-1)*a + (1)*b))
    (hc36 : 0 < ((-1)*b + (1)*e))
    (hc37 : 0 < ((-1)*b + (1)*d))
    (hc38 : 0 < ((-1)*b + (1)*c))
    (hc39 : 0 < ((-1)*c + (1)*e))
    (hc40 : 0 < ((-1)*c + (1)*d))
    (hc41 : 0 < ((-1)*d + (1)*e))
    (hc42 : 0 < ((2)*c + (1)*d + (-1)*e))
    (hc43 : 0 < ((1)*b + (-1)*c + (-1)*d + (1)*e))
    (hc44 : 0 < ((1)*b + (1)*c + (1)*d + (-1)*e))
    (hc45 : 0 < ((2)*b + (1)*d + (-1)*e))
    (hc46 : 0 < ((2)*b + (1)*c + (-1)*d))
    (hc47 : 0 < ((2)*b + (1)*c + (-1)*e))
    (hc48 : 0 < ((2)*a + (-1)*b + (-1)*c + (-1)*d + (1)*e))
    (hc49 : 0 < ((2)*a + (-1)*b + (1)*c + (1)*d + (-1)*e))
    (hc50 : 0 < ((2)*a + (1)*d + (-1)*e))
    (hc51 : 0 < ((2)*a + (1)*c + (-1)*d))
    (hc52 : 0 < ((2)*a + (1)*c + (-1)*e))
    (hc53 : 0 < ((2)*a + (1)*b + (-1)*c))
    (hc54 : 0 < ((2)*a + (1)*b + (-1)*d))
    (hc55 : 0 < ((2)*a + (1)*b + (-1)*e))
    (hr : ((3)*a + (-1)*b) = 0), False) ∧
  (∀ (a b c d e : Int)
    (hc0 : 0 < ((-1)*a + (1)*b))
    (hc1 : 0 < ((2)*a + (1)*c + (-1)*e))
    (hr : ((3)*a + (1)*b + (2)*c + (-2)*e) = 0), False) := by
  exact ⟨Odd19Branch0.odd19_branch_0, Odd19Branch5.odd19_branch_5, Odd19Branch6.odd19_branch_6, Odd19Branch8.odd19_branch_8, Odd19Branch9.odd19_branch_9, Odd19Branch17.odd19_branch_17⟩
