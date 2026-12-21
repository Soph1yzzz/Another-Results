import Std

namespace Odd19Branch16

structure Constraints (a b c d e : Int) : Prop where
  hc0 : (((3)*c + (-1)*d) = 0) ∨ (((3)*c + (-1)*e) = 0) ∨ (((3)*c + (1)*d + (-2)*e) = 0) ∨ (((1)*a + (-1)*b + (-2)*c + (2)*e) = 0) ∨ (((1)*a + (-1)*b + (-2)*c + (1)*d + (1)*e) = 0) ∨ (((1)*a + (-3)*c + (-1)*d + (1)*e) = 0) ∨ (((1)*a + (-3)*c + (2)*e) = 0) ∨ (((1)*a + (-3)*c + (1)*d + (1)*e) = 0) ∨ (((1)*a + (-2)*c + (-1)*d + (2)*e) = 0) ∨ (((1)*a + (1)*b + (2)*c + (1)*d + (-1)*e) = 0) ∨ (((1)*a + (2)*b + (1)*c + (1)*d + (-1)*e) = 0) ∨ (((2)*a + (-3)*c + (-1)*d + (2)*e) = 0) ∨ (((2)*a + (-3)*c + (1)*e) = 0) ∨ (((2)*a + (-3)*c + (1)*d) = 0) ∨ (((2)*a + (1)*b + (-2)*c + (1)*e) = 0) ∨ (((2)*a + (1)*b + (-2)*c + (1)*d) = 0) ∨ (((2)*a + (1)*b + (-1)*c + (-1)*d + (1)*e) = 0) ∨ (((2)*a + (2)*b + (1)*d + (-1)*e) = 0) ∨ (((2)*a + (2)*b + (1)*c + (-1)*d) = 0) ∨ (((2)*a + (2)*b + (1)*c + (-1)*e) = 0) ∨ (((2)*a + (2)*b + (1)*c + (1)*d + (-2)*e) = 0)
  hc1 : (((3)*c + (-1)*d) = 0) ∨ (((3)*c + (-1)*e) = 0) ∨ (((3)*c + (1)*d + (-2)*e) = 0) ∨ (((1)*b + (-3)*c + (-1)*d + (1)*e) = 0) ∨ (((1)*b + (-3)*c + (2)*e) = 0) ∨ (((1)*b + (-3)*c + (1)*d + (1)*e) = 0) ∨ (((1)*b + (-2)*c + (-1)*d + (2)*e) = 0) ∨ (((2)*b + (-3)*c + (-1)*d + (2)*e) = 0) ∨ (((2)*b + (-3)*c + (1)*e) = 0) ∨ (((2)*b + (-3)*c + (1)*d) = 0) ∨ (((1)*a + (1)*b + (2)*c + (1)*d + (-1)*e) = 0) ∨ (((1)*a + (2)*b + (-2)*c + (1)*e) = 0) ∨ (((1)*a + (2)*b + (-2)*c + (1)*d) = 0) ∨ (((1)*a + (2)*b + (-1)*c + (-1)*d + (1)*e) = 0) ∨ (((2)*a + (1)*b + (1)*c + (1)*d + (-1)*e) = 0) ∨ (((2)*a + (2)*b + (1)*d + (-1)*e) = 0) ∨ (((2)*a + (2)*b + (1)*c + (-1)*d) = 0) ∨ (((2)*a + (2)*b + (1)*c + (-1)*e) = 0) ∨ (((2)*a + (2)*b + (1)*c + (1)*d + (-2)*e) = 0)
  hc2 : (((3)*d + (-1)*e) = 0) ∨ (((1)*c + (-3)*d + (2)*e) = 0) ∨ (((1)*c + (3)*d + (-2)*e) = 0) ∨ (((1)*b + (-1)*c + (-3)*d + (1)*e) = 0) ∨ (((1)*b + (-1)*c + (-2)*d + (2)*e) = 0) ∨ (((1)*b + (-3)*d + (2)*e) = 0) ∨ (((1)*b + (1)*c + (-3)*d + (1)*e) = 0) ∨ (((2)*b + (-1)*c + (-3)*d + (2)*e) = 0) ∨ (((2)*b + (-3)*d + (1)*e) = 0) ∨ (((2)*b + (1)*c + (-3)*d + (2)*e) = 0) ∨ (((2)*b + (1)*c + (-2)*d + (1)*e) = 0) ∨ (((1)*a + (1)*b + (1)*c + (-2)*d + (1)*e) = 0) ∨ (((1)*a + (1)*b + (1)*c + (2)*d + (-1)*e) = 0) ∨ (((1)*a + (2)*b + (-1)*c + (-1)*d + (1)*e) = 0) ∨ (((1)*a + (2)*b + (-2)*d + (1)*e) = 0) ∨ (((2)*a + (1)*b + (1)*c + (1)*d + (-1)*e) = 0) ∨ (((2)*a + (2)*b + (1)*d + (-1)*e) = 0) ∨ (((2)*a + (2)*b + (1)*c + (-1)*d) = 0) ∨ (((2)*a + (2)*b + (1)*c + (-1)*e) = 0) ∨ (((2)*a + (2)*b + (1)*c + (1)*d + (-2)*e) = 0)
  hc3 : (((3)*d + (-1)*e) = 0) ∨ (((1)*c + (-3)*d + (2)*e) = 0) ∨ (((2)*c + (-3)*d + (1)*e) = 0) ∨ (((1)*b + (-2)*c + (3)*d + (-2)*e) = 0) ∨ (((1)*b + (-1)*c + (3)*d + (-1)*e) = 0) ∨ (((1)*b + (-3)*d + (2)*e) = 0) ∨ (((1)*b + (3)*d + (-2)*e) = 0) ∨ (((1)*b + (1)*c + (-3)*d + (1)*e) = 0) ∨ (((1)*b + (2)*c + (-3)*d + (2)*e) = 0) ∨ (((1)*b + (2)*c + (-2)*d + (1)*e) = 0) ∨ (((1)*a + (2)*c + (-2)*d + (1)*e) = 0) ∨ (((1)*a + (1)*b + (1)*c + (-2)*d + (1)*e) = 0) ∨ (((1)*a + (1)*b + (1)*c + (2)*d + (-1)*e) = 0) ∨ (((2)*a + (-1)*b + (2)*c + (-1)*d) = 0) ∨ (((2)*a + (2)*c + (1)*d + (-1)*e) = 0) ∨ (((2)*a + (1)*b + (1)*c + (1)*d + (-1)*e) = 0) ∨ (((2)*a + (1)*b + (2)*c + (-1)*d) = 0) ∨ (((2)*a + (1)*b + (2)*c + (-1)*e) = 0) ∨ (((2)*a + (1)*b + (2)*c + (1)*d + (-2)*e) = 0)
  hc4 : ((1)*c + (-1)*d) ≠ 0
  hc5 : ((1)*b + (-2)*c + (1)*e) ≠ 0
  hc6 : ((1)*b + (-1)*c + (-1)*d + (1)*e) ≠ 0
  hc7 : ((1)*b + (-1)*c) ≠ 0
  hc8 : ((1)*b + (-1)*d) ≠ 0
  hc9 : ((2)*b + (1)*d + (-1)*e) ≠ 0
  hc10 : ((2)*b + (1)*c + (-1)*e) ≠ 0
  hc11 : ((1)*a + (-2)*b + (-1)*c + (-1)*d + (1)*e) ≠ 0
  hc12 : ((1)*a + (-2)*b + (2)*d + (-1)*e) ≠ 0
  hc13 : ((1)*a + (-1)*b + (-1)*c + (-2)*d + (1)*e) ≠ 0
  hc14 : ((1)*a + (-1)*b + (-1)*c + (2)*d + (-1)*e) ≠ 0
  hc15 : ((1)*a + (-1)*b + (-1)*d + (1)*e) ≠ 0
  hc16 : ((1)*a + (-1)*b) ≠ 0
  hc17 : ((1)*a + (-1)*b + (1)*d + (-1)*e) ≠ 0
  hc18 : ((1)*a + (-1)*b + (1)*c + (-1)*d) ≠ 0
  hc19 : ((1)*a + (-1)*b + (1)*c + (1)*d + (-1)*e) ≠ 0
  hc20 : ((1)*a + (-2)*c + (2)*d + (-1)*e) ≠ 0
  hc21 : ((1)*a + (-1)*c + (-1)*d + (1)*e) ≠ 0
  hc22 : ((1)*a + (-1)*c) ≠ 0
  hc23 : ((1)*a + (-1)*c + (1)*d + (-1)*e) ≠ 0
  hc24 : ((1)*a + (-2)*d + (1)*e) ≠ 0
  hc25 : ((1)*a + (-1)*d) ≠ 0
  hc26 : ((1)*a + (1)*d + (-1)*e) ≠ 0
  hc27 : ((1)*a + (1)*c + (-2)*d) ≠ 0
  hc28 : ((1)*a + (1)*c) ≠ 0
  hc29 : ((1)*a + (2)*c + (-1)*d) ≠ 0
  hc30 : ((1)*a + (1)*b + (-1)*c + (-1)*d) ≠ 0
  hc31 : ((1)*a + (1)*b + (-1)*c + (2)*d + (-1)*e) ≠ 0
  hc32 : ((1)*a + (1)*b) ≠ 0
  hc33 : ((1)*a + (1)*b + (2)*c + (-2)*d) ≠ 0
  hc34 : ((1)*a + (2)*b + (-1)*c + (1)*d + (-1)*e) ≠ 0
  hc35 : ((2)*a + (-1)*b + (1)*c + (2)*d + (-2)*e) ≠ 0
  hc36 : ((2)*a + (-1)*b + (2)*c + (1)*d + (-2)*e) ≠ 0
  hc37 : ((2)*a + (-1)*c + (-1)*d) ≠ 0
  hc38 : ((2)*a + (1)*c + (1)*d + (-2)*e) ≠ 0
  hc39 : ((2)*a + (1)*b + (-1)*c + (2)*d + (-2)*e) ≠ 0
  hc40 : 0 < ((-1)*a + (1)*b)
  hc41 : 0 < ((-1)*b + (1)*d)
  hc42 : 0 < ((-1)*b + (1)*c)
  hc43 : 0 < ((-1)*c + (1)*e)
  hc44 : 0 < ((-1)*c + (1)*d)
  hc45 : 0 < ((-1)*d + (1)*e)
  hc46 : 0 < ((2)*c + (1)*d + (-1)*e)
  hc47 : 0 < ((1)*b + (1)*c + (1)*d + (-1)*e)
  hc48 : 0 < ((2)*b + (1)*d + (-1)*e)
  hc49 : 0 < ((2)*b + (1)*c + (-1)*d)
  hc50 : 0 < ((2)*b + (1)*c + (-1)*e)
  hc51 : 0 < ((1)*a)
  hc52 : 0 < ((2)*a + (1)*d + (-1)*e)
  hc53 : 0 < ((2)*a + (1)*c + (-1)*d)
  hc54 : 0 < ((2)*a + (1)*c + (-1)*e)
  hc55 : 0 < ((2)*a + (1)*b + (-1)*c)
  hc56 : 0 < ((2)*a + (1)*b + (-1)*c + (1)*d + (-1)*e)
  hc57 : 0 < ((2)*a + (1)*b + (-1)*d)
  hc58 : 0 < ((2)*a + (1)*b + (-1)*e)

private theorem node0 (a b c d e : Int) (hC : Constraints a b c d e) (h0 : ((3)*a + (1)*b + (1)*c + (-1)*e) = 0) (h1 : ((3)*d + (-1)*e) = 0) : False := by
  have hp0 : 0 < ((2)*b + (1)*d + (-1)*e) := hC.hc48
  have hp1 : 0 < ((-1)*b + (1)*d) := hC.hc41
  clear hC
  omega

private theorem node1 (a b c d e : Int) (hC : Constraints a b c d e) (h0 : ((3)*a + (1)*b + (3)*d + (-3)*e) = 0) (h1 : ((1)*c + (-3)*d + (2)*e) = 0) : False := by
  have hp0 : 0 < ((2)*b + (1)*c + (-1)*e) := hC.hc50
  have hp1 : 0 < ((2)*a + (1)*d + (-1)*e) := hC.hc52
  clear hC
  omega

private theorem node2 (a b c d e : Int) (hC : Constraints a b c d e) (h0 : ((6)*a + (2)*b + (3)*d + (-3)*e) = 0) (h1 : ((2)*c + (-3)*d + (1)*e) = 0) : False := by
  have hp0 : 0 < ((2)*b + (1)*c + (-1)*e) := hC.hc50
  have hp1 : 0 < ((2)*a + (1)*c + (-1)*d) := hC.hc53
  clear hC
  omega

private theorem node3 (a b c d e : Int) (hC : Constraints a b c d e) (h0 : ((1)*a + (1)*c) = 0) (h1 : ((1)*b + (-2)*c + (-1)*e) = 0) (h2 : ((3)*d + (-1)*e) = 0) : False := by
  have hz : ((1)*a + (1)*c) ≠ 0 := hC.hc28
  clear hC
  omega

private theorem node4 (a b c d e : Int) (hC : Constraints a b c d e) (h0 : ((3)*a + (6)*d + (-5)*e) = 0) (h1 : ((1)*b + (-3)*d + (2)*e) = 0) (h2 : ((1)*c + (-3)*d + (2)*e) = 0) : False := by
  have hz : ((1)*b + (-1)*c) ≠ 0 := hC.hc7
  clear hC
  omega

private theorem node5 (a b c d e : Int) (hC : Constraints a b c d e) (h0 : ((3)*a + (-12)*d + (7)*e) = 0) (h1 : ((1)*b + (9)*d + (-6)*e) = 0) (h2 : ((1)*c + (3)*d + (-2)*e) = 0) : False := by
  have hp0 : 0 < ((2)*a + (1)*b + (-1)*d) := hC.hc57
  have hp1 : 0 < ((-1)*b + (1)*c) := hC.hc42
  clear hC
  omega

private theorem node6 (a b c d e : Int) (hC : Constraints a b c d e) (h0 : ((3)*a + (15)*d + (-8)*e) = 0) (h1 : ((1)*b + (-9)*d + (4)*e) = 0) (h2 : ((1)*c + (-6)*d + (3)*e) = 0) : False := by
  have hp0 : 0 < ((2)*b + (1)*c + (-1)*e) := hC.hc50
  have hp1 : 0 < ((-1)*b + (1)*d) := hC.hc41
  clear hC
  omega

private theorem node7 (a b c d e : Int) (hC : Constraints a b c d e) (h0 : ((3)*a + (12)*d + (-11)*e) = 0) (h1 : ((1)*b + (-7)*d + (6)*e) = 0) (h2 : ((1)*c + (-5)*d + (4)*e) = 0) : False := by
  have hp0 : 0 < ((2)*b + (1)*c + (-1)*d) := hC.hc49
  have hp1 : 0 < ((2)*a + (1)*b + (-1)*c) := hC.hc55
  clear hC
  omega

private theorem node8 (a b c d e : Int) (hC : Constraints a b c d e) (h0 : ((3)*a + (3)*d + (-2)*e) = 0) (h1 : ((1)*b + (-1)*d) = 0) (h2 : ((1)*c + (-2)*d + (1)*e) = 0) : False := by
  have hz : ((1)*b + (-1)*d) ≠ 0 := hC.hc8
  clear hC
  omega

private theorem node9 (a b c d e : Int) (hC : Constraints a b c d e) (h0 : ((12)*a + (15)*d + (-11)*e) = 0) (h1 : ((2)*b + (-3)*d + (1)*e) = 0) (h2 : ((4)*c + (-9)*d + (5)*e) = 0) : False := by
  have hp0 : 0 < ((-1)*c + (1)*d) := hC.hc44
  have hp1 : 0 < ((-1)*b + (1)*c) := hC.hc42
  clear hC
  omega

private theorem node10 (a b c d e : Int) (hC : Constraints a b c d e) (h0 : ((15)*a + (12)*d + (-13)*e) = 0) (h1 : ((5)*b + (-3)*d + (2)*e) = 0) (h2 : ((5)*c + (-9)*d + (6)*e) = 0) : False := by
  have hp0 : 0 < ((2)*a + (1)*b + (-1)*c) := hC.hc55
  have hp1 : 0 < ((-1)*a + (1)*b) := hC.hc40
  clear hC
  omega

private theorem node11 (a b c d e : Int) (hC : Constraints a b c d e) (h0 : ((15)*a + (9)*d + (-10)*e) = 0) (h1 : ((5)*b + (-1)*d) = 0) (h2 : ((5)*c + (-8)*d + (5)*e) = 0) : False := by
  have hp0 : 0 < ((2)*a + (1)*c + (-1)*e) := hC.hc54
  have hp1 : 0 < ((-1)*c + (1)*d) := hC.hc44
  clear hC
  omega

private theorem node12 (a b c d e : Int) (hC : Constraints a b c d e) (h0 : ((1)*a + (1)*d + (-1)*e) = 0) (h1 : ((3)*b + (-3)*d + (2)*e) = 0) (h2 : ((3)*c + (-6)*d + (4)*e) = 0) : False := by
  have hz : ((1)*a + (1)*d + (-1)*e) ≠ 0 := hC.hc26
  clear hC
  omega

private theorem node13 (a b c d e : Int) (hC : Constraints a b c d e) (h0 : ((1)*a + (-1)*d) = 0) (h1 : ((3)*b + (9)*d + (-4)*e) = 0) (h2 : ((3)*c + (1)*e) = 0) : False := by
  have hz : ((1)*a + (-1)*d) ≠ 0 := hC.hc25
  clear hC
  omega

private theorem node14 (a b c d e : Int) (hC : Constraints a b c d e) (h0 : ((1)*a + (2)*d + (-2)*e) = 0) (h1 : ((3)*b + (-9)*d + (8)*e) = 0) (h2 : ((3)*c + (-9)*d + (7)*e) = 0) : False := by
  have hz : ((2)*a + (-1)*b + (2)*c + (1)*d + (-2)*e) ≠ 0 := hC.hc36
  clear hC
  omega

private theorem node15 (a b c d e : Int) (hC : Constraints a b c d e) (h0 : ((9)*a + (12)*d + (-11)*e) = 0) (h1 : ((9)*b + (-15)*d + (10)*e) = 0) (h2 : ((9)*c + (-21)*d + (14)*e) = 0) : False := by
  have hz : ((2)*a + (-1)*b + (1)*c + (2)*d + (-2)*e) ≠ 0 := hC.hc35
  clear hC
  omega

private theorem node16 (a b c d e : Int) (hC : Constraints a b c d e) (h0 : ((6)*a + (3)*d + (-5)*e) = 0) (h1 : ((3)*b + (1)*e) = 0) (h2 : ((6)*c + (-9)*d + (7)*e) = 0) : False := by
  have hz : ((1)*a + (-1)*b + (1)*c + (-1)*d) ≠ 0 := hC.hc18
  clear hC
  omega

private theorem node17 (a b c d e : Int) (hC : Constraints a b c d e) (h0 : ((9)*a + (6)*d + (-7)*e) = 0) (h1 : ((9)*b + (-3)*d + (2)*e) = 0) (h2 : ((9)*c + (-15)*d + (10)*e) = 0) : False := by
  have hz : ((1)*a + (-1)*b + (1)*d + (-1)*e) ≠ 0 := hC.hc17
  clear hC
  omega

private theorem node18 (a b c d e : Int) (hC : Constraints a b c d e) (h0 : ((9)*a + (3)*d + (-4)*e) = 0) (h1 : ((9)*b + (3)*d + (-4)*e) = 0) (h2 : ((9)*c + (-12)*d + (7)*e) = 0) : False := by
  have hz : ((1)*a + (-1)*b) ≠ 0 := hC.hc16
  clear hC
  omega

private theorem node19 (a b c d e : Int) (hC : Constraints a b c d e) (h0 : ((9)*a + (-1)*e) = 0) (h1 : ((9)*b + (9)*d + (-10)*e) = 0) (h2 : ((9)*c + (-9)*d + (4)*e) = 0) : False := by
  have hz : ((1)*a + (-2)*c + (2)*d + (-1)*e) ≠ 0 := hC.hc20
  clear hC
  omega

private theorem node20 (a b c d e : Int) (hC : Constraints a b c d e) (h0 : ((3)*a + (3)*c + (-3)*d + (1)*e) = 0) (h1 : ((1)*b + (-2)*c + (3)*d + (-2)*e) = 0) : False := by
  have hw : (((3)*d + (-1)*e) = 0) ∨ (((1)*c + (-3)*d + (2)*e) = 0) ∨ (((1)*c + (3)*d + (-2)*e) = 0) ∨ (((1)*b + (-1)*c + (-3)*d + (1)*e) = 0) ∨ (((1)*b + (-1)*c + (-2)*d + (2)*e) = 0) ∨ (((1)*b + (-3)*d + (2)*e) = 0) ∨ (((1)*b + (1)*c + (-3)*d + (1)*e) = 0) ∨ (((2)*b + (-1)*c + (-3)*d + (2)*e) = 0) ∨ (((2)*b + (-3)*d + (1)*e) = 0) ∨ (((2)*b + (1)*c + (-3)*d + (2)*e) = 0) ∨ (((2)*b + (1)*c + (-2)*d + (1)*e) = 0) ∨ (((1)*a + (1)*b + (1)*c + (-2)*d + (1)*e) = 0) ∨ (((1)*a + (1)*b + (1)*c + (2)*d + (-1)*e) = 0) ∨ (((1)*a + (2)*b + (-1)*c + (-1)*d + (1)*e) = 0) ∨ (((1)*a + (2)*b + (-2)*d + (1)*e) = 0) ∨ (((2)*a + (1)*b + (1)*c + (1)*d + (-1)*e) = 0) ∨ (((2)*a + (2)*b + (1)*d + (-1)*e) = 0) ∨ (((2)*a + (2)*b + (1)*c + (-1)*d) = 0) ∨ (((2)*a + (2)*b + (1)*c + (-1)*e) = 0) ∨ (((2)*a + (2)*b + (1)*c + (1)*d + (-2)*e) = 0) := hC.hc2
  rcases hw with hw | hw | hw | hw | hw | hw | hw | hw | hw | hw | hw | hw | hw | hw | hw | hw | hw | hw | hw | hw
  · exact node3 a b c d e hC
      (by clear hC; omega)
      (by clear hC; omega)
      (by clear hC; omega)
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
  · exact node4 a b c d e hC
      (by clear hC; omega)
      (by clear hC; omega)
      (by clear hC; omega)
  · exact node8 a b c d e hC
      (by clear hC; omega)
      (by clear hC; omega)
      (by clear hC; omega)
  · exact node4 a b c d e hC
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
  · exact node13 a b c d e hC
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
  · exact node18 a b c d e hC
      (by clear hC; omega)
      (by clear hC; omega)
      (by clear hC; omega)
  · exact node19 a b c d e hC
      (by clear hC; omega)
      (by clear hC; omega)
      (by clear hC; omega)

private theorem node21 (a b c d e : Int) (hC : Constraints a b c d e) (h0 : ((3)*a + (2)*c + (-3)*d) = 0) (h1 : ((1)*b + (-1)*c + (3)*d + (-1)*e) = 0) : False := by
  have hp0 : 0 < ((1)*b + (1)*c + (1)*d + (-1)*e) := hC.hc47
  have hp1 : 0 < ((-1)*c + (1)*d) := hC.hc44
  clear hC
  omega

private theorem node22 (a b c d e : Int) (hC : Constraints a b c d e) (h0 : ((9)*a + (10)*d + (-9)*e) = 0) (h1 : ((1)*b + (-3)*d + (2)*e) = 0) (h2 : ((3)*c + (-1)*d) = 0) : False := by
  have hp0 : 0 < ((2)*a + (1)*b + (-1)*d) := hC.hc57
  have hp1 : 0 < ((2)*a + (1)*b + (-1)*c) := hC.hc55
  clear hC
  omega

private theorem node23 (a b c d e : Int) (hC : Constraints a b c d e) (h0 : ((9)*a + (9)*d + (-8)*e) = 0) (h1 : ((1)*b + (-3)*d + (2)*e) = 0) (h2 : ((3)*c + (-1)*e) = 0) : False := by
  have hp0 : 0 < ((-1)*c + (1)*e) := hC.hc43
  have hp1 : 0 < ((2)*a + (1)*b + (-1)*d) := hC.hc57
  clear hC
  omega

private theorem node24 (a b c d e : Int) (hC : Constraints a b c d e) (h0 : ((9)*a + (8)*d + (-7)*e) = 0) (h1 : ((1)*b + (-3)*d + (2)*e) = 0) (h2 : ((3)*c + (1)*d + (-2)*e) = 0) : False := by
  have hp0 : 0 < ((2)*a + (1)*c + (-1)*d) := hC.hc53
  have hp1 : 0 < ((2)*a + (1)*b + (-1)*c) := hC.hc55
  clear hC
  omega

private theorem node25 (a b c d e : Int) (hC : Constraints a b c d e) (h0 : ((9)*a + (11)*d + (-10)*e) = 0) (h1 : ((1)*b + (-3)*d + (2)*e) = 0) (h2 : ((3)*c + (-2)*d + (1)*e) = 0) : False := by
  have hp0 : 0 < ((2)*b + (1)*d + (-1)*e) := hC.hc48
  have hp1 : 0 < ((-1)*b + (1)*c) := hC.hc42
  clear hC
  omega

private theorem node26 (a b c d e : Int) (hC : Constraints a b c d e) (h0 : ((3)*a + (4)*d + (-3)*e) = 0) (h1 : ((1)*b + (-3)*d + (2)*e) = 0) (h2 : ((1)*c + (-1)*d) = 0) : False := by
  have hz : ((1)*c + (-1)*d) ≠ 0 := hC.hc4
  clear hC
  omega

private theorem node27 (a b c d e : Int) (hC : Constraints a b c d e) (h0 : ((9)*a + (13)*d + (-10)*e) = 0) (h1 : ((1)*b + (-3)*d + (2)*e) = 0) (h2 : ((3)*c + (-4)*d + (1)*e) = 0) : False := by
  have hp0 : 0 < ((2)*c + (1)*d + (-1)*e) := hC.hc46
  have hp1 : 0 < ((2)*a + (1)*b + (-1)*c) := hC.hc55
  clear hC
  omega

private theorem node28 (a b c d e : Int) (hC : Constraints a b c d e) (h0 : ((9)*a + (14)*d + (-11)*e) = 0) (h1 : ((1)*b + (-3)*d + (2)*e) = 0) (h2 : ((3)*c + (-5)*d + (2)*e) = 0) : False := by
  have hp0 : 0 < ((2)*c + (1)*d + (-1)*e) := hC.hc46
  have hp1 : 0 < ((2)*a + (1)*c + (-1)*e) := hC.hc54
  clear hC
  omega

private theorem node29 (a b c d e : Int) (hC : Constraints a b c d e) (h0 : ((3)*a + (5)*d + (-4)*e) = 0) (h1 : ((1)*b + (-3)*d + (2)*e) = 0) (h2 : ((1)*c + (-2)*d + (1)*e) = 0) : False := by
  have hz : ((1)*b + (-1)*c + (-1)*d + (1)*e) ≠ 0 := hC.hc6
  clear hC
  omega

private theorem node30 (a b c d e : Int) (hC : Constraints a b c d e) (h0 : ((9)*a + (16)*d + (-13)*e) = 0) (h1 : ((1)*b + (-3)*d + (2)*e) = 0) (h2 : ((3)*c + (-7)*d + (4)*e) = 0) : False := by
  have hp0 : 0 < ((2)*a + (1)*b + (-1)*c + (1)*d + (-1)*e) := hC.hc56
  have hp1 : 0 < ((2)*c + (1)*d + (-1)*e) := hC.hc46
  clear hC
  omega

private theorem node31 (a b c d e : Int) (hC : Constraints a b c d e) (h0 : ((5)*a + (2)*d + (-3)*e) = 0) (h1 : ((1)*b + (-3)*d + (2)*e) = 0) (h2 : ((5)*c + (9)*d + (-6)*e) = 0) : False := by
  have hz : ((2)*a + (-1)*c + (-1)*d) ≠ 0 := hC.hc37
  clear hC
  omega

private theorem node32 (a b c d e : Int) (hC : Constraints a b c d e) (h0 : ((19)*a + (-9)*e) = 0) (h1 : ((19)*b + (11)*e) = 0) (h2 : ((19)*c + (-3)*e) = 0) (h3 : ((19)*d + (-9)*e) = 0) : False := by
  have hz : ((1)*a + (-1)*d) ≠ 0 := hC.hc25
  clear hC
  omega

private theorem node33 (a b c d e : Int) (hC : Constraints a b c d e) (h0 : ((3)*a + (-1)*e) = 0) (h1 : ((3)*b + (1)*e) = 0) (h2 : ((3)*c + (-1)*e) = 0) (h3 : ((9)*d + (-5)*e) = 0) : False := by
  have hz : ((1)*a + (1)*b) ≠ 0 := hC.hc32
  clear hC
  omega

private theorem node34 (a b c d e : Int) (hC : Constraints a b c d e) (h0 : ((13)*a + (-3)*e) = 0) (h1 : ((13)*b + (2)*e) = 0) (h2 : ((13)*c + (-6)*e) = 0) (h3 : ((13)*d + (-8)*e) = 0) : False := by
  have hz : ((1)*a + (-2)*d + (1)*e) ≠ 0 := hC.hc24
  clear hC
  omega

private theorem node35 (a b c d e : Int) (hC : Constraints a b c d e) (h0 : ((21)*a + (1)*e) = 0) (h1 : ((3)*b + (-1)*e) = 0) (h2 : ((21)*c + (-17)*e) = 0) (h3 : ((9)*d + (-7)*e) = 0) : False := by
  have hp0 : 0 < ((-1)*a + (1)*b) := hC.hc40
  have hp1 : 0 < ((1)*a) := hC.hc51
  clear hC
  omega

private theorem node36 (a b c d e : Int) (hC : Constraints a b c d e) (h0 : ((1)*a) = 0) (h1 : ((4)*b + (-1)*e) = 0) (h2 : ((4)*c + (-3)*e) = 0) (h3 : ((4)*d + (-3)*e) = 0) : False := by
  have hz : ((1)*a + (1)*b + (-1)*c + (2)*d + (-1)*e) ≠ 0 := hC.hc31
  clear hC
  omega

private theorem node37 (a b c d e : Int) (hC : Constraints a b c d e) (h0 : ((8)*a + (-3)*e) = 0) (h1 : ((32)*b + (13)*e) = 0) (h2 : ((32)*c + (-9)*e) = 0) (h3 : ((32)*d + (-17)*e) = 0) : False := by
  have hp0 : 0 < ((-1)*a + (1)*b) := hC.hc40
  have hp1 : 0 < ((1)*a) := hC.hc51
  clear hC
  omega

private theorem node38 (a b c d e : Int) (hC : Constraints a b c d e) (h0 : ((19)*a + (-1)*e) = 0) (h1 : ((19)*b + (-3)*e) = 0) (h2 : ((19)*c + (-13)*e) = 0) (h3 : ((57)*d + (-41)*e) = 0) : False := by
  have hz : ((2)*b + (1)*c + (-1)*e) ≠ 0 := hC.hc10
  clear hC
  omega

private theorem node39 (a b c d e : Int) (hC : Constraints a b c d e) (h0 : ((25)*a + (-3)*e) = 0) (h1 : ((25)*b + (-1)*e) = 0) (h2 : ((5)*c + (-3)*e) = 0) (h3 : ((25)*d + (-17)*e) = 0) : False := by
  have hz : ((1)*a + (-1)*b + (1)*c + (-1)*d) ≠ 0 := hC.hc18
  clear hC
  omega

private theorem node40 (a b c d e : Int) (hC : Constraints a b c d e) (h0 : ((49)*a + (-3)*e) = 0) (h1 : ((7)*b + (-1)*e) = 0) (h2 : ((49)*c + (-33)*e) = 0) (h3 : ((7)*d + (-5)*e) = 0) : False := by
  have hz : ((2)*b + (1)*d + (-1)*e) ≠ 0 := hC.hc9
  clear hC
  omega

private theorem node41 (a b c d e : Int) (hC : Constraints a b c d e) (h0 : ((23)*a + (-9)*e) = 0) (h1 : ((23)*b + (10)*e) = 0) (h2 : ((23)*c + (-6)*e) = 0) (h3 : ((23)*d + (-12)*e) = 0) : False := by
  have hz : ((2)*a + (-1)*c + (-1)*d) ≠ 0 := hC.hc37
  clear hC
  omega

private theorem node42 (a b c d e : Int) (hC : Constraints a b c d e) (h0 : ((19)*a + (-3)*e) = 0) (h1 : ((38)*b + (1)*e) = 0) (h2 : ((38)*c + (-21)*e) = 0) (h3 : ((38)*d + (-25)*e) = 0) : False := by
  have hz : ((1)*a + (-2)*b + (-1)*c + (-1)*d + (1)*e) ≠ 0 := hC.hc11
  clear hC
  omega

private theorem node43 (a b c d e : Int) (hC : Constraints a b c d e) (h0 : ((23)*a + (-5)*e) = 0) (h1 : ((23)*b + (3)*e) = 0) (h2 : ((23)*c + (-11)*e) = 0) (h3 : ((69)*d + (-43)*e) = 0) : False := by
  have hp0 : 0 < ((-1)*a + (1)*b) := hC.hc40
  have hp1 : 0 < ((1)*a) := hC.hc51
  clear hC
  omega

private theorem node44 (a b c d e : Int) (hC : Constraints a b c d e) (h0 : ((31)*a + (-9)*e) = 0) (h1 : ((31)*b + (8)*e) = 0) (h2 : ((31)*c + (-12)*e) = 0) (h3 : ((31)*d + (-18)*e) = 0) : False := by
  have hz : ((1)*a + (-1)*b + (-1)*c + (-2)*d + (1)*e) ≠ 0 := hC.hc13
  clear hC
  omega

private theorem node45 (a b c d e : Int) (hC : Constraints a b c d e) (h0 : ((11)*a + (-1)*e) = 0) (h1 : ((11)*b + (-1)*e) = 0) (h2 : ((11)*c + (-7)*e) = 0) (h3 : ((33)*d + (-23)*e) = 0) : False := by
  have hz : ((1)*a + (-1)*b) ≠ 0 := hC.hc16
  clear hC
  omega

private theorem node46 (a b c d e : Int) (hC : Constraints a b c d e) (h0 : ((7)*a + (12)*d + (-9)*e) = 0) (h1 : ((1)*b + (-3)*d + (2)*e) = 0) (h2 : ((7)*c + (-15)*d + (6)*e) = 0) : False := by
  have hw : (((3)*c + (-1)*d) = 0) ∨ (((3)*c + (-1)*e) = 0) ∨ (((3)*c + (1)*d + (-2)*e) = 0) ∨ (((1)*a + (-1)*b + (-2)*c + (2)*e) = 0) ∨ (((1)*a + (-1)*b + (-2)*c + (1)*d + (1)*e) = 0) ∨ (((1)*a + (-3)*c + (-1)*d + (1)*e) = 0) ∨ (((1)*a + (-3)*c + (2)*e) = 0) ∨ (((1)*a + (-3)*c + (1)*d + (1)*e) = 0) ∨ (((1)*a + (-2)*c + (-1)*d + (2)*e) = 0) ∨ (((1)*a + (1)*b + (2)*c + (1)*d + (-1)*e) = 0) ∨ (((1)*a + (2)*b + (1)*c + (1)*d + (-1)*e) = 0) ∨ (((2)*a + (-3)*c + (-1)*d + (2)*e) = 0) ∨ (((2)*a + (-3)*c + (1)*e) = 0) ∨ (((2)*a + (-3)*c + (1)*d) = 0) ∨ (((2)*a + (1)*b + (-2)*c + (1)*e) = 0) ∨ (((2)*a + (1)*b + (-2)*c + (1)*d) = 0) ∨ (((2)*a + (1)*b + (-1)*c + (-1)*d + (1)*e) = 0) ∨ (((2)*a + (2)*b + (1)*d + (-1)*e) = 0) ∨ (((2)*a + (2)*b + (1)*c + (-1)*d) = 0) ∨ (((2)*a + (2)*b + (1)*c + (-1)*e) = 0) ∨ (((2)*a + (2)*b + (1)*c + (1)*d + (-2)*e) = 0) := hC.hc0
  rcases hw with hw | hw | hw | hw | hw | hw | hw | hw | hw | hw | hw | hw | hw | hw | hw | hw | hw | hw | hw | hw | hw
  · exact node32 a b c d e hC
      (by clear hC; omega)
      (by clear hC; omega)
      (by clear hC; omega)
      (by clear hC; omega)
  · exact node33 a b c d e hC
      (by clear hC; omega)
      (by clear hC; omega)
      (by clear hC; omega)
      (by clear hC; omega)
  · exact node34 a b c d e hC
      (by clear hC; omega)
      (by clear hC; omega)
      (by clear hC; omega)
      (by clear hC; omega)
  · exact node35 a b c d e hC
      (by clear hC; omega)
      (by clear hC; omega)
      (by clear hC; omega)
      (by clear hC; omega)
  · exact node36 a b c d e hC
      (by clear hC; omega)
      (by clear hC; omega)
      (by clear hC; omega)
      (by clear hC; omega)
  · exact node37 a b c d e hC
      (by clear hC; omega)
      (by clear hC; omega)
      (by clear hC; omega)
      (by clear hC; omega)
  · exact node38 a b c d e hC
      (by clear hC; omega)
      (by clear hC; omega)
      (by clear hC; omega)
      (by clear hC; omega)
  · exact node39 a b c d e hC
      (by clear hC; omega)
      (by clear hC; omega)
      (by clear hC; omega)
      (by clear hC; omega)
  · exact node40 a b c d e hC
      (by clear hC; omega)
      (by clear hC; omega)
      (by clear hC; omega)
      (by clear hC; omega)
  · exact node41 a b c d e hC
      (by clear hC; omega)
      (by clear hC; omega)
      (by clear hC; omega)
      (by clear hC; omega)
  · exact node34 a b c d e hC
      (by clear hC; omega)
      (by clear hC; omega)
      (by clear hC; omega)
      (by clear hC; omega)
  · exact node42 a b c d e hC
      (by clear hC; omega)
      (by clear hC; omega)
      (by clear hC; omega)
      (by clear hC; omega)
  · exact node43 a b c d e hC
      (by clear hC; omega)
      (by clear hC; omega)
      (by clear hC; omega)
      (by clear hC; omega)
  · exact node44 a b c d e hC
      (by clear hC; omega)
      (by clear hC; omega)
      (by clear hC; omega)
      (by clear hC; omega)
  · exact node45 a b c d e hC
      (by clear hC; omega)
      (by clear hC; omega)
      (by clear hC; omega)
      (by clear hC; omega)
  · exact node34 a b c d e hC
      (by clear hC; omega)
      (by clear hC; omega)
      (by clear hC; omega)
      (by clear hC; omega)
  · exact node39 a b c d e hC
      (by clear hC; omega)
      (by clear hC; omega)
      (by clear hC; omega)
      (by clear hC; omega)
  · exact node39 a b c d e hC
      (by clear hC; omega)
      (by clear hC; omega)
      (by clear hC; omega)
      (by clear hC; omega)
  · exact node34 a b c d e hC
      (by clear hC; omega)
      (by clear hC; omega)
      (by clear hC; omega)
      (by clear hC; omega)
  · exact node45 a b c d e hC
      (by clear hC; omega)
      (by clear hC; omega)
      (by clear hC; omega)
      (by clear hC; omega)
  · exact node36 a b c d e hC
      (by clear hC; omega)
      (by clear hC; omega)
      (by clear hC; omega)
      (by clear hC; omega)

private theorem node47 (a b c d e : Int) (hC : Constraints a b c d e) (h0 : ((7)*a + (13)*d + (-10)*e) = 0) (h1 : ((1)*b + (-3)*d + (2)*e) = 0) (h2 : ((7)*c + (-18)*d + (9)*e) = 0) : False := by
  have hp0 : 0 < ((2)*b + (1)*c + (-1)*e) := hC.hc50
  have hp1 : 0 < ((2)*a + (1)*c + (-1)*d) := hC.hc53
  clear hC
  omega

private theorem node48 (a b c d e : Int) (hC : Constraints a b c d e) (h0 : ((2)*a + (4)*d + (-3)*e) = 0) (h1 : ((1)*b + (-3)*d + (2)*e) = 0) (h2 : ((2)*c + (-6)*d + (3)*e) = 0) : False := by
  have hz : ((1)*a + (1)*b + (-1)*c + (2)*d + (-1)*e) ≠ 0 := hC.hc31
  clear hC
  omega

private theorem node49 (a b c d e : Int) (hC : Constraints a b c d e) (h0 : ((1)*a + (-1)*d) = 0) (h1 : ((1)*b + (-3)*d + (2)*e) = 0) (h2 : ((1)*c + (6)*d + (-3)*e) = 0) : False := by
  have hz : ((1)*a + (-1)*d) ≠ 0 := hC.hc25
  clear hC
  omega

private theorem node50 (a b c d e : Int) (hC : Constraints a b c d e) (h0 : ((2)*a + (7)*d + (-5)*e) = 0) (h1 : ((1)*b + (-3)*d + (2)*e) = 0) (h2 : ((2)*c + (-15)*d + (9)*e) = 0) : False := by
  have hz : ((1)*a + (-1)*b + (1)*c + (-1)*d) ≠ 0 := hC.hc18
  clear hC
  omega

private theorem node51 (a b c d e : Int) (hC : Constraints a b c d e) (h0 : ((1)*a + (-2)*d + (1)*e) = 0) (h1 : ((1)*b + (-3)*d + (2)*e) = 0) (h2 : ((1)*c + (9)*d + (-6)*e) = 0) : False := by
  have hz : ((1)*a + (-2)*d + (1)*e) ≠ 0 := hC.hc24
  clear hC
  omega

private theorem node52 (a b c d e : Int) (hC : Constraints a b c d e) (h0 : ((1)*a + (-3)*d + (2)*e) = 0) (h1 : ((1)*b + (-3)*d + (2)*e) = 0) (h2 : ((1)*c + (12)*d + (-9)*e) = 0) : False := by
  have hz : ((1)*a + (-1)*b) ≠ 0 := hC.hc16
  clear hC
  omega

private theorem node53 (a b c d e : Int) (hC : Constraints a b c d e) (h0 : ((1)*a + (-4)*d + (3)*e) = 0) (h1 : ((1)*b + (-3)*d + (2)*e) = 0) (h2 : ((1)*c + (15)*d + (-12)*e) = 0) : False := by
  have hz : ((1)*a + (-2)*b + (2)*d + (-1)*e) ≠ 0 := hC.hc12
  clear hC
  omega

private theorem node54 (a b c d e : Int) (hC : Constraints a b c d e) (h0 : ((3)*a + (1)*c + (3)*d + (-3)*e) = 0) (h1 : ((1)*b + (-3)*d + (2)*e) = 0) : False := by
  have hw : (((3)*c + (-1)*d) = 0) ∨ (((3)*c + (-1)*e) = 0) ∨ (((3)*c + (1)*d + (-2)*e) = 0) ∨ (((1)*b + (-3)*c + (-1)*d + (1)*e) = 0) ∨ (((1)*b + (-3)*c + (2)*e) = 0) ∨ (((1)*b + (-3)*c + (1)*d + (1)*e) = 0) ∨ (((1)*b + (-2)*c + (-1)*d + (2)*e) = 0) ∨ (((2)*b + (-3)*c + (-1)*d + (2)*e) = 0) ∨ (((2)*b + (-3)*c + (1)*e) = 0) ∨ (((2)*b + (-3)*c + (1)*d) = 0) ∨ (((1)*a + (1)*b + (2)*c + (1)*d + (-1)*e) = 0) ∨ (((1)*a + (2)*b + (-2)*c + (1)*e) = 0) ∨ (((1)*a + (2)*b + (-2)*c + (1)*d) = 0) ∨ (((1)*a + (2)*b + (-1)*c + (-1)*d + (1)*e) = 0) ∨ (((2)*a + (1)*b + (1)*c + (1)*d + (-1)*e) = 0) ∨ (((2)*a + (2)*b + (1)*d + (-1)*e) = 0) ∨ (((2)*a + (2)*b + (1)*c + (-1)*d) = 0) ∨ (((2)*a + (2)*b + (1)*c + (-1)*e) = 0) ∨ (((2)*a + (2)*b + (1)*c + (1)*d + (-2)*e) = 0) := hC.hc1
  rcases hw with hw | hw | hw | hw | hw | hw | hw | hw | hw | hw | hw | hw | hw | hw | hw | hw | hw | hw | hw
  · exact node22 a b c d e hC
      (by clear hC; omega)
      (by clear hC; omega)
      (by clear hC; omega)
  · exact node23 a b c d e hC
      (by clear hC; omega)
      (by clear hC; omega)
      (by clear hC; omega)
  · exact node24 a b c d e hC
      (by clear hC; omega)
      (by clear hC; omega)
      (by clear hC; omega)
  · exact node25 a b c d e hC
      (by clear hC; omega)
      (by clear hC; omega)
      (by clear hC; omega)
  · exact node26 a b c d e hC
      (by clear hC; omega)
      (by clear hC; omega)
      (by clear hC; omega)
  · exact node27 a b c d e hC
      (by clear hC; omega)
      (by clear hC; omega)
      (by clear hC; omega)
  · exact node26 a b c d e hC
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
  · exact node46 a b c d e hC
      (by clear hC; omega)
      (by clear hC; omega)
      (by clear hC; omega)
  · exact node47 a b c d e hC
      (by clear hC; omega)
      (by clear hC; omega)
      (by clear hC; omega)
  · exact node48 a b c d e hC
      (by clear hC; omega)
      (by clear hC; omega)
      (by clear hC; omega)
  · exact node49 a b c d e hC
      (by clear hC; omega)
      (by clear hC; omega)
      (by clear hC; omega)
  · exact node50 a b c d e hC
      (by clear hC; omega)
      (by clear hC; omega)
      (by clear hC; omega)
  · exact node51 a b c d e hC
      (by clear hC; omega)
      (by clear hC; omega)
      (by clear hC; omega)
  · exact node52 a b c d e hC
      (by clear hC; omega)
      (by clear hC; omega)
      (by clear hC; omega)
  · exact node53 a b c d e hC
      (by clear hC; omega)
      (by clear hC; omega)
      (by clear hC; omega)

private theorem node55 (a b c d e : Int) (hC : Constraints a b c d e) (h0 : ((3)*a + (1)*c + (-3)*d + (1)*e) = 0) (h1 : ((1)*b + (3)*d + (-2)*e) = 0) : False := by
  have hp0 : 0 < ((2)*a + (1)*b + (-1)*d) := hC.hc57
  have hp1 : 0 < ((-1)*b + (1)*c) := hC.hc42
  clear hC
  omega

private theorem node56 (a b c d e : Int) (hC : Constraints a b c d e) (h0 : ((3)*a + (3)*d + (-2)*e) = 0) (h1 : ((3)*b + (-8)*d + (3)*e) = 0) (h2 : ((3)*c + (-1)*d) = 0) : False := by
  have hp0 : 0 < ((2)*a + (1)*b + (-1)*e) := hC.hc58
  have hp1 : 0 < ((2)*a + (1)*b + (-1)*d) := hC.hc57
  clear hC
  omega

private theorem node57 (a b c d e : Int) (hC : Constraints a b c d e) (h0 : ((3)*a + (3)*d + (-2)*e) = 0) (h1 : ((3)*b + (-9)*d + (4)*e) = 0) (h2 : ((3)*c + (-1)*e) = 0) : False := by
  have hz : ((1)*a + (1)*b + (2)*c + (-2)*d) ≠ 0 := hC.hc33
  clear hC
  omega

private theorem node58 (a b c d e : Int) (hC : Constraints a b c d e) (h0 : ((3)*a + (3)*d + (-2)*e) = 0) (h1 : ((3)*b + (-10)*d + (5)*e) = 0) (h2 : ((3)*c + (1)*d + (-2)*e) = 0) : False := by
  have hp0 : 0 < ((2)*a + (1)*b + (-1)*d) := hC.hc57
  have hp1 : 0 < ((-1)*d + (1)*e) := hC.hc45
  clear hC
  omega

private theorem node59 (a b c d e : Int) (hC : Constraints a b c d e) (h0 : ((3)*a + (3)*d + (-2)*e) = 0) (h1 : ((2)*b + (-5)*d + (2)*e) = 0) (h2 : ((2)*c + (-1)*d) = 0) : False := by
  have hp0 : 0 < ((2)*b + (1)*d + (-1)*e) := hC.hc48
  have hp1 : 0 < ((-1)*b + (1)*c) := hC.hc42
  clear hC
  omega

private theorem node60 (a b c d e : Int) (hC : Constraints a b c d e) (h0 : ((3)*a + (3)*d + (-2)*e) = 0) (h1 : ((4)*b + (-9)*d + (5)*e) = 0) (h2 : ((4)*c + (-3)*d + (-1)*e) = 0) : False := by
  have hp0 : 0 < ((-1)*c + (1)*d) := hC.hc44
  have hp1 : 0 < ((-1)*b + (1)*c) := hC.hc42
  clear hC
  omega

private theorem node61 (a b c d e : Int) (hC : Constraints a b c d e) (h0 : ((3)*a + (3)*d + (-2)*e) = 0) (h1 : ((1)*b + (-2)*d + (1)*e) = 0) (h2 : ((1)*c + (-1)*d) = 0) : False := by
  have hz : ((1)*b + (-2)*c + (1)*e) ≠ 0 := hC.hc5
  clear hC
  omega

private theorem node62 (a b c d e : Int) (hC : Constraints a b c d e) (h0 : ((3)*a + (3)*d + (-2)*e) = 0) (h1 : ((3)*b + (-7)*d + (4)*e) = 0) (h2 : ((3)*c + (-2)*d + (-1)*e) = 0) : False := by
  have hp0 : 0 < ((-1)*c + (1)*d) := hC.hc44
  have hp1 : 0 < ((-1)*b + (1)*c) := hC.hc42
  clear hC
  omega

private theorem node63 (a b c d e : Int) (hC : Constraints a b c d e) (h0 : ((3)*a + (3)*d + (-2)*e) = 0) (h1 : ((5)*b + (-9)*d + (4)*e) = 0) (h2 : ((5)*c + (-6)*d + (1)*e) = 0) : False := by
  have hp0 : 0 < ((2)*a + (1)*b + (-1)*c) := hC.hc55
  have hp1 : 0 < ((-1)*a + (1)*b) := hC.hc40
  clear hC
  omega

private theorem node64 (a b c d e : Int) (hC : Constraints a b c d e) (h0 : ((3)*a + (3)*d + (-2)*e) = 0) (h1 : ((5)*b + (-8)*d + (3)*e) = 0) (h2 : ((5)*c + (-7)*d + (2)*e) = 0) : False := by
  have hp0 : 0 < ((2)*b + (1)*d + (-1)*e) := hC.hc48
  have hp1 : 0 < ((2)*a + (1)*b + (-1)*d) := hC.hc57
  clear hC
  omega

private theorem node65 (a b c d e : Int) (hC : Constraints a b c d e) (h0 : ((3)*a + (3)*d + (-2)*e) = 0) (h1 : ((3)*b + (-18)*d + (7)*e) = 0) (h2 : ((3)*c + (9)*d + (-4)*e) = 0) : False := by
  have hz : ((2)*a + (-1)*c + (-1)*d) ≠ 0 := hC.hc37
  clear hC
  omega

private theorem node66 (a b c d e : Int) (hC : Constraints a b c d e) (h0 : ((3)*a + (3)*d + (-2)*e) = 0) (h1 : ((12)*b + (-21)*d + (11)*e) = 0) (h2 : ((12)*c + (-15)*d + (1)*e) = 0) : False := by
  have hp0 : 0 < ((2)*c + (1)*d + (-1)*e) := hC.hc46
  have hp1 : 0 < ((-1)*c + (1)*d) := hC.hc44
  clear hC
  omega

private theorem node67 (a b c d e : Int) (hC : Constraints a b c d e) (h0 : ((3)*a + (3)*d + (-2)*e) = 0) (h1 : ((6)*b + (-9)*d + (4)*e) = 0) (h2 : ((6)*c + (-9)*d + (2)*e) = 0) : False := by
  have hz : ((1)*a + (-1)*b + (1)*c + (1)*d + (-1)*e) ≠ 0 := hC.hc19
  clear hC
  omega

private theorem node68 (a b c d e : Int) (hC : Constraints a b c d e) (h0 : ((3)*a + (3)*d + (-2)*e) = 0) (h1 : ((9)*b + (-15)*d + (8)*e) = 0) (h2 : ((9)*c + (-12)*d + (1)*e) = 0) : False := by
  have hz : ((2)*a + (-1)*b + (2)*c + (1)*d + (-2)*e) ≠ 0 := hC.hc36
  clear hC
  omega

private theorem node69 (a b c d e : Int) (hC : Constraints a b c d e) (h0 : ((3)*a + (-1)*e) = 0) (h1 : ((1)*b + (1)*c) = 0) (h2 : ((3)*d + (-1)*e) = 0) : False := by
  have hz : ((1)*a + (-1)*b + (-1)*c + (2)*d + (-1)*e) ≠ 0 := hC.hc14
  clear hC
  omega

private theorem node70 (a b c d e : Int) (hC : Constraints a b c d e) (h0 : ((3)*a + (3)*d + (-2)*e) = 0) (h1 : ((6)*b + (-3)*d + (1)*e) = 0) (h2 : ((6)*c + (-15)*d + (5)*e) = 0) : False := by
  have hz : ((1)*a + (-2)*b + (2)*d + (-1)*e) ≠ 0 := hC.hc12
  clear hC
  omega

private theorem node71 (a b c d e : Int) (hC : Constraints a b c d e) (h0 : ((3)*a + (3)*d + (-2)*e) = 0) (h1 : ((3)*b + (1)*e) = 0) (h2 : ((3)*c + (-9)*d + (2)*e) = 0) : False := by
  have hz : ((1)*a + (1)*c + (-2)*d) ≠ 0 := hC.hc27
  clear hC
  omega

private theorem node72 (a b c d e : Int) (hC : Constraints a b c d e) (h0 : ((3)*a + (3)*d + (-2)*e) = 0) (h1 : ((3)*b + (3)*d + (-2)*e) = 0) (h2 : ((3)*c + (-12)*d + (5)*e) = 0) : False := by
  have hz : ((1)*a + (-1)*b) ≠ 0 := hC.hc16
  clear hC
  omega

private theorem node73 (a b c d e : Int) (hC : Constraints a b c d e) (h0 : ((3)*a + (3)*d + (-2)*e) = 0) (h1 : ((3)*b + (6)*d + (-5)*e) = 0) (h2 : ((3)*c + (-15)*d + (8)*e) = 0) : False := by
  have hz : ((1)*a + (-1)*b + (-1)*d + (1)*e) ≠ 0 := hC.hc15
  clear hC
  omega

private theorem node74 (a b c d e : Int) (hC : Constraints a b c d e) (h0 : ((3)*a + (3)*d + (-2)*e) = 0) (h1 : ((1)*b + (1)*c + (-3)*d + (1)*e) = 0) : False := by
  have hw : (((3)*c + (-1)*d) = 0) ∨ (((3)*c + (-1)*e) = 0) ∨ (((3)*c + (1)*d + (-2)*e) = 0) ∨ (((1)*b + (-3)*c + (-1)*d + (1)*e) = 0) ∨ (((1)*b + (-3)*c + (2)*e) = 0) ∨ (((1)*b + (-3)*c + (1)*d + (1)*e) = 0) ∨ (((1)*b + (-2)*c + (-1)*d + (2)*e) = 0) ∨ (((2)*b + (-3)*c + (-1)*d + (2)*e) = 0) ∨ (((2)*b + (-3)*c + (1)*e) = 0) ∨ (((2)*b + (-3)*c + (1)*d) = 0) ∨ (((1)*a + (1)*b + (2)*c + (1)*d + (-1)*e) = 0) ∨ (((1)*a + (2)*b + (-2)*c + (1)*e) = 0) ∨ (((1)*a + (2)*b + (-2)*c + (1)*d) = 0) ∨ (((1)*a + (2)*b + (-1)*c + (-1)*d + (1)*e) = 0) ∨ (((2)*a + (1)*b + (1)*c + (1)*d + (-1)*e) = 0) ∨ (((2)*a + (2)*b + (1)*d + (-1)*e) = 0) ∨ (((2)*a + (2)*b + (1)*c + (-1)*d) = 0) ∨ (((2)*a + (2)*b + (1)*c + (-1)*e) = 0) ∨ (((2)*a + (2)*b + (1)*c + (1)*d + (-2)*e) = 0) := hC.hc1
  rcases hw with hw | hw | hw | hw | hw | hw | hw | hw | hw | hw | hw | hw | hw | hw | hw | hw | hw | hw | hw
  · exact node56 a b c d e hC
      (by clear hC; omega)
      (by clear hC; omega)
      (by clear hC; omega)
  · exact node57 a b c d e hC
      (by clear hC; omega)
      (by clear hC; omega)
      (by clear hC; omega)
  · exact node58 a b c d e hC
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
  · exact node61 a b c d e hC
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
  · exact node73 a b c d e hC
      (by clear hC; omega)
      (by clear hC; omega)
      (by clear hC; omega)

private theorem node75 (a b c d e : Int) (hC : Constraints a b c d e) (h0 : ((9)*a + (8)*d + (-9)*e) = 0) (h1 : ((3)*b + (-7)*d + (6)*e) = 0) (h2 : ((3)*c + (-1)*d) = 0) : False := by
  have hp0 : 0 < ((2)*a + (1)*b + (-1)*d) := hC.hc57
  have hp1 : 0 < ((2)*a + (1)*b + (-1)*c) := hC.hc55
  clear hC
  omega

private theorem node76 (a b c d e : Int) (hC : Constraints a b c d e) (h0 : ((9)*a + (9)*d + (-10)*e) = 0) (h1 : ((3)*b + (-9)*d + (8)*e) = 0) (h2 : ((3)*c + (-1)*e) = 0) : False := by
  have hp0 : 0 < ((-1)*c + (1)*e) := hC.hc43
  have hp1 : 0 < ((2)*a + (1)*b + (-1)*d) := hC.hc57
  clear hC
  omega

private theorem node77 (a b c d e : Int) (hC : Constraints a b c d e) (h0 : ((9)*a + (10)*d + (-11)*e) = 0) (h1 : ((3)*b + (-11)*d + (10)*e) = 0) (h2 : ((3)*c + (1)*d + (-2)*e) = 0) : False := by
  have hp0 : 0 < ((2)*a + (1)*c + (-1)*d) := hC.hc53
  have hp1 : 0 < ((2)*a + (1)*b + (-1)*c) := hC.hc55
  clear hC
  omega

private theorem node78 (a b c d e : Int) (hC : Constraints a b c d e) (h0 : ((15)*a + (13)*d + (-14)*e) = 0) (h1 : ((5)*b + (-11)*d + (8)*e) = 0) (h2 : ((5)*c + (-2)*d + (1)*e) = 0) : False := by
  have hp0 : 0 < ((2)*b + (1)*d + (-1)*e) := hC.hc48
  have hp1 : 0 < ((-1)*b + (1)*c) := hC.hc42
  clear hC
  omega

private theorem node79 (a b c d e : Int) (hC : Constraints a b c d e) (h0 : ((5)*a + (4)*d + (-5)*e) = 0) (h1 : ((5)*b + (-9)*d + (10)*e) = 0) (h2 : ((5)*c + (-3)*d) = 0) : False := by
  have hz : ((2)*a + (1)*c + (1)*d + (-2)*e) ≠ 0 := hC.hc38
  clear hC
  omega

private theorem node80 (a b c d e : Int) (hC : Constraints a b c d e) (h0 : ((15)*a + (11)*d + (-14)*e) = 0) (h1 : ((5)*b + (-7)*d + (8)*e) = 0) (h2 : ((5)*c + (-4)*d + (1)*e) = 0) : False := by
  have hp0 : 0 < ((2)*c + (1)*d + (-1)*e) := hC.hc46
  have hp1 : 0 < ((2)*a + (1)*b + (-1)*c) := hC.hc55
  clear hC
  omega

private theorem node81 (a b c d e : Int) (hC : Constraints a b c d e) (h0 : ((6)*a + (5)*d + (-6)*e) = 0) (h1 : ((1)*b + (-2)*d + (2)*e) = 0) (h2 : ((2)*c + (-1)*d) = 0) : False := by
  have hp0 : 0 < ((2)*a + (1)*b + (-1)*c) := hC.hc55
  have hp1 : 0 < ((-1)*c + (1)*d) := hC.hc44
  clear hC
  omega

private theorem node82 (a b c d e : Int) (hC : Constraints a b c d e) (h0 : ((21)*a + (16)*d + (-19)*e) = 0) (h1 : ((7)*b + (-11)*d + (10)*e) = 0) (h2 : ((7)*c + (-5)*d + (2)*e) = 0) : False := by
  have hp0 : 0 < ((-1)*d + (1)*e) := hC.hc45
  have hp1 : 0 < ((-1)*a + (1)*b) := hC.hc40
  clear hC
  omega

private theorem node83 (a b c d e : Int) (hC : Constraints a b c d e) (h0 : ((7)*a + (5)*d + (-6)*e) = 0) (h1 : ((7)*b + (-9)*d + (8)*e) = 0) (h2 : ((7)*c + (-6)*d + (3)*e) = 0) : False := by
  have hz : ((1)*a + (2)*c + (-1)*d) ≠ 0 := hC.hc29
  clear hC
  omega

private theorem node84 (a b c d e : Int) (hC : Constraints a b c d e) (h0 : ((21)*a + (14)*d + (-17)*e) = 0) (h1 : ((7)*b + (-7)*d + (6)*e) = 0) (h2 : ((7)*c + (-7)*d + (4)*e) = 0) : False := by
  have hp0 : 0 < ((-1)*d + (1)*e) := hC.hc45
  have hp1 : 0 < ((-1)*a + (1)*b) := hC.hc40
  clear hC
  omega

private theorem node85 (a b c d e : Int) (hC : Constraints a b c d e) (h0 : ((1)*a + (4)*d + (-3)*e) = 0) (h1 : ((1)*b + (-21)*d + (14)*e) = 0) (h2 : ((1)*c + (9)*d + (-6)*e) = 0) : False := by
  have hz : ((2)*a + (-1)*c + (-1)*d) ≠ 0 := hC.hc37
  clear hC
  omega

private theorem node86 (a b c d e : Int) (hC : Constraints a b c d e) (h0 : ((17)*a + (12)*d + (-15)*e) = 0) (h1 : ((17)*b + (-21)*d + (22)*e) = 0) (h2 : ((17)*c + (-15)*d + (6)*e) = 0) : False := by
  have hp0 : 0 < ((2)*a + (1)*b + (-1)*e) := hC.hc58
  have hp1 : 0 < ((-1)*c + (1)*d) := hC.hc44
  clear hC
  omega

private theorem node87 (a b c d e : Int) (hC : Constraints a b c d e) (h0 : ((17)*a + (11)*d + (-14)*e) = 0) (h1 : ((17)*b + (-15)*d + (16)*e) = 0) (h2 : ((17)*c + (-18)*d + (9)*e) = 0) : False := by
  have hp0 : 0 < ((1)*b + (1)*c + (1)*d + (-1)*e) := hC.hc47
  have hp1 : 0 < ((2)*a + (1)*b + (-1)*c) := hC.hc55
  clear hC
  omega

private theorem node88 (a b c d e : Int) (hC : Constraints a b c d e) (h0 : ((1)*a + (-1)*d) = 0) (h1 : ((1)*b + (9)*d + (-4)*e) = 0) (h2 : ((1)*c + (-6)*d + (3)*e) = 0) : False := by
  have hz : ((1)*a + (-1)*d) ≠ 0 := hC.hc25
  clear hC
  omega

private theorem node89 (a b c d e : Int) (hC : Constraints a b c d e) (h0 : ((10)*a + (5)*d + (-7)*e) = 0) (h1 : ((5)*b + (1)*e) = 0) (h2 : ((10)*c + (-15)*d + (9)*e) = 0) : False := by
  have hz : ((1)*a + (-1)*b + (1)*c + (-1)*d) ≠ 0 := hC.hc18
  clear hC
  omega

private theorem node90 (a b c d e : Int) (hC : Constraints a b c d e) (h0 : ((7)*a + (4)*d + (-5)*e) = 0) (h1 : ((7)*b + (-3)*d + (2)*e) = 0) (h2 : ((7)*c + (-9)*d + (6)*e) = 0) : False := by
  have hz : ((1)*a + (-1)*b + (1)*d + (-1)*e) ≠ 0 := hC.hc17
  clear hC
  omega

private theorem node91 (a b c d e : Int) (hC : Constraints a b c d e) (h0 : ((7)*a + (3)*d + (-4)*e) = 0) (h1 : ((7)*b + (3)*d + (-4)*e) = 0) (h2 : ((7)*c + (-12)*d + (9)*e) = 0) : False := by
  have hz : ((1)*a + (-1)*b) ≠ 0 := hC.hc16
  clear hC
  omega

private theorem node92 (a b c d e : Int) (hC : Constraints a b c d e) (h0 : ((7)*a + (2)*d + (-3)*e) = 0) (h1 : ((7)*b + (9)*d + (-10)*e) = 0) (h2 : ((7)*c + (-15)*d + (12)*e) = 0) : False := by
  have hz : ((1)*a + (-1)*b + (-1)*d + (1)*e) ≠ 0 := hC.hc15
  clear hC
  omega

private theorem node93 (a b c d e : Int) (hC : Constraints a b c d e) (h0 : ((3)*a + (-1)*c + (3)*d + (-3)*e) = 0) (h1 : ((1)*b + (2)*c + (-3)*d + (2)*e) = 0) : False := by
  have hw : (((3)*c + (-1)*d) = 0) ∨ (((3)*c + (-1)*e) = 0) ∨ (((3)*c + (1)*d + (-2)*e) = 0) ∨ (((1)*b + (-3)*c + (-1)*d + (1)*e) = 0) ∨ (((1)*b + (-3)*c + (2)*e) = 0) ∨ (((1)*b + (-3)*c + (1)*d + (1)*e) = 0) ∨ (((1)*b + (-2)*c + (-1)*d + (2)*e) = 0) ∨ (((2)*b + (-3)*c + (-1)*d + (2)*e) = 0) ∨ (((2)*b + (-3)*c + (1)*e) = 0) ∨ (((2)*b + (-3)*c + (1)*d) = 0) ∨ (((1)*a + (1)*b + (2)*c + (1)*d + (-1)*e) = 0) ∨ (((1)*a + (2)*b + (-2)*c + (1)*e) = 0) ∨ (((1)*a + (2)*b + (-2)*c + (1)*d) = 0) ∨ (((1)*a + (2)*b + (-1)*c + (-1)*d + (1)*e) = 0) ∨ (((2)*a + (1)*b + (1)*c + (1)*d + (-1)*e) = 0) ∨ (((2)*a + (2)*b + (1)*d + (-1)*e) = 0) ∨ (((2)*a + (2)*b + (1)*c + (-1)*d) = 0) ∨ (((2)*a + (2)*b + (1)*c + (-1)*e) = 0) ∨ (((2)*a + (2)*b + (1)*c + (1)*d + (-2)*e) = 0) := hC.hc1
  rcases hw with hw | hw | hw | hw | hw | hw | hw | hw | hw | hw | hw | hw | hw | hw | hw | hw | hw | hw | hw
  · exact node75 a b c d e hC
      (by clear hC; omega)
      (by clear hC; omega)
      (by clear hC; omega)
  · exact node76 a b c d e hC
      (by clear hC; omega)
      (by clear hC; omega)
      (by clear hC; omega)
  · exact node77 a b c d e hC
      (by clear hC; omega)
      (by clear hC; omega)
      (by clear hC; omega)
  · exact node78 a b c d e hC
      (by clear hC; omega)
      (by clear hC; omega)
      (by clear hC; omega)
  · exact node79 a b c d e hC
      (by clear hC; omega)
      (by clear hC; omega)
      (by clear hC; omega)
  · exact node80 a b c d e hC
      (by clear hC; omega)
      (by clear hC; omega)
      (by clear hC; omega)
  · exact node81 a b c d e hC
      (by clear hC; omega)
      (by clear hC; omega)
      (by clear hC; omega)
  · exact node82 a b c d e hC
      (by clear hC; omega)
      (by clear hC; omega)
      (by clear hC; omega)
  · exact node83 a b c d e hC
      (by clear hC; omega)
      (by clear hC; omega)
      (by clear hC; omega)
  · exact node84 a b c d e hC
      (by clear hC; omega)
      (by clear hC; omega)
      (by clear hC; omega)
  · exact node85 a b c d e hC
      (by clear hC; omega)
      (by clear hC; omega)
      (by clear hC; omega)
  · exact node86 a b c d e hC
      (by clear hC; omega)
      (by clear hC; omega)
      (by clear hC; omega)
  · exact node87 a b c d e hC
      (by clear hC; omega)
      (by clear hC; omega)
      (by clear hC; omega)
  · exact node83 a b c d e hC
      (by clear hC; omega)
      (by clear hC; omega)
      (by clear hC; omega)
  · exact node88 a b c d e hC
      (by clear hC; omega)
      (by clear hC; omega)
      (by clear hC; omega)
  · exact node89 a b c d e hC
      (by clear hC; omega)
      (by clear hC; omega)
      (by clear hC; omega)
  · exact node90 a b c d e hC
      (by clear hC; omega)
      (by clear hC; omega)
      (by clear hC; omega)
  · exact node91 a b c d e hC
      (by clear hC; omega)
      (by clear hC; omega)
      (by clear hC; omega)
  · exact node92 a b c d e hC
      (by clear hC; omega)
      (by clear hC; omega)
      (by clear hC; omega)

private theorem node94 (a b c d e : Int) (hC : Constraints a b c d e) (h0 : ((3)*a + (-1)*c + (2)*d + (-2)*e) = 0) (h1 : ((1)*b + (2)*c + (-2)*d + (1)*e) = 0) : False := by
  have hp0 : 0 < ((2)*a + (1)*b + (-1)*e) := hC.hc58
  have hp1 : 0 < ((-1)*b + (1)*d) := hC.hc41
  clear hC
  omega

private theorem node95 (a b c d e : Int) (hC : Constraints a b c d e) (h0 : ((1)*a + (2)*c + (-2)*d + (1)*e) = 0) (h1 : ((1)*b + (-5)*c + (6)*d + (-4)*e) = 0) : False := by
  have hz : ((2)*a + (1)*b + (-1)*c + (2)*d + (-2)*e) ≠ 0 := hC.hc39
  clear hC
  omega

private theorem node96 (a b c d e : Int) (hC : Constraints a b c d e) (h0 : ((1)*a + (1)*d + (-1)*e) = 0) (h1 : ((1)*b + (1)*c + (-3)*d + (2)*e) = 0) : False := by
  have hz : ((1)*a + (1)*d + (-1)*e) ≠ 0 := hC.hc26
  clear hC
  omega

private theorem node97 (a b c d e : Int) (hC : Constraints a b c d e) (h0 : ((1)*a + (-1)*d) = 0) (h1 : ((1)*b + (1)*c + (3)*d + (-1)*e) = 0) : False := by
  have hz : ((1)*a + (-1)*d) ≠ 0 := hC.hc25
  clear hC
  omega

private theorem node98 (a b c d e : Int) (hC : Constraints a b c d e) (h0 : ((5)*a + (3)*c + (-1)*d + (-1)*e) = 0) (h1 : ((5)*b + (-4)*c + (3)*d + (-2)*e) = 0) : False := by
  have hz : ((1)*a + (2)*b + (-1)*c + (1)*d + (-1)*e) ≠ 0 := hC.hc34
  clear hC
  omega

private theorem node99 (a b c d e : Int) (hC : Constraints a b c d e) (h0 : ((2)*a + (2)*c + (1)*d + (-1)*e) = 0) (h1 : ((2)*b + (-4)*c + (-3)*d + (1)*e) = 0) : False := by
  have hz : ((1)*a + (1)*b + (-1)*c + (-1)*d) ≠ 0 := hC.hc30
  clear hC
  omega

private theorem node100 (a b c d e : Int) (hC : Constraints a b c d e) (h0 : ((1)*a + (-1)*c + (1)*d + (-1)*e) = 0) (h1 : ((1)*b + (4)*c + (-3)*d + (2)*e) = 0) : False := by
  have hz : ((1)*a + (-1)*c + (1)*d + (-1)*e) ≠ 0 := hC.hc23
  clear hC
  omega

private theorem node101 (a b c d e : Int) (hC : Constraints a b c d e) (h0 : ((1)*a + (-1)*c) = 0) (h1 : ((1)*b + (4)*c + (-1)*e) = 0) : False := by
  have hz : ((1)*a + (-1)*c) ≠ 0 := hC.hc22
  clear hC
  omega

private theorem node102 (a b c d e : Int) (hC : Constraints a b c d e) (h0 : ((1)*a + (-1)*c + (-1)*d + (1)*e) = 0) (h1 : ((1)*b + (4)*c + (3)*d + (-4)*e) = 0) : False := by
  have hz : ((1)*a + (-1)*c + (-1)*d + (1)*e) ≠ 0 := hC.hc21
  clear hC
  omega

private theorem node103 (a b c d e : Int) (hC : Constraints a b c d e) (h0 : ((3)*a + (1)*b + (1)*c + (-1)*e) = 0) : False := by
  have hw : (((3)*d + (-1)*e) = 0) ∨ (((1)*c + (-3)*d + (2)*e) = 0) ∨ (((2)*c + (-3)*d + (1)*e) = 0) ∨ (((1)*b + (-2)*c + (3)*d + (-2)*e) = 0) ∨ (((1)*b + (-1)*c + (3)*d + (-1)*e) = 0) ∨ (((1)*b + (-3)*d + (2)*e) = 0) ∨ (((1)*b + (3)*d + (-2)*e) = 0) ∨ (((1)*b + (1)*c + (-3)*d + (1)*e) = 0) ∨ (((1)*b + (2)*c + (-3)*d + (2)*e) = 0) ∨ (((1)*b + (2)*c + (-2)*d + (1)*e) = 0) ∨ (((1)*a + (2)*c + (-2)*d + (1)*e) = 0) ∨ (((1)*a + (1)*b + (1)*c + (-2)*d + (1)*e) = 0) ∨ (((1)*a + (1)*b + (1)*c + (2)*d + (-1)*e) = 0) ∨ (((2)*a + (-1)*b + (2)*c + (-1)*d) = 0) ∨ (((2)*a + (2)*c + (1)*d + (-1)*e) = 0) ∨ (((2)*a + (1)*b + (1)*c + (1)*d + (-1)*e) = 0) ∨ (((2)*a + (1)*b + (2)*c + (-1)*d) = 0) ∨ (((2)*a + (1)*b + (2)*c + (-1)*e) = 0) ∨ (((2)*a + (1)*b + (2)*c + (1)*d + (-2)*e) = 0) := hC.hc3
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
  · exact node20 a b c d e hC
      (by clear hC; omega)
      (by clear hC; omega)
  · exact node21 a b c d e hC
      (by clear hC; omega)
      (by clear hC; omega)
  · exact node54 a b c d e hC
      (by clear hC; omega)
      (by clear hC; omega)
  · exact node55 a b c d e hC
      (by clear hC; omega)
      (by clear hC; omega)
  · exact node74 a b c d e hC
      (by clear hC; omega)
      (by clear hC; omega)
  · exact node93 a b c d e hC
      (by clear hC; omega)
      (by clear hC; omega)
  · exact node94 a b c d e hC
      (by clear hC; omega)
      (by clear hC; omega)
  · exact node95 a b c d e hC
      (by clear hC; omega)
      (by clear hC; omega)
  · exact node96 a b c d e hC
      (by clear hC; omega)
      (by clear hC; omega)
  · exact node97 a b c d e hC
      (by clear hC; omega)
      (by clear hC; omega)
  · exact node98 a b c d e hC
      (by clear hC; omega)
      (by clear hC; omega)
  · exact node99 a b c d e hC
      (by clear hC; omega)
      (by clear hC; omega)
  · exact node97 a b c d e hC
      (by clear hC; omega)
      (by clear hC; omega)
  · exact node100 a b c d e hC
      (by clear hC; omega)
      (by clear hC; omega)
  · exact node101 a b c d e hC
      (by clear hC; omega)
      (by clear hC; omega)
  · exact node102 a b c d e hC
      (by clear hC; omega)
      (by clear hC; omega)

theorem odd19_branch_16 (a b c d e : Int)
    (hc0 : (((3)*c + (-1)*d) = 0) ∨ (((3)*c + (-1)*e) = 0) ∨ (((3)*c + (1)*d + (-2)*e) = 0) ∨ (((1)*a + (-1)*b + (-2)*c + (2)*e) = 0) ∨ (((1)*a + (-1)*b + (-2)*c + (1)*d + (1)*e) = 0) ∨ (((1)*a + (-3)*c + (-1)*d + (1)*e) = 0) ∨ (((1)*a + (-3)*c + (2)*e) = 0) ∨ (((1)*a + (-3)*c + (1)*d + (1)*e) = 0) ∨ (((1)*a + (-2)*c + (-1)*d + (2)*e) = 0) ∨ (((1)*a + (1)*b + (2)*c + (1)*d + (-1)*e) = 0) ∨ (((1)*a + (2)*b + (1)*c + (1)*d + (-1)*e) = 0) ∨ (((2)*a + (-3)*c + (-1)*d + (2)*e) = 0) ∨ (((2)*a + (-3)*c + (1)*e) = 0) ∨ (((2)*a + (-3)*c + (1)*d) = 0) ∨ (((2)*a + (1)*b + (-2)*c + (1)*e) = 0) ∨ (((2)*a + (1)*b + (-2)*c + (1)*d) = 0) ∨ (((2)*a + (1)*b + (-1)*c + (-1)*d + (1)*e) = 0) ∨ (((2)*a + (2)*b + (1)*d + (-1)*e) = 0) ∨ (((2)*a + (2)*b + (1)*c + (-1)*d) = 0) ∨ (((2)*a + (2)*b + (1)*c + (-1)*e) = 0) ∨ (((2)*a + (2)*b + (1)*c + (1)*d + (-2)*e) = 0))
    (hc1 : (((3)*c + (-1)*d) = 0) ∨ (((3)*c + (-1)*e) = 0) ∨ (((3)*c + (1)*d + (-2)*e) = 0) ∨ (((1)*b + (-3)*c + (-1)*d + (1)*e) = 0) ∨ (((1)*b + (-3)*c + (2)*e) = 0) ∨ (((1)*b + (-3)*c + (1)*d + (1)*e) = 0) ∨ (((1)*b + (-2)*c + (-1)*d + (2)*e) = 0) ∨ (((2)*b + (-3)*c + (-1)*d + (2)*e) = 0) ∨ (((2)*b + (-3)*c + (1)*e) = 0) ∨ (((2)*b + (-3)*c + (1)*d) = 0) ∨ (((1)*a + (1)*b + (2)*c + (1)*d + (-1)*e) = 0) ∨ (((1)*a + (2)*b + (-2)*c + (1)*e) = 0) ∨ (((1)*a + (2)*b + (-2)*c + (1)*d) = 0) ∨ (((1)*a + (2)*b + (-1)*c + (-1)*d + (1)*e) = 0) ∨ (((2)*a + (1)*b + (1)*c + (1)*d + (-1)*e) = 0) ∨ (((2)*a + (2)*b + (1)*d + (-1)*e) = 0) ∨ (((2)*a + (2)*b + (1)*c + (-1)*d) = 0) ∨ (((2)*a + (2)*b + (1)*c + (-1)*e) = 0) ∨ (((2)*a + (2)*b + (1)*c + (1)*d + (-2)*e) = 0))
    (hc2 : (((3)*d + (-1)*e) = 0) ∨ (((1)*c + (-3)*d + (2)*e) = 0) ∨ (((1)*c + (3)*d + (-2)*e) = 0) ∨ (((1)*b + (-1)*c + (-3)*d + (1)*e) = 0) ∨ (((1)*b + (-1)*c + (-2)*d + (2)*e) = 0) ∨ (((1)*b + (-3)*d + (2)*e) = 0) ∨ (((1)*b + (1)*c + (-3)*d + (1)*e) = 0) ∨ (((2)*b + (-1)*c + (-3)*d + (2)*e) = 0) ∨ (((2)*b + (-3)*d + (1)*e) = 0) ∨ (((2)*b + (1)*c + (-3)*d + (2)*e) = 0) ∨ (((2)*b + (1)*c + (-2)*d + (1)*e) = 0) ∨ (((1)*a + (1)*b + (1)*c + (-2)*d + (1)*e) = 0) ∨ (((1)*a + (1)*b + (1)*c + (2)*d + (-1)*e) = 0) ∨ (((1)*a + (2)*b + (-1)*c + (-1)*d + (1)*e) = 0) ∨ (((1)*a + (2)*b + (-2)*d + (1)*e) = 0) ∨ (((2)*a + (1)*b + (1)*c + (1)*d + (-1)*e) = 0) ∨ (((2)*a + (2)*b + (1)*d + (-1)*e) = 0) ∨ (((2)*a + (2)*b + (1)*c + (-1)*d) = 0) ∨ (((2)*a + (2)*b + (1)*c + (-1)*e) = 0) ∨ (((2)*a + (2)*b + (1)*c + (1)*d + (-2)*e) = 0))
    (hc3 : (((3)*d + (-1)*e) = 0) ∨ (((1)*c + (-3)*d + (2)*e) = 0) ∨ (((2)*c + (-3)*d + (1)*e) = 0) ∨ (((1)*b + (-2)*c + (3)*d + (-2)*e) = 0) ∨ (((1)*b + (-1)*c + (3)*d + (-1)*e) = 0) ∨ (((1)*b + (-3)*d + (2)*e) = 0) ∨ (((1)*b + (3)*d + (-2)*e) = 0) ∨ (((1)*b + (1)*c + (-3)*d + (1)*e) = 0) ∨ (((1)*b + (2)*c + (-3)*d + (2)*e) = 0) ∨ (((1)*b + (2)*c + (-2)*d + (1)*e) = 0) ∨ (((1)*a + (2)*c + (-2)*d + (1)*e) = 0) ∨ (((1)*a + (1)*b + (1)*c + (-2)*d + (1)*e) = 0) ∨ (((1)*a + (1)*b + (1)*c + (2)*d + (-1)*e) = 0) ∨ (((2)*a + (-1)*b + (2)*c + (-1)*d) = 0) ∨ (((2)*a + (2)*c + (1)*d + (-1)*e) = 0) ∨ (((2)*a + (1)*b + (1)*c + (1)*d + (-1)*e) = 0) ∨ (((2)*a + (1)*b + (2)*c + (-1)*d) = 0) ∨ (((2)*a + (1)*b + (2)*c + (-1)*e) = 0) ∨ (((2)*a + (1)*b + (2)*c + (1)*d + (-2)*e) = 0))
    (hc4 : ((1)*c + (-1)*d) ≠ 0)
    (hc5 : ((1)*b + (-2)*c + (1)*e) ≠ 0)
    (hc6 : ((1)*b + (-1)*c + (-1)*d + (1)*e) ≠ 0)
    (hc7 : ((1)*b + (-1)*c) ≠ 0)
    (hc8 : ((1)*b + (-1)*d) ≠ 0)
    (hc9 : ((2)*b + (1)*d + (-1)*e) ≠ 0)
    (hc10 : ((2)*b + (1)*c + (-1)*e) ≠ 0)
    (hc11 : ((1)*a + (-2)*b + (-1)*c + (-1)*d + (1)*e) ≠ 0)
    (hc12 : ((1)*a + (-2)*b + (2)*d + (-1)*e) ≠ 0)
    (hc13 : ((1)*a + (-1)*b + (-1)*c + (-2)*d + (1)*e) ≠ 0)
    (hc14 : ((1)*a + (-1)*b + (-1)*c + (2)*d + (-1)*e) ≠ 0)
    (hc15 : ((1)*a + (-1)*b + (-1)*d + (1)*e) ≠ 0)
    (hc16 : ((1)*a + (-1)*b) ≠ 0)
    (hc17 : ((1)*a + (-1)*b + (1)*d + (-1)*e) ≠ 0)
    (hc18 : ((1)*a + (-1)*b + (1)*c + (-1)*d) ≠ 0)
    (hc19 : ((1)*a + (-1)*b + (1)*c + (1)*d + (-1)*e) ≠ 0)
    (hc20 : ((1)*a + (-2)*c + (2)*d + (-1)*e) ≠ 0)
    (hc21 : ((1)*a + (-1)*c + (-1)*d + (1)*e) ≠ 0)
    (hc22 : ((1)*a + (-1)*c) ≠ 0)
    (hc23 : ((1)*a + (-1)*c + (1)*d + (-1)*e) ≠ 0)
    (hc24 : ((1)*a + (-2)*d + (1)*e) ≠ 0)
    (hc25 : ((1)*a + (-1)*d) ≠ 0)
    (hc26 : ((1)*a + (1)*d + (-1)*e) ≠ 0)
    (hc27 : ((1)*a + (1)*c + (-2)*d) ≠ 0)
    (hc28 : ((1)*a + (1)*c) ≠ 0)
    (hc29 : ((1)*a + (2)*c + (-1)*d) ≠ 0)
    (hc30 : ((1)*a + (1)*b + (-1)*c + (-1)*d) ≠ 0)
    (hc31 : ((1)*a + (1)*b + (-1)*c + (2)*d + (-1)*e) ≠ 0)
    (hc32 : ((1)*a + (1)*b) ≠ 0)
    (hc33 : ((1)*a + (1)*b + (2)*c + (-2)*d) ≠ 0)
    (hc34 : ((1)*a + (2)*b + (-1)*c + (1)*d + (-1)*e) ≠ 0)
    (hc35 : ((2)*a + (-1)*b + (1)*c + (2)*d + (-2)*e) ≠ 0)
    (hc36 : ((2)*a + (-1)*b + (2)*c + (1)*d + (-2)*e) ≠ 0)
    (hc37 : ((2)*a + (-1)*c + (-1)*d) ≠ 0)
    (hc38 : ((2)*a + (1)*c + (1)*d + (-2)*e) ≠ 0)
    (hc39 : ((2)*a + (1)*b + (-1)*c + (2)*d + (-2)*e) ≠ 0)
    (hc40 : 0 < ((-1)*a + (1)*b))
    (hc41 : 0 < ((-1)*b + (1)*d))
    (hc42 : 0 < ((-1)*b + (1)*c))
    (hc43 : 0 < ((-1)*c + (1)*e))
    (hc44 : 0 < ((-1)*c + (1)*d))
    (hc45 : 0 < ((-1)*d + (1)*e))
    (hc46 : 0 < ((2)*c + (1)*d + (-1)*e))
    (hc47 : 0 < ((1)*b + (1)*c + (1)*d + (-1)*e))
    (hc48 : 0 < ((2)*b + (1)*d + (-1)*e))
    (hc49 : 0 < ((2)*b + (1)*c + (-1)*d))
    (hc50 : 0 < ((2)*b + (1)*c + (-1)*e))
    (hc51 : 0 < ((1)*a))
    (hc52 : 0 < ((2)*a + (1)*d + (-1)*e))
    (hc53 : 0 < ((2)*a + (1)*c + (-1)*d))
    (hc54 : 0 < ((2)*a + (1)*c + (-1)*e))
    (hc55 : 0 < ((2)*a + (1)*b + (-1)*c))
    (hc56 : 0 < ((2)*a + (1)*b + (-1)*c + (1)*d + (-1)*e))
    (hc57 : 0 < ((2)*a + (1)*b + (-1)*d))
    (hc58 : 0 < ((2)*a + (1)*b + (-1)*e))
    (hr : ((3)*a + (1)*b + (1)*c + (-1)*e) = 0) : False := by
  have hC : Constraints a b c d e := ⟨hc0, hc1, hc2, hc3, hc4, hc5, hc6, hc7, hc8, hc9, hc10, hc11, hc12, hc13, hc14, hc15, hc16, hc17, hc18, hc19, hc20, hc21, hc22, hc23, hc24, hc25, hc26, hc27, hc28, hc29, hc30, hc31, hc32, hc33, hc34, hc35, hc36, hc37, hc38, hc39, hc40, hc41, hc42, hc43, hc44, hc45, hc46, hc47, hc48, hc49, hc50, hc51, hc52, hc53, hc54, hc55, hc56, hc57, hc58⟩
  exact node103 a b c d e hC hr
end Odd19Branch16
