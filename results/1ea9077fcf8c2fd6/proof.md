import Std

theorem odd19_root_row_filter (a b c d e : Int)
    (ho0 : 0 < a)
    (ho1 : a < b)
    (ho2 : b < c)
    (ho3 : c < d)
    (ho4 : d < e)
    (hp0 : a % 2 = 1)
    (hp1 : b % 2 = 1)
    (hp2 : c % 2 = 1)
    (hp3 : d % 2 = 1)
    (hp4 : e % 2 = 1)
    (hn0 : ((1)*b + (-2)*c + (1)*d) ≠ 0)
    (hn1 : ((1)*b + (-2)*c + (2)*d + (-1)*e) ≠ 0)
    (hn2 : ((1)*b + (-1)*c + (-1)*d + (1)*e) ≠ 0)
    (hn3 : ((1)*b + (-2)*d + (1)*e) ≠ 0)
    (hn4 : ((1)*b + (2)*d + (-1)*e) ≠ 0)
    (hn5 : ((1)*b + (1)*c + (1)*d + (-1)*e) ≠ 0)
    (hn6 : ((1)*b + (2)*c + (-1)*d) ≠ 0)
    (hn7 : ((1)*a + (-1)*b + (-1)*c + (1)*e) ≠ 0)
    (hn8 : ((1)*a + (-1)*b + (-1)*c + (1)*d) ≠ 0)
    (hn9 : ((1)*a + (-1)*b + (-1)*c + (2)*d + (-1)*e) ≠ 0)
    (hn10 : ((1)*a + (-1)*b + (-1)*d + (1)*e) ≠ 0)
    (hn11 : ((1)*a + (-1)*b + (1)*c + (-2)*d + (1)*e) ≠ 0)
    (hn12 : ((1)*a + (-2)*c + (2)*d + (-1)*e) ≠ 0)
    (hn13 : ((1)*a + (-2)*d + (1)*e) ≠ 0)
    (hn14 : ((1)*a + (2)*d + (-1)*e) ≠ 0)
    (hn15 : ((1)*a + (2)*c + (-1)*e) ≠ 0)
    (hn16 : ((1)*a + (1)*b + (-1)*c + (2)*d + (-1)*e) ≠ 0)
    (hn17 : ((1)*a + (1)*b + (2)*d + (-2)*e) ≠ 0)
    (hn18 : ((1)*a + (1)*b + (1)*c + (-1)*e) ≠ 0)
    (hn19 : ((1)*a + (1)*b + (1)*c + (1)*d + (-2)*e) ≠ 0)
    (hn20 : ((1)*a + (1)*b + (2)*c + (-2)*d) ≠ 0)
    (hn21 : ((1)*a + (1)*b + (2)*c + (-1)*d + (-1)*e) ≠ 0)
    (hn22 : ((1)*a + (1)*b + (2)*c + (-2)*e) ≠ 0)
    (hn23 : ((2)*a + (-1)*b + (1)*c + (1)*d + (-1)*e) ≠ 0)
    (hn24 : ((2)*a + (-1)*b + (2)*c + (-1)*e) ≠ 0)
    (hn25 : ((2)*a + (1)*c + (1)*d + (-2)*e) ≠ 0)
    (hn26 : ((2)*a + (2)*c + (-1)*d + (-1)*e) ≠ 0)
    (hn27 : ((2)*a + (1)*b + (-1)*c + (1)*d + (-1)*e) ≠ 0)
    (hn28 : ((2)*a + (1)*b + (-1)*d) ≠ 0)
    (hn29 : ((2)*a + (1)*b + (-1)*e) ≠ 0)
    (hn30 : ((2)*a + (1)*b + (1)*d + (-2)*e) ≠ 0)
    (hn31 : ((2)*a + (1)*b + (1)*c + (-1)*d + (-1)*e) ≠ 0)
    (hn32 : ((2)*a + (1)*b + (1)*c + (-2)*e) ≠ 0)
    (hraw : (((1)*d + (-1)*e) = 0) ∨ (((1)*d) = 0) ∨ (((1)*d + (1)*e) = 0) ∨ (((1)*c + (-1)*d) = 0) ∨ (((1)*c + (-1)*d + (1)*e) = 0) ∨ (((1)*c + (-1)*d + (2)*e) = 0) ∨ (((1)*c + (1)*d + (-2)*e) = 0) ∨ (((1)*c + (1)*d) = 0) ∨ (((2)*c + (-1)*d + (-1)*e) = 0) ∨ (((2)*c + (-1)*d + (1)*e) = 0) ∨ (((1)*b + (-2)*c + (1)*d) = 0) ∨ (((1)*b + (-2)*c + (2)*d + (-1)*e) = 0) ∨ (((1)*b + (-1)*c + (-1)*d + (1)*e) = 0) ∨ (((1)*b + (-1)*c + (1)*d + (-1)*e) = 0) ∨ (((1)*b + (-1)*c + (1)*d + (1)*e) = 0) ∨ (((1)*b + (-1)*c + (2)*d + (-2)*e) = 0) ∨ (((1)*b + (-1)*c + (2)*d) = 0) ∨ (((1)*b + (-2)*d + (1)*e) = 0) ∨ (((1)*b + (-1)*d) = 0) ∨ (((1)*b + (-1)*d + (2)*e) = 0) ∨ (((1)*b + (1)*d + (-2)*e) = 0) ∨ (((1)*b + (1)*d) = 0) ∨ (((1)*b + (2)*d + (-1)*e) = 0) ∨ (((1)*b + (1)*c + (-2)*d) = 0) ∨ (((1)*b + (1)*c + (-2)*d + (2)*e) = 0) ∨ (((1)*b + (1)*c + (-1)*d + (-1)*e) = 0) ∨ (((1)*b + (1)*c + (-1)*d + (1)*e) = 0) ∨ (((1)*b + (1)*c + (1)*d + (-1)*e) = 0) ∨ (((1)*b + (2)*c + (-2)*d + (1)*e) = 0) ∨ (((1)*b + (2)*c + (-1)*d) = 0) ∨ (((1)*a + (-1)*b + (-2)*c + (2)*d + (-2)*e) = 0) ∨ (((1)*a + (-1)*b + (-2)*c + (2)*d) = 0) ∨ (((1)*a + (-1)*b + (-1)*c + (-1)*e) = 0) ∨ (((1)*a + (-1)*b + (-1)*c + (1)*e) = 0) ∨ (((1)*a + (-1)*b + (-1)*c + (1)*d + (-2)*e) = 0) ∨ (((1)*a + (-1)*b + (-1)*c + (1)*d) = 0) ∨ (((1)*a + (-1)*b + (-1)*c + (2)*d + (-1)*e) = 0) ∨ (((1)*a + (-1)*b + (-2)*d) = 0) ∨ (((1)*a + (-1)*b + (-2)*d + (2)*e) = 0) ∨ (((1)*a + (-1)*b + (-1)*d + (-1)*e) = 0) ∨ (((1)*a + (-1)*b + (-1)*d + (1)*e) = 0) ∨ (((1)*a + (-1)*b + (-2)*e) = 0) ∨ (((1)*a + (-1)*b) = 0) ∨ (((1)*a + (-1)*b + (2)*d + (-2)*e) = 0) ∨ (((1)*a + (-1)*b + (2)*d) = 0) ∨ (((1)*a + (-1)*b + (1)*c + (-2)*d + (1)*e) = 0) ∨ (((1)*a + (-1)*b + (1)*c + (-1)*e) = 0) ∨ (((1)*a + (-1)*b + (1)*c + (1)*e) = 0) ∨ (((1)*a + (-1)*b + (1)*c + (1)*d + (-2)*e) = 0) ∨ (((1)*a + (-1)*b + (1)*c + (1)*d) = 0) ∨ (((1)*a + (-1)*b + (2)*c + (-2)*d) = 0) ∨ (((1)*a + (-1)*b + (2)*c + (-2)*d + (2)*e) = 0) ∨ (((1)*a + (-1)*b + (2)*c + (-1)*d + (-1)*e) = 0) ∨ (((1)*a + (-1)*b + (2)*c + (-1)*d + (1)*e) = 0) ∨ (((1)*a + (-1)*b + (2)*c + (-2)*e) = 0) ∨ (((1)*a + (-1)*b + (2)*c) = 0) ∨ (((1)*a + (-2)*c + (2)*d + (-1)*e) = 0) ∨ (((1)*a + (-1)*c + (2)*d + (-2)*e) = 0) ∨ (((1)*a + (-1)*c + (2)*d) = 0) ∨ (((1)*a + (-2)*d + (1)*e) = 0) ∨ (((1)*a + (-1)*e) = 0) ∨ (((1)*a) = 0) ∨ (((1)*a + (2)*d + (-1)*e) = 0) ∨ (((1)*a + (1)*c + (-2)*d) = 0) ∨ (((1)*a + (1)*c + (-2)*d + (2)*e) = 0) ∨ (((1)*a + (1)*c + (-2)*e) = 0) ∨ (((1)*a + (1)*c + (-1)*e) = 0) ∨ (((1)*a + (1)*c) = 0) ∨ (((1)*a + (2)*c + (-2)*d + (1)*e) = 0) ∨ (((1)*a + (2)*c + (-1)*e) = 0) ∨ (((1)*a + (1)*b + (-2)*c + (2)*d + (-2)*e) = 0) ∨ (((1)*a + (1)*b + (-2)*c + (2)*d) = 0) ∨ (((1)*a + (1)*b + (-1)*c + (-1)*e) = 0) ∨ (((1)*a + (1)*b + (-1)*c + (1)*e) = 0) ∨ (((1)*a + (1)*b + (-1)*c + (1)*d + (-2)*e) = 0) ∨ (((1)*a + (1)*b + (-1)*c + (1)*d) = 0) ∨ (((1)*a + (1)*b + (-1)*c + (2)*d + (-1)*e) = 0) ∨ (((1)*a + (1)*b + (-2)*d) = 0) ∨ (((1)*a + (1)*b + (-2)*d + (2)*e) = 0) ∨ (((1)*a + (1)*b + (-1)*d + (-1)*e) = 0) ∨ (((1)*a + (1)*b + (-1)*d + (1)*e) = 0) ∨ (((1)*a + (1)*b + (-2)*e) = 0) ∨ (((1)*a + (1)*b) = 0) ∨ (((1)*a + (1)*b + (2)*d + (-2)*e) = 0) ∨ (((1)*a + (1)*b + (2)*d) = 0) ∨ (((1)*a + (1)*b + (1)*c + (-2)*d + (1)*e) = 0) ∨ (((1)*a + (1)*b + (1)*c + (-1)*e) = 0) ∨ (((1)*a + (1)*b + (1)*c + (1)*e) = 0) ∨ (((1)*a + (1)*b + (1)*c + (1)*d + (-2)*e) = 0) ∨ (((1)*a + (1)*b + (1)*c + (1)*d) = 0) ∨ (((1)*a + (1)*b + (2)*c + (-2)*d) = 0) ∨ (((1)*a + (1)*b + (2)*c + (-2)*d + (2)*e) = 0) ∨ (((1)*a + (1)*b + (2)*c + (-1)*d + (-1)*e) = 0) ∨ (((1)*a + (1)*b + (2)*c + (-1)*d + (1)*e) = 0) ∨ (((1)*a + (1)*b + (2)*c + (-2)*e) = 0) ∨ (((1)*a + (1)*b + (2)*c) = 0) ∨ (((2)*a + (-1)*b + (-1)*c + (1)*d + (-1)*e) = 0) ∨ (((2)*a + (-1)*b + (-1)*d) = 0) ∨ (((2)*a + (-1)*b + (-1)*e) = 0) ∨ (((2)*a + (-1)*b + (1)*d + (-2)*e) = 0) ∨ (((2)*a + (-1)*b + (1)*d) = 0) ∨ (((2)*a + (-1)*b + (1)*c + (-1)*d + (-1)*e) = 0) ∨ (((2)*a + (-1)*b + (1)*c + (-1)*d + (1)*e) = 0) ∨ (((2)*a + (-1)*b + (1)*c + (-2)*e) = 0) ∨ (((2)*a + (-1)*b + (1)*c) = 0) ∨ (((2)*a + (-1)*b + (1)*c + (1)*d + (-1)*e) = 0) ∨ (((2)*a + (-1)*b + (2)*c + (-1)*d) = 0) ∨ (((2)*a + (-1)*b + (2)*c + (-1)*e) = 0) ∨ (((2)*a + (-1)*c + (1)*d + (-2)*e) = 0) ∨ (((2)*a + (-1)*c + (1)*d) = 0) ∨ (((2)*a + (-1)*d + (-1)*e) = 0) ∨ (((2)*a + (-1)*d + (1)*e) = 0) ∨ (((2)*a + (1)*c + (1)*d + (-2)*e) = 0) ∨ (((2)*a + (1)*c + (1)*d) = 0) ∨ (((2)*a + (2)*c + (-1)*d + (-1)*e) = 0) ∨ (((2)*a + (2)*c + (-1)*d + (1)*e) = 0) ∨ (((2)*a + (1)*b + (-1)*c + (1)*d + (-1)*e) = 0) ∨ (((2)*a + (1)*b + (-1)*d) = 0) ∨ (((2)*a + (1)*b + (-1)*e) = 0) ∨ (((2)*a + (1)*b + (1)*d + (-2)*e) = 0) ∨ (((2)*a + (1)*b + (1)*d) = 0) ∨ (((2)*a + (1)*b + (1)*c + (-1)*d + (-1)*e) = 0) ∨ (((2)*a + (1)*b + (1)*c + (-1)*d + (1)*e) = 0) ∨ (((2)*a + (1)*b + (1)*c + (-2)*e) = 0) ∨ (((2)*a + (1)*b + (1)*c) = 0) ∨ (((2)*a + (1)*b + (1)*c + (1)*d + (-1)*e) = 0) ∨ (((2)*a + (1)*b + (2)*c + (-1)*d) = 0) ∨ (((2)*a + (1)*b + (2)*c + (-1)*e) = 0) ∨ (((3)*a + (-1)*b + (-2)*e) = 0) ∨ (((3)*a + (-1)*b) = 0) ∨ (((3)*a + (-1)*b + (1)*c + (-1)*e) = 0) ∨ (((3)*a + (-1)*b + (2)*c + (-2)*e) = 0) ∨ (((3)*a + (-1)*b + (2)*c) = 0) ∨ (((3)*a + (-1)*e) = 0) ∨ (((3)*a + (1)*c + (-2)*e) = 0) ∨ (((3)*a + (1)*c) = 0) ∨ (((3)*a + (2)*c + (-1)*e) = 0) ∨ (((3)*a + (1)*b + (-2)*e) = 0) ∨ (((3)*a + (1)*b) = 0) ∨ (((3)*a + (1)*b + (1)*c + (-1)*e) = 0) ∨ (((3)*a + (1)*b + (2)*c + (-2)*e) = 0) ∨ (((3)*a + (1)*b + (2)*c) = 0)) :
    (((1)*b + (2)*c + (-2)*d + (1)*e) = 0) ∨ (((1)*a + (-1)*b + (-2)*c + (2)*d) = 0) ∨ (((1)*a + (-1)*b + (-2)*d + (2)*e) = 0) ∨ (((1)*a + (2)*c + (-2)*d + (1)*e) = 0) ∨ (((1)*a + (1)*b + (1)*c + (-2)*d + (1)*e) = 0) ∨ (((2)*a + (-1)*b + (2)*c + (-1)*d) = 0) ∨ (((2)*a + (1)*b + (1)*c + (1)*d + (-1)*e) = 0) ∨ (((2)*a + (1)*b + (2)*c + (-1)*d) = 0) ∨ (((2)*a + (1)*b + (2)*c + (-1)*e) = 0) ∨ (((3)*a + (-1)*b) = 0) ∨ (((3)*a + (-1)*b + (1)*c + (-1)*e) = 0) ∨ (((3)*a + (-1)*b + (2)*c + (-2)*e) = 0) ∨ (((3)*a + (-1)*e) = 0) ∨ (((3)*a + (1)*c + (-2)*e) = 0) ∨ (((3)*a + (2)*c + (-1)*e) = 0) ∨ (((3)*a + (1)*b + (-2)*e) = 0) ∨ (((3)*a + (1)*b + (1)*c + (-1)*e) = 0) ∨ (((3)*a + (1)*b + (2)*c + (-2)*e) = 0) := by
  rcases hraw with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h
  · exfalso
    clear hn0 hn1 hn2 hn3 hn4 hn5 hn6 hn7 hn8 hn9 hn10 hn11 hn12 hn13 hn14 hn15 hn16 hn17 hn18 hn19 hn20 hn21 hn22 hn23 hn24 hn25 hn26 hn27 hn28 hn29 hn30 hn31 hn32 hp0 hp1 hp2 hp3 hp4
    omega
  · exfalso
    clear hn0 hn1 hn2 hn3 hn4 hn5 hn6 hn7 hn8 hn9 hn10 hn11 hn12 hn13 hn14 hn15 hn16 hn17 hn18 hn19 hn20 hn21 hn22 hn23 hn24 hn25 hn26 hn27 hn28 hn29 hn30 hn31 hn32 ho0 ho1 ho2 ho3 ho4
    omega
  · exfalso
    clear hn0 hn1 hn2 hn3 hn4 hn5 hn6 hn7 hn8 hn9 hn10 hn11 hn12 hn13 hn14 hn15 hn16 hn17 hn18 hn19 hn20 hn21 hn22 hn23 hn24 hn25 hn26 hn27 hn28 hn29 hn30 hn31 hn32 hp0 hp1 hp2 hp3 hp4
    omega
  · exfalso
    clear hn0 hn1 hn2 hn3 hn4 hn5 hn6 hn7 hn8 hn9 hn10 hn11 hn12 hn13 hn14 hn15 hn16 hn17 hn18 hn19 hn20 hn21 hn22 hn23 hn24 hn25 hn26 hn27 hn28 hn29 hn30 hn31 hn32 hp0 hp1 hp2 hp3 hp4
    omega
  · exfalso
    clear hn0 hn1 hn2 hn3 hn4 hn5 hn6 hn7 hn8 hn9 hn10 hn11 hn12 hn13 hn14 hn15 hn16 hn17 hn18 hn19 hn20 hn21 hn22 hn23 hn24 hn25 hn26 hn27 hn28 hn29 hn30 hn31 hn32 ho0 ho1 ho2 ho3 ho4
    omega
  · exfalso
    clear hn0 hn1 hn2 hn3 hn4 hn5 hn6 hn7 hn8 hn9 hn10 hn11 hn12 hn13 hn14 hn15 hn16 hn17 hn18 hn19 hn20 hn21 hn22 hn23 hn24 hn25 hn26 hn27 hn28 hn29 hn30 hn31 hn32 hp0 hp1 hp2 hp3 hp4
    omega
  · exfalso
    clear hn0 hn1 hn2 hn3 hn4 hn5 hn6 hn7 hn8 hn9 hn10 hn11 hn12 hn13 hn14 hn15 hn16 hn17 hn18 hn19 hn20 hn21 hn22 hn23 hn24 hn25 hn26 hn27 hn28 hn29 hn30 hn31 hn32 hp0 hp1 hp2 hp3 hp4
    omega
  · exfalso
    clear hn0 hn1 hn2 hn3 hn4 hn5 hn6 hn7 hn8 hn9 hn10 hn11 hn12 hn13 hn14 hn15 hn16 hn17 hn18 hn19 hn20 hn21 hn22 hn23 hn24 hn25 hn26 hn27 hn28 hn29 hn30 hn31 hn32 hp0 hp1 hp2 hp3 hp4
    omega
  · exfalso
    clear hn0 hn1 hn2 hn3 hn4 hn5 hn6 hn7 hn8 hn9 hn10 hn11 hn12 hn13 hn14 hn15 hn16 hn17 hn18 hn19 hn20 hn21 hn22 hn23 hn24 hn25 hn26 hn27 hn28 hn29 hn30 hn31 hn32 hp0 hp1 hp2 hp3 hp4
    omega
  · exfalso
    clear hn0 hn1 hn2 hn3 hn4 hn5 hn6 hn7 hn8 hn9 hn10 hn11 hn12 hn13 hn14 hn15 hn16 hn17 hn18 hn19 hn20 hn21 hn22 hn23 hn24 hn25 hn26 hn27 hn28 hn29 hn30 hn31 hn32 hp0 hp1 hp2 hp3 hp4
    omega
  · exact False.elim (hn0 h)
  · exact False.elim (hn1 h)
  · exact False.elim (hn2 h)
  · exfalso
    clear hn0 hn1 hn2 hn3 hn4 hn5 hn6 hn7 hn8 hn9 hn10 hn11 hn12 hn13 hn14 hn15 hn16 hn17 hn18 hn19 hn20 hn21 hn22 hn23 hn24 hn25 hn26 hn27 hn28 hn29 hn30 hn31 hn32 hp0 hp1 hp2 hp3 hp4
    omega
  · exfalso
    clear hn0 hn1 hn2 hn3 hn4 hn5 hn6 hn7 hn8 hn9 hn10 hn11 hn12 hn13 hn14 hn15 hn16 hn17 hn18 hn19 hn20 hn21 hn22 hn23 hn24 hn25 hn26 hn27 hn28 hn29 hn30 hn31 hn32 hp0 hp1 hp2 hp3 hp4
    omega
  · exfalso
    clear hn0 hn1 hn2 hn3 hn4 hn5 hn6 hn7 hn8 hn9 hn10 hn11 hn12 hn13 hn14 hn15 hn16 hn17 hn18 hn19 hn20 hn21 hn22 hn23 hn24 hn25 hn26 hn27 hn28 hn29 hn30 hn31 hn32 hp0 hp1 hp2 hp3 hp4
    omega
  · exfalso
    clear hn0 hn1 hn2 hn3 hn4 hn5 hn6 hn7 hn8 hn9 hn10 hn11 hn12 hn13 hn14 hn15 hn16 hn17 hn18 hn19 hn20 hn21 hn22 hn23 hn24 hn25 hn26 hn27 hn28 hn29 hn30 hn31 hn32 hp0 hp1 hp2 hp3 hp4
    omega
  · exact False.elim (hn3 h)
  · exfalso
    clear hn0 hn1 hn2 hn3 hn4 hn5 hn6 hn7 hn8 hn9 hn10 hn11 hn12 hn13 hn14 hn15 hn16 hn17 hn18 hn19 hn20 hn21 hn22 hn23 hn24 hn25 hn26 hn27 hn28 hn29 hn30 hn31 hn32 hp0 hp1 hp2 hp3 hp4
    omega
  · exfalso
    clear hn0 hn1 hn2 hn3 hn4 hn5 hn6 hn7 hn8 hn9 hn10 hn11 hn12 hn13 hn14 hn15 hn16 hn17 hn18 hn19 hn20 hn21 hn22 hn23 hn24 hn25 hn26 hn27 hn28 hn29 hn30 hn31 hn32 hp0 hp1 hp2 hp3 hp4
    omega
  · exfalso
    clear hn0 hn1 hn2 hn3 hn4 hn5 hn6 hn7 hn8 hn9 hn10 hn11 hn12 hn13 hn14 hn15 hn16 hn17 hn18 hn19 hn20 hn21 hn22 hn23 hn24 hn25 hn26 hn27 hn28 hn29 hn30 hn31 hn32 hp0 hp1 hp2 hp3 hp4
    omega
  · exfalso
    clear hn0 hn1 hn2 hn3 hn4 hn5 hn6 hn7 hn8 hn9 hn10 hn11 hn12 hn13 hn14 hn15 hn16 hn17 hn18 hn19 hn20 hn21 hn22 hn23 hn24 hn25 hn26 hn27 hn28 hn29 hn30 hn31 hn32 hp0 hp1 hp2 hp3 hp4
    omega
  · exact False.elim (hn4 h)
  · exfalso
    clear hn0 hn1 hn2 hn3 hn4 hn5 hn6 hn7 hn8 hn9 hn10 hn11 hn12 hn13 hn14 hn15 hn16 hn17 hn18 hn19 hn20 hn21 hn22 hn23 hn24 hn25 hn26 hn27 hn28 hn29 hn30 hn31 hn32 hp0 hp1 hp2 hp3 hp4
    omega
  · exfalso
    clear hn0 hn1 hn2 hn3 hn4 hn5 hn6 hn7 hn8 hn9 hn10 hn11 hn12 hn13 hn14 hn15 hn16 hn17 hn18 hn19 hn20 hn21 hn22 hn23 hn24 hn25 hn26 hn27 hn28 hn29 hn30 hn31 hn32 hp0 hp1 hp2 hp3 hp4
    omega
  · exfalso
    clear hn0 hn1 hn2 hn3 hn4 hn5 hn6 hn7 hn8 hn9 hn10 hn11 hn12 hn13 hn14 hn15 hn16 hn17 hn18 hn19 hn20 hn21 hn22 hn23 hn24 hn25 hn26 hn27 hn28 hn29 hn30 hn31 hn32 hp0 hp1 hp2 hp3 hp4
    omega
  · exfalso
    clear hn0 hn1 hn2 hn3 hn4 hn5 hn6 hn7 hn8 hn9 hn10 hn11 hn12 hn13 hn14 hn15 hn16 hn17 hn18 hn19 hn20 hn21 hn22 hn23 hn24 hn25 hn26 hn27 hn28 hn29 hn30 hn31 hn32 hp0 hp1 hp2 hp3 hp4
    omega
  · exact False.elim (hn5 h)
  · exact Or.inl h
  · exact False.elim (hn6 h)
  · exfalso
    clear hn0 hn1 hn2 hn3 hn4 hn5 hn6 hn7 hn8 hn9 hn10 hn11 hn12 hn13 hn14 hn15 hn16 hn17 hn18 hn19 hn20 hn21 hn22 hn23 hn24 hn25 hn26 hn27 hn28 hn29 hn30 hn31 hn32 hp0 hp1 hp2 hp3 hp4
    omega
  · exact Or.inr (Or.inl h)
  · exfalso
    clear hn0 hn1 hn2 hn3 hn4 hn5 hn6 hn7 hn8 hn9 hn10 hn11 hn12 hn13 hn14 hn15 hn16 hn17 hn18 hn19 hn20 hn21 hn22 hn23 hn24 hn25 hn26 hn27 hn28 hn29 hn30 hn31 hn32 hp0 hp1 hp2 hp3 hp4
    omega
  · exact False.elim (hn7 h)
  · exfalso
    clear hn0 hn1 hn2 hn3 hn4 hn5 hn6 hn7 hn8 hn9 hn10 hn11 hn12 hn13 hn14 hn15 hn16 hn17 hn18 hn19 hn20 hn21 hn22 hn23 hn24 hn25 hn26 hn27 hn28 hn29 hn30 hn31 hn32 hp0 hp1 hp2 hp3 hp4
    omega
  · exact False.elim (hn8 h)
  · exact False.elim (hn9 h)
  · exfalso
    clear hn0 hn1 hn2 hn3 hn4 hn5 hn6 hn7 hn8 hn9 hn10 hn11 hn12 hn13 hn14 hn15 hn16 hn17 hn18 hn19 hn20 hn21 hn22 hn23 hn24 hn25 hn26 hn27 hn28 hn29 hn30 hn31 hn32 hp0 hp1 hp2 hp3 hp4
    omega
  · exact Or.inr (Or.inr (Or.inl h))
  · exfalso
    clear hn0 hn1 hn2 hn3 hn4 hn5 hn6 hn7 hn8 hn9 hn10 hn11 hn12 hn13 hn14 hn15 hn16 hn17 hn18 hn19 hn20 hn21 hn22 hn23 hn24 hn25 hn26 hn27 hn28 hn29 hn30 hn31 hn32 hp0 hp1 hp2 hp3 hp4
    omega
  · exact False.elim (hn10 h)
  · exfalso
    clear hn0 hn1 hn2 hn3 hn4 hn5 hn6 hn7 hn8 hn9 hn10 hn11 hn12 hn13 hn14 hn15 hn16 hn17 hn18 hn19 hn20 hn21 hn22 hn23 hn24 hn25 hn26 hn27 hn28 hn29 hn30 hn31 hn32 hp0 hp1 hp2 hp3 hp4
    omega
  · exfalso
    clear hn0 hn1 hn2 hn3 hn4 hn5 hn6 hn7 hn8 hn9 hn10 hn11 hn12 hn13 hn14 hn15 hn16 hn17 hn18 hn19 hn20 hn21 hn22 hn23 hn24 hn25 hn26 hn27 hn28 hn29 hn30 hn31 hn32 hp0 hp1 hp2 hp3 hp4
    omega
  · exfalso
    clear hn0 hn1 hn2 hn3 hn4 hn5 hn6 hn7 hn8 hn9 hn10 hn11 hn12 hn13 hn14 hn15 hn16 hn17 hn18 hn19 hn20 hn21 hn22 hn23 hn24 hn25 hn26 hn27 hn28 hn29 hn30 hn31 hn32 hp0 hp1 hp2 hp3 hp4
    omega
  · exfalso
    clear hn0 hn1 hn2 hn3 hn4 hn5 hn6 hn7 hn8 hn9 hn10 hn11 hn12 hn13 hn14 hn15 hn16 hn17 hn18 hn19 hn20 hn21 hn22 hn23 hn24 hn25 hn26 hn27 hn28 hn29 hn30 hn31 hn32 hp0 hp1 hp2 hp3 hp4
    omega
  · exact False.elim (hn11 h)
  · exfalso
    clear hn0 hn1 hn2 hn3 hn4 hn5 hn6 hn7 hn8 hn9 hn10 hn11 hn12 hn13 hn14 hn15 hn16 hn17 hn18 hn19 hn20 hn21 hn22 hn23 hn24 hn25 hn26 hn27 hn28 hn29 hn30 hn31 hn32 hp0 hp1 hp2 hp3 hp4
    omega
  · exfalso
    clear hn0 hn1 hn2 hn3 hn4 hn5 hn6 hn7 hn8 hn9 hn10 hn11 hn12 hn13 hn14 hn15 hn16 hn17 hn18 hn19 hn20 hn21 hn22 hn23 hn24 hn25 hn26 hn27 hn28 hn29 hn30 hn31 hn32 hp0 hp1 hp2 hp3 hp4
    omega
  · exfalso
    clear hn0 hn1 hn2 hn3 hn4 hn5 hn6 hn7 hn8 hn9 hn10 hn11 hn12 hn13 hn14 hn15 hn16 hn17 hn18 hn19 hn20 hn21 hn22 hn23 hn24 hn25 hn26 hn27 hn28 hn29 hn30 hn31 hn32 hp0 hp1 hp2 hp3 hp4
    omega
  · exfalso
    clear hn0 hn1 hn2 hn3 hn4 hn5 hn6 hn7 hn8 hn9 hn10 hn11 hn12 hn13 hn14 hn15 hn16 hn17 hn18 hn19 hn20 hn21 hn22 hn23 hn24 hn25 hn26 hn27 hn28 hn29 hn30 hn31 hn32 hp0 hp1 hp2 hp3 hp4
    omega
  · exfalso
    clear hn0 hn1 hn2 hn3 hn4 hn5 hn6 hn7 hn8 hn9 hn10 hn11 hn12 hn13 hn14 hn15 hn16 hn17 hn18 hn19 hn20 hn21 hn22 hn23 hn24 hn25 hn26 hn27 hn28 hn29 hn30 hn31 hn32 hp0 hp1 hp2 hp3 hp4
    omega
  · exfalso
    clear hn0 hn1 hn2 hn3 hn4 hn5 hn6 hn7 hn8 hn9 hn10 hn11 hn12 hn13 hn14 hn15 hn16 hn17 hn18 hn19 hn20 hn21 hn22 hn23 hn24 hn25 hn26 hn27 hn28 hn29 hn30 hn31 hn32 hp0 hp1 hp2 hp3 hp4
    omega
  · exfalso
    clear hn0 hn1 hn2 hn3 hn4 hn5 hn6 hn7 hn8 hn9 hn10 hn11 hn12 hn13 hn14 hn15 hn16 hn17 hn18 hn19 hn20 hn21 hn22 hn23 hn24 hn25 hn26 hn27 hn28 hn29 hn30 hn31 hn32 hp0 hp1 hp2 hp3 hp4
    omega
  · exfalso
    clear hn0 hn1 hn2 hn3 hn4 hn5 hn6 hn7 hn8 hn9 hn10 hn11 hn12 hn13 hn14 hn15 hn16 hn17 hn18 hn19 hn20 hn21 hn22 hn23 hn24 hn25 hn26 hn27 hn28 hn29 hn30 hn31 hn32 hp0 hp1 hp2 hp3 hp4
    omega
  · exfalso
    clear hn0 hn1 hn2 hn3 hn4 hn5 hn6 hn7 hn8 hn9 hn10 hn11 hn12 hn13 hn14 hn15 hn16 hn17 hn18 hn19 hn20 hn21 hn22 hn23 hn24 hn25 hn26 hn27 hn28 hn29 hn30 hn31 hn32 hp0 hp1 hp2 hp3 hp4
    omega
  · exfalso
    clear hn0 hn1 hn2 hn3 hn4 hn5 hn6 hn7 hn8 hn9 hn10 hn11 hn12 hn13 hn14 hn15 hn16 hn17 hn18 hn19 hn20 hn21 hn22 hn23 hn24 hn25 hn26 hn27 hn28 hn29 hn30 hn31 hn32 hp0 hp1 hp2 hp3 hp4
    omega
  · exact False.elim (hn12 h)
  · exfalso
    clear hn0 hn1 hn2 hn3 hn4 hn5 hn6 hn7 hn8 hn9 hn10 hn11 hn12 hn13 hn14 hn15 hn16 hn17 hn18 hn19 hn20 hn21 hn22 hn23 hn24 hn25 hn26 hn27 hn28 hn29 hn30 hn31 hn32 hp0 hp1 hp2 hp3 hp4
    omega
  · exfalso
    clear hn0 hn1 hn2 hn3 hn4 hn5 hn6 hn7 hn8 hn9 hn10 hn11 hn12 hn13 hn14 hn15 hn16 hn17 hn18 hn19 hn20 hn21 hn22 hn23 hn24 hn25 hn26 hn27 hn28 hn29 hn30 hn31 hn32 hp0 hp1 hp2 hp3 hp4
    omega
  · exact False.elim (hn13 h)
  · exfalso
    clear hn0 hn1 hn2 hn3 hn4 hn5 hn6 hn7 hn8 hn9 hn10 hn11 hn12 hn13 hn14 hn15 hn16 hn17 hn18 hn19 hn20 hn21 hn22 hn23 hn24 hn25 hn26 hn27 hn28 hn29 hn30 hn31 hn32 hp0 hp1 hp2 hp3 hp4
    omega
  · exfalso
    clear hn0 hn1 hn2 hn3 hn4 hn5 hn6 hn7 hn8 hn9 hn10 hn11 hn12 hn13 hn14 hn15 hn16 hn17 hn18 hn19 hn20 hn21 hn22 hn23 hn24 hn25 hn26 hn27 hn28 hn29 hn30 hn31 hn32 ho0 ho1 ho2 ho3 ho4
    omega
  · exact False.elim (hn14 h)
  · exfalso
    clear hn0 hn1 hn2 hn3 hn4 hn5 hn6 hn7 hn8 hn9 hn10 hn11 hn12 hn13 hn14 hn15 hn16 hn17 hn18 hn19 hn20 hn21 hn22 hn23 hn24 hn25 hn26 hn27 hn28 hn29 hn30 hn31 hn32 hp0 hp1 hp2 hp3 hp4
    omega
  · exfalso
    clear hn0 hn1 hn2 hn3 hn4 hn5 hn6 hn7 hn8 hn9 hn10 hn11 hn12 hn13 hn14 hn15 hn16 hn17 hn18 hn19 hn20 hn21 hn22 hn23 hn24 hn25 hn26 hn27 hn28 hn29 hn30 hn31 hn32 hp0 hp1 hp2 hp3 hp4
    omega
  · exfalso
    clear hn0 hn1 hn2 hn3 hn4 hn5 hn6 hn7 hn8 hn9 hn10 hn11 hn12 hn13 hn14 hn15 hn16 hn17 hn18 hn19 hn20 hn21 hn22 hn23 hn24 hn25 hn26 hn27 hn28 hn29 hn30 hn31 hn32 hp0 hp1 hp2 hp3 hp4
    omega
  · exfalso
    clear hn0 hn1 hn2 hn3 hn4 hn5 hn6 hn7 hn8 hn9 hn10 hn11 hn12 hn13 hn14 hn15 hn16 hn17 hn18 hn19 hn20 hn21 hn22 hn23 hn24 hn25 hn26 hn27 hn28 hn29 hn30 hn31 hn32 ho0 ho1 ho2 ho3 ho4
    omega
  · exfalso
    clear hn0 hn1 hn2 hn3 hn4 hn5 hn6 hn7 hn8 hn9 hn10 hn11 hn12 hn13 hn14 hn15 hn16 hn17 hn18 hn19 hn20 hn21 hn22 hn23 hn24 hn25 hn26 hn27 hn28 hn29 hn30 hn31 hn32 hp0 hp1 hp2 hp3 hp4
    omega
  · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
  · exact False.elim (hn15 h)
  · exfalso
    clear hn0 hn1 hn2 hn3 hn4 hn5 hn6 hn7 hn8 hn9 hn10 hn11 hn12 hn13 hn14 hn15 hn16 hn17 hn18 hn19 hn20 hn21 hn22 hn23 hn24 hn25 hn26 hn27 hn28 hn29 hn30 hn31 hn32 hp0 hp1 hp2 hp3 hp4
    omega
  · exfalso
    clear hn0 hn1 hn2 hn3 hn4 hn5 hn6 hn7 hn8 hn9 hn10 hn11 hn12 hn13 hn14 hn15 hn16 hn17 hn18 hn19 hn20 hn21 hn22 hn23 hn24 hn25 hn26 hn27 hn28 hn29 hn30 hn31 hn32 hp0 hp1 hp2 hp3 hp4
    omega
  · exfalso
    clear hn0 hn1 hn2 hn3 hn4 hn5 hn6 hn7 hn8 hn9 hn10 hn11 hn12 hn13 hn14 hn15 hn16 hn17 hn18 hn19 hn20 hn21 hn22 hn23 hn24 hn25 hn26 hn27 hn28 hn29 hn30 hn31 hn32 hp0 hp1 hp2 hp3 hp4
    omega
  · exfalso
    clear hn0 hn1 hn2 hn3 hn4 hn5 hn6 hn7 hn8 hn9 hn10 hn11 hn12 hn13 hn14 hn15 hn16 hn17 hn18 hn19 hn20 hn21 hn22 hn23 hn24 hn25 hn26 hn27 hn28 hn29 hn30 hn31 hn32 hp0 hp1 hp2 hp3 hp4
    omega
  · exfalso
    clear hn0 hn1 hn2 hn3 hn4 hn5 hn6 hn7 hn8 hn9 hn10 hn11 hn12 hn13 hn14 hn15 hn16 hn17 hn18 hn19 hn20 hn21 hn22 hn23 hn24 hn25 hn26 hn27 hn28 hn29 hn30 hn31 hn32 hp0 hp1 hp2 hp3 hp4
    omega
  · exfalso
    clear hn0 hn1 hn2 hn3 hn4 hn5 hn6 hn7 hn8 hn9 hn10 hn11 hn12 hn13 hn14 hn15 hn16 hn17 hn18 hn19 hn20 hn21 hn22 hn23 hn24 hn25 hn26 hn27 hn28 hn29 hn30 hn31 hn32 hp0 hp1 hp2 hp3 hp4
    omega
  · exact False.elim (hn16 h)
  · exfalso
    clear hn0 hn1 hn2 hn3 hn4 hn5 hn6 hn7 hn8 hn9 hn10 hn11 hn12 hn13 hn14 hn15 hn16 hn17 hn18 hn19 hn20 hn21 hn22 hn23 hn24 hn25 hn26 hn27 hn28 hn29 hn30 hn31 hn32 hp0 hp1 hp2 hp3 hp4
    omega
  · exfalso
    clear hn0 hn1 hn2 hn3 hn4 hn5 hn6 hn7 hn8 hn9 hn10 hn11 hn12 hn13 hn14 hn15 hn16 hn17 hn18 hn19 hn20 hn21 hn22 hn23 hn24 hn25 hn26 hn27 hn28 hn29 hn30 hn31 hn32 hp0 hp1 hp2 hp3 hp4
    omega
  · exfalso
    clear hn0 hn1 hn2 hn3 hn4 hn5 hn6 hn7 hn8 hn9 hn10 hn11 hn12 hn13 hn14 hn15 hn16 hn17 hn18 hn19 hn20 hn21 hn22 hn23 hn24 hn25 hn26 hn27 hn28 hn29 hn30 hn31 hn32 hp0 hp1 hp2 hp3 hp4
    omega
  · exfalso
    clear hn0 hn1 hn2 hn3 hn4 hn5 hn6 hn7 hn8 hn9 hn10 hn11 hn12 hn13 hn14 hn15 hn16 hn17 hn18 hn19 hn20 hn21 hn22 hn23 hn24 hn25 hn26 hn27 hn28 hn29 hn30 hn31 hn32 hp0 hp1 hp2 hp3 hp4
    omega
  · exfalso
    clear hn0 hn1 hn2 hn3 hn4 hn5 hn6 hn7 hn8 hn9 hn10 hn11 hn12 hn13 hn14 hn15 hn16 hn17 hn18 hn19 hn20 hn21 hn22 hn23 hn24 hn25 hn26 hn27 hn28 hn29 hn30 hn31 hn32 hp0 hp1 hp2 hp3 hp4
    omega
  · exfalso
    clear hn0 hn1 hn2 hn3 hn4 hn5 hn6 hn7 hn8 hn9 hn10 hn11 hn12 hn13 hn14 hn15 hn16 hn17 hn18 hn19 hn20 hn21 hn22 hn23 hn24 hn25 hn26 hn27 hn28 hn29 hn30 hn31 hn32 hp0 hp1 hp2 hp3 hp4
    omega
  · exact False.elim (hn17 h)
  · exfalso
    clear hn0 hn1 hn2 hn3 hn4 hn5 hn6 hn7 hn8 hn9 hn10 hn11 hn12 hn13 hn14 hn15 hn16 hn17 hn18 hn19 hn20 hn21 hn22 hn23 hn24 hn25 hn26 hn27 hn28 hn29 hn30 hn31 hn32 hp0 hp1 hp2 hp3 hp4
    omega
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))
  · exact False.elim (hn18 h)
  · exfalso
    clear hn0 hn1 hn2 hn3 hn4 hn5 hn6 hn7 hn8 hn9 hn10 hn11 hn12 hn13 hn14 hn15 hn16 hn17 hn18 hn19 hn20 hn21 hn22 hn23 hn24 hn25 hn26 hn27 hn28 hn29 hn30 hn31 hn32 hp0 hp1 hp2 hp3 hp4
    omega
  · exact False.elim (hn19 h)
  · exfalso
    clear hn0 hn1 hn2 hn3 hn4 hn5 hn6 hn7 hn8 hn9 hn10 hn11 hn12 hn13 hn14 hn15 hn16 hn17 hn18 hn19 hn20 hn21 hn22 hn23 hn24 hn25 hn26 hn27 hn28 hn29 hn30 hn31 hn32 hp0 hp1 hp2 hp3 hp4
    omega
  · exact False.elim (hn20 h)
  · exfalso
    clear hn0 hn1 hn2 hn3 hn4 hn5 hn6 hn7 hn8 hn9 hn10 hn11 hn12 hn13 hn14 hn15 hn16 hn17 hn18 hn19 hn20 hn21 hn22 hn23 hn24 hn25 hn26 hn27 hn28 hn29 hn30 hn31 hn32 hp0 hp1 hp2 hp3 hp4
    omega
  · exact False.elim (hn21 h)
  · exfalso
    clear hn0 hn1 hn2 hn3 hn4 hn5 hn6 hn7 hn8 hn9 hn10 hn11 hn12 hn13 hn14 hn15 hn16 hn17 hn18 hn19 hn20 hn21 hn22 hn23 hn24 hn25 hn26 hn27 hn28 hn29 hn30 hn31 hn32 hp0 hp1 hp2 hp3 hp4
    omega
  · exact False.elim (hn22 h)
  · exfalso
    clear hn0 hn1 hn2 hn3 hn4 hn5 hn6 hn7 hn8 hn9 hn10 hn11 hn12 hn13 hn14 hn15 hn16 hn17 hn18 hn19 hn20 hn21 hn22 hn23 hn24 hn25 hn26 hn27 hn28 hn29 hn30 hn31 hn32 hp0 hp1 hp2 hp3 hp4
    omega
  · exfalso
    clear hn0 hn1 hn2 hn3 hn4 hn5 hn6 hn7 hn8 hn9 hn10 hn11 hn12 hn13 hn14 hn15 hn16 hn17 hn18 hn19 hn20 hn21 hn22 hn23 hn24 hn25 hn26 hn27 hn28 hn29 hn30 hn31 hn32 hp0 hp1 hp2 hp3 hp4
    omega
  · exfalso
    clear hn0 hn1 hn2 hn3 hn4 hn5 hn6 hn7 hn8 hn9 hn10 hn11 hn12 hn13 hn14 hn15 hn16 hn17 hn18 hn19 hn20 hn21 hn22 hn23 hn24 hn25 hn26 hn27 hn28 hn29 hn30 hn31 hn32 hp0 hp1 hp2 hp3 hp4
    omega
  · exfalso
    clear hn0 hn1 hn2 hn3 hn4 hn5 hn6 hn7 hn8 hn9 hn10 hn11 hn12 hn13 hn14 hn15 hn16 hn17 hn18 hn19 hn20 hn21 hn22 hn23 hn24 hn25 hn26 hn27 hn28 hn29 hn30 hn31 hn32 hp0 hp1 hp2 hp3 hp4
    omega
  · exfalso
    clear hn0 hn1 hn2 hn3 hn4 hn5 hn6 hn7 hn8 hn9 hn10 hn11 hn12 hn13 hn14 hn15 hn16 hn17 hn18 hn19 hn20 hn21 hn22 hn23 hn24 hn25 hn26 hn27 hn28 hn29 hn30 hn31 hn32 hp0 hp1 hp2 hp3 hp4
    omega
  · exfalso
    clear hn0 hn1 hn2 hn3 hn4 hn5 hn6 hn7 hn8 hn9 hn10 hn11 hn12 hn13 hn14 hn15 hn16 hn17 hn18 hn19 hn20 hn21 hn22 hn23 hn24 hn25 hn26 hn27 hn28 hn29 hn30 hn31 hn32 hp0 hp1 hp2 hp3 hp4
    omega
  · exfalso
    clear hn0 hn1 hn2 hn3 hn4 hn5 hn6 hn7 hn8 hn9 hn10 hn11 hn12 hn13 hn14 hn15 hn16 hn17 hn18 hn19 hn20 hn21 hn22 hn23 hn24 hn25 hn26 hn27 hn28 hn29 hn30 hn31 hn32 hp0 hp1 hp2 hp3 hp4
    omega
  · exfalso
    clear hn0 hn1 hn2 hn3 hn4 hn5 hn6 hn7 hn8 hn9 hn10 hn11 hn12 hn13 hn14 hn15 hn16 hn17 hn18 hn19 hn20 hn21 hn22 hn23 hn24 hn25 hn26 hn27 hn28 hn29 hn30 hn31 hn32 hp0 hp1 hp2 hp3 hp4
    omega
  · exfalso
    clear hn0 hn1 hn2 hn3 hn4 hn5 hn6 hn7 hn8 hn9 hn10 hn11 hn12 hn13 hn14 hn15 hn16 hn17 hn18 hn19 hn20 hn21 hn22 hn23 hn24 hn25 hn26 hn27 hn28 hn29 hn30 hn31 hn32 hp0 hp1 hp2 hp3 hp4
    omega
  · exfalso
    clear hn0 hn1 hn2 hn3 hn4 hn5 hn6 hn7 hn8 hn9 hn10 hn11 hn12 hn13 hn14 hn15 hn16 hn17 hn18 hn19 hn20 hn21 hn22 hn23 hn24 hn25 hn26 hn27 hn28 hn29 hn30 hn31 hn32 hp0 hp1 hp2 hp3 hp4
    omega
  · exact False.elim (hn23 h)
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))
  · exact False.elim (hn24 h)
  · exfalso
    clear hn0 hn1 hn2 hn3 hn4 hn5 hn6 hn7 hn8 hn9 hn10 hn11 hn12 hn13 hn14 hn15 hn16 hn17 hn18 hn19 hn20 hn21 hn22 hn23 hn24 hn25 hn26 hn27 hn28 hn29 hn30 hn31 hn32 hp0 hp1 hp2 hp3 hp4
    omega
  · exfalso
    clear hn0 hn1 hn2 hn3 hn4 hn5 hn6 hn7 hn8 hn9 hn10 hn11 hn12 hn13 hn14 hn15 hn16 hn17 hn18 hn19 hn20 hn21 hn22 hn23 hn24 hn25 hn26 hn27 hn28 hn29 hn30 hn31 hn32 hp0 hp1 hp2 hp3 hp4
    omega
  · exfalso
    clear hn0 hn1 hn2 hn3 hn4 hn5 hn6 hn7 hn8 hn9 hn10 hn11 hn12 hn13 hn14 hn15 hn16 hn17 hn18 hn19 hn20 hn21 hn22 hn23 hn24 hn25 hn26 hn27 hn28 hn29 hn30 hn31 hn32 hp0 hp1 hp2 hp3 hp4
    omega
  · exfalso
    clear hn0 hn1 hn2 hn3 hn4 hn5 hn6 hn7 hn8 hn9 hn10 hn11 hn12 hn13 hn14 hn15 hn16 hn17 hn18 hn19 hn20 hn21 hn22 hn23 hn24 hn25 hn26 hn27 hn28 hn29 hn30 hn31 hn32 hp0 hp1 hp2 hp3 hp4
    omega
  · exact False.elim (hn25 h)
  · exfalso
    clear hn0 hn1 hn2 hn3 hn4 hn5 hn6 hn7 hn8 hn9 hn10 hn11 hn12 hn13 hn14 hn15 hn16 hn17 hn18 hn19 hn20 hn21 hn22 hn23 hn24 hn25 hn26 hn27 hn28 hn29 hn30 hn31 hn32 hp0 hp1 hp2 hp3 hp4
    omega
  · exact False.elim (hn26 h)
  · exfalso
    clear hn0 hn1 hn2 hn3 hn4 hn5 hn6 hn7 hn8 hn9 hn10 hn11 hn12 hn13 hn14 hn15 hn16 hn17 hn18 hn19 hn20 hn21 hn22 hn23 hn24 hn25 hn26 hn27 hn28 hn29 hn30 hn31 hn32 hp0 hp1 hp2 hp3 hp4
    omega
  · exact False.elim (hn27 h)
  · exact False.elim (hn28 h)
  · exact False.elim (hn29 h)
  · exact False.elim (hn30 h)
  · exfalso
    clear hn0 hn1 hn2 hn3 hn4 hn5 hn6 hn7 hn8 hn9 hn10 hn11 hn12 hn13 hn14 hn15 hn16 hn17 hn18 hn19 hn20 hn21 hn22 hn23 hn24 hn25 hn26 hn27 hn28 hn29 hn30 hn31 hn32 hp0 hp1 hp2 hp3 hp4
    omega
  · exact False.elim (hn31 h)
  · exfalso
    clear hn0 hn1 hn2 hn3 hn4 hn5 hn6 hn7 hn8 hn9 hn10 hn11 hn12 hn13 hn14 hn15 hn16 hn17 hn18 hn19 hn20 hn21 hn22 hn23 hn24 hn25 hn26 hn27 hn28 hn29 hn30 hn31 hn32 hp0 hp1 hp2 hp3 hp4
    omega
  · exact False.elim (hn32 h)
  · exfalso
    clear hn0 hn1 hn2 hn3 hn4 hn5 hn6 hn7 hn8 hn9 hn10 hn11 hn12 hn13 hn14 hn15 hn16 hn17 hn18 hn19 hn20 hn21 hn22 hn23 hn24 hn25 hn26 hn27 hn28 hn29 hn30 hn31 hn32 hp0 hp1 hp2 hp3 hp4
    omega
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))))))
  · exfalso
    clear hn0 hn1 hn2 hn3 hn4 hn5 hn6 hn7 hn8 hn9 hn10 hn11 hn12 hn13 hn14 hn15 hn16 hn17 hn18 hn19 hn20 hn21 hn22 hn23 hn24 hn25 hn26 hn27 hn28 hn29 hn30 hn31 hn32 hp0 hp1 hp2 hp3 hp4
    omega
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))))))))
  · exfalso
    clear hn0 hn1 hn2 hn3 hn4 hn5 hn6 hn7 hn8 hn9 hn10 hn11 hn12 hn13 hn14 hn15 hn16 hn17 hn18 hn19 hn20 hn21 hn22 hn23 hn24 hn25 hn26 hn27 hn28 hn29 hn30 hn31 hn32 hp0 hp1 hp2 hp3 hp4
    omega
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))))))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))))))))))
  · exfalso
    clear hn0 hn1 hn2 hn3 hn4 hn5 hn6 hn7 hn8 hn9 hn10 hn11 hn12 hn13 hn14 hn15 hn16 hn17 hn18 hn19 hn20 hn21 hn22 hn23 hn24 hn25 hn26 hn27 hn28 hn29 hn30 hn31 hn32 hp0 hp1 hp2 hp3 hp4
    omega
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))))))))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))))))))))))
  · exfalso
    clear hn0 hn1 hn2 hn3 hn4 hn5 hn6 hn7 hn8 hn9 hn10 hn11 hn12 hn13 hn14 hn15 hn16 hn17 hn18 hn19 hn20 hn21 hn22 hn23 hn24 hn25 hn26 hn27 hn28 hn29 hn30 hn31 hn32 hp0 hp1 hp2 hp3 hp4
    omega
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))))))))))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (h)))))))))))))))))
  · exfalso
    clear hn0 hn1 hn2 hn3 hn4 hn5 hn6 hn7 hn8 hn9 hn10 hn11 hn12 hn13 hn14 hn15 hn16 hn17 hn18 hn19 hn20 hn21 hn22 hn23 hn24 hn25 hn26 hn27 hn28 hn29 hn30 hn31 hn32 hp0 hp1 hp2 hp3 hp4
    omega
