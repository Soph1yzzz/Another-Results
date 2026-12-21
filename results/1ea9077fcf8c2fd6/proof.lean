import Std

theorem odd19_root_row_filter_reuse (a b c d e : Int)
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


def Odd19RootRaw (a b c d e : Int) : Prop :=
  (((1)*d + (-1)*e) = 0) ∨ (((1)*d) = 0) ∨ (((1)*d + (1)*e) = 0) ∨ (((1)*c + (-1)*d) = 0) ∨ (((1)*c + (-1)*d + (1)*e) = 0) ∨ (((1)*c + (-1)*d + (2)*e) = 0) ∨ (((1)*c + (1)*d + (-2)*e) = 0) ∨ (((1)*c + (1)*d) = 0) ∨ (((2)*c + (-1)*d + (-1)*e) = 0) ∨ (((2)*c + (-1)*d + (1)*e) = 0) ∨ (((1)*b + (-2)*c + (1)*d) = 0) ∨ (((1)*b + (-2)*c + (2)*d + (-1)*e) = 0) ∨ (((1)*b + (-1)*c + (-1)*d + (1)*e) = 0) ∨ (((1)*b + (-1)*c + (1)*d + (-1)*e) = 0) ∨ (((1)*b + (-1)*c + (1)*d + (1)*e) = 0) ∨ (((1)*b + (-1)*c + (2)*d + (-2)*e) = 0) ∨ (((1)*b + (-1)*c + (2)*d) = 0) ∨ (((1)*b + (-2)*d + (1)*e) = 0) ∨ (((1)*b + (-1)*d) = 0) ∨ (((1)*b + (-1)*d + (2)*e) = 0) ∨ (((1)*b + (1)*d + (-2)*e) = 0) ∨ (((1)*b + (1)*d) = 0) ∨ (((1)*b + (2)*d + (-1)*e) = 0) ∨ (((1)*b + (1)*c + (-2)*d) = 0) ∨ (((1)*b + (1)*c + (-2)*d + (2)*e) = 0) ∨ (((1)*b + (1)*c + (-1)*d + (-1)*e) = 0) ∨ (((1)*b + (1)*c + (-1)*d + (1)*e) = 0) ∨ (((1)*b + (1)*c + (1)*d + (-1)*e) = 0) ∨ (((1)*b + (2)*c + (-2)*d + (1)*e) = 0) ∨ (((1)*b + (2)*c + (-1)*d) = 0) ∨ (((1)*a + (-1)*b + (-2)*c + (2)*d + (-2)*e) = 0) ∨ (((1)*a + (-1)*b + (-2)*c + (2)*d) = 0) ∨ (((1)*a + (-1)*b + (-1)*c + (-1)*e) = 0) ∨ (((1)*a + (-1)*b + (-1)*c + (1)*e) = 0) ∨ (((1)*a + (-1)*b + (-1)*c + (1)*d + (-2)*e) = 0) ∨ (((1)*a + (-1)*b + (-1)*c + (1)*d) = 0) ∨ (((1)*a + (-1)*b + (-1)*c + (2)*d + (-1)*e) = 0) ∨ (((1)*a + (-1)*b + (-2)*d) = 0) ∨ (((1)*a + (-1)*b + (-2)*d + (2)*e) = 0) ∨ (((1)*a + (-1)*b + (-1)*d + (-1)*e) = 0) ∨ (((1)*a + (-1)*b + (-1)*d + (1)*e) = 0) ∨ (((1)*a + (-1)*b + (-2)*e) = 0) ∨ (((1)*a + (-1)*b) = 0) ∨ (((1)*a + (-1)*b + (2)*d + (-2)*e) = 0) ∨ (((1)*a + (-1)*b + (2)*d) = 0) ∨ (((1)*a + (-1)*b + (1)*c + (-2)*d + (1)*e) = 0) ∨ (((1)*a + (-1)*b + (1)*c + (-1)*e) = 0) ∨ (((1)*a + (-1)*b + (1)*c + (1)*e) = 0) ∨ (((1)*a + (-1)*b + (1)*c + (1)*d + (-2)*e) = 0) ∨ (((1)*a + (-1)*b + (1)*c + (1)*d) = 0) ∨ (((1)*a + (-1)*b + (2)*c + (-2)*d) = 0) ∨ (((1)*a + (-1)*b + (2)*c + (-2)*d + (2)*e) = 0) ∨ (((1)*a + (-1)*b + (2)*c + (-1)*d + (-1)*e) = 0) ∨ (((1)*a + (-1)*b + (2)*c + (-1)*d + (1)*e) = 0) ∨ (((1)*a + (-1)*b + (2)*c + (-2)*e) = 0) ∨ (((1)*a + (-1)*b + (2)*c) = 0) ∨ (((1)*a + (-2)*c + (2)*d + (-1)*e) = 0) ∨ (((1)*a + (-1)*c + (2)*d + (-2)*e) = 0) ∨ (((1)*a + (-1)*c + (2)*d) = 0) ∨ (((1)*a + (-2)*d + (1)*e) = 0) ∨ (((1)*a + (-1)*e) = 0) ∨ (((1)*a) = 0) ∨ (((1)*a + (2)*d + (-1)*e) = 0) ∨ (((1)*a + (1)*c + (-2)*d) = 0) ∨ (((1)*a + (1)*c + (-2)*d + (2)*e) = 0) ∨ (((1)*a + (1)*c + (-2)*e) = 0) ∨ (((1)*a + (1)*c + (-1)*e) = 0) ∨ (((1)*a + (1)*c) = 0) ∨ (((1)*a + (2)*c + (-2)*d + (1)*e) = 0) ∨ (((1)*a + (2)*c + (-1)*e) = 0) ∨ (((1)*a + (1)*b + (-2)*c + (2)*d + (-2)*e) = 0) ∨ (((1)*a + (1)*b + (-2)*c + (2)*d) = 0) ∨ (((1)*a + (1)*b + (-1)*c + (-1)*e) = 0) ∨ (((1)*a + (1)*b + (-1)*c + (1)*e) = 0) ∨ (((1)*a + (1)*b + (-1)*c + (1)*d + (-2)*e) = 0) ∨ (((1)*a + (1)*b + (-1)*c + (1)*d) = 0) ∨ (((1)*a + (1)*b + (-1)*c + (2)*d + (-1)*e) = 0) ∨ (((1)*a + (1)*b + (-2)*d) = 0) ∨ (((1)*a + (1)*b + (-2)*d + (2)*e) = 0) ∨ (((1)*a + (1)*b + (-1)*d + (-1)*e) = 0) ∨ (((1)*a + (1)*b + (-1)*d + (1)*e) = 0) ∨ (((1)*a + (1)*b + (-2)*e) = 0) ∨ (((1)*a + (1)*b) = 0) ∨ (((1)*a + (1)*b + (2)*d + (-2)*e) = 0) ∨ (((1)*a + (1)*b + (2)*d) = 0) ∨ (((1)*a + (1)*b + (1)*c + (-2)*d + (1)*e) = 0) ∨ (((1)*a + (1)*b + (1)*c + (-1)*e) = 0) ∨ (((1)*a + (1)*b + (1)*c + (1)*e) = 0) ∨ (((1)*a + (1)*b + (1)*c + (1)*d + (-2)*e) = 0) ∨ (((1)*a + (1)*b + (1)*c + (1)*d) = 0) ∨ (((1)*a + (1)*b + (2)*c + (-2)*d) = 0) ∨ (((1)*a + (1)*b + (2)*c + (-2)*d + (2)*e) = 0) ∨ (((1)*a + (1)*b + (2)*c + (-1)*d + (-1)*e) = 0) ∨ (((1)*a + (1)*b + (2)*c + (-1)*d + (1)*e) = 0) ∨ (((1)*a + (1)*b + (2)*c + (-2)*e) = 0) ∨ (((1)*a + (1)*b + (2)*c) = 0) ∨ (((2)*a + (-1)*b + (-1)*c + (1)*d + (-1)*e) = 0) ∨ (((2)*a + (-1)*b + (-1)*d) = 0) ∨ (((2)*a + (-1)*b + (-1)*e) = 0) ∨ (((2)*a + (-1)*b + (1)*d + (-2)*e) = 0) ∨ (((2)*a + (-1)*b + (1)*d) = 0) ∨ (((2)*a + (-1)*b + (1)*c + (-1)*d + (-1)*e) = 0) ∨ (((2)*a + (-1)*b + (1)*c + (-1)*d + (1)*e) = 0) ∨ (((2)*a + (-1)*b + (1)*c + (-2)*e) = 0) ∨ (((2)*a + (-1)*b + (1)*c) = 0) ∨ (((2)*a + (-1)*b + (1)*c + (1)*d + (-1)*e) = 0) ∨ (((2)*a + (-1)*b + (2)*c + (-1)*d) = 0) ∨ (((2)*a + (-1)*b + (2)*c + (-1)*e) = 0) ∨ (((2)*a + (-1)*c + (1)*d + (-2)*e) = 0) ∨ (((2)*a + (-1)*c + (1)*d) = 0) ∨ (((2)*a + (-1)*d + (-1)*e) = 0) ∨ (((2)*a + (-1)*d + (1)*e) = 0) ∨ (((2)*a + (1)*c + (1)*d + (-2)*e) = 0) ∨ (((2)*a + (1)*c + (1)*d) = 0) ∨ (((2)*a + (2)*c + (-1)*d + (-1)*e) = 0) ∨ (((2)*a + (2)*c + (-1)*d + (1)*e) = 0) ∨ (((2)*a + (1)*b + (-1)*c + (1)*d + (-1)*e) = 0) ∨ (((2)*a + (1)*b + (-1)*d) = 0) ∨ (((2)*a + (1)*b + (-1)*e) = 0) ∨ (((2)*a + (1)*b + (1)*d + (-2)*e) = 0) ∨ (((2)*a + (1)*b + (1)*d) = 0) ∨ (((2)*a + (1)*b + (1)*c + (-1)*d + (-1)*e) = 0) ∨ (((2)*a + (1)*b + (1)*c + (-1)*d + (1)*e) = 0) ∨ (((2)*a + (1)*b + (1)*c + (-2)*e) = 0) ∨ (((2)*a + (1)*b + (1)*c) = 0) ∨ (((2)*a + (1)*b + (1)*c + (1)*d + (-1)*e) = 0) ∨ (((2)*a + (1)*b + (2)*c + (-1)*d) = 0) ∨ (((2)*a + (1)*b + (2)*c + (-1)*e) = 0) ∨ (((3)*a + (-1)*b + (-2)*e) = 0) ∨ (((3)*a + (-1)*b) = 0) ∨ (((3)*a + (-1)*b + (1)*c + (-1)*e) = 0) ∨ (((3)*a + (-1)*b + (2)*c + (-2)*e) = 0) ∨ (((3)*a + (-1)*b + (2)*c) = 0) ∨ (((3)*a + (-1)*e) = 0) ∨ (((3)*a + (1)*c + (-2)*e) = 0) ∨ (((3)*a + (1)*c) = 0) ∨ (((3)*a + (2)*c + (-1)*e) = 0) ∨ (((3)*a + (1)*b + (-2)*e) = 0) ∨ (((3)*a + (1)*b) = 0) ∨ (((3)*a + (1)*b + (1)*c + (-1)*e) = 0) ∨ (((3)*a + (1)*b + (2)*c + (-2)*e) = 0) ∨ (((3)*a + (1)*b + (2)*c) = 0)

private theorem raw_0 (a b c d e : Int) (h : (((1)*d + (-1)*e) = 0)) : Odd19RootRaw a b c d e := Or.inl h

private theorem raw_1 (a b c d e : Int) (h : (((1)*d) = 0)) : Odd19RootRaw a b c d e := Or.inr (Or.inl h)

private theorem raw_2 (a b c d e : Int) (h : (((1)*d + (1)*e) = 0)) : Odd19RootRaw a b c d e := Or.inr (Or.inr (Or.inl h))

private theorem raw_3 (a b c d e : Int) (h : (((1)*c + (-1)*d) = 0)) : Odd19RootRaw a b c d e := Or.inr (Or.inr (Or.inr (Or.inl h)))

private theorem raw_4 (a b c d e : Int) (h : (((1)*c + (-1)*d + (1)*e) = 0)) : Odd19RootRaw a b c d e := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))

private theorem raw_5 (a b c d e : Int) (h : (((1)*c + (-1)*d + (2)*e) = 0)) : Odd19RootRaw a b c d e := Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))

private theorem raw_6 (a b c d e : Int) (h : (((1)*c + (1)*d + (-2)*e) = 0)) : Odd19RootRaw a b c d e := Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))))

private theorem raw_7 (a b c d e : Int) (h : (((1)*c + (1)*d) = 0)) : Odd19RootRaw a b c d e := Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))))

private theorem raw_8 (a b c d e : Int) (h : (((2)*c + (-1)*d + (-1)*e) = 0)) : Odd19RootRaw a b c d e := Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))))))

private theorem raw_9 (a b c d e : Int) (h : (((2)*c + (-1)*d + (1)*e) = 0)) : Odd19RootRaw a b c d e := Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))))))

private theorem raw_10 (a b c d e : Int) (h : (((1)*b + (-2)*c + (1)*d) = 0)) : Odd19RootRaw a b c d e := Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))))))))

private theorem raw_11 (a b c d e : Int) (h : (((1)*b + (-2)*c + (2)*d + (-1)*e) = 0)) : Odd19RootRaw a b c d e := Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))))))))

private theorem raw_12 (a b c d e : Int) (h : (((1)*b + (-1)*c + (-1)*d + (1)*e) = 0)) : Odd19RootRaw a b c d e := Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))))))))))

private theorem raw_13 (a b c d e : Int) (h : (((1)*b + (-1)*c + (1)*d + (-1)*e) = 0)) : Odd19RootRaw a b c d e := Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))))))))))

private theorem raw_14 (a b c d e : Int) (h : (((1)*b + (-1)*c + (1)*d + (1)*e) = 0)) : Odd19RootRaw a b c d e := Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))))))))))))

private theorem raw_15 (a b c d e : Int) (h : (((1)*b + (-1)*c + (2)*d + (-2)*e) = 0)) : Odd19RootRaw a b c d e := Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))))))))))))

private theorem raw_16 (a b c d e : Int) (h : (((1)*b + (-1)*c + (2)*d) = 0)) : Odd19RootRaw a b c d e := Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))))))))))))))

private theorem raw_17 (a b c d e : Int) (h : (((1)*b + (-2)*d + (1)*e) = 0)) : Odd19RootRaw a b c d e := Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))))))))))))))

private theorem raw_18 (a b c d e : Int) (h : (((1)*b + (-1)*d) = 0)) : Odd19RootRaw a b c d e := Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))))))))))))))))

private theorem raw_19 (a b c d e : Int) (h : (((1)*b + (-1)*d + (2)*e) = 0)) : Odd19RootRaw a b c d e := Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))))))))))))))))

private theorem raw_20 (a b c d e : Int) (h : (((1)*b + (1)*d + (-2)*e) = 0)) : Odd19RootRaw a b c d e := Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))))))))))))))))))

private theorem raw_21 (a b c d e : Int) (h : (((1)*b + (1)*d) = 0)) : Odd19RootRaw a b c d e := Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))))))))))))))))))

private theorem raw_22 (a b c d e : Int) (h : (((1)*b + (2)*d + (-1)*e) = 0)) : Odd19RootRaw a b c d e := Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))))))))))))))))))))

private theorem raw_23 (a b c d e : Int) (h : (((1)*b + (1)*c + (-2)*d) = 0)) : Odd19RootRaw a b c d e := Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))))))))))))))))))))

private theorem raw_24 (a b c d e : Int) (h : (((1)*b + (1)*c + (-2)*d + (2)*e) = 0)) : Odd19RootRaw a b c d e := Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))))))))))))))))))))))

private theorem raw_25 (a b c d e : Int) (h : (((1)*b + (1)*c + (-1)*d + (-1)*e) = 0)) : Odd19RootRaw a b c d e := Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))))))))))))))))))))))

private theorem raw_26 (a b c d e : Int) (h : (((1)*b + (1)*c + (-1)*d + (1)*e) = 0)) : Odd19RootRaw a b c d e := Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))))))))))))))))))))))))

private theorem raw_27 (a b c d e : Int) (h : (((1)*b + (1)*c + (1)*d + (-1)*e) = 0)) : Odd19RootRaw a b c d e := Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))))))))))))))))))))))))

private theorem raw_28 (a b c d e : Int) (h : (((1)*b + (2)*c + (-2)*d + (1)*e) = 0)) : Odd19RootRaw a b c d e := Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))))))))))))))))))))))))))

private theorem raw_29 (a b c d e : Int) (h : (((1)*b + (2)*c + (-1)*d) = 0)) : Odd19RootRaw a b c d e := Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))))))))))))))))))))))))))

private theorem raw_30 (a b c d e : Int) (h : (((1)*a + (-1)*b + (-2)*c + (2)*d + (-2)*e) = 0)) : Odd19RootRaw a b c d e := Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))))))))))))))))))))))))))))

private theorem raw_31 (a b c d e : Int) (h : (((1)*a + (-1)*b + (-2)*c + (2)*d) = 0)) : Odd19RootRaw a b c d e := Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))))))))))))))))))))))))))))

private theorem raw_32 (a b c d e : Int) (h : (((1)*a + (-1)*b + (-1)*c + (-1)*e) = 0)) : Odd19RootRaw a b c d e := Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))))))))))))))))))))))))))))))

private theorem raw_33 (a b c d e : Int) (h : (((1)*a + (-1)*b + (-1)*c + (1)*e) = 0)) : Odd19RootRaw a b c d e := Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))))))))))))))))))))))))))))))

private theorem raw_34 (a b c d e : Int) (h : (((1)*a + (-1)*b + (-1)*c + (1)*d + (-2)*e) = 0)) : Odd19RootRaw a b c d e := Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))))))))))))))))))))))))))))))))

private theorem raw_35 (a b c d e : Int) (h : (((1)*a + (-1)*b + (-1)*c + (1)*d) = 0)) : Odd19RootRaw a b c d e := Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))))))))))))))))))))))))))))))))

private theorem raw_36 (a b c d e : Int) (h : (((1)*a + (-1)*b + (-1)*c + (2)*d + (-1)*e) = 0)) : Odd19RootRaw a b c d e := Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))))))))))))))))))))))))))))))))))

private theorem raw_37 (a b c d e : Int) (h : (((1)*a + (-1)*b + (-2)*d) = 0)) : Odd19RootRaw a b c d e := Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))))))))))))))))))))))))))))))))))

private theorem raw_38 (a b c d e : Int) (h : (((1)*a + (-1)*b + (-2)*d + (2)*e) = 0)) : Odd19RootRaw a b c d e := Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))))))))))))))))))))))))))))))))))))

private theorem raw_39 (a b c d e : Int) (h : (((1)*a + (-1)*b + (-1)*d + (-1)*e) = 0)) : Odd19RootRaw a b c d e := Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))))))))))))))))))))))))))))))))))))

private theorem raw_40 (a b c d e : Int) (h : (((1)*a + (-1)*b + (-1)*d + (1)*e) = 0)) : Odd19RootRaw a b c d e := Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))))))))))))))))))))))))))))))))))))))

private theorem raw_41 (a b c d e : Int) (h : (((1)*a + (-1)*b + (-2)*e) = 0)) : Odd19RootRaw a b c d e := Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))))))))))))))))))))))))))))))))))))))

private theorem raw_42 (a b c d e : Int) (h : (((1)*a + (-1)*b) = 0)) : Odd19RootRaw a b c d e := Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))))))))))))))))))))))))))))))))))))))))

private theorem raw_43 (a b c d e : Int) (h : (((1)*a + (-1)*b + (2)*d + (-2)*e) = 0)) : Odd19RootRaw a b c d e := Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))))))))))))))))))))))))))))))))))))))))

private theorem raw_44 (a b c d e : Int) (h : (((1)*a + (-1)*b + (2)*d) = 0)) : Odd19RootRaw a b c d e := Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))))))))))))))))))))))))))))))))))))))))))

private theorem raw_45 (a b c d e : Int) (h : (((1)*a + (-1)*b + (1)*c + (-2)*d + (1)*e) = 0)) : Odd19RootRaw a b c d e := Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))))))))))))))))))))))))))))))))))))))))))

private theorem raw_46 (a b c d e : Int) (h : (((1)*a + (-1)*b + (1)*c + (-1)*e) = 0)) : Odd19RootRaw a b c d e := Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))))))))))))))))))))))))))))))))))))))))))))

private theorem raw_47 (a b c d e : Int) (h : (((1)*a + (-1)*b + (1)*c + (1)*e) = 0)) : Odd19RootRaw a b c d e := Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))))))))))))))))))))))))))))))))))))))))))))

private theorem raw_48 (a b c d e : Int) (h : (((1)*a + (-1)*b + (1)*c + (1)*d + (-2)*e) = 0)) : Odd19RootRaw a b c d e := Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))))))))))))))))))))))))))))))))))))))))))))))

private theorem raw_49 (a b c d e : Int) (h : (((1)*a + (-1)*b + (1)*c + (1)*d) = 0)) : Odd19RootRaw a b c d e := Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))))))))))))))))))))))))))))))))))))))))))))))

private theorem raw_50 (a b c d e : Int) (h : (((1)*a + (-1)*b + (2)*c + (-2)*d) = 0)) : Odd19RootRaw a b c d e := Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))))))))))))))))))))))))))))))))))))))))))))))))

private theorem raw_51 (a b c d e : Int) (h : (((1)*a + (-1)*b + (2)*c + (-2)*d + (2)*e) = 0)) : Odd19RootRaw a b c d e := Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))))))))))))))))))))))))))))))))))))))))))))))))

private theorem raw_52 (a b c d e : Int) (h : (((1)*a + (-1)*b + (2)*c + (-1)*d + (-1)*e) = 0)) : Odd19RootRaw a b c d e := Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))))))))))))))))))))))))))))))))))))))))))))))))))

private theorem raw_53 (a b c d e : Int) (h : (((1)*a + (-1)*b + (2)*c + (-1)*d + (1)*e) = 0)) : Odd19RootRaw a b c d e := Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))))))))))))))))))))))))))))))))))))))))))))))))))

private theorem raw_54 (a b c d e : Int) (h : (((1)*a + (-1)*b + (2)*c + (-2)*e) = 0)) : Odd19RootRaw a b c d e := Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))))))))))))))))))))))))))))))))))))))))))))))))))))

private theorem raw_55 (a b c d e : Int) (h : (((1)*a + (-1)*b + (2)*c) = 0)) : Odd19RootRaw a b c d e := Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))))))))))))))))))))))))))))))))))))))))))))))))))))

private theorem raw_56 (a b c d e : Int) (h : (((1)*a + (-2)*c + (2)*d + (-1)*e) = 0)) : Odd19RootRaw a b c d e := Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))))))))))))))))))))))))))))))))))))))))))))))))))))))

private theorem raw_57 (a b c d e : Int) (h : (((1)*a + (-1)*c + (2)*d + (-2)*e) = 0)) : Odd19RootRaw a b c d e := Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))))))))))))))))))))))))))))))))))))))))))))))))))))))

private theorem raw_58 (a b c d e : Int) (h : (((1)*a + (-1)*c + (2)*d) = 0)) : Odd19RootRaw a b c d e := Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))))))))))))))))))))))))))))))))))))))))))))))))))))))))

private theorem raw_59 (a b c d e : Int) (h : (((1)*a + (-2)*d + (1)*e) = 0)) : Odd19RootRaw a b c d e := Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))

private theorem raw_60 (a b c d e : Int) (h : (((1)*a + (-1)*e) = 0)) : Odd19RootRaw a b c d e := Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))

private theorem raw_61 (a b c d e : Int) (h : (((1)*a) = 0)) : Odd19RootRaw a b c d e := Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))

private theorem raw_62 (a b c d e : Int) (h : (((1)*a + (2)*d + (-1)*e) = 0)) : Odd19RootRaw a b c d e := Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))

private theorem raw_63 (a b c d e : Int) (h : (((1)*a + (1)*c + (-2)*d) = 0)) : Odd19RootRaw a b c d e := Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))

private theorem raw_64 (a b c d e : Int) (h : (((1)*a + (1)*c + (-2)*d + (2)*e) = 0)) : Odd19RootRaw a b c d e := Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))

private theorem raw_65 (a b c d e : Int) (h : (((1)*a + (1)*c + (-2)*e) = 0)) : Odd19RootRaw a b c d e := Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))

private theorem raw_66 (a b c d e : Int) (h : (((1)*a + (1)*c + (-1)*e) = 0)) : Odd19RootRaw a b c d e := Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))

private theorem raw_67 (a b c d e : Int) (h : (((1)*a + (1)*c) = 0)) : Odd19RootRaw a b c d e := Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))

private theorem raw_68 (a b c d e : Int) (h : (((1)*a + (2)*c + (-2)*d + (1)*e) = 0)) : Odd19RootRaw a b c d e := Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))

private theorem raw_69 (a b c d e : Int) (h : (((1)*a + (2)*c + (-1)*e) = 0)) : Odd19RootRaw a b c d e := Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))

private theorem raw_70 (a b c d e : Int) (h : (((1)*a + (1)*b + (-2)*c + (2)*d + (-2)*e) = 0)) : Odd19RootRaw a b c d e := Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))

private theorem raw_71 (a b c d e : Int) (h : (((1)*a + (1)*b + (-2)*c + (2)*d) = 0)) : Odd19RootRaw a b c d e := Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))

private theorem raw_72 (a b c d e : Int) (h : (((1)*a + (1)*b + (-1)*c + (-1)*e) = 0)) : Odd19RootRaw a b c d e := Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))

private theorem raw_73 (a b c d e : Int) (h : (((1)*a + (1)*b + (-1)*c + (1)*e) = 0)) : Odd19RootRaw a b c d e := Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))

private theorem raw_74 (a b c d e : Int) (h : (((1)*a + (1)*b + (-1)*c + (1)*d + (-2)*e) = 0)) : Odd19RootRaw a b c d e := Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))

private theorem raw_75 (a b c d e : Int) (h : (((1)*a + (1)*b + (-1)*c + (1)*d) = 0)) : Odd19RootRaw a b c d e := Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))

private theorem raw_76 (a b c d e : Int) (h : (((1)*a + (1)*b + (-1)*c + (2)*d + (-1)*e) = 0)) : Odd19RootRaw a b c d e := Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))

private theorem raw_77 (a b c d e : Int) (h : (((1)*a + (1)*b + (-2)*d) = 0)) : Odd19RootRaw a b c d e := Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))

private theorem raw_78 (a b c d e : Int) (h : (((1)*a + (1)*b + (-2)*d + (2)*e) = 0)) : Odd19RootRaw a b c d e := Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))

private theorem raw_79 (a b c d e : Int) (h : (((1)*a + (1)*b + (-1)*d + (-1)*e) = 0)) : Odd19RootRaw a b c d e := Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))

private theorem raw_80 (a b c d e : Int) (h : (((1)*a + (1)*b + (-1)*d + (1)*e) = 0)) : Odd19RootRaw a b c d e := Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))

private theorem raw_81 (a b c d e : Int) (h : (((1)*a + (1)*b + (-2)*e) = 0)) : Odd19RootRaw a b c d e := Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))

private theorem raw_82 (a b c d e : Int) (h : (((1)*a + (1)*b) = 0)) : Odd19RootRaw a b c d e := Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))

private theorem raw_83 (a b c d e : Int) (h : (((1)*a + (1)*b + (2)*d + (-2)*e) = 0)) : Odd19RootRaw a b c d e := Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))

private theorem raw_84 (a b c d e : Int) (h : (((1)*a + (1)*b + (2)*d) = 0)) : Odd19RootRaw a b c d e := Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))

private theorem raw_85 (a b c d e : Int) (h : (((1)*a + (1)*b + (1)*c + (-2)*d + (1)*e) = 0)) : Odd19RootRaw a b c d e := Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))

private theorem raw_86 (a b c d e : Int) (h : (((1)*a + (1)*b + (1)*c + (-1)*e) = 0)) : Odd19RootRaw a b c d e := Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))

private theorem raw_87 (a b c d e : Int) (h : (((1)*a + (1)*b + (1)*c + (1)*e) = 0)) : Odd19RootRaw a b c d e := Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))

private theorem raw_88 (a b c d e : Int) (h : (((1)*a + (1)*b + (1)*c + (1)*d + (-2)*e) = 0)) : Odd19RootRaw a b c d e := Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))

private theorem raw_89 (a b c d e : Int) (h : (((1)*a + (1)*b + (1)*c + (1)*d) = 0)) : Odd19RootRaw a b c d e := Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))

private theorem raw_90 (a b c d e : Int) (h : (((1)*a + (1)*b + (2)*c + (-2)*d) = 0)) : Odd19RootRaw a b c d e := Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))

private theorem raw_91 (a b c d e : Int) (h : (((1)*a + (1)*b + (2)*c + (-2)*d + (2)*e) = 0)) : Odd19RootRaw a b c d e := Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))

private theorem raw_92 (a b c d e : Int) (h : (((1)*a + (1)*b + (2)*c + (-1)*d + (-1)*e) = 0)) : Odd19RootRaw a b c d e := Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))

private theorem raw_93 (a b c d e : Int) (h : (((1)*a + (1)*b + (2)*c + (-1)*d + (1)*e) = 0)) : Odd19RootRaw a b c d e := Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))

private theorem raw_94 (a b c d e : Int) (h : (((1)*a + (1)*b + (2)*c + (-2)*e) = 0)) : Odd19RootRaw a b c d e := Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))

private theorem raw_95 (a b c d e : Int) (h : (((1)*a + (1)*b + (2)*c) = 0)) : Odd19RootRaw a b c d e := Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))

private theorem raw_96 (a b c d e : Int) (h : (((2)*a + (-1)*b + (-1)*c + (1)*d + (-1)*e) = 0)) : Odd19RootRaw a b c d e := Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))

private theorem raw_97 (a b c d e : Int) (h : (((2)*a + (-1)*b + (-1)*d) = 0)) : Odd19RootRaw a b c d e := Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))

private theorem raw_98 (a b c d e : Int) (h : (((2)*a + (-1)*b + (-1)*e) = 0)) : Odd19RootRaw a b c d e := Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))

private theorem raw_99 (a b c d e : Int) (h : (((2)*a + (-1)*b + (1)*d + (-2)*e) = 0)) : Odd19RootRaw a b c d e := Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))

private theorem raw_100 (a b c d e : Int) (h : (((2)*a + (-1)*b + (1)*d) = 0)) : Odd19RootRaw a b c d e := Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))

private theorem raw_101 (a b c d e : Int) (h : (((2)*a + (-1)*b + (1)*c + (-1)*d + (-1)*e) = 0)) : Odd19RootRaw a b c d e := Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))

private theorem raw_102 (a b c d e : Int) (h : (((2)*a + (-1)*b + (1)*c + (-1)*d + (1)*e) = 0)) : Odd19RootRaw a b c d e := Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))

private theorem raw_103 (a b c d e : Int) (h : (((2)*a + (-1)*b + (1)*c + (-2)*e) = 0)) : Odd19RootRaw a b c d e := Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))

private theorem raw_104 (a b c d e : Int) (h : (((2)*a + (-1)*b + (1)*c) = 0)) : Odd19RootRaw a b c d e := Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))

private theorem raw_105 (a b c d e : Int) (h : (((2)*a + (-1)*b + (1)*c + (1)*d + (-1)*e) = 0)) : Odd19RootRaw a b c d e := Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))

private theorem raw_106 (a b c d e : Int) (h : (((2)*a + (-1)*b + (2)*c + (-1)*d) = 0)) : Odd19RootRaw a b c d e := Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))

private theorem raw_107 (a b c d e : Int) (h : (((2)*a + (-1)*b + (2)*c + (-1)*e) = 0)) : Odd19RootRaw a b c d e := Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))

private theorem raw_108 (a b c d e : Int) (h : (((2)*a + (-1)*c + (1)*d + (-2)*e) = 0)) : Odd19RootRaw a b c d e := Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))

private theorem raw_109 (a b c d e : Int) (h : (((2)*a + (-1)*c + (1)*d) = 0)) : Odd19RootRaw a b c d e := Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))

private theorem raw_110 (a b c d e : Int) (h : (((2)*a + (-1)*d + (-1)*e) = 0)) : Odd19RootRaw a b c d e := Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))

private theorem raw_111 (a b c d e : Int) (h : (((2)*a + (-1)*d + (1)*e) = 0)) : Odd19RootRaw a b c d e := Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))

private theorem raw_112 (a b c d e : Int) (h : (((2)*a + (1)*c + (1)*d + (-2)*e) = 0)) : Odd19RootRaw a b c d e := Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))

private theorem raw_113 (a b c d e : Int) (h : (((2)*a + (1)*c + (1)*d) = 0)) : Odd19RootRaw a b c d e := Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))

private theorem raw_114 (a b c d e : Int) (h : (((2)*a + (2)*c + (-1)*d + (-1)*e) = 0)) : Odd19RootRaw a b c d e := Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))

private theorem raw_115 (a b c d e : Int) (h : (((2)*a + (2)*c + (-1)*d + (1)*e) = 0)) : Odd19RootRaw a b c d e := Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))

private theorem raw_116 (a b c d e : Int) (h : (((2)*a + (1)*b + (-1)*c + (1)*d + (-1)*e) = 0)) : Odd19RootRaw a b c d e := Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))

private theorem raw_117 (a b c d e : Int) (h : (((2)*a + (1)*b + (-1)*d) = 0)) : Odd19RootRaw a b c d e := Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))

private theorem raw_118 (a b c d e : Int) (h : (((2)*a + (1)*b + (-1)*e) = 0)) : Odd19RootRaw a b c d e := Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))

private theorem raw_119 (a b c d e : Int) (h : (((2)*a + (1)*b + (1)*d + (-2)*e) = 0)) : Odd19RootRaw a b c d e := Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))

private theorem raw_120 (a b c d e : Int) (h : (((2)*a + (1)*b + (1)*d) = 0)) : Odd19RootRaw a b c d e := Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))

private theorem raw_121 (a b c d e : Int) (h : (((2)*a + (1)*b + (1)*c + (-1)*d + (-1)*e) = 0)) : Odd19RootRaw a b c d e := Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))

private theorem raw_122 (a b c d e : Int) (h : (((2)*a + (1)*b + (1)*c + (-1)*d + (1)*e) = 0)) : Odd19RootRaw a b c d e := Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))

private theorem raw_123 (a b c d e : Int) (h : (((2)*a + (1)*b + (1)*c + (-2)*e) = 0)) : Odd19RootRaw a b c d e := Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))

private theorem raw_124 (a b c d e : Int) (h : (((2)*a + (1)*b + (1)*c) = 0)) : Odd19RootRaw a b c d e := Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))

private theorem raw_125 (a b c d e : Int) (h : (((2)*a + (1)*b + (1)*c + (1)*d + (-1)*e) = 0)) : Odd19RootRaw a b c d e := Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))

private theorem raw_126 (a b c d e : Int) (h : (((2)*a + (1)*b + (2)*c + (-1)*d) = 0)) : Odd19RootRaw a b c d e := Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))

private theorem raw_127 (a b c d e : Int) (h : (((2)*a + (1)*b + (2)*c + (-1)*e) = 0)) : Odd19RootRaw a b c d e := Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))

private theorem raw_128 (a b c d e : Int) (h : (((3)*a + (-1)*b + (-2)*e) = 0)) : Odd19RootRaw a b c d e := Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))

private theorem raw_129 (a b c d e : Int) (h : (((3)*a + (-1)*b) = 0)) : Odd19RootRaw a b c d e := Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))

private theorem raw_130 (a b c d e : Int) (h : (((3)*a + (-1)*b + (1)*c + (-1)*e) = 0)) : Odd19RootRaw a b c d e := Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))

private theorem raw_131 (a b c d e : Int) (h : (((3)*a + (-1)*b + (2)*c + (-2)*e) = 0)) : Odd19RootRaw a b c d e := Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))

private theorem raw_132 (a b c d e : Int) (h : (((3)*a + (-1)*b + (2)*c) = 0)) : Odd19RootRaw a b c d e := Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))

private theorem raw_133 (a b c d e : Int) (h : (((3)*a + (-1)*e) = 0)) : Odd19RootRaw a b c d e := Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))

private theorem raw_134 (a b c d e : Int) (h : (((3)*a + (1)*c + (-2)*e) = 0)) : Odd19RootRaw a b c d e := Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))

private theorem raw_135 (a b c d e : Int) (h : (((3)*a + (1)*c) = 0)) : Odd19RootRaw a b c d e := Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))

private theorem raw_136 (a b c d e : Int) (h : (((3)*a + (2)*c + (-1)*e) = 0)) : Odd19RootRaw a b c d e := Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))

private theorem raw_137 (a b c d e : Int) (h : (((3)*a + (1)*b + (-2)*e) = 0)) : Odd19RootRaw a b c d e := Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))

private theorem raw_138 (a b c d e : Int) (h : (((3)*a + (1)*b) = 0)) : Odd19RootRaw a b c d e := Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))

private theorem raw_139 (a b c d e : Int) (h : (((3)*a + (1)*b + (1)*c + (-1)*e) = 0)) : Odd19RootRaw a b c d e := Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))

private theorem raw_140 (a b c d e : Int) (h : (((3)*a + (1)*b + (2)*c + (-2)*e) = 0)) : Odd19RootRaw a b c d e := Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))

private theorem raw_141 (a b c d e : Int) (h : (((3)*a + (1)*b + (2)*c) = 0)) : Odd19RootRaw a b c d e := Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (h)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))

private theorem raw_group000 (a b c d e s t u : Int)
    (hs : s=-1 ∨ s=0 ∨ s=1) (ht : t=-1 ∨ t=0 ∨ t=1) (hu : u=-1 ∨ u=0 ∨ u=1)
    (hc : (if (-1:Int)=0 then (0:Nat) else 1)+(if (-1:Int)=0 then (0:Nat) else 1)+(if (-1:Int)=0 then (0:Nat) else 1)+(if s=0 then (0:Nat) else 1)+(if t=0 then (0:Nat) else 1)+(if u=0 then (0:Nat) else 1)=4 ∨ (if (-1:Int)=0 then (0:Nat) else 1)+(if (-1:Int)=0 then (0:Nat) else 1)+(if (-1:Int)=0 then (0:Nat) else 1)+(if s=0 then (0:Nat) else 1)+(if t=0 then (0:Nat) else 1)+(if u=0 then (0:Nat) else 1)=6) (he : (-1:Int)*a+(-1:Int)*b+(-1:Int)*c+s*e+t*(a+c-d)+u*(a+d-e)=0) : Odd19RootRaw a b c d e := by
  rcases hs with h|h|h <;> rcases ht with i|i|i <;> rcases hu with j|j|j <;> subst s <;> subst t <;> subst u
  · exact raw_141 a b c d e (by clear hc; omega)
  · simp at hc
  · exact raw_91 a b c d e (by clear hc; omega)
  · simp at hc
  · exact raw_87 a b c d e (by clear hc; omega)
  · simp at hc
  · exact raw_84 a b c d e (by clear hc; omega)
  · simp at hc
  · exact raw_41 a b c d e (by clear hc; omega)
  · simp at hc
  · exact raw_126 a b c d e (by clear hc; omega)
  · simp at hc
  · exact raw_125 a b c d e (by clear hc; omega)
  · simp at hc
  · exact raw_26 a b c d e (by clear hc; omega)
  · simp at hc
  · exact raw_21 a b c d e (by clear hc; omega)
  · simp at hc
  · exact raw_140 a b c d e (by clear hc; omega)
  · simp at hc
  · exact raw_90 a b c d e (by clear hc; omega)
  · simp at hc
  · exact raw_86 a b c d e (by clear hc; omega)
  · simp at hc
  · exact raw_83 a b c d e (by clear hc; omega)
  · simp at hc
  · exact raw_42 a b c d e (by clear hc; omega)

private theorem raw_group001 (a b c d e s t u : Int)
    (hs : s=-1 ∨ s=0 ∨ s=1) (ht : t=-1 ∨ t=0 ∨ t=1) (hu : u=-1 ∨ u=0 ∨ u=1)
    (hc : (if (-1:Int)=0 then (0:Nat) else 1)+(if (-1:Int)=0 then (0:Nat) else 1)+(if (0:Int)=0 then (0:Nat) else 1)+(if s=0 then (0:Nat) else 1)+(if t=0 then (0:Nat) else 1)+(if u=0 then (0:Nat) else 1)=4 ∨ (if (-1:Int)=0 then (0:Nat) else 1)+(if (-1:Int)=0 then (0:Nat) else 1)+(if (0:Int)=0 then (0:Nat) else 1)+(if s=0 then (0:Nat) else 1)+(if t=0 then (0:Nat) else 1)+(if u=0 then (0:Nat) else 1)=6) (he : (-1:Int)*a+(-1:Int)*b+(0:Int)*c+s*e+t*(a+c-d)+u*(a+d-e)=0) : Odd19RootRaw a b c d e := by
  rcases hs with h|h|h <;> rcases ht with i|i|i <;> rcases hu with j|j|j <;> subst s <;> subst t <;> subst u
  · simp at hc
  · exact raw_122 a b c d e (by clear hc; omega)
  · simp at hc
  · exact raw_120 a b c d e (by clear hc; omega)
  · simp at hc
  · exact raw_19 a b c d e (by clear hc; omega)
  · simp at hc
  · exact raw_14 a b c d e (by clear hc; omega)
  · simp at hc
  · exact raw_139 a b c d e (by clear hc; omega)
  · simp at hc
  · exact raw_85 a b c d e (by clear hc; omega)
  · simp at hc
  · simp at hc
  · simp at hc
  · exact raw_76 a b c d e (by clear hc; omega)
  · simp at hc
  · exact raw_46 a b c d e (by clear hc; omega)
  · simp at hc
  · exact raw_121 a b c d e (by clear hc; omega)
  · simp at hc
  · exact raw_119 a b c d e (by clear hc; omega)
  · simp at hc
  · exact raw_18 a b c d e (by clear hc; omega)
  · simp at hc
  · exact raw_13 a b c d e (by clear hc; omega)
  · simp at hc

private theorem raw_group002 (a b c d e s t u : Int)
    (hs : s=-1 ∨ s=0 ∨ s=1) (ht : t=-1 ∨ t=0 ∨ t=1) (hu : u=-1 ∨ u=0 ∨ u=1)
    (hc : (if (-1:Int)=0 then (0:Nat) else 1)+(if (-1:Int)=0 then (0:Nat) else 1)+(if (1:Int)=0 then (0:Nat) else 1)+(if s=0 then (0:Nat) else 1)+(if t=0 then (0:Nat) else 1)+(if u=0 then (0:Nat) else 1)=4 ∨ (if (-1:Int)=0 then (0:Nat) else 1)+(if (-1:Int)=0 then (0:Nat) else 1)+(if (1:Int)=0 then (0:Nat) else 1)+(if s=0 then (0:Nat) else 1)+(if t=0 then (0:Nat) else 1)+(if u=0 then (0:Nat) else 1)=6) (he : (-1:Int)*a+(-1:Int)*b+(1:Int)*c+s*e+t*(a+c-d)+u*(a+d-e)=0) : Odd19RootRaw a b c d e := by
  rcases hs with h|h|h <;> rcases ht with i|i|i <;> rcases hu with j|j|j <;> subst s <;> subst t <;> subst u
  · exact raw_138 a b c d e (by clear hc; omega)
  · simp at hc
  · exact raw_78 a b c d e (by clear hc; omega)
  · simp at hc
  · exact raw_73 a b c d e (by clear hc; omega)
  · simp at hc
  · exact raw_71 a b c d e (by clear hc; omega)
  · simp at hc
  · exact raw_54 a b c d e (by clear hc; omega)
  · simp at hc
  · exact raw_117 a b c d e (by clear hc; omega)
  · simp at hc
  · exact raw_116 a b c d e (by clear hc; omega)
  · simp at hc
  · exact raw_12 a b c d e (by clear hc; omega)
  · simp at hc
  · exact raw_10 a b c d e (by clear hc; omega)
  · simp at hc
  · exact raw_137 a b c d e (by clear hc; omega)
  · simp at hc
  · exact raw_77 a b c d e (by clear hc; omega)
  · simp at hc
  · exact raw_72 a b c d e (by clear hc; omega)
  · simp at hc
  · exact raw_70 a b c d e (by clear hc; omega)
  · simp at hc
  · exact raw_55 a b c d e (by clear hc; omega)

private theorem raw_group010 (a b c d e s t u : Int)
    (hs : s=-1 ∨ s=0 ∨ s=1) (ht : t=-1 ∨ t=0 ∨ t=1) (hu : u=-1 ∨ u=0 ∨ u=1)
    (hc : (if (-1:Int)=0 then (0:Nat) else 1)+(if (0:Int)=0 then (0:Nat) else 1)+(if (-1:Int)=0 then (0:Nat) else 1)+(if s=0 then (0:Nat) else 1)+(if t=0 then (0:Nat) else 1)+(if u=0 then (0:Nat) else 1)=4 ∨ (if (-1:Int)=0 then (0:Nat) else 1)+(if (0:Int)=0 then (0:Nat) else 1)+(if (-1:Int)=0 then (0:Nat) else 1)+(if s=0 then (0:Nat) else 1)+(if t=0 then (0:Nat) else 1)+(if u=0 then (0:Nat) else 1)=6) (he : (-1:Int)*a+(0:Int)*b+(-1:Int)*c+s*e+t*(a+c-d)+u*(a+d-e)=0) : Odd19RootRaw a b c d e := by
  rcases hs with h|h|h <;> rcases ht with i|i|i <;> rcases hu with j|j|j <;> subst s <;> subst t <;> subst u
  · simp at hc
  · exact raw_115 a b c d e (by clear hc; omega)
  · simp at hc
  · exact raw_113 a b c d e (by clear hc; omega)
  · simp at hc
  · exact raw_5 a b c d e (by clear hc; omega)
  · simp at hc
  · exact raw_2 a b c d e (by clear hc; omega)
  · simp at hc
  · exact raw_136 a b c d e (by clear hc; omega)
  · simp at hc
  · exact raw_68 a b c d e (by clear hc; omega)
  · simp at hc
  · simp at hc
  · simp at hc
  · exact raw_62 a b c d e (by clear hc; omega)
  · simp at hc
  · exact raw_60 a b c d e (by clear hc; omega)
  · simp at hc
  · exact raw_114 a b c d e (by clear hc; omega)
  · simp at hc
  · exact raw_112 a b c d e (by clear hc; omega)
  · simp at hc
  · exact raw_3 a b c d e (by clear hc; omega)
  · simp at hc
  · exact raw_0 a b c d e (by clear hc; omega)
  · simp at hc

private theorem raw_group011 (a b c d e s t u : Int)
    (hs : s=-1 ∨ s=0 ∨ s=1) (ht : t=-1 ∨ t=0 ∨ t=1) (hu : u=-1 ∨ u=0 ∨ u=1)
    (hc : (if (-1:Int)=0 then (0:Nat) else 1)+(if (0:Int)=0 then (0:Nat) else 1)+(if (0:Int)=0 then (0:Nat) else 1)+(if s=0 then (0:Nat) else 1)+(if t=0 then (0:Nat) else 1)+(if u=0 then (0:Nat) else 1)=4 ∨ (if (-1:Int)=0 then (0:Nat) else 1)+(if (0:Int)=0 then (0:Nat) else 1)+(if (0:Int)=0 then (0:Nat) else 1)+(if s=0 then (0:Nat) else 1)+(if t=0 then (0:Nat) else 1)+(if u=0 then (0:Nat) else 1)=6) (he : (-1:Int)*a+(0:Int)*b+(0:Int)*c+s*e+t*(a+c-d)+u*(a+d-e)=0) : Odd19RootRaw a b c d e := by
  rcases hs with h|h|h <;> rcases ht with i|i|i <;> rcases hu with j|j|j <;> subst s <;> subst t <;> subst u
  · exact raw_135 a b c d e (by clear hc; omega)
  · simp at hc
  · exact raw_64 a b c d e (by clear hc; omega)
  · simp at hc
  · simp at hc
  · simp at hc
  · exact raw_58 a b c d e (by clear hc; omega)
  · simp at hc
  · exact raw_65 a b c d e (by clear hc; omega)
  · simp at hc
  · simp at hc
  · simp at hc
  · simp at hc
  · simp at hc
  · simp at hc
  · simp at hc
  · simp at hc
  · simp at hc
  · exact raw_134 a b c d e (by clear hc; omega)
  · simp at hc
  · exact raw_63 a b c d e (by clear hc; omega)
  · simp at hc
  · simp at hc
  · simp at hc
  · exact raw_57 a b c d e (by clear hc; omega)
  · simp at hc
  · exact raw_67 a b c d e (by clear hc; omega)

private theorem raw_group012 (a b c d e s t u : Int)
    (hs : s=-1 ∨ s=0 ∨ s=1) (ht : t=-1 ∨ t=0 ∨ t=1) (hu : u=-1 ∨ u=0 ∨ u=1)
    (hc : (if (-1:Int)=0 then (0:Nat) else 1)+(if (0:Int)=0 then (0:Nat) else 1)+(if (1:Int)=0 then (0:Nat) else 1)+(if s=0 then (0:Nat) else 1)+(if t=0 then (0:Nat) else 1)+(if u=0 then (0:Nat) else 1)=4 ∨ (if (-1:Int)=0 then (0:Nat) else 1)+(if (0:Int)=0 then (0:Nat) else 1)+(if (1:Int)=0 then (0:Nat) else 1)+(if s=0 then (0:Nat) else 1)+(if t=0 then (0:Nat) else 1)+(if u=0 then (0:Nat) else 1)=6) (he : (-1:Int)*a+(0:Int)*b+(1:Int)*c+s*e+t*(a+c-d)+u*(a+d-e)=0) : Odd19RootRaw a b c d e := by
  rcases hs with h|h|h <;> rcases ht with i|i|i <;> rcases hu with j|j|j <;> subst s <;> subst t <;> subst u
  · simp at hc
  · exact raw_111 a b c d e (by clear hc; omega)
  · simp at hc
  · exact raw_109 a b c d e (by clear hc; omega)
  · simp at hc
  · exact raw_6 a b c d e (by clear hc; omega)
  · simp at hc
  · exact raw_8 a b c d e (by clear hc; omega)
  · simp at hc
  · exact raw_133 a b c d e (by clear hc; omega)
  · simp at hc
  · exact raw_59 a b c d e (by clear hc; omega)
  · simp at hc
  · simp at hc
  · simp at hc
  · exact raw_56 a b c d e (by clear hc; omega)
  · simp at hc
  · exact raw_69 a b c d e (by clear hc; omega)
  · simp at hc
  · exact raw_110 a b c d e (by clear hc; omega)
  · simp at hc
  · exact raw_108 a b c d e (by clear hc; omega)
  · simp at hc
  · exact raw_7 a b c d e (by clear hc; omega)
  · simp at hc
  · exact raw_9 a b c d e (by clear hc; omega)
  · simp at hc

private theorem raw_group020 (a b c d e s t u : Int)
    (hs : s=-1 ∨ s=0 ∨ s=1) (ht : t=-1 ∨ t=0 ∨ t=1) (hu : u=-1 ∨ u=0 ∨ u=1)
    (hc : (if (-1:Int)=0 then (0:Nat) else 1)+(if (1:Int)=0 then (0:Nat) else 1)+(if (-1:Int)=0 then (0:Nat) else 1)+(if s=0 then (0:Nat) else 1)+(if t=0 then (0:Nat) else 1)+(if u=0 then (0:Nat) else 1)=4 ∨ (if (-1:Int)=0 then (0:Nat) else 1)+(if (1:Int)=0 then (0:Nat) else 1)+(if (-1:Int)=0 then (0:Nat) else 1)+(if s=0 then (0:Nat) else 1)+(if t=0 then (0:Nat) else 1)+(if u=0 then (0:Nat) else 1)=6) (he : (-1:Int)*a+(1:Int)*b+(-1:Int)*c+s*e+t*(a+c-d)+u*(a+d-e)=0) : Odd19RootRaw a b c d e := by
  rcases hs with h|h|h <;> rcases ht with i|i|i <;> rcases hu with j|j|j <;> subst s <;> subst t <;> subst u
  · exact raw_132 a b c d e (by clear hc; omega)
  · simp at hc
  · exact raw_51 a b c d e (by clear hc; omega)
  · simp at hc
  · exact raw_47 a b c d e (by clear hc; omega)
  · simp at hc
  · exact raw_44 a b c d e (by clear hc; omega)
  · simp at hc
  · exact raw_81 a b c d e (by clear hc; omega)
  · simp at hc
  · exact raw_106 a b c d e (by clear hc; omega)
  · simp at hc
  · exact raw_105 a b c d e (by clear hc; omega)
  · simp at hc
  · exact raw_13 a b c d e (by clear hc; omega)
  · simp at hc
  · exact raw_18 a b c d e (by clear hc; omega)
  · simp at hc
  · exact raw_131 a b c d e (by clear hc; omega)
  · simp at hc
  · exact raw_50 a b c d e (by clear hc; omega)
  · simp at hc
  · exact raw_46 a b c d e (by clear hc; omega)
  · simp at hc
  · exact raw_43 a b c d e (by clear hc; omega)
  · simp at hc
  · exact raw_82 a b c d e (by clear hc; omega)

private theorem raw_group021 (a b c d e s t u : Int)
    (hs : s=-1 ∨ s=0 ∨ s=1) (ht : t=-1 ∨ t=0 ∨ t=1) (hu : u=-1 ∨ u=0 ∨ u=1)
    (hc : (if (-1:Int)=0 then (0:Nat) else 1)+(if (1:Int)=0 then (0:Nat) else 1)+(if (0:Int)=0 then (0:Nat) else 1)+(if s=0 then (0:Nat) else 1)+(if t=0 then (0:Nat) else 1)+(if u=0 then (0:Nat) else 1)=4 ∨ (if (-1:Int)=0 then (0:Nat) else 1)+(if (1:Int)=0 then (0:Nat) else 1)+(if (0:Int)=0 then (0:Nat) else 1)+(if s=0 then (0:Nat) else 1)+(if t=0 then (0:Nat) else 1)+(if u=0 then (0:Nat) else 1)=6) (he : (-1:Int)*a+(1:Int)*b+(0:Int)*c+s*e+t*(a+c-d)+u*(a+d-e)=0) : Odd19RootRaw a b c d e := by
  rcases hs with h|h|h <;> rcases ht with i|i|i <;> rcases hu with j|j|j <;> subst s <;> subst t <;> subst u
  · simp at hc
  · exact raw_102 a b c d e (by clear hc; omega)
  · simp at hc
  · exact raw_100 a b c d e (by clear hc; omega)
  · simp at hc
  · exact raw_20 a b c d e (by clear hc; omega)
  · simp at hc
  · exact raw_25 a b c d e (by clear hc; omega)
  · simp at hc
  · exact raw_130 a b c d e (by clear hc; omega)
  · simp at hc
  · exact raw_45 a b c d e (by clear hc; omega)
  · simp at hc
  · simp at hc
  · simp at hc
  · exact raw_36 a b c d e (by clear hc; omega)
  · simp at hc
  · exact raw_86 a b c d e (by clear hc; omega)
  · simp at hc
  · exact raw_101 a b c d e (by clear hc; omega)
  · simp at hc
  · exact raw_99 a b c d e (by clear hc; omega)
  · simp at hc
  · exact raw_21 a b c d e (by clear hc; omega)
  · simp at hc
  · exact raw_26 a b c d e (by clear hc; omega)
  · simp at hc

private theorem raw_group022 (a b c d e s t u : Int)
    (hs : s=-1 ∨ s=0 ∨ s=1) (ht : t=-1 ∨ t=0 ∨ t=1) (hu : u=-1 ∨ u=0 ∨ u=1)
    (hc : (if (-1:Int)=0 then (0:Nat) else 1)+(if (1:Int)=0 then (0:Nat) else 1)+(if (1:Int)=0 then (0:Nat) else 1)+(if s=0 then (0:Nat) else 1)+(if t=0 then (0:Nat) else 1)+(if u=0 then (0:Nat) else 1)=4 ∨ (if (-1:Int)=0 then (0:Nat) else 1)+(if (1:Int)=0 then (0:Nat) else 1)+(if (1:Int)=0 then (0:Nat) else 1)+(if s=0 then (0:Nat) else 1)+(if t=0 then (0:Nat) else 1)+(if u=0 then (0:Nat) else 1)=6) (he : (-1:Int)*a+(1:Int)*b+(1:Int)*c+s*e+t*(a+c-d)+u*(a+d-e)=0) : Odd19RootRaw a b c d e := by
  rcases hs with h|h|h <;> rcases ht with i|i|i <;> rcases hu with j|j|j <;> subst s <;> subst t <;> subst u
  · exact raw_129 a b c d e (by clear hc; omega)
  · simp at hc
  · exact raw_38 a b c d e (by clear hc; omega)
  · simp at hc
  · exact raw_33 a b c d e (by clear hc; omega)
  · simp at hc
  · exact raw_31 a b c d e (by clear hc; omega)
  · simp at hc
  · exact raw_94 a b c d e (by clear hc; omega)
  · simp at hc
  · exact raw_97 a b c d e (by clear hc; omega)
  · simp at hc
  · exact raw_96 a b c d e (by clear hc; omega)
  · simp at hc
  · exact raw_27 a b c d e (by clear hc; omega)
  · simp at hc
  · exact raw_29 a b c d e (by clear hc; omega)
  · simp at hc
  · exact raw_128 a b c d e (by clear hc; omega)
  · simp at hc
  · exact raw_37 a b c d e (by clear hc; omega)
  · simp at hc
  · exact raw_32 a b c d e (by clear hc; omega)
  · simp at hc
  · exact raw_30 a b c d e (by clear hc; omega)
  · simp at hc
  · exact raw_95 a b c d e (by clear hc; omega)

private theorem raw_group100 (a b c d e s t u : Int)
    (hs : s=-1 ∨ s=0 ∨ s=1) (ht : t=-1 ∨ t=0 ∨ t=1) (hu : u=-1 ∨ u=0 ∨ u=1)
    (hc : (if (0:Int)=0 then (0:Nat) else 1)+(if (-1:Int)=0 then (0:Nat) else 1)+(if (-1:Int)=0 then (0:Nat) else 1)+(if s=0 then (0:Nat) else 1)+(if t=0 then (0:Nat) else 1)+(if u=0 then (0:Nat) else 1)=4 ∨ (if (0:Int)=0 then (0:Nat) else 1)+(if (-1:Int)=0 then (0:Nat) else 1)+(if (-1:Int)=0 then (0:Nat) else 1)+(if s=0 then (0:Nat) else 1)+(if t=0 then (0:Nat) else 1)+(if u=0 then (0:Nat) else 1)=6) (he : (0:Int)*a+(-1:Int)*b+(-1:Int)*c+s*e+t*(a+c-d)+u*(a+d-e)=0) : Odd19RootRaw a b c d e := by
  rcases hs with h|h|h <;> rcases ht with i|i|i <;> rcases hu with j|j|j <;> subst s <;> subst t <;> subst u
  · simp at hc
  · exact raw_93 a b c d e (by clear hc; omega)
  · simp at hc
  · exact raw_89 a b c d e (by clear hc; omega)
  · simp at hc
  · exact raw_34 a b c d e (by clear hc; omega)
  · simp at hc
  · exact raw_39 a b c d e (by clear hc; omega)
  · simp at hc
  · exact raw_127 a b c d e (by clear hc; omega)
  · simp at hc
  · exact raw_28 a b c d e (by clear hc; omega)
  · simp at hc
  · simp at hc
  · simp at hc
  · exact raw_22 a b c d e (by clear hc; omega)
  · simp at hc
  · exact raw_98 a b c d e (by clear hc; omega)
  · simp at hc
  · exact raw_92 a b c d e (by clear hc; omega)
  · simp at hc
  · exact raw_88 a b c d e (by clear hc; omega)
  · simp at hc
  · exact raw_35 a b c d e (by clear hc; omega)
  · simp at hc
  · exact raw_40 a b c d e (by clear hc; omega)
  · simp at hc

private theorem raw_group101 (a b c d e s t u : Int)
    (hs : s=-1 ∨ s=0 ∨ s=1) (ht : t=-1 ∨ t=0 ∨ t=1) (hu : u=-1 ∨ u=0 ∨ u=1)
    (hc : (if (0:Int)=0 then (0:Nat) else 1)+(if (-1:Int)=0 then (0:Nat) else 1)+(if (0:Int)=0 then (0:Nat) else 1)+(if s=0 then (0:Nat) else 1)+(if t=0 then (0:Nat) else 1)+(if u=0 then (0:Nat) else 1)=4 ∨ (if (0:Int)=0 then (0:Nat) else 1)+(if (-1:Int)=0 then (0:Nat) else 1)+(if (0:Int)=0 then (0:Nat) else 1)+(if s=0 then (0:Nat) else 1)+(if t=0 then (0:Nat) else 1)+(if u=0 then (0:Nat) else 1)=6) (he : (0:Int)*a+(-1:Int)*b+(0:Int)*c+s*e+t*(a+c-d)+u*(a+d-e)=0) : Odd19RootRaw a b c d e := by
  rcases hs with h|h|h <;> rcases ht with i|i|i <;> rcases hu with j|j|j <;> subst s <;> subst t <;> subst u
  · exact raw_124 a b c d e (by clear hc; omega)
  · simp at hc
  · exact raw_24 a b c d e (by clear hc; omega)
  · simp at hc
  · simp at hc
  · simp at hc
  · exact raw_16 a b c d e (by clear hc; omega)
  · simp at hc
  · exact raw_103 a b c d e (by clear hc; omega)
  · simp at hc
  · simp at hc
  · simp at hc
  · simp at hc
  · simp at hc
  · simp at hc
  · simp at hc
  · simp at hc
  · simp at hc
  · exact raw_123 a b c d e (by clear hc; omega)
  · simp at hc
  · exact raw_23 a b c d e (by clear hc; omega)
  · simp at hc
  · simp at hc
  · simp at hc
  · exact raw_15 a b c d e (by clear hc; omega)
  · simp at hc
  · exact raw_104 a b c d e (by clear hc; omega)

private theorem raw_group102 (a b c d e s t u : Int)
    (hs : s=-1 ∨ s=0 ∨ s=1) (ht : t=-1 ∨ t=0 ∨ t=1) (hu : u=-1 ∨ u=0 ∨ u=1)
    (hc : (if (0:Int)=0 then (0:Nat) else 1)+(if (-1:Int)=0 then (0:Nat) else 1)+(if (1:Int)=0 then (0:Nat) else 1)+(if s=0 then (0:Nat) else 1)+(if t=0 then (0:Nat) else 1)+(if u=0 then (0:Nat) else 1)=4 ∨ (if (0:Int)=0 then (0:Nat) else 1)+(if (-1:Int)=0 then (0:Nat) else 1)+(if (1:Int)=0 then (0:Nat) else 1)+(if s=0 then (0:Nat) else 1)+(if t=0 then (0:Nat) else 1)+(if u=0 then (0:Nat) else 1)=6) (he : (0:Int)*a+(-1:Int)*b+(1:Int)*c+s*e+t*(a+c-d)+u*(a+d-e)=0) : Odd19RootRaw a b c d e := by
  rcases hs with h|h|h <;> rcases ht with i|i|i <;> rcases hu with j|j|j <;> subst s <;> subst t <;> subst u
  · simp at hc
  · exact raw_80 a b c d e (by clear hc; omega)
  · simp at hc
  · exact raw_75 a b c d e (by clear hc; omega)
  · simp at hc
  · exact raw_48 a b c d e (by clear hc; omega)
  · simp at hc
  · exact raw_52 a b c d e (by clear hc; omega)
  · simp at hc
  · exact raw_118 a b c d e (by clear hc; omega)
  · simp at hc
  · exact raw_17 a b c d e (by clear hc; omega)
  · simp at hc
  · simp at hc
  · simp at hc
  · exact raw_11 a b c d e (by clear hc; omega)
  · simp at hc
  · exact raw_107 a b c d e (by clear hc; omega)
  · simp at hc
  · exact raw_79 a b c d e (by clear hc; omega)
  · simp at hc
  · exact raw_74 a b c d e (by clear hc; omega)
  · simp at hc
  · exact raw_49 a b c d e (by clear hc; omega)
  · simp at hc
  · exact raw_53 a b c d e (by clear hc; omega)
  · simp at hc

private theorem raw_group110 (a b c d e s t u : Int)
    (hs : s=-1 ∨ s=0 ∨ s=1) (ht : t=-1 ∨ t=0 ∨ t=1) (hu : u=-1 ∨ u=0 ∨ u=1)
    (hc : (if (0:Int)=0 then (0:Nat) else 1)+(if (0:Int)=0 then (0:Nat) else 1)+(if (-1:Int)=0 then (0:Nat) else 1)+(if s=0 then (0:Nat) else 1)+(if t=0 then (0:Nat) else 1)+(if u=0 then (0:Nat) else 1)=4 ∨ (if (0:Int)=0 then (0:Nat) else 1)+(if (0:Int)=0 then (0:Nat) else 1)+(if (-1:Int)=0 then (0:Nat) else 1)+(if s=0 then (0:Nat) else 1)+(if t=0 then (0:Nat) else 1)+(if u=0 then (0:Nat) else 1)=6) (he : (0:Int)*a+(0:Int)*b+(-1:Int)*c+s*e+t*(a+c-d)+u*(a+d-e)=0) : Odd19RootRaw a b c d e := by
  rcases hs with h|h|h <;> rcases ht with i|i|i <;> rcases hu with j|j|j <;> subst s <;> subst t <;> subst u
  · exact raw_67 a b c d e (by clear hc; omega)
  · simp at hc
  · exact raw_4 a b c d e (by clear hc; omega)
  · simp at hc
  · simp at hc
  · simp at hc
  · exact raw_1 a b c d e (by clear hc; omega)
  · simp at hc
  · exact raw_60 a b c d e (by clear hc; omega)
  · simp at hc
  · simp at hc
  · simp at hc
  · simp at hc
  · simp at hc
  · simp at hc
  · simp at hc
  · simp at hc
  · simp at hc
  · exact raw_66 a b c d e (by clear hc; omega)
  · simp at hc
  · exact raw_3 a b c d e (by clear hc; omega)
  · simp at hc
  · simp at hc
  · simp at hc
  · exact raw_0 a b c d e (by clear hc; omega)
  · simp at hc
  · exact raw_61 a b c d e (by clear hc; omega)

private theorem raw_group111 (a b c d e s t u : Int)
    (hs : s=-1 ∨ s=0 ∨ s=1) (ht : t=-1 ∨ t=0 ∨ t=1) (hu : u=-1 ∨ u=0 ∨ u=1)
    (hc : (if (0:Int)=0 then (0:Nat) else 1)+(if (0:Int)=0 then (0:Nat) else 1)+(if (0:Int)=0 then (0:Nat) else 1)+(if s=0 then (0:Nat) else 1)+(if t=0 then (0:Nat) else 1)+(if u=0 then (0:Nat) else 1)=4 ∨ (if (0:Int)=0 then (0:Nat) else 1)+(if (0:Int)=0 then (0:Nat) else 1)+(if (0:Int)=0 then (0:Nat) else 1)+(if s=0 then (0:Nat) else 1)+(if t=0 then (0:Nat) else 1)+(if u=0 then (0:Nat) else 1)=6) (he : (0:Int)*a+(0:Int)*b+(0:Int)*c+s*e+t*(a+c-d)+u*(a+d-e)=0) : Odd19RootRaw a b c d e := by
  rcases hs with h|h|h <;> rcases ht with i|i|i <;> rcases hu with j|j|j <;> subst s <;> subst t <;> subst u
  · simp at hc
  · simp at hc
  · simp at hc
  · simp at hc
  · simp at hc
  · simp at hc
  · simp at hc
  · simp at hc
  · simp at hc
  · simp at hc
  · simp at hc
  · simp at hc
  · simp at hc
  · simp at hc
  · simp at hc
  · simp at hc
  · simp at hc
  · simp at hc
  · simp at hc
  · simp at hc
  · simp at hc
  · simp at hc
  · simp at hc
  · simp at hc
  · simp at hc
  · simp at hc
  · simp at hc

private theorem raw_group112 (a b c d e s t u : Int)
    (hs : s=-1 ∨ s=0 ∨ s=1) (ht : t=-1 ∨ t=0 ∨ t=1) (hu : u=-1 ∨ u=0 ∨ u=1)
    (hc : (if (0:Int)=0 then (0:Nat) else 1)+(if (0:Int)=0 then (0:Nat) else 1)+(if (1:Int)=0 then (0:Nat) else 1)+(if s=0 then (0:Nat) else 1)+(if t=0 then (0:Nat) else 1)+(if u=0 then (0:Nat) else 1)=4 ∨ (if (0:Int)=0 then (0:Nat) else 1)+(if (0:Int)=0 then (0:Nat) else 1)+(if (1:Int)=0 then (0:Nat) else 1)+(if s=0 then (0:Nat) else 1)+(if t=0 then (0:Nat) else 1)+(if u=0 then (0:Nat) else 1)=6) (he : (0:Int)*a+(0:Int)*b+(1:Int)*c+s*e+t*(a+c-d)+u*(a+d-e)=0) : Odd19RootRaw a b c d e := by
  rcases hs with h|h|h <;> rcases ht with i|i|i <;> rcases hu with j|j|j <;> subst s <;> subst t <;> subst u
  · exact raw_61 a b c d e (by clear hc; omega)
  · simp at hc
  · exact raw_0 a b c d e (by clear hc; omega)
  · simp at hc
  · simp at hc
  · simp at hc
  · exact raw_3 a b c d e (by clear hc; omega)
  · simp at hc
  · exact raw_66 a b c d e (by clear hc; omega)
  · simp at hc
  · simp at hc
  · simp at hc
  · simp at hc
  · simp at hc
  · simp at hc
  · simp at hc
  · simp at hc
  · simp at hc
  · exact raw_60 a b c d e (by clear hc; omega)
  · simp at hc
  · exact raw_1 a b c d e (by clear hc; omega)
  · simp at hc
  · simp at hc
  · simp at hc
  · exact raw_4 a b c d e (by clear hc; omega)
  · simp at hc
  · exact raw_67 a b c d e (by clear hc; omega)

private theorem raw_group120 (a b c d e s t u : Int)
    (hs : s=-1 ∨ s=0 ∨ s=1) (ht : t=-1 ∨ t=0 ∨ t=1) (hu : u=-1 ∨ u=0 ∨ u=1)
    (hc : (if (0:Int)=0 then (0:Nat) else 1)+(if (1:Int)=0 then (0:Nat) else 1)+(if (-1:Int)=0 then (0:Nat) else 1)+(if s=0 then (0:Nat) else 1)+(if t=0 then (0:Nat) else 1)+(if u=0 then (0:Nat) else 1)=4 ∨ (if (0:Int)=0 then (0:Nat) else 1)+(if (1:Int)=0 then (0:Nat) else 1)+(if (-1:Int)=0 then (0:Nat) else 1)+(if s=0 then (0:Nat) else 1)+(if t=0 then (0:Nat) else 1)+(if u=0 then (0:Nat) else 1)=6) (he : (0:Int)*a+(1:Int)*b+(-1:Int)*c+s*e+t*(a+c-d)+u*(a+d-e)=0) : Odd19RootRaw a b c d e := by
  rcases hs with h|h|h <;> rcases ht with i|i|i <;> rcases hu with j|j|j <;> subst s <;> subst t <;> subst u
  · simp at hc
  · exact raw_53 a b c d e (by clear hc; omega)
  · simp at hc
  · exact raw_49 a b c d e (by clear hc; omega)
  · simp at hc
  · exact raw_74 a b c d e (by clear hc; omega)
  · simp at hc
  · exact raw_79 a b c d e (by clear hc; omega)
  · simp at hc
  · exact raw_107 a b c d e (by clear hc; omega)
  · simp at hc
  · exact raw_11 a b c d e (by clear hc; omega)
  · simp at hc
  · simp at hc
  · simp at hc
  · exact raw_17 a b c d e (by clear hc; omega)
  · simp at hc
  · exact raw_118 a b c d e (by clear hc; omega)
  · simp at hc
  · exact raw_52 a b c d e (by clear hc; omega)
  · simp at hc
  · exact raw_48 a b c d e (by clear hc; omega)
  · simp at hc
  · exact raw_75 a b c d e (by clear hc; omega)
  · simp at hc
  · exact raw_80 a b c d e (by clear hc; omega)
  · simp at hc

private theorem raw_group121 (a b c d e s t u : Int)
    (hs : s=-1 ∨ s=0 ∨ s=1) (ht : t=-1 ∨ t=0 ∨ t=1) (hu : u=-1 ∨ u=0 ∨ u=1)
    (hc : (if (0:Int)=0 then (0:Nat) else 1)+(if (1:Int)=0 then (0:Nat) else 1)+(if (0:Int)=0 then (0:Nat) else 1)+(if s=0 then (0:Nat) else 1)+(if t=0 then (0:Nat) else 1)+(if u=0 then (0:Nat) else 1)=4 ∨ (if (0:Int)=0 then (0:Nat) else 1)+(if (1:Int)=0 then (0:Nat) else 1)+(if (0:Int)=0 then (0:Nat) else 1)+(if s=0 then (0:Nat) else 1)+(if t=0 then (0:Nat) else 1)+(if u=0 then (0:Nat) else 1)=6) (he : (0:Int)*a+(1:Int)*b+(0:Int)*c+s*e+t*(a+c-d)+u*(a+d-e)=0) : Odd19RootRaw a b c d e := by
  rcases hs with h|h|h <;> rcases ht with i|i|i <;> rcases hu with j|j|j <;> subst s <;> subst t <;> subst u
  · exact raw_104 a b c d e (by clear hc; omega)
  · simp at hc
  · exact raw_15 a b c d e (by clear hc; omega)
  · simp at hc
  · simp at hc
  · simp at hc
  · exact raw_23 a b c d e (by clear hc; omega)
  · simp at hc
  · exact raw_123 a b c d e (by clear hc; omega)
  · simp at hc
  · simp at hc
  · simp at hc
  · simp at hc
  · simp at hc
  · simp at hc
  · simp at hc
  · simp at hc
  · simp at hc
  · exact raw_103 a b c d e (by clear hc; omega)
  · simp at hc
  · exact raw_16 a b c d e (by clear hc; omega)
  · simp at hc
  · simp at hc
  · simp at hc
  · exact raw_24 a b c d e (by clear hc; omega)
  · simp at hc
  · exact raw_124 a b c d e (by clear hc; omega)

private theorem raw_group122 (a b c d e s t u : Int)
    (hs : s=-1 ∨ s=0 ∨ s=1) (ht : t=-1 ∨ t=0 ∨ t=1) (hu : u=-1 ∨ u=0 ∨ u=1)
    (hc : (if (0:Int)=0 then (0:Nat) else 1)+(if (1:Int)=0 then (0:Nat) else 1)+(if (1:Int)=0 then (0:Nat) else 1)+(if s=0 then (0:Nat) else 1)+(if t=0 then (0:Nat) else 1)+(if u=0 then (0:Nat) else 1)=4 ∨ (if (0:Int)=0 then (0:Nat) else 1)+(if (1:Int)=0 then (0:Nat) else 1)+(if (1:Int)=0 then (0:Nat) else 1)+(if s=0 then (0:Nat) else 1)+(if t=0 then (0:Nat) else 1)+(if u=0 then (0:Nat) else 1)=6) (he : (0:Int)*a+(1:Int)*b+(1:Int)*c+s*e+t*(a+c-d)+u*(a+d-e)=0) : Odd19RootRaw a b c d e := by
  rcases hs with h|h|h <;> rcases ht with i|i|i <;> rcases hu with j|j|j <;> subst s <;> subst t <;> subst u
  · simp at hc
  · exact raw_40 a b c d e (by clear hc; omega)
  · simp at hc
  · exact raw_35 a b c d e (by clear hc; omega)
  · simp at hc
  · exact raw_88 a b c d e (by clear hc; omega)
  · simp at hc
  · exact raw_92 a b c d e (by clear hc; omega)
  · simp at hc
  · exact raw_98 a b c d e (by clear hc; omega)
  · simp at hc
  · exact raw_22 a b c d e (by clear hc; omega)
  · simp at hc
  · simp at hc
  · simp at hc
  · exact raw_28 a b c d e (by clear hc; omega)
  · simp at hc
  · exact raw_127 a b c d e (by clear hc; omega)
  · simp at hc
  · exact raw_39 a b c d e (by clear hc; omega)
  · simp at hc
  · exact raw_34 a b c d e (by clear hc; omega)
  · simp at hc
  · exact raw_89 a b c d e (by clear hc; omega)
  · simp at hc
  · exact raw_93 a b c d e (by clear hc; omega)
  · simp at hc

private theorem raw_group200 (a b c d e s t u : Int)
    (hs : s=-1 ∨ s=0 ∨ s=1) (ht : t=-1 ∨ t=0 ∨ t=1) (hu : u=-1 ∨ u=0 ∨ u=1)
    (hc : (if (1:Int)=0 then (0:Nat) else 1)+(if (-1:Int)=0 then (0:Nat) else 1)+(if (-1:Int)=0 then (0:Nat) else 1)+(if s=0 then (0:Nat) else 1)+(if t=0 then (0:Nat) else 1)+(if u=0 then (0:Nat) else 1)=4 ∨ (if (1:Int)=0 then (0:Nat) else 1)+(if (-1:Int)=0 then (0:Nat) else 1)+(if (-1:Int)=0 then (0:Nat) else 1)+(if s=0 then (0:Nat) else 1)+(if t=0 then (0:Nat) else 1)+(if u=0 then (0:Nat) else 1)=6) (he : (1:Int)*a+(-1:Int)*b+(-1:Int)*c+s*e+t*(a+c-d)+u*(a+d-e)=0) : Odd19RootRaw a b c d e := by
  rcases hs with h|h|h <;> rcases ht with i|i|i <;> rcases hu with j|j|j <;> subst s <;> subst t <;> subst u
  · exact raw_95 a b c d e (by clear hc; omega)
  · simp at hc
  · exact raw_30 a b c d e (by clear hc; omega)
  · simp at hc
  · exact raw_32 a b c d e (by clear hc; omega)
  · simp at hc
  · exact raw_37 a b c d e (by clear hc; omega)
  · simp at hc
  · exact raw_128 a b c d e (by clear hc; omega)
  · simp at hc
  · exact raw_29 a b c d e (by clear hc; omega)
  · simp at hc
  · exact raw_27 a b c d e (by clear hc; omega)
  · simp at hc
  · exact raw_96 a b c d e (by clear hc; omega)
  · simp at hc
  · exact raw_97 a b c d e (by clear hc; omega)
  · simp at hc
  · exact raw_94 a b c d e (by clear hc; omega)
  · simp at hc
  · exact raw_31 a b c d e (by clear hc; omega)
  · simp at hc
  · exact raw_33 a b c d e (by clear hc; omega)
  · simp at hc
  · exact raw_38 a b c d e (by clear hc; omega)
  · simp at hc
  · exact raw_129 a b c d e (by clear hc; omega)

private theorem raw_group201 (a b c d e s t u : Int)
    (hs : s=-1 ∨ s=0 ∨ s=1) (ht : t=-1 ∨ t=0 ∨ t=1) (hu : u=-1 ∨ u=0 ∨ u=1)
    (hc : (if (1:Int)=0 then (0:Nat) else 1)+(if (-1:Int)=0 then (0:Nat) else 1)+(if (0:Int)=0 then (0:Nat) else 1)+(if s=0 then (0:Nat) else 1)+(if t=0 then (0:Nat) else 1)+(if u=0 then (0:Nat) else 1)=4 ∨ (if (1:Int)=0 then (0:Nat) else 1)+(if (-1:Int)=0 then (0:Nat) else 1)+(if (0:Int)=0 then (0:Nat) else 1)+(if s=0 then (0:Nat) else 1)+(if t=0 then (0:Nat) else 1)+(if u=0 then (0:Nat) else 1)=6) (he : (1:Int)*a+(-1:Int)*b+(0:Int)*c+s*e+t*(a+c-d)+u*(a+d-e)=0) : Odd19RootRaw a b c d e := by
  rcases hs with h|h|h <;> rcases ht with i|i|i <;> rcases hu with j|j|j <;> subst s <;> subst t <;> subst u
  · simp at hc
  · exact raw_26 a b c d e (by clear hc; omega)
  · simp at hc
  · exact raw_21 a b c d e (by clear hc; omega)
  · simp at hc
  · exact raw_99 a b c d e (by clear hc; omega)
  · simp at hc
  · exact raw_101 a b c d e (by clear hc; omega)
  · simp at hc
  · exact raw_86 a b c d e (by clear hc; omega)
  · simp at hc
  · exact raw_36 a b c d e (by clear hc; omega)
  · simp at hc
  · simp at hc
  · simp at hc
  · exact raw_45 a b c d e (by clear hc; omega)
  · simp at hc
  · exact raw_130 a b c d e (by clear hc; omega)
  · simp at hc
  · exact raw_25 a b c d e (by clear hc; omega)
  · simp at hc
  · exact raw_20 a b c d e (by clear hc; omega)
  · simp at hc
  · exact raw_100 a b c d e (by clear hc; omega)
  · simp at hc
  · exact raw_102 a b c d e (by clear hc; omega)
  · simp at hc

private theorem raw_group202 (a b c d e s t u : Int)
    (hs : s=-1 ∨ s=0 ∨ s=1) (ht : t=-1 ∨ t=0 ∨ t=1) (hu : u=-1 ∨ u=0 ∨ u=1)
    (hc : (if (1:Int)=0 then (0:Nat) else 1)+(if (-1:Int)=0 then (0:Nat) else 1)+(if (1:Int)=0 then (0:Nat) else 1)+(if s=0 then (0:Nat) else 1)+(if t=0 then (0:Nat) else 1)+(if u=0 then (0:Nat) else 1)=4 ∨ (if (1:Int)=0 then (0:Nat) else 1)+(if (-1:Int)=0 then (0:Nat) else 1)+(if (1:Int)=0 then (0:Nat) else 1)+(if s=0 then (0:Nat) else 1)+(if t=0 then (0:Nat) else 1)+(if u=0 then (0:Nat) else 1)=6) (he : (1:Int)*a+(-1:Int)*b+(1:Int)*c+s*e+t*(a+c-d)+u*(a+d-e)=0) : Odd19RootRaw a b c d e := by
  rcases hs with h|h|h <;> rcases ht with i|i|i <;> rcases hu with j|j|j <;> subst s <;> subst t <;> subst u
  · exact raw_82 a b c d e (by clear hc; omega)
  · simp at hc
  · exact raw_43 a b c d e (by clear hc; omega)
  · simp at hc
  · exact raw_46 a b c d e (by clear hc; omega)
  · simp at hc
  · exact raw_50 a b c d e (by clear hc; omega)
  · simp at hc
  · exact raw_131 a b c d e (by clear hc; omega)
  · simp at hc
  · exact raw_18 a b c d e (by clear hc; omega)
  · simp at hc
  · exact raw_13 a b c d e (by clear hc; omega)
  · simp at hc
  · exact raw_105 a b c d e (by clear hc; omega)
  · simp at hc
  · exact raw_106 a b c d e (by clear hc; omega)
  · simp at hc
  · exact raw_81 a b c d e (by clear hc; omega)
  · simp at hc
  · exact raw_44 a b c d e (by clear hc; omega)
  · simp at hc
  · exact raw_47 a b c d e (by clear hc; omega)
  · simp at hc
  · exact raw_51 a b c d e (by clear hc; omega)
  · simp at hc
  · exact raw_132 a b c d e (by clear hc; omega)

private theorem raw_group210 (a b c d e s t u : Int)
    (hs : s=-1 ∨ s=0 ∨ s=1) (ht : t=-1 ∨ t=0 ∨ t=1) (hu : u=-1 ∨ u=0 ∨ u=1)
    (hc : (if (1:Int)=0 then (0:Nat) else 1)+(if (0:Int)=0 then (0:Nat) else 1)+(if (-1:Int)=0 then (0:Nat) else 1)+(if s=0 then (0:Nat) else 1)+(if t=0 then (0:Nat) else 1)+(if u=0 then (0:Nat) else 1)=4 ∨ (if (1:Int)=0 then (0:Nat) else 1)+(if (0:Int)=0 then (0:Nat) else 1)+(if (-1:Int)=0 then (0:Nat) else 1)+(if s=0 then (0:Nat) else 1)+(if t=0 then (0:Nat) else 1)+(if u=0 then (0:Nat) else 1)=6) (he : (1:Int)*a+(0:Int)*b+(-1:Int)*c+s*e+t*(a+c-d)+u*(a+d-e)=0) : Odd19RootRaw a b c d e := by
  rcases hs with h|h|h <;> rcases ht with i|i|i <;> rcases hu with j|j|j <;> subst s <;> subst t <;> subst u
  · simp at hc
  · exact raw_9 a b c d e (by clear hc; omega)
  · simp at hc
  · exact raw_7 a b c d e (by clear hc; omega)
  · simp at hc
  · exact raw_108 a b c d e (by clear hc; omega)
  · simp at hc
  · exact raw_110 a b c d e (by clear hc; omega)
  · simp at hc
  · exact raw_69 a b c d e (by clear hc; omega)
  · simp at hc
  · exact raw_56 a b c d e (by clear hc; omega)
  · simp at hc
  · simp at hc
  · simp at hc
  · exact raw_59 a b c d e (by clear hc; omega)
  · simp at hc
  · exact raw_133 a b c d e (by clear hc; omega)
  · simp at hc
  · exact raw_8 a b c d e (by clear hc; omega)
  · simp at hc
  · exact raw_6 a b c d e (by clear hc; omega)
  · simp at hc
  · exact raw_109 a b c d e (by clear hc; omega)
  · simp at hc
  · exact raw_111 a b c d e (by clear hc; omega)
  · simp at hc

private theorem raw_group211 (a b c d e s t u : Int)
    (hs : s=-1 ∨ s=0 ∨ s=1) (ht : t=-1 ∨ t=0 ∨ t=1) (hu : u=-1 ∨ u=0 ∨ u=1)
    (hc : (if (1:Int)=0 then (0:Nat) else 1)+(if (0:Int)=0 then (0:Nat) else 1)+(if (0:Int)=0 then (0:Nat) else 1)+(if s=0 then (0:Nat) else 1)+(if t=0 then (0:Nat) else 1)+(if u=0 then (0:Nat) else 1)=4 ∨ (if (1:Int)=0 then (0:Nat) else 1)+(if (0:Int)=0 then (0:Nat) else 1)+(if (0:Int)=0 then (0:Nat) else 1)+(if s=0 then (0:Nat) else 1)+(if t=0 then (0:Nat) else 1)+(if u=0 then (0:Nat) else 1)=6) (he : (1:Int)*a+(0:Int)*b+(0:Int)*c+s*e+t*(a+c-d)+u*(a+d-e)=0) : Odd19RootRaw a b c d e := by
  rcases hs with h|h|h <;> rcases ht with i|i|i <;> rcases hu with j|j|j <;> subst s <;> subst t <;> subst u
  · exact raw_67 a b c d e (by clear hc; omega)
  · simp at hc
  · exact raw_57 a b c d e (by clear hc; omega)
  · simp at hc
  · simp at hc
  · simp at hc
  · exact raw_63 a b c d e (by clear hc; omega)
  · simp at hc
  · exact raw_134 a b c d e (by clear hc; omega)
  · simp at hc
  · simp at hc
  · simp at hc
  · simp at hc
  · simp at hc
  · simp at hc
  · simp at hc
  · simp at hc
  · simp at hc
  · exact raw_65 a b c d e (by clear hc; omega)
  · simp at hc
  · exact raw_58 a b c d e (by clear hc; omega)
  · simp at hc
  · simp at hc
  · simp at hc
  · exact raw_64 a b c d e (by clear hc; omega)
  · simp at hc
  · exact raw_135 a b c d e (by clear hc; omega)

private theorem raw_group212 (a b c d e s t u : Int)
    (hs : s=-1 ∨ s=0 ∨ s=1) (ht : t=-1 ∨ t=0 ∨ t=1) (hu : u=-1 ∨ u=0 ∨ u=1)
    (hc : (if (1:Int)=0 then (0:Nat) else 1)+(if (0:Int)=0 then (0:Nat) else 1)+(if (1:Int)=0 then (0:Nat) else 1)+(if s=0 then (0:Nat) else 1)+(if t=0 then (0:Nat) else 1)+(if u=0 then (0:Nat) else 1)=4 ∨ (if (1:Int)=0 then (0:Nat) else 1)+(if (0:Int)=0 then (0:Nat) else 1)+(if (1:Int)=0 then (0:Nat) else 1)+(if s=0 then (0:Nat) else 1)+(if t=0 then (0:Nat) else 1)+(if u=0 then (0:Nat) else 1)=6) (he : (1:Int)*a+(0:Int)*b+(1:Int)*c+s*e+t*(a+c-d)+u*(a+d-e)=0) : Odd19RootRaw a b c d e := by
  rcases hs with h|h|h <;> rcases ht with i|i|i <;> rcases hu with j|j|j <;> subst s <;> subst t <;> subst u
  · simp at hc
  · exact raw_0 a b c d e (by clear hc; omega)
  · simp at hc
  · exact raw_3 a b c d e (by clear hc; omega)
  · simp at hc
  · exact raw_112 a b c d e (by clear hc; omega)
  · simp at hc
  · exact raw_114 a b c d e (by clear hc; omega)
  · simp at hc
  · exact raw_60 a b c d e (by clear hc; omega)
  · simp at hc
  · exact raw_62 a b c d e (by clear hc; omega)
  · simp at hc
  · simp at hc
  · simp at hc
  · exact raw_68 a b c d e (by clear hc; omega)
  · simp at hc
  · exact raw_136 a b c d e (by clear hc; omega)
  · simp at hc
  · exact raw_2 a b c d e (by clear hc; omega)
  · simp at hc
  · exact raw_5 a b c d e (by clear hc; omega)
  · simp at hc
  · exact raw_113 a b c d e (by clear hc; omega)
  · simp at hc
  · exact raw_115 a b c d e (by clear hc; omega)
  · simp at hc

private theorem raw_group220 (a b c d e s t u : Int)
    (hs : s=-1 ∨ s=0 ∨ s=1) (ht : t=-1 ∨ t=0 ∨ t=1) (hu : u=-1 ∨ u=0 ∨ u=1)
    (hc : (if (1:Int)=0 then (0:Nat) else 1)+(if (1:Int)=0 then (0:Nat) else 1)+(if (-1:Int)=0 then (0:Nat) else 1)+(if s=0 then (0:Nat) else 1)+(if t=0 then (0:Nat) else 1)+(if u=0 then (0:Nat) else 1)=4 ∨ (if (1:Int)=0 then (0:Nat) else 1)+(if (1:Int)=0 then (0:Nat) else 1)+(if (-1:Int)=0 then (0:Nat) else 1)+(if s=0 then (0:Nat) else 1)+(if t=0 then (0:Nat) else 1)+(if u=0 then (0:Nat) else 1)=6) (he : (1:Int)*a+(1:Int)*b+(-1:Int)*c+s*e+t*(a+c-d)+u*(a+d-e)=0) : Odd19RootRaw a b c d e := by
  rcases hs with h|h|h <;> rcases ht with i|i|i <;> rcases hu with j|j|j <;> subst s <;> subst t <;> subst u
  · exact raw_55 a b c d e (by clear hc; omega)
  · simp at hc
  · exact raw_70 a b c d e (by clear hc; omega)
  · simp at hc
  · exact raw_72 a b c d e (by clear hc; omega)
  · simp at hc
  · exact raw_77 a b c d e (by clear hc; omega)
  · simp at hc
  · exact raw_137 a b c d e (by clear hc; omega)
  · simp at hc
  · exact raw_10 a b c d e (by clear hc; omega)
  · simp at hc
  · exact raw_12 a b c d e (by clear hc; omega)
  · simp at hc
  · exact raw_116 a b c d e (by clear hc; omega)
  · simp at hc
  · exact raw_117 a b c d e (by clear hc; omega)
  · simp at hc
  · exact raw_54 a b c d e (by clear hc; omega)
  · simp at hc
  · exact raw_71 a b c d e (by clear hc; omega)
  · simp at hc
  · exact raw_73 a b c d e (by clear hc; omega)
  · simp at hc
  · exact raw_78 a b c d e (by clear hc; omega)
  · simp at hc
  · exact raw_138 a b c d e (by clear hc; omega)

private theorem raw_group221 (a b c d e s t u : Int)
    (hs : s=-1 ∨ s=0 ∨ s=1) (ht : t=-1 ∨ t=0 ∨ t=1) (hu : u=-1 ∨ u=0 ∨ u=1)
    (hc : (if (1:Int)=0 then (0:Nat) else 1)+(if (1:Int)=0 then (0:Nat) else 1)+(if (0:Int)=0 then (0:Nat) else 1)+(if s=0 then (0:Nat) else 1)+(if t=0 then (0:Nat) else 1)+(if u=0 then (0:Nat) else 1)=4 ∨ (if (1:Int)=0 then (0:Nat) else 1)+(if (1:Int)=0 then (0:Nat) else 1)+(if (0:Int)=0 then (0:Nat) else 1)+(if s=0 then (0:Nat) else 1)+(if t=0 then (0:Nat) else 1)+(if u=0 then (0:Nat) else 1)=6) (he : (1:Int)*a+(1:Int)*b+(0:Int)*c+s*e+t*(a+c-d)+u*(a+d-e)=0) : Odd19RootRaw a b c d e := by
  rcases hs with h|h|h <;> rcases ht with i|i|i <;> rcases hu with j|j|j <;> subst s <;> subst t <;> subst u
  · simp at hc
  · exact raw_13 a b c d e (by clear hc; omega)
  · simp at hc
  · exact raw_18 a b c d e (by clear hc; omega)
  · simp at hc
  · exact raw_119 a b c d e (by clear hc; omega)
  · simp at hc
  · exact raw_121 a b c d e (by clear hc; omega)
  · simp at hc
  · exact raw_46 a b c d e (by clear hc; omega)
  · simp at hc
  · exact raw_76 a b c d e (by clear hc; omega)
  · simp at hc
  · simp at hc
  · simp at hc
  · exact raw_85 a b c d e (by clear hc; omega)
  · simp at hc
  · exact raw_139 a b c d e (by clear hc; omega)
  · simp at hc
  · exact raw_14 a b c d e (by clear hc; omega)
  · simp at hc
  · exact raw_19 a b c d e (by clear hc; omega)
  · simp at hc
  · exact raw_120 a b c d e (by clear hc; omega)
  · simp at hc
  · exact raw_122 a b c d e (by clear hc; omega)
  · simp at hc

private theorem raw_group222 (a b c d e s t u : Int)
    (hs : s=-1 ∨ s=0 ∨ s=1) (ht : t=-1 ∨ t=0 ∨ t=1) (hu : u=-1 ∨ u=0 ∨ u=1)
    (hc : (if (1:Int)=0 then (0:Nat) else 1)+(if (1:Int)=0 then (0:Nat) else 1)+(if (1:Int)=0 then (0:Nat) else 1)+(if s=0 then (0:Nat) else 1)+(if t=0 then (0:Nat) else 1)+(if u=0 then (0:Nat) else 1)=4 ∨ (if (1:Int)=0 then (0:Nat) else 1)+(if (1:Int)=0 then (0:Nat) else 1)+(if (1:Int)=0 then (0:Nat) else 1)+(if s=0 then (0:Nat) else 1)+(if t=0 then (0:Nat) else 1)+(if u=0 then (0:Nat) else 1)=6) (he : (1:Int)*a+(1:Int)*b+(1:Int)*c+s*e+t*(a+c-d)+u*(a+d-e)=0) : Odd19RootRaw a b c d e := by
  rcases hs with h|h|h <;> rcases ht with i|i|i <;> rcases hu with j|j|j <;> subst s <;> subst t <;> subst u
  · exact raw_42 a b c d e (by clear hc; omega)
  · simp at hc
  · exact raw_83 a b c d e (by clear hc; omega)
  · simp at hc
  · exact raw_86 a b c d e (by clear hc; omega)
  · simp at hc
  · exact raw_90 a b c d e (by clear hc; omega)
  · simp at hc
  · exact raw_140 a b c d e (by clear hc; omega)
  · simp at hc
  · exact raw_21 a b c d e (by clear hc; omega)
  · simp at hc
  · exact raw_26 a b c d e (by clear hc; omega)
  · simp at hc
  · exact raw_125 a b c d e (by clear hc; omega)
  · simp at hc
  · exact raw_126 a b c d e (by clear hc; omega)
  · simp at hc
  · exact raw_41 a b c d e (by clear hc; omega)
  · simp at hc
  · exact raw_84 a b c d e (by clear hc; omega)
  · simp at hc
  · exact raw_87 a b c d e (by clear hc; omega)
  · simp at hc
  · exact raw_91 a b c d e (by clear hc; omega)
  · simp at hc
  · exact raw_141 a b c d e (by clear hc; omega)

theorem odd19_raw_from_ternary (a b c d e p q r s t u : Int)
  (hp : p=-1 ∨ p=0 ∨ p=1) (hq : q=-1 ∨ q=0 ∨ q=1) (hr : r=-1 ∨ r=0 ∨ r=1)
  (hs : s=-1 ∨ s=0 ∨ s=1) (ht : t=-1 ∨ t=0 ∨ t=1) (hu : u=-1 ∨ u=0 ∨ u=1)
  (hc : (if p=0 then (0:Nat) else 1)+(if q=0 then (0:Nat) else 1)+(if r=0 then (0:Nat) else 1)+(if s=0 then (0:Nat) else 1)+(if t=0 then (0:Nat) else 1)+(if u=0 then (0:Nat) else 1)=4 ∨ (if p=0 then (0:Nat) else 1)+(if q=0 then (0:Nat) else 1)+(if r=0 then (0:Nat) else 1)+(if s=0 then (0:Nat) else 1)+(if t=0 then (0:Nat) else 1)+(if u=0 then (0:Nat) else 1)=6)
  (he : p*a+q*b+r*c+s*e+t*(a+c-d)+u*(a+d-e)=0) : Odd19RootRaw a b c d e := by
  rcases hp with h|h|h <;> rcases hq with i|i|i <;> rcases hr with j|j|j <;> subst p <;> subst q <;> subst r
  · exact raw_group000 a b c d e s t u hs ht hu hc he
  · exact raw_group001 a b c d e s t u hs ht hu hc he
  · exact raw_group002 a b c d e s t u hs ht hu hc he
  · exact raw_group010 a b c d e s t u hs ht hu hc he
  · exact raw_group011 a b c d e s t u hs ht hu hc he
  · exact raw_group012 a b c d e s t u hs ht hu hc he
  · exact raw_group020 a b c d e s t u hs ht hu hc he
  · exact raw_group021 a b c d e s t u hs ht hu hc he
  · exact raw_group022 a b c d e s t u hs ht hu hc he
  · exact raw_group100 a b c d e s t u hs ht hu hc he
  · exact raw_group101 a b c d e s t u hs ht hu hc he
  · exact raw_group102 a b c d e s t u hs ht hu hc he
  · exact raw_group110 a b c d e s t u hs ht hu hc he
  · exact raw_group111 a b c d e s t u hs ht hu hc he
  · exact raw_group112 a b c d e s t u hs ht hu hc he
  · exact raw_group120 a b c d e s t u hs ht hu hc he
  · exact raw_group121 a b c d e s t u hs ht hu hc he
  · exact raw_group122 a b c d e s t u hs ht hu hc he
  · exact raw_group200 a b c d e s t u hs ht hu hc he
  · exact raw_group201 a b c d e s t u hs ht hu hc he
  · exact raw_group202 a b c d e s t u hs ht hu hc he
  · exact raw_group210 a b c d e s t u hs ht hu hc he
  · exact raw_group211 a b c d e s t u hs ht hu hc he
  · exact raw_group212 a b c d e s t u hs ht hu hc he
  · exact raw_group220 a b c d e s t u hs ht hu hc he
  · exact raw_group221 a b c d e s t u hs ht hu hc he
  · exact raw_group222 a b c d e s t u hs ht hu hc he
