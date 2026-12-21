import Mathlib.Data.Finset.Card

theorem packed_edge_transfer (g u : Nat) (h : g &&& u = g)
    (k : Nat) (hk : g.testBit k = true) : u.testBit k = true := by
  have hh := congrArg (fun n : Nat => n.testBit k) h
  rw [Nat.testBit_and, hk] at hh
  simpa using hh
