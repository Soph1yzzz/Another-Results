import Mathlib.Data.Fintype.Fin
import Mathlib.Tactic.FinCases

theorem primitiveSortedNorm140 :
    ∀ a b : Fin 7, a ≤ b →
    ∀ c : Fin 7, b ≤ c →
    ∀ d : Fin 7, c ≤ d →
    ∀ e : Fin 7, d ≤ e →
    ∀ f : Fin 7, e ≤ f →
    Nat.gcd a.val (Nat.gcd b.val (Nat.gcd c.val (Nat.gcd d.val (Nat.gcd e.val f.val)))) = 1 →
    (a.val+b.val+c.val+d.val+e.val+f.val)%2 = 0 →
    (let T := a.val+b.val+c.val+d.val+e.val+f.val
     let L := max (max (T-a.val-2*b.val) (T-b.val-2*a.val)) (max (T-a.val-b.val-c.val) f.val)
     a.val^2+b.val^2+c.val^2+d.val^2+e.val^2+f.val^2 ≤
       max (T-a.val) L + max (T-b.val) L + max (T-c.val) L +
       max (T-d.val) L + max (T-e.val) L + max (T-f.val) L) →
    a.val^2+b.val^2+c.val^2+d.val^2+e.val^2+f.val^2 ≤ 140 := by
  intro a
  fin_cases a <;> decide

theorem primitiveSortedNorm140Closed :
    ∀ a b : Fin 7, a ≤ b →
    ∀ c : Fin 7, b ≤ c →
    ∀ d : Fin 7, c ≤ d →
    ∀ e : Fin 7, d ≤ e →
    ∀ f : Fin 7, e ≤ f →
    Nat.gcd a.val (Nat.gcd b.val (Nat.gcd c.val (Nat.gcd d.val (Nat.gcd e.val f.val)))) = 1 →
    (a.val+b.val+c.val+d.val+e.val+f.val)%2 = 0 →
    ((fun T : Nat => (fun L : Nat =>
     a.val^2+b.val^2+c.val^2+d.val^2+e.val^2+f.val^2 ≤
       max (T-a.val) L + max (T-b.val) L + max (T-c.val) L +
       max (T-d.val) L + max (T-e.val) L + max (T-f.val) L)
   (max (max (T-a.val-2*b.val) (T-b.val-2*a.val)) (max (T-a.val-b.val-c.val) f.val)))
   (a.val+b.val+c.val+d.val+e.val+f.val)) →
    a.val^2+b.val^2+c.val^2+d.val^2+e.val^2+f.val^2 ≤ 140 := by
  exact primitiveSortedNorm140
