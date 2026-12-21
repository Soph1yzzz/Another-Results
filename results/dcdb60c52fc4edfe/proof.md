import Mathlib.Data.Int.Basic
import Lean.Elab.Tactic.Omega

theorem six_ternary_raw_rows (u v w x y z k1 k2 k3 k4 k5 k6 : Int)
    (h1 : k1=-1 ∨ k1=0 ∨ k1=1)
    (h2 : k2=-1 ∨ k2=0 ∨ k2=1)
    (h3 : k3=-1 ∨ k3=0 ∨ k3=1)
    (h4 : k4=-1 ∨ k4=0 ∨ k4=1)
    (h5 : k5=-1 ∨ k5=0 ∨ k5=1)
    (h6 : k6=-1 ∨ k6=0 ∨ k6=1)
    (hcount : (if k1=0 then (0:ℕ) else 1) + (if k2=0 then (0:ℕ) else 1) + (if k3=0 then (0:ℕ) else 1) + (if k4=0 then (0:ℕ) else 1) + (if k5=0 then (0:ℕ) else 1) + (if k6=0 then (0:ℕ) else 1) = 4 ∨ (if k1=0 then (0:ℕ) else 1) + (if k2=0 then (0:ℕ) else 1) + (if k3=0 then (0:ℕ) else 1) + (if k4=0 then (0:ℕ) else 1) + (if k5=0 then (0:ℕ) else 1) + (if k6=0 then (0:ℕ) else 1) = 6)
    (hfirst : (k1=1) ∨ (k1=0 ∧ k2=1) ∨ (k1=0 ∧ k2=0 ∧ k3=1) ∨ (k1=0 ∧ k2=0 ∧ k3=0 ∧ k4=1) ∨ (k1=0 ∧ k2=0 ∧ k3=0 ∧ k4=0 ∧ k5=1) ∨ (k1=0 ∧ k2=0 ∧ k3=0 ∧ k4=0 ∧ k5=0 ∧ k6=1))
    (hs : k1*u + k2*v + k3*w + k4*x + k5*y + k6*z=0) : (((((((((1 : Int)*(w) + (-1 : Int)*(x) + (-1 : Int)*(y) + (-1 : Int)*(z)) = 0 ∨ ((1 : Int)*(w) + (-1 : Int)*(x) + (-1 : Int)*(y) + (1 : Int)*(z)) = 0) ∨ (((1 : Int)*(w) + (-1 : Int)*(x) + (1 : Int)*(y) + (-1 : Int)*(z)) = 0 ∨ ((1 : Int)*(w) + (-1 : Int)*(x) + (1 : Int)*(y) + (1 : Int)*(z)) = 0)) ∨ ((((1 : Int)*(w) + (1 : Int)*(x) + (-1 : Int)*(y) + (-1 : Int)*(z)) = 0 ∨ ((1 : Int)*(w) + (1 : Int)*(x) + (-1 : Int)*(y) + (1 : Int)*(z)) = 0) ∨ (((1 : Int)*(w) + (1 : Int)*(x) + (1 : Int)*(y) + (-1 : Int)*(z)) = 0 ∨ (((1 : Int)*(w) + (1 : Int)*(x) + (1 : Int)*(y) + (1 : Int)*(z)) = 0 ∨ ((1 : Int)*(v) + (-1 : Int)*(w) + (-1 : Int)*(x) + (-1 : Int)*(y)) = 0)))) ∨ (((((1 : Int)*(v) + (-1 : Int)*(w) + (-1 : Int)*(x) + (-1 : Int)*(z)) = 0 ∨ ((1 : Int)*(v) + (-1 : Int)*(w) + (-1 : Int)*(x) + (1 : Int)*(z)) = 0) ∨ (((1 : Int)*(v) + (-1 : Int)*(w) + (-1 : Int)*(x) + (1 : Int)*(y)) = 0 ∨ (((1 : Int)*(v) + (-1 : Int)*(w) + (-1 : Int)*(y) + (-1 : Int)*(z)) = 0 ∨ ((1 : Int)*(v) + (-1 : Int)*(w) + (-1 : Int)*(y) + (1 : Int)*(z)) = 0))) ∨ ((((1 : Int)*(v) + (-1 : Int)*(w) + (1 : Int)*(y) + (-1 : Int)*(z)) = 0 ∨ ((1 : Int)*(v) + (-1 : Int)*(w) + (1 : Int)*(y) + (1 : Int)*(z)) = 0) ∨ (((1 : Int)*(v) + (-1 : Int)*(w) + (1 : Int)*(x) + (-1 : Int)*(y)) = 0 ∨ (((1 : Int)*(v) + (-1 : Int)*(w) + (1 : Int)*(x) + (-1 : Int)*(z)) = 0 ∨ ((1 : Int)*(v) + (-1 : Int)*(w) + (1 : Int)*(x) + (1 : Int)*(z)) = 0))))) ∨ ((((((1 : Int)*(v) + (-1 : Int)*(w) + (1 : Int)*(x) + (1 : Int)*(y)) = 0 ∨ ((1 : Int)*(v) + (-1 : Int)*(x) + (-1 : Int)*(y) + (-1 : Int)*(z)) = 0) ∨ (((1 : Int)*(v) + (-1 : Int)*(x) + (-1 : Int)*(y) + (1 : Int)*(z)) = 0 ∨ ((1 : Int)*(v) + (-1 : Int)*(x) + (1 : Int)*(y) + (-1 : Int)*(z)) = 0)) ∨ ((((1 : Int)*(v) + (-1 : Int)*(x) + (1 : Int)*(y) + (1 : Int)*(z)) = 0 ∨ ((1 : Int)*(v) + (1 : Int)*(x) + (-1 : Int)*(y) + (-1 : Int)*(z)) = 0) ∨ (((1 : Int)*(v) + (1 : Int)*(x) + (-1 : Int)*(y) + (1 : Int)*(z)) = 0 ∨ (((1 : Int)*(v) + (1 : Int)*(x) + (1 : Int)*(y) + (-1 : Int)*(z)) = 0 ∨ ((1 : Int)*(v) + (1 : Int)*(x) + (1 : Int)*(y) + (1 : Int)*(z)) = 0)))) ∨ (((((1 : Int)*(v) + (1 : Int)*(w) + (-1 : Int)*(x) + (-1 : Int)*(y)) = 0 ∨ ((1 : Int)*(v) + (1 : Int)*(w) + (-1 : Int)*(x) + (-1 : Int)*(z)) = 0) ∨ (((1 : Int)*(v) + (1 : Int)*(w) + (-1 : Int)*(x) + (1 : Int)*(z)) = 0 ∨ (((1 : Int)*(v) + (1 : Int)*(w) + (-1 : Int)*(x) + (1 : Int)*(y)) = 0 ∨ ((1 : Int)*(v) + (1 : Int)*(w) + (-1 : Int)*(y) + (-1 : Int)*(z)) = 0))) ∨ ((((1 : Int)*(v) + (1 : Int)*(w) + (-1 : Int)*(y) + (1 : Int)*(z)) = 0 ∨ ((1 : Int)*(v) + (1 : Int)*(w) + (1 : Int)*(y) + (-1 : Int)*(z)) = 0) ∨ (((1 : Int)*(v) + (1 : Int)*(w) + (1 : Int)*(y) + (1 : Int)*(z)) = 0 ∨ (((1 : Int)*(v) + (1 : Int)*(w) + (1 : Int)*(x) + (-1 : Int)*(y)) = 0 ∨ ((1 : Int)*(v) + (1 : Int)*(w) + (1 : Int)*(x) + (-1 : Int)*(z)) = 0)))))) ∨ (((((((1 : Int)*(v) + (1 : Int)*(w) + (1 : Int)*(x) + (1 : Int)*(z)) = 0 ∨ ((1 : Int)*(v) + (1 : Int)*(w) + (1 : Int)*(x) + (1 : Int)*(y)) = 0) ∨ (((1 : Int)*(u) + (-1 : Int)*(v) + (-1 : Int)*(w) + (-1 : Int)*(x) + (-1 : Int)*(y) + (-1 : Int)*(z)) = 0 ∨ ((1 : Int)*(u) + (-1 : Int)*(v) + (-1 : Int)*(w) + (-1 : Int)*(x) + (-1 : Int)*(y) + (1 : Int)*(z)) = 0)) ∨ ((((1 : Int)*(u) + (-1 : Int)*(v) + (-1 : Int)*(w) + (-1 : Int)*(x)) = 0 ∨ ((1 : Int)*(u) + (-1 : Int)*(v) + (-1 : Int)*(w) + (-1 : Int)*(x) + (1 : Int)*(y) + (-1 : Int)*(z)) = 0) ∨ (((1 : Int)*(u) + (-1 : Int)*(v) + (-1 : Int)*(w) + (-1 : Int)*(x) + (1 : Int)*(y) + (1 : Int)*(z)) = 0 ∨ (((1 : Int)*(u) + (-1 : Int)*(v) + (-1 : Int)*(w) + (-1 : Int)*(y)) = 0 ∨ ((1 : Int)*(u) + (-1 : Int)*(v) + (-1 : Int)*(w) + (-1 : Int)*(z)) = 0)))) ∨ (((((1 : Int)*(u) + (-1 : Int)*(v) + (-1 : Int)*(w) + (1 : Int)*(z)) = 0 ∨ ((1 : Int)*(u) + (-1 : Int)*(v) + (-1 : Int)*(w) + (1 : Int)*(y)) = 0) ∨ (((1 : Int)*(u) + (-1 : Int)*(v) + (-1 : Int)*(w) + (1 : Int)*(x) + (-1 : Int)*(y) + (-1 : Int)*(z)) = 0 ∨ (((1 : Int)*(u) + (-1 : Int)*(v) + (-1 : Int)*(w) + (1 : Int)*(x) + (-1 : Int)*(y) + (1 : Int)*(z)) = 0 ∨ ((1 : Int)*(u) + (-1 : Int)*(v) + (-1 : Int)*(w) + (1 : Int)*(x)) = 0))) ∨ ((((1 : Int)*(u) + (-1 : Int)*(v) + (-1 : Int)*(w) + (1 : Int)*(x) + (1 : Int)*(y) + (-1 : Int)*(z)) = 0 ∨ ((1 : Int)*(u) + (-1 : Int)*(v) + (-1 : Int)*(w) + (1 : Int)*(x) + (1 : Int)*(y) + (1 : Int)*(z)) = 0) ∨ (((1 : Int)*(u) + (-1 : Int)*(v) + (-1 : Int)*(x) + (-1 : Int)*(y)) = 0 ∨ (((1 : Int)*(u) + (-1 : Int)*(v) + (-1 : Int)*(x) + (-1 : Int)*(z)) = 0 ∨ ((1 : Int)*(u) + (-1 : Int)*(v) + (-1 : Int)*(x) + (1 : Int)*(z)) = 0))))) ∨ ((((((1 : Int)*(u) + (-1 : Int)*(v) + (-1 : Int)*(x) + (1 : Int)*(y)) = 0 ∨ ((1 : Int)*(u) + (-1 : Int)*(v) + (-1 : Int)*(y) + (-1 : Int)*(z)) = 0) ∨ (((1 : Int)*(u) + (-1 : Int)*(v) + (-1 : Int)*(y) + (1 : Int)*(z)) = 0 ∨ ((1 : Int)*(u) + (-1 : Int)*(v) + (1 : Int)*(y) + (-1 : Int)*(z)) = 0)) ∨ ((((1 : Int)*(u) + (-1 : Int)*(v) + (1 : Int)*(y) + (1 : Int)*(z)) = 0 ∨ ((1 : Int)*(u) + (-1 : Int)*(v) + (1 : Int)*(x) + (-1 : Int)*(y)) = 0) ∨ (((1 : Int)*(u) + (-1 : Int)*(v) + (1 : Int)*(x) + (-1 : Int)*(z)) = 0 ∨ (((1 : Int)*(u) + (-1 : Int)*(v) + (1 : Int)*(x) + (1 : Int)*(z)) = 0 ∨ ((1 : Int)*(u) + (-1 : Int)*(v) + (1 : Int)*(x) + (1 : Int)*(y)) = 0)))) ∨ (((((1 : Int)*(u) + (-1 : Int)*(v) + (1 : Int)*(w) + (-1 : Int)*(x) + (-1 : Int)*(y) + (-1 : Int)*(z)) = 0 ∨ ((1 : Int)*(u) + (-1 : Int)*(v) + (1 : Int)*(w) + (-1 : Int)*(x) + (-1 : Int)*(y) + (1 : Int)*(z)) = 0) ∨ (((1 : Int)*(u) + (-1 : Int)*(v) + (1 : Int)*(w) + (-1 : Int)*(x)) = 0 ∨ (((1 : Int)*(u) + (-1 : Int)*(v) + (1 : Int)*(w) + (-1 : Int)*(x) + (1 : Int)*(y) + (-1 : Int)*(z)) = 0 ∨ ((1 : Int)*(u) + (-1 : Int)*(v) + (1 : Int)*(w) + (-1 : Int)*(x) + (1 : Int)*(y) + (1 : Int)*(z)) = 0))) ∨ ((((1 : Int)*(u) + (-1 : Int)*(v) + (1 : Int)*(w) + (-1 : Int)*(y)) = 0 ∨ ((1 : Int)*(u) + (-1 : Int)*(v) + (1 : Int)*(w) + (-1 : Int)*(z)) = 0) ∨ (((1 : Int)*(u) + (-1 : Int)*(v) + (1 : Int)*(w) + (1 : Int)*(z)) = 0 ∨ (((1 : Int)*(u) + (-1 : Int)*(v) + (1 : Int)*(w) + (1 : Int)*(y)) = 0 ∨ ((1 : Int)*(u) + (-1 : Int)*(v) + (1 : Int)*(w) + (1 : Int)*(x) + (-1 : Int)*(y) + (-1 : Int)*(z)) = 0))))))) ∨ ((((((((1 : Int)*(u) + (-1 : Int)*(v) + (1 : Int)*(w) + (1 : Int)*(x) + (-1 : Int)*(y) + (1 : Int)*(z)) = 0 ∨ ((1 : Int)*(u) + (-1 : Int)*(v) + (1 : Int)*(w) + (1 : Int)*(x)) = 0) ∨ (((1 : Int)*(u) + (-1 : Int)*(v) + (1 : Int)*(w) + (1 : Int)*(x) + (1 : Int)*(y) + (-1 : Int)*(z)) = 0 ∨ ((1 : Int)*(u) + (-1 : Int)*(v) + (1 : Int)*(w) + (1 : Int)*(x) + (1 : Int)*(y) + (1 : Int)*(z)) = 0)) ∨ ((((1 : Int)*(u) + (-1 : Int)*(w) + (-1 : Int)*(x) + (-1 : Int)*(y)) = 0 ∨ ((1 : Int)*(u) + (-1 : Int)*(w) + (-1 : Int)*(x) + (-1 : Int)*(z)) = 0) ∨ (((1 : Int)*(u) + (-1 : Int)*(w) + (-1 : Int)*(x) + (1 : Int)*(z)) = 0 ∨ (((1 : Int)*(u) + (-1 : Int)*(w) + (-1 : Int)*(x) + (1 : Int)*(y)) = 0 ∨ ((1 : Int)*(u) + (-1 : Int)*(w) + (-1 : Int)*(y) + (-1 : Int)*(z)) = 0)))) ∨ (((((1 : Int)*(u) + (-1 : Int)*(w) + (-1 : Int)*(y) + (1 : Int)*(z)) = 0 ∨ ((1 : Int)*(u) + (-1 : Int)*(w) + (1 : Int)*(y) + (-1 : Int)*(z)) = 0) ∨ (((1 : Int)*(u) + (-1 : Int)*(w) + (1 : Int)*(y) + (1 : Int)*(z)) = 0 ∨ (((1 : Int)*(u) + (-1 : Int)*(w) + (1 : Int)*(x) + (-1 : Int)*(y)) = 0 ∨ ((1 : Int)*(u) + (-1 : Int)*(w) + (1 : Int)*(x) + (-1 : Int)*(z)) = 0))) ∨ ((((1 : Int)*(u) + (-1 : Int)*(w) + (1 : Int)*(x) + (1 : Int)*(z)) = 0 ∨ ((1 : Int)*(u) + (-1 : Int)*(w) + (1 : Int)*(x) + (1 : Int)*(y)) = 0) ∨ (((1 : Int)*(u) + (-1 : Int)*(x) + (-1 : Int)*(y) + (-1 : Int)*(z)) = 0 ∨ (((1 : Int)*(u) + (-1 : Int)*(x) + (-1 : Int)*(y) + (1 : Int)*(z)) = 0 ∨ ((1 : Int)*(u) + (-1 : Int)*(x) + (1 : Int)*(y) + (-1 : Int)*(z)) = 0))))) ∨ ((((((1 : Int)*(u) + (-1 : Int)*(x) + (1 : Int)*(y) + (1 : Int)*(z)) = 0 ∨ ((1 : Int)*(u) + (1 : Int)*(x) + (-1 : Int)*(y) + (-1 : Int)*(z)) = 0) ∨ (((1 : Int)*(u) + (1 : Int)*(x) + (-1 : Int)*(y) + (1 : Int)*(z)) = 0 ∨ ((1 : Int)*(u) + (1 : Int)*(x) + (1 : Int)*(y) + (-1 : Int)*(z)) = 0)) ∨ ((((1 : Int)*(u) + (1 : Int)*(x) + (1 : Int)*(y) + (1 : Int)*(z)) = 0 ∨ ((1 : Int)*(u) + (1 : Int)*(w) + (-1 : Int)*(x) + (-1 : Int)*(y)) = 0) ∨ (((1 : Int)*(u) + (1 : Int)*(w) + (-1 : Int)*(x) + (-1 : Int)*(z)) = 0 ∨ (((1 : Int)*(u) + (1 : Int)*(w) + (-1 : Int)*(x) + (1 : Int)*(z)) = 0 ∨ ((1 : Int)*(u) + (1 : Int)*(w) + (-1 : Int)*(x) + (1 : Int)*(y)) = 0)))) ∨ (((((1 : Int)*(u) + (1 : Int)*(w) + (-1 : Int)*(y) + (-1 : Int)*(z)) = 0 ∨ ((1 : Int)*(u) + (1 : Int)*(w) + (-1 : Int)*(y) + (1 : Int)*(z)) = 0) ∨ (((1 : Int)*(u) + (1 : Int)*(w) + (1 : Int)*(y) + (-1 : Int)*(z)) = 0 ∨ (((1 : Int)*(u) + (1 : Int)*(w) + (1 : Int)*(y) + (1 : Int)*(z)) = 0 ∨ ((1 : Int)*(u) + (1 : Int)*(w) + (1 : Int)*(x) + (-1 : Int)*(y)) = 0))) ∨ ((((1 : Int)*(u) + (1 : Int)*(w) + (1 : Int)*(x) + (-1 : Int)*(z)) = 0 ∨ ((1 : Int)*(u) + (1 : Int)*(w) + (1 : Int)*(x) + (1 : Int)*(z)) = 0) ∨ (((1 : Int)*(u) + (1 : Int)*(w) + (1 : Int)*(x) + (1 : Int)*(y)) = 0 ∨ (((1 : Int)*(u) + (1 : Int)*(v) + (-1 : Int)*(w) + (-1 : Int)*(x) + (-1 : Int)*(y) + (-1 : Int)*(z)) = 0 ∨ ((1 : Int)*(u) + (1 : Int)*(v) + (-1 : Int)*(w) + (-1 : Int)*(x) + (-1 : Int)*(y) + (1 : Int)*(z)) = 0)))))) ∨ (((((((1 : Int)*(u) + (1 : Int)*(v) + (-1 : Int)*(w) + (-1 : Int)*(x)) = 0 ∨ ((1 : Int)*(u) + (1 : Int)*(v) + (-1 : Int)*(w) + (-1 : Int)*(x) + (1 : Int)*(y) + (-1 : Int)*(z)) = 0) ∨ (((1 : Int)*(u) + (1 : Int)*(v) + (-1 : Int)*(w) + (-1 : Int)*(x) + (1 : Int)*(y) + (1 : Int)*(z)) = 0 ∨ ((1 : Int)*(u) + (1 : Int)*(v) + (-1 : Int)*(w) + (-1 : Int)*(y)) = 0)) ∨ ((((1 : Int)*(u) + (1 : Int)*(v) + (-1 : Int)*(w) + (-1 : Int)*(z)) = 0 ∨ ((1 : Int)*(u) + (1 : Int)*(v) + (-1 : Int)*(w) + (1 : Int)*(z)) = 0) ∨ (((1 : Int)*(u) + (1 : Int)*(v) + (-1 : Int)*(w) + (1 : Int)*(y)) = 0 ∨ (((1 : Int)*(u) + (1 : Int)*(v) + (-1 : Int)*(w) + (1 : Int)*(x) + (-1 : Int)*(y) + (-1 : Int)*(z)) = 0 ∨ ((1 : Int)*(u) + (1 : Int)*(v) + (-1 : Int)*(w) + (1 : Int)*(x) + (-1 : Int)*(y) + (1 : Int)*(z)) = 0)))) ∨ (((((1 : Int)*(u) + (1 : Int)*(v) + (-1 : Int)*(w) + (1 : Int)*(x)) = 0 ∨ ((1 : Int)*(u) + (1 : Int)*(v) + (-1 : Int)*(w) + (1 : Int)*(x) + (1 : Int)*(y) + (-1 : Int)*(z)) = 0) ∨ (((1 : Int)*(u) + (1 : Int)*(v) + (-1 : Int)*(w) + (1 : Int)*(x) + (1 : Int)*(y) + (1 : Int)*(z)) = 0 ∨ (((1 : Int)*(u) + (1 : Int)*(v) + (-1 : Int)*(x) + (-1 : Int)*(y)) = 0 ∨ ((1 : Int)*(u) + (1 : Int)*(v) + (-1 : Int)*(x) + (-1 : Int)*(z)) = 0))) ∨ ((((1 : Int)*(u) + (1 : Int)*(v) + (-1 : Int)*(x) + (1 : Int)*(z)) = 0 ∨ ((1 : Int)*(u) + (1 : Int)*(v) + (-1 : Int)*(x) + (1 : Int)*(y)) = 0) ∨ (((1 : Int)*(u) + (1 : Int)*(v) + (-1 : Int)*(y) + (-1 : Int)*(z)) = 0 ∨ (((1 : Int)*(u) + (1 : Int)*(v) + (-1 : Int)*(y) + (1 : Int)*(z)) = 0 ∨ ((1 : Int)*(u) + (1 : Int)*(v) + (1 : Int)*(y) + (-1 : Int)*(z)) = 0))))) ∨ ((((((1 : Int)*(u) + (1 : Int)*(v) + (1 : Int)*(y) + (1 : Int)*(z)) = 0 ∨ ((1 : Int)*(u) + (1 : Int)*(v) + (1 : Int)*(x) + (-1 : Int)*(y)) = 0) ∨ (((1 : Int)*(u) + (1 : Int)*(v) + (1 : Int)*(x) + (-1 : Int)*(z)) = 0 ∨ ((1 : Int)*(u) + (1 : Int)*(v) + (1 : Int)*(x) + (1 : Int)*(z)) = 0)) ∨ ((((1 : Int)*(u) + (1 : Int)*(v) + (1 : Int)*(x) + (1 : Int)*(y)) = 0 ∨ ((1 : Int)*(u) + (1 : Int)*(v) + (1 : Int)*(w) + (-1 : Int)*(x) + (-1 : Int)*(y) + (-1 : Int)*(z)) = 0) ∨ (((1 : Int)*(u) + (1 : Int)*(v) + (1 : Int)*(w) + (-1 : Int)*(x) + (-1 : Int)*(y) + (1 : Int)*(z)) = 0 ∨ (((1 : Int)*(u) + (1 : Int)*(v) + (1 : Int)*(w) + (-1 : Int)*(x)) = 0 ∨ ((1 : Int)*(u) + (1 : Int)*(v) + (1 : Int)*(w) + (-1 : Int)*(x) + (1 : Int)*(y) + (-1 : Int)*(z)) = 0)))) ∨ (((((1 : Int)*(u) + (1 : Int)*(v) + (1 : Int)*(w) + (-1 : Int)*(x) + (1 : Int)*(y) + (1 : Int)*(z)) = 0 ∨ ((1 : Int)*(u) + (1 : Int)*(v) + (1 : Int)*(w) + (-1 : Int)*(y)) = 0) ∨ (((1 : Int)*(u) + (1 : Int)*(v) + (1 : Int)*(w) + (-1 : Int)*(z)) = 0 ∨ (((1 : Int)*(u) + (1 : Int)*(v) + (1 : Int)*(w) + (1 : Int)*(z)) = 0 ∨ ((1 : Int)*(u) + (1 : Int)*(v) + (1 : Int)*(w) + (1 : Int)*(y)) = 0))) ∨ ((((1 : Int)*(u) + (1 : Int)*(v) + (1 : Int)*(w) + (1 : Int)*(x) + (-1 : Int)*(y) + (-1 : Int)*(z)) = 0 ∨ ((1 : Int)*(u) + (1 : Int)*(v) + (1 : Int)*(w) + (1 : Int)*(x) + (-1 : Int)*(y) + (1 : Int)*(z)) = 0) ∨ (((1 : Int)*(u) + (1 : Int)*(v) + (1 : Int)*(w) + (1 : Int)*(x)) = 0 ∨ (((1 : Int)*(u) + (1 : Int)*(v) + (1 : Int)*(w) + (1 : Int)*(x) + (1 : Int)*(y) + (-1 : Int)*(z)) = 0 ∨ ((1 : Int)*(u) + (1 : Int)*(v) + (1 : Int)*(w) + (1 : Int)*(x) + (1 : Int)*(y) + (1 : Int)*(z)) = 0)))))))) := by
  rcases h1 with hh | hh | hh
  · subst k1
    simp at hfirst
  · subst k1
    rcases h2 with hh | hh | hh
    · subst k2
      simp at hfirst
    · subst k2
      rcases h3 with hh | hh | hh
      · subst k3
        simp at hfirst
      · subst k3
        exfalso
        clear hs hfirst
        have bdk4 : (if k4=0 then (0:ℕ) else 1) ≤ 1 := by split <;> decide
        have bdk5 : (if k5=0 then (0:ℕ) else 1) ≤ 1 := by split <;> decide
        have bdk6 : (if k6=0 then (0:ℕ) else 1) ≤ 1 := by split <;> decide
        simp at hcount <;> omega
      · subst k3
        rcases h4 with hh | hh | hh
        · subst k4
          rcases h5 with hh | hh | hh
          · subst k5
            rcases h6 with hh | hh | hh
            · subst k6
              exact (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (by omega))))))))
            · subst k6
              exfalso
              clear hs hfirst
              simp at hcount <;> omega
            · subst k6
              exact (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (by omega))))))))
          · subst k5
            exfalso
            clear hs hfirst
            have bdk6 : (if k6=0 then (0:ℕ) else 1) ≤ 1 := by split <;> decide
            simp at hcount <;> omega
          · subst k5
            rcases h6 with hh | hh | hh
            · subst k6
              exact (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (Or.inl (by omega))))))))
            · subst k6
              exfalso
              clear hs hfirst
              simp at hcount <;> omega
            · subst k6
              exact (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (Or.inr (by omega))))))))
        · subst k4
          exfalso
          clear hs hfirst
          have bdk5 : (if k5=0 then (0:ℕ) else 1) ≤ 1 := by split <;> decide
          have bdk6 : (if k6=0 then (0:ℕ) else 1) ≤ 1 := by split <;> decide
          simp at hcount <;> omega
        · subst k4
          rcases h5 with hh | hh | hh
          · subst k5
            rcases h6 with hh | hh | hh
            · subst k6
              exact (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (Or.inl (Or.inl (by omega))))))))
            · subst k6
              exfalso
              clear hs hfirst
              simp at hcount <;> omega
            · subst k6
              exact (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (Or.inl (Or.inr (by omega))))))))
          · subst k5
            exfalso
            clear hs hfirst
            have bdk6 : (if k6=0 then (0:ℕ) else 1) ≤ 1 := by split <;> decide
            simp at hcount <;> omega
          · subst k5
            rcases h6 with hh | hh | hh
            · subst k6
              exact (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (Or.inr (Or.inl (by omega))))))))
            · subst k6
              exfalso
              clear hs hfirst
              simp at hcount <;> omega
            · subst k6
              exact (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (Or.inr (Or.inr (Or.inl (by omega)))))))))
    · subst k2
      rcases h3 with hh | hh | hh
      · subst k3
        rcases h4 with hh | hh | hh
        · subst k4
          rcases h5 with hh | hh | hh
          · subst k5
            rcases h6 with hh | hh | hh
            · subst k6
              exfalso
              clear hs hfirst
              simp at hcount <;> omega
            · subst k6
              exact (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (by omega)))))))))
            · subst k6
              exfalso
              clear hs hfirst
              simp at hcount <;> omega
          · subst k5
            rcases h6 with hh | hh | hh
            · subst k6
              exact (Or.inl (Or.inl (Or.inl (Or.inr (Or.inl (Or.inl (Or.inl (by omega))))))))
            · subst k6
              exfalso
              clear hs hfirst
              simp at hcount <;> omega
            · subst k6
              exact (Or.inl (Or.inl (Or.inl (Or.inr (Or.inl (Or.inl (Or.inr (by omega))))))))
          · subst k5
            rcases h6 with hh | hh | hh
            · subst k6
              exfalso
              clear hs hfirst
              simp at hcount <;> omega
            · subst k6
              exact (Or.inl (Or.inl (Or.inl (Or.inr (Or.inl (Or.inr (Or.inl (by omega))))))))
            · subst k6
              exfalso
              clear hs hfirst
              simp at hcount <;> omega
        · subst k4
          rcases h5 with hh | hh | hh
          · subst k5
            rcases h6 with hh | hh | hh
            · subst k6
              exact (Or.inl (Or.inl (Or.inl (Or.inr (Or.inl (Or.inr (Or.inr (Or.inl (by omega)))))))))
            · subst k6
              exfalso
              clear hs hfirst
              simp at hcount <;> omega
            · subst k6
              exact (Or.inl (Or.inl (Or.inl (Or.inr (Or.inl (Or.inr (Or.inr (Or.inr (by omega)))))))))
          · subst k5
            exfalso
            clear hs hfirst
            have bdk6 : (if k6=0 then (0:ℕ) else 1) ≤ 1 := by split <;> decide
            simp at hcount <;> omega
          · subst k5
            rcases h6 with hh | hh | hh
            · subst k6
              exact (Or.inl (Or.inl (Or.inl (Or.inr (Or.inr (Or.inl (Or.inl (by omega))))))))
            · subst k6
              exfalso
              clear hs hfirst
              simp at hcount <;> omega
            · subst k6
              exact (Or.inl (Or.inl (Or.inl (Or.inr (Or.inr (Or.inl (Or.inr (by omega))))))))
        · subst k4
          rcases h5 with hh | hh | hh
          · subst k5
            rcases h6 with hh | hh | hh
            · subst k6
              exfalso
              clear hs hfirst
              simp at hcount <;> omega
            · subst k6
              exact (Or.inl (Or.inl (Or.inl (Or.inr (Or.inr (Or.inr (Or.inl (by omega))))))))
            · subst k6
              exfalso
              clear hs hfirst
              simp at hcount <;> omega
          · subst k5
            rcases h6 with hh | hh | hh
            · subst k6
              exact (Or.inl (Or.inl (Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by omega)))))))))
            · subst k6
              exfalso
              clear hs hfirst
              simp at hcount <;> omega
            · subst k6
              exact (Or.inl (Or.inl (Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (by omega)))))))))
          · subst k5
            rcases h6 with hh | hh | hh
            · subst k6
              exfalso
              clear hs hfirst
              simp at hcount <;> omega
            · subst k6
              exact (Or.inl (Or.inl (Or.inr (Or.inl (Or.inl (Or.inl (Or.inl (by omega))))))))
            · subst k6
              exfalso
              clear hs hfirst
              simp at hcount <;> omega
      · subst k3
        rcases h4 with hh | hh | hh
        · subst k4
          rcases h5 with hh | hh | hh
          · subst k5
            rcases h6 with hh | hh | hh
            · subst k6
              exact (Or.inl (Or.inl (Or.inr (Or.inl (Or.inl (Or.inl (Or.inr (by omega))))))))
            · subst k6
              exfalso
              clear hs hfirst
              simp at hcount <;> omega
            · subst k6
              exact (Or.inl (Or.inl (Or.inr (Or.inl (Or.inl (Or.inr (Or.inl (by omega))))))))
          · subst k5
            exfalso
            clear hs hfirst
            have bdk6 : (if k6=0 then (0:ℕ) else 1) ≤ 1 := by split <;> decide
            simp at hcount <;> omega
          · subst k5
            rcases h6 with hh | hh | hh
            · subst k6
              exact (Or.inl (Or.inl (Or.inr (Or.inl (Or.inl (Or.inr (Or.inr (by omega))))))))
            · subst k6
              exfalso
              clear hs hfirst
              simp at hcount <;> omega
            · subst k6
              exact (Or.inl (Or.inl (Or.inr (Or.inl (Or.inr (Or.inl (Or.inl (by omega))))))))
        · subst k4
          exfalso
          clear hs hfirst
          have bdk5 : (if k5=0 then (0:ℕ) else 1) ≤ 1 := by split <;> decide
          have bdk6 : (if k6=0 then (0:ℕ) else 1) ≤ 1 := by split <;> decide
          simp at hcount <;> omega
        · subst k4
          rcases h5 with hh | hh | hh
          · subst k5
            rcases h6 with hh | hh | hh
            · subst k6
              exact (Or.inl (Or.inl (Or.inr (Or.inl (Or.inr (Or.inl (Or.inr (by omega))))))))
            · subst k6
              exfalso
              clear hs hfirst
              simp at hcount <;> omega
            · subst k6
              exact (Or.inl (Or.inl (Or.inr (Or.inl (Or.inr (Or.inr (Or.inl (by omega))))))))
          · subst k5
            exfalso
            clear hs hfirst
            have bdk6 : (if k6=0 then (0:ℕ) else 1) ≤ 1 := by split <;> decide
            simp at hcount <;> omega
          · subst k5
            rcases h6 with hh | hh | hh
            · subst k6
              exact (Or.inl (Or.inl (Or.inr (Or.inl (Or.inr (Or.inr (Or.inr (Or.inl (by omega)))))))))
            · subst k6
              exfalso
              clear hs hfirst
              simp at hcount <;> omega
            · subst k6
              exact (Or.inl (Or.inl (Or.inr (Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (by omega)))))))))
      · subst k3
        rcases h4 with hh | hh | hh
        · subst k4
          rcases h5 with hh | hh | hh
          · subst k5
            rcases h6 with hh | hh | hh
            · subst k6
              exfalso
              clear hs hfirst
              simp at hcount <;> omega
            · subst k6
              exact (Or.inl (Or.inl (Or.inr (Or.inr (Or.inl (Or.inl (Or.inl (by omega))))))))
            · subst k6
              exfalso
              clear hs hfirst
              simp at hcount <;> omega
          · subst k5
            rcases h6 with hh | hh | hh
            · subst k6
              exact (Or.inl (Or.inl (Or.inr (Or.inr (Or.inl (Or.inl (Or.inr (by omega))))))))
            · subst k6
              exfalso
              clear hs hfirst
              simp at hcount <;> omega
            · subst k6
              exact (Or.inl (Or.inl (Or.inr (Or.inr (Or.inl (Or.inr (Or.inl (by omega))))))))
          · subst k5
            rcases h6 with hh | hh | hh
            · subst k6
              exfalso
              clear hs hfirst
              simp at hcount <;> omega
            · subst k6
              exact (Or.inl (Or.inl (Or.inr (Or.inr (Or.inl (Or.inr (Or.inr (Or.inl (by omega)))))))))
            · subst k6
              exfalso
              clear hs hfirst
              simp at hcount <;> omega
        · subst k4
          rcases h5 with hh | hh | hh
          · subst k5
            rcases h6 with hh | hh | hh
            · subst k6
              exact (Or.inl (Or.inl (Or.inr (Or.inr (Or.inl (Or.inr (Or.inr (Or.inr (by omega)))))))))
            · subst k6
              exfalso
              clear hs hfirst
              simp at hcount <;> omega
            · subst k6
              exact (Or.inl (Or.inl (Or.inr (Or.inr (Or.inr (Or.inl (Or.inl (by omega))))))))
          · subst k5
            exfalso
            clear hs hfirst
            have bdk6 : (if k6=0 then (0:ℕ) else 1) ≤ 1 := by split <;> decide
            simp at hcount <;> omega
          · subst k5
            rcases h6 with hh | hh | hh
            · subst k6
              exact (Or.inl (Or.inl (Or.inr (Or.inr (Or.inr (Or.inl (Or.inr (by omega))))))))
            · subst k6
              exfalso
              clear hs hfirst
              simp at hcount <;> omega
            · subst k6
              exact (Or.inl (Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by omega))))))))
        · subst k4
          rcases h5 with hh | hh | hh
          · subst k5
            rcases h6 with hh | hh | hh
            · subst k6
              exfalso
              clear hs hfirst
              simp at hcount <;> omega
            · subst k6
              exact (Or.inl (Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by omega)))))))))
            · subst k6
              exfalso
              clear hs hfirst
              simp at hcount <;> omega
          · subst k5
            rcases h6 with hh | hh | hh
            · subst k6
              exact (Or.inl (Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (by omega)))))))))
            · subst k6
              exfalso
              clear hs hfirst
              simp at hcount <;> omega
            · subst k6
              exact (Or.inl (Or.inr (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (by omega))))))))
          · subst k5
            rcases h6 with hh | hh | hh
            · subst k6
              exfalso
              clear hs hfirst
              simp at hcount <;> omega
            · subst k6
              exact (Or.inl (Or.inr (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (by omega))))))))
            · subst k6
              exfalso
              clear hs hfirst
              simp at hcount <;> omega
  · subst k1
    rcases h2 with hh | hh | hh
    · subst k2
      rcases h3 with hh | hh | hh
      · subst k3
        rcases h4 with hh | hh | hh
        · subst k4
          rcases h5 with hh | hh | hh
          · subst k5
            rcases h6 with hh | hh | hh
            · subst k6
              exact (Or.inl (Or.inr (Or.inl (Or.inl (Or.inl (Or.inr (Or.inl (by omega))))))))
            · subst k6
              exfalso
              clear hs hfirst
              simp at hcount <;> omega
            · subst k6
              exact (Or.inl (Or.inr (Or.inl (Or.inl (Or.inl (Or.inr (Or.inr (by omega))))))))
          · subst k5
            rcases h6 with hh | hh | hh
            · subst k6
              exfalso
              clear hs hfirst
              simp at hcount <;> omega
            · subst k6
              exact (Or.inl (Or.inr (Or.inl (Or.inl (Or.inr (Or.inl (Or.inl (by omega))))))))
            · subst k6
              exfalso
              clear hs hfirst
              simp at hcount <;> omega
          · subst k5
            rcases h6 with hh | hh | hh
            · subst k6
              exact (Or.inl (Or.inr (Or.inl (Or.inl (Or.inr (Or.inl (Or.inr (by omega))))))))
            · subst k6
              exfalso
              clear hs hfirst
              simp at hcount <;> omega
            · subst k6
              exact (Or.inl (Or.inr (Or.inl (Or.inl (Or.inr (Or.inr (Or.inl (by omega))))))))
        · subst k4
          rcases h5 with hh | hh | hh
          · subst k5
            rcases h6 with hh | hh | hh
            · subst k6
              exfalso
              clear hs hfirst
              simp at hcount <;> omega
            · subst k6
              exact (Or.inl (Or.inr (Or.inl (Or.inl (Or.inr (Or.inr (Or.inr (Or.inl (by omega)))))))))
            · subst k6
              exfalso
              clear hs hfirst
              simp at hcount <;> omega
          · subst k5
            rcases h6 with hh | hh | hh
            · subst k6
              exact (Or.inl (Or.inr (Or.inl (Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (by omega)))))))))
            · subst k6
              exfalso
              clear hs hfirst
              simp at hcount <;> omega
            · subst k6
              exact (Or.inl (Or.inr (Or.inl (Or.inr (Or.inl (Or.inl (Or.inl (by omega))))))))
          · subst k5
            rcases h6 with hh | hh | hh
            · subst k6
              exfalso
              clear hs hfirst
              simp at hcount <;> omega
            · subst k6
              exact (Or.inl (Or.inr (Or.inl (Or.inr (Or.inl (Or.inl (Or.inr (by omega))))))))
            · subst k6
              exfalso
              clear hs hfirst
              simp at hcount <;> omega
        · subst k4
          rcases h5 with hh | hh | hh
          · subst k5
            rcases h6 with hh | hh | hh
            · subst k6
              exact (Or.inl (Or.inr (Or.inl (Or.inr (Or.inl (Or.inr (Or.inl (by omega))))))))
            · subst k6
              exfalso
              clear hs hfirst
              simp at hcount <;> omega
            · subst k6
              exact (Or.inl (Or.inr (Or.inl (Or.inr (Or.inl (Or.inr (Or.inr (Or.inl (by omega)))))))))
          · subst k5
            rcases h6 with hh | hh | hh
            · subst k6
              exfalso
              clear hs hfirst
              simp at hcount <;> omega
            · subst k6
              exact (Or.inl (Or.inr (Or.inl (Or.inr (Or.inl (Or.inr (Or.inr (Or.inr (by omega)))))))))
            · subst k6
              exfalso
              clear hs hfirst
              simp at hcount <;> omega
          · subst k5
            rcases h6 with hh | hh | hh
            · subst k6
              exact (Or.inl (Or.inr (Or.inl (Or.inr (Or.inr (Or.inl (Or.inl (by omega))))))))
            · subst k6
              exfalso
              clear hs hfirst
              simp at hcount <;> omega
            · subst k6
              exact (Or.inl (Or.inr (Or.inl (Or.inr (Or.inr (Or.inl (Or.inr (by omega))))))))
      · subst k3
        rcases h4 with hh | hh | hh
        · subst k4
          rcases h5 with hh | hh | hh
          · subst k5
            rcases h6 with hh | hh | hh
            · subst k6
              exfalso
              clear hs hfirst
              simp at hcount <;> omega
            · subst k6
              exact (Or.inl (Or.inr (Or.inl (Or.inr (Or.inr (Or.inr (Or.inl (by omega))))))))
            · subst k6
              exfalso
              clear hs hfirst
              simp at hcount <;> omega
          · subst k5
            rcases h6 with hh | hh | hh
            · subst k6
              exact (Or.inl (Or.inr (Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by omega)))))))))
            · subst k6
              exfalso
              clear hs hfirst
              simp at hcount <;> omega
            · subst k6
              exact (Or.inl (Or.inr (Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (by omega)))))))))
          · subst k5
            rcases h6 with hh | hh | hh
            · subst k6
              exfalso
              clear hs hfirst
              simp at hcount <;> omega
            · subst k6
              exact (Or.inl (Or.inr (Or.inr (Or.inl (Or.inl (Or.inl (Or.inl (by omega))))))))
            · subst k6
              exfalso
              clear hs hfirst
              simp at hcount <;> omega
        · subst k4
          rcases h5 with hh | hh | hh
          · subst k5
            rcases h6 with hh | hh | hh
            · subst k6
              exact (Or.inl (Or.inr (Or.inr (Or.inl (Or.inl (Or.inl (Or.inr (by omega))))))))
            · subst k6
              exfalso
              clear hs hfirst
              simp at hcount <;> omega
            · subst k6
              exact (Or.inl (Or.inr (Or.inr (Or.inl (Or.inl (Or.inr (Or.inl (by omega))))))))
          · subst k5
            exfalso
            clear hs hfirst
            have bdk6 : (if k6=0 then (0:ℕ) else 1) ≤ 1 := by split <;> decide
            simp at hcount <;> omega
          · subst k5
            rcases h6 with hh | hh | hh
            · subst k6
              exact (Or.inl (Or.inr (Or.inr (Or.inl (Or.inl (Or.inr (Or.inr (by omega))))))))
            · subst k6
              exfalso
              clear hs hfirst
              simp at hcount <;> omega
            · subst k6
              exact (Or.inl (Or.inr (Or.inr (Or.inl (Or.inr (Or.inl (Or.inl (by omega))))))))
        · subst k4
          rcases h5 with hh | hh | hh
          · subst k5
            rcases h6 with hh | hh | hh
            · subst k6
              exfalso
              clear hs hfirst
              simp at hcount <;> omega
            · subst k6
              exact (Or.inl (Or.inr (Or.inr (Or.inl (Or.inr (Or.inl (Or.inr (by omega))))))))
            · subst k6
              exfalso
              clear hs hfirst
              simp at hcount <;> omega
          · subst k5
            rcases h6 with hh | hh | hh
            · subst k6
              exact (Or.inl (Or.inr (Or.inr (Or.inl (Or.inr (Or.inr (Or.inl (by omega))))))))
            · subst k6
              exfalso
              clear hs hfirst
              simp at hcount <;> omega
            · subst k6
              exact (Or.inl (Or.inr (Or.inr (Or.inl (Or.inr (Or.inr (Or.inr (Or.inl (by omega)))))))))
          · subst k5
            rcases h6 with hh | hh | hh
            · subst k6
              exfalso
              clear hs hfirst
              simp at hcount <;> omega
            · subst k6
              exact (Or.inl (Or.inr (Or.inr (Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (by omega)))))))))
            · subst k6
              exfalso
              clear hs hfirst
              simp at hcount <;> omega
      · subst k3
        rcases h4 with hh | hh | hh
        · subst k4
          rcases h5 with hh | hh | hh
          · subst k5
            rcases h6 with hh | hh | hh
            · subst k6
              exact (Or.inl (Or.inr (Or.inr (Or.inr (Or.inl (Or.inl (Or.inl (by omega))))))))
            · subst k6
              exfalso
              clear hs hfirst
              simp at hcount <;> omega
            · subst k6
              exact (Or.inl (Or.inr (Or.inr (Or.inr (Or.inl (Or.inl (Or.inr (by omega))))))))
          · subst k5
            rcases h6 with hh | hh | hh
            · subst k6
              exfalso
              clear hs hfirst
              simp at hcount <;> omega
            · subst k6
              exact (Or.inl (Or.inr (Or.inr (Or.inr (Or.inl (Or.inr (Or.inl (by omega))))))))
            · subst k6
              exfalso
              clear hs hfirst
              simp at hcount <;> omega
          · subst k5
            rcases h6 with hh | hh | hh
            · subst k6
              exact (Or.inl (Or.inr (Or.inr (Or.inr (Or.inl (Or.inr (Or.inr (Or.inl (by omega)))))))))
            · subst k6
              exfalso
              clear hs hfirst
              simp at hcount <;> omega
            · subst k6
              exact (Or.inl (Or.inr (Or.inr (Or.inr (Or.inl (Or.inr (Or.inr (Or.inr (by omega)))))))))
        · subst k4
          rcases h5 with hh | hh | hh
          · subst k5
            rcases h6 with hh | hh | hh
            · subst k6
              exfalso
              clear hs hfirst
              simp at hcount <;> omega
            · subst k6
              exact (Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (Or.inl (by omega))))))))
            · subst k6
              exfalso
              clear hs hfirst
              simp at hcount <;> omega
          · subst k5
            rcases h6 with hh | hh | hh
            · subst k6
              exact (Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (Or.inr (by omega))))))))
            · subst k6
              exfalso
              clear hs hfirst
              simp at hcount <;> omega
            · subst k6
              exact (Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by omega))))))))
          · subst k5
            rcases h6 with hh | hh | hh
            · subst k6
              exfalso
              clear hs hfirst
              simp at hcount <;> omega
            · subst k6
              exact (Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by omega)))))))))
            · subst k6
              exfalso
              clear hs hfirst
              simp at hcount <;> omega
        · subst k4
          rcases h5 with hh | hh | hh
          · subst k5
            rcases h6 with hh | hh | hh
            · subst k6
              exact (Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (by omega)))))))))
            · subst k6
              exfalso
              clear hs hfirst
              simp at hcount <;> omega
            · subst k6
              exact (Or.inr (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (by omega))))))))
          · subst k5
            rcases h6 with hh | hh | hh
            · subst k6
              exfalso
              clear hs hfirst
              simp at hcount <;> omega
            · subst k6
              exact (Or.inr (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (by omega))))))))
            · subst k6
              exfalso
              clear hs hfirst
              simp at hcount <;> omega
          · subst k5
            rcases h6 with hh | hh | hh
            · subst k6
              exact (Or.inr (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (Or.inl (by omega))))))))
            · subst k6
              exfalso
              clear hs hfirst
              simp at hcount <;> omega
            · subst k6
              exact (Or.inr (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (Or.inr (by omega))))))))
    · subst k2
      rcases h3 with hh | hh | hh
      · subst k3
        rcases h4 with hh | hh | hh
        · subst k4
          rcases h5 with hh | hh | hh
          · subst k5
            rcases h6 with hh | hh | hh
            · subst k6
              exfalso
              clear hs hfirst
              simp at hcount <;> omega
            · subst k6
              exact (Or.inr (Or.inl (Or.inl (Or.inl (Or.inr (Or.inl (Or.inl (by omega))))))))
            · subst k6
              exfalso
              clear hs hfirst
              simp at hcount <;> omega
          · subst k5
            rcases h6 with hh | hh | hh
            · subst k6
              exact (Or.inr (Or.inl (Or.inl (Or.inl (Or.inr (Or.inl (Or.inr (by omega))))))))
            · subst k6
              exfalso
              clear hs hfirst
              simp at hcount <;> omega
            · subst k6
              exact (Or.inr (Or.inl (Or.inl (Or.inl (Or.inr (Or.inr (Or.inl (by omega))))))))
          · subst k5
            rcases h6 with hh | hh | hh
            · subst k6
              exfalso
              clear hs hfirst
              simp at hcount <;> omega
            · subst k6
              exact (Or.inr (Or.inl (Or.inl (Or.inl (Or.inr (Or.inr (Or.inr (Or.inl (by omega)))))))))
            · subst k6
              exfalso
              clear hs hfirst
              simp at hcount <;> omega
        · subst k4
          rcases h5 with hh | hh | hh
          · subst k5
            rcases h6 with hh | hh | hh
            · subst k6
              exact (Or.inr (Or.inl (Or.inl (Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (by omega)))))))))
            · subst k6
              exfalso
              clear hs hfirst
              simp at hcount <;> omega
            · subst k6
              exact (Or.inr (Or.inl (Or.inl (Or.inr (Or.inl (Or.inl (Or.inl (by omega))))))))
          · subst k5
            exfalso
            clear hs hfirst
            have bdk6 : (if k6=0 then (0:ℕ) else 1) ≤ 1 := by split <;> decide
            simp at hcount <;> omega
          · subst k5
            rcases h6 with hh | hh | hh
            · subst k6
              exact (Or.inr (Or.inl (Or.inl (Or.inr (Or.inl (Or.inl (Or.inr (by omega))))))))
            · subst k6
              exfalso
              clear hs hfirst
              simp at hcount <;> omega
            · subst k6
              exact (Or.inr (Or.inl (Or.inl (Or.inr (Or.inl (Or.inr (Or.inl (by omega))))))))
        · subst k4
          rcases h5 with hh | hh | hh
          · subst k5
            rcases h6 with hh | hh | hh
            · subst k6
              exfalso
              clear hs hfirst
              simp at hcount <;> omega
            · subst k6
              exact (Or.inr (Or.inl (Or.inl (Or.inr (Or.inl (Or.inr (Or.inr (Or.inl (by omega)))))))))
            · subst k6
              exfalso
              clear hs hfirst
              simp at hcount <;> omega
          · subst k5
            rcases h6 with hh | hh | hh
            · subst k6
              exact (Or.inr (Or.inl (Or.inl (Or.inr (Or.inl (Or.inr (Or.inr (Or.inr (by omega)))))))))
            · subst k6
              exfalso
              clear hs hfirst
              simp at hcount <;> omega
            · subst k6
              exact (Or.inr (Or.inl (Or.inl (Or.inr (Or.inr (Or.inl (Or.inl (by omega))))))))
          · subst k5
            rcases h6 with hh | hh | hh
            · subst k6
              exfalso
              clear hs hfirst
              simp at hcount <;> omega
            · subst k6
              exact (Or.inr (Or.inl (Or.inl (Or.inr (Or.inr (Or.inl (Or.inr (by omega))))))))
            · subst k6
              exfalso
              clear hs hfirst
              simp at hcount <;> omega
      · subst k3
        rcases h4 with hh | hh | hh
        · subst k4
          rcases h5 with hh | hh | hh
          · subst k5
            rcases h6 with hh | hh | hh
            · subst k6
              exact (Or.inr (Or.inl (Or.inl (Or.inr (Or.inr (Or.inr (Or.inl (by omega))))))))
            · subst k6
              exfalso
              clear hs hfirst
              simp at hcount <;> omega
            · subst k6
              exact (Or.inr (Or.inl (Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by omega)))))))))
          · subst k5
            exfalso
            clear hs hfirst
            have bdk6 : (if k6=0 then (0:ℕ) else 1) ≤ 1 := by split <;> decide
            simp at hcount <;> omega
          · subst k5
            rcases h6 with hh | hh | hh
            · subst k6
              exact (Or.inr (Or.inl (Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (by omega)))))))))
            · subst k6
              exfalso
              clear hs hfirst
              simp at hcount <;> omega
            · subst k6
              exact (Or.inr (Or.inl (Or.inr (Or.inl (Or.inl (Or.inl (Or.inl (by omega))))))))
        · subst k4
          exfalso
          clear hs hfirst
          have bdk5 : (if k5=0 then (0:ℕ) else 1) ≤ 1 := by split <;> decide
          have bdk6 : (if k6=0 then (0:ℕ) else 1) ≤ 1 := by split <;> decide
          simp at hcount <;> omega
        · subst k4
          rcases h5 with hh | hh | hh
          · subst k5
            rcases h6 with hh | hh | hh
            · subst k6
              exact (Or.inr (Or.inl (Or.inr (Or.inl (Or.inl (Or.inl (Or.inr (by omega))))))))
            · subst k6
              exfalso
              clear hs hfirst
              simp at hcount <;> omega
            · subst k6
              exact (Or.inr (Or.inl (Or.inr (Or.inl (Or.inl (Or.inr (Or.inl (by omega))))))))
          · subst k5
            exfalso
            clear hs hfirst
            have bdk6 : (if k6=0 then (0:ℕ) else 1) ≤ 1 := by split <;> decide
            simp at hcount <;> omega
          · subst k5
            rcases h6 with hh | hh | hh
            · subst k6
              exact (Or.inr (Or.inl (Or.inr (Or.inl (Or.inl (Or.inr (Or.inr (by omega))))))))
            · subst k6
              exfalso
              clear hs hfirst
              simp at hcount <;> omega
            · subst k6
              exact (Or.inr (Or.inl (Or.inr (Or.inl (Or.inr (Or.inl (Or.inl (by omega))))))))
      · subst k3
        rcases h4 with hh | hh | hh
        · subst k4
          rcases h5 with hh | hh | hh
          · subst k5
            rcases h6 with hh | hh | hh
            · subst k6
              exfalso
              clear hs hfirst
              simp at hcount <;> omega
            · subst k6
              exact (Or.inr (Or.inl (Or.inr (Or.inl (Or.inr (Or.inl (Or.inr (by omega))))))))
            · subst k6
              exfalso
              clear hs hfirst
              simp at hcount <;> omega
          · subst k5
            rcases h6 with hh | hh | hh
            · subst k6
              exact (Or.inr (Or.inl (Or.inr (Or.inl (Or.inr (Or.inr (Or.inl (by omega))))))))
            · subst k6
              exfalso
              clear hs hfirst
              simp at hcount <;> omega
            · subst k6
              exact (Or.inr (Or.inl (Or.inr (Or.inl (Or.inr (Or.inr (Or.inr (Or.inl (by omega)))))))))
          · subst k5
            rcases h6 with hh | hh | hh
            · subst k6
              exfalso
              clear hs hfirst
              simp at hcount <;> omega
            · subst k6
              exact (Or.inr (Or.inl (Or.inr (Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (by omega)))))))))
            · subst k6
              exfalso
              clear hs hfirst
              simp at hcount <;> omega
        · subst k4
          rcases h5 with hh | hh | hh
          · subst k5
            rcases h6 with hh | hh | hh
            · subst k6
              exact (Or.inr (Or.inl (Or.inr (Or.inr (Or.inl (Or.inl (Or.inl (by omega))))))))
            · subst k6
              exfalso
              clear hs hfirst
              simp at hcount <;> omega
            · subst k6
              exact (Or.inr (Or.inl (Or.inr (Or.inr (Or.inl (Or.inl (Or.inr (by omega))))))))
          · subst k5
            exfalso
            clear hs hfirst
            have bdk6 : (if k6=0 then (0:ℕ) else 1) ≤ 1 := by split <;> decide
            simp at hcount <;> omega
          · subst k5
            rcases h6 with hh | hh | hh
            · subst k6
              exact (Or.inr (Or.inl (Or.inr (Or.inr (Or.inl (Or.inr (Or.inl (by omega))))))))
            · subst k6
              exfalso
              clear hs hfirst
              simp at hcount <;> omega
            · subst k6
              exact (Or.inr (Or.inl (Or.inr (Or.inr (Or.inl (Or.inr (Or.inr (Or.inl (by omega)))))))))
        · subst k4
          rcases h5 with hh | hh | hh
          · subst k5
            rcases h6 with hh | hh | hh
            · subst k6
              exfalso
              clear hs hfirst
              simp at hcount <;> omega
            · subst k6
              exact (Or.inr (Or.inl (Or.inr (Or.inr (Or.inl (Or.inr (Or.inr (Or.inr (by omega)))))))))
            · subst k6
              exfalso
              clear hs hfirst
              simp at hcount <;> omega
          · subst k5
            rcases h6 with hh | hh | hh
            · subst k6
              exact (Or.inr (Or.inl (Or.inr (Or.inr (Or.inr (Or.inl (Or.inl (by omega))))))))
            · subst k6
              exfalso
              clear hs hfirst
              simp at hcount <;> omega
            · subst k6
              exact (Or.inr (Or.inl (Or.inr (Or.inr (Or.inr (Or.inl (Or.inr (by omega))))))))
          · subst k5
            rcases h6 with hh | hh | hh
            · subst k6
              exfalso
              clear hs hfirst
              simp at hcount <;> omega
            · subst k6
              exact (Or.inr (Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by omega))))))))
            · subst k6
              exfalso
              clear hs hfirst
              simp at hcount <;> omega
    · subst k2
      rcases h3 with hh | hh | hh
      · subst k3
        rcases h4 with hh | hh | hh
        · subst k4
          rcases h5 with hh | hh | hh
          · subst k5
            rcases h6 with hh | hh | hh
            · subst k6
              exact (Or.inr (Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by omega)))))))))
            · subst k6
              exfalso
              clear hs hfirst
              simp at hcount <;> omega
            · subst k6
              exact (Or.inr (Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (by omega)))))))))
          · subst k5
            rcases h6 with hh | hh | hh
            · subst k6
              exfalso
              clear hs hfirst
              simp at hcount <;> omega
            · subst k6
              exact (Or.inr (Or.inr (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (by omega))))))))
            · subst k6
              exfalso
              clear hs hfirst
              simp at hcount <;> omega
          · subst k5
            rcases h6 with hh | hh | hh
            · subst k6
              exact (Or.inr (Or.inr (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (by omega))))))))
            · subst k6
              exfalso
              clear hs hfirst
              simp at hcount <;> omega
            · subst k6
              exact (Or.inr (Or.inr (Or.inl (Or.inl (Or.inl (Or.inr (Or.inl (by omega))))))))
        · subst k4
          rcases h5 with hh | hh | hh
          · subst k5
            rcases h6 with hh | hh | hh
            · subst k6
              exfalso
              clear hs hfirst
              simp at hcount <;> omega
            · subst k6
              exact (Or.inr (Or.inr (Or.inl (Or.inl (Or.inl (Or.inr (Or.inr (by omega))))))))
            · subst k6
              exfalso
              clear hs hfirst
              simp at hcount <;> omega
          · subst k5
            rcases h6 with hh | hh | hh
            · subst k6
              exact (Or.inr (Or.inr (Or.inl (Or.inl (Or.inr (Or.inl (Or.inl (by omega))))))))
            · subst k6
              exfalso
              clear hs hfirst
              simp at hcount <;> omega
            · subst k6
              exact (Or.inr (Or.inr (Or.inl (Or.inl (Or.inr (Or.inl (Or.inr (by omega))))))))
          · subst k5
            rcases h6 with hh | hh | hh
            · subst k6
              exfalso
              clear hs hfirst
              simp at hcount <;> omega
            · subst k6
              exact (Or.inr (Or.inr (Or.inl (Or.inl (Or.inr (Or.inr (Or.inl (by omega))))))))
            · subst k6
              exfalso
              clear hs hfirst
              simp at hcount <;> omega
        · subst k4
          rcases h5 with hh | hh | hh
          · subst k5
            rcases h6 with hh | hh | hh
            · subst k6
              exact (Or.inr (Or.inr (Or.inl (Or.inl (Or.inr (Or.inr (Or.inr (Or.inl (by omega)))))))))
            · subst k6
              exfalso
              clear hs hfirst
              simp at hcount <;> omega
            · subst k6
              exact (Or.inr (Or.inr (Or.inl (Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (by omega)))))))))
          · subst k5
            rcases h6 with hh | hh | hh
            · subst k6
              exfalso
              clear hs hfirst
              simp at hcount <;> omega
            · subst k6
              exact (Or.inr (Or.inr (Or.inl (Or.inr (Or.inl (Or.inl (Or.inl (by omega))))))))
            · subst k6
              exfalso
              clear hs hfirst
              simp at hcount <;> omega
          · subst k5
            rcases h6 with hh | hh | hh
            · subst k6
              exact (Or.inr (Or.inr (Or.inl (Or.inr (Or.inl (Or.inl (Or.inr (by omega))))))))
            · subst k6
              exfalso
              clear hs hfirst
              simp at hcount <;> omega
            · subst k6
              exact (Or.inr (Or.inr (Or.inl (Or.inr (Or.inl (Or.inr (Or.inl (by omega))))))))
      · subst k3
        rcases h4 with hh | hh | hh
        · subst k4
          rcases h5 with hh | hh | hh
          · subst k5
            rcases h6 with hh | hh | hh
            · subst k6
              exfalso
              clear hs hfirst
              simp at hcount <;> omega
            · subst k6
              exact (Or.inr (Or.inr (Or.inl (Or.inr (Or.inl (Or.inr (Or.inr (Or.inl (by omega)))))))))
            · subst k6
              exfalso
              clear hs hfirst
              simp at hcount <;> omega
          · subst k5
            rcases h6 with hh | hh | hh
            · subst k6
              exact (Or.inr (Or.inr (Or.inl (Or.inr (Or.inl (Or.inr (Or.inr (Or.inr (by omega)))))))))
            · subst k6
              exfalso
              clear hs hfirst
              simp at hcount <;> omega
            · subst k6
              exact (Or.inr (Or.inr (Or.inl (Or.inr (Or.inr (Or.inl (Or.inl (by omega))))))))
          · subst k5
            rcases h6 with hh | hh | hh
            · subst k6
              exfalso
              clear hs hfirst
              simp at hcount <;> omega
            · subst k6
              exact (Or.inr (Or.inr (Or.inl (Or.inr (Or.inr (Or.inl (Or.inr (by omega))))))))
            · subst k6
              exfalso
              clear hs hfirst
              simp at hcount <;> omega
        · subst k4
          rcases h5 with hh | hh | hh
          · subst k5
            rcases h6 with hh | hh | hh
            · subst k6
              exact (Or.inr (Or.inr (Or.inl (Or.inr (Or.inr (Or.inr (Or.inl (by omega))))))))
            · subst k6
              exfalso
              clear hs hfirst
              simp at hcount <;> omega
            · subst k6
              exact (Or.inr (Or.inr (Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by omega)))))))))
          · subst k5
            exfalso
            clear hs hfirst
            have bdk6 : (if k6=0 then (0:ℕ) else 1) ≤ 1 := by split <;> decide
            simp at hcount <;> omega
          · subst k5
            rcases h6 with hh | hh | hh
            · subst k6
              exact (Or.inr (Or.inr (Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (by omega)))))))))
            · subst k6
              exfalso
              clear hs hfirst
              simp at hcount <;> omega
            · subst k6
              exact (Or.inr (Or.inr (Or.inr (Or.inl (Or.inl (Or.inl (Or.inl (by omega))))))))
        · subst k4
          rcases h5 with hh | hh | hh
          · subst k5
            rcases h6 with hh | hh | hh
            · subst k6
              exfalso
              clear hs hfirst
              simp at hcount <;> omega
            · subst k6
              exact (Or.inr (Or.inr (Or.inr (Or.inl (Or.inl (Or.inl (Or.inr (by omega))))))))
            · subst k6
              exfalso
              clear hs hfirst
              simp at hcount <;> omega
          · subst k5
            rcases h6 with hh | hh | hh
            · subst k6
              exact (Or.inr (Or.inr (Or.inr (Or.inl (Or.inl (Or.inr (Or.inl (by omega))))))))
            · subst k6
              exfalso
              clear hs hfirst
              simp at hcount <;> omega
            · subst k6
              exact (Or.inr (Or.inr (Or.inr (Or.inl (Or.inl (Or.inr (Or.inr (by omega))))))))
          · subst k5
            rcases h6 with hh | hh | hh
            · subst k6
              exfalso
              clear hs hfirst
              simp at hcount <;> omega
            · subst k6
              exact (Or.inr (Or.inr (Or.inr (Or.inl (Or.inr (Or.inl (Or.inl (by omega))))))))
            · subst k6
              exfalso
              clear hs hfirst
              simp at hcount <;> omega
      · subst k3
        rcases h4 with hh | hh | hh
        · subst k4
          rcases h5 with hh | hh | hh
          · subst k5
            rcases h6 with hh | hh | hh
            · subst k6
              exact (Or.inr (Or.inr (Or.inr (Or.inl (Or.inr (Or.inl (Or.inr (by omega))))))))
            · subst k6
              exfalso
              clear hs hfirst
              simp at hcount <;> omega
            · subst k6
              exact (Or.inr (Or.inr (Or.inr (Or.inl (Or.inr (Or.inr (Or.inl (by omega))))))))
          · subst k5
            rcases h6 with hh | hh | hh
            · subst k6
              exfalso
              clear hs hfirst
              simp at hcount <;> omega
            · subst k6
              exact (Or.inr (Or.inr (Or.inr (Or.inl (Or.inr (Or.inr (Or.inr (Or.inl (by omega)))))))))
            · subst k6
              exfalso
              clear hs hfirst
              simp at hcount <;> omega
          · subst k5
            rcases h6 with hh | hh | hh
            · subst k6
              exact (Or.inr (Or.inr (Or.inr (Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (by omega)))))))))
            · subst k6
              exfalso
              clear hs hfirst
              simp at hcount <;> omega
            · subst k6
              exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (Or.inl (Or.inl (by omega))))))))
        · subst k4
          rcases h5 with hh | hh | hh
          · subst k5
            rcases h6 with hh | hh | hh
            · subst k6
              exfalso
              clear hs hfirst
              simp at hcount <;> omega
            · subst k6
              exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (Or.inl (Or.inr (by omega))))))))
            · subst k6
              exfalso
              clear hs hfirst
              simp at hcount <;> omega
          · subst k5
            rcases h6 with hh | hh | hh
            · subst k6
              exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (Or.inr (Or.inl (by omega))))))))
            · subst k6
              exfalso
              clear hs hfirst
              simp at hcount <;> omega
            · subst k6
              exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (Or.inr (Or.inr (Or.inl (by omega)))))))))
          · subst k5
            rcases h6 with hh | hh | hh
            · subst k6
              exfalso
              clear hs hfirst
              simp at hcount <;> omega
            · subst k6
              exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (Or.inr (Or.inr (Or.inr (by omega)))))))))
            · subst k6
              exfalso
              clear hs hfirst
              simp at hcount <;> omega
        · subst k4
          rcases h5 with hh | hh | hh
          · subst k5
            rcases h6 with hh | hh | hh
            · subst k6
              exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (Or.inl (by omega))))))))
            · subst k6
              exfalso
              clear hs hfirst
              simp at hcount <;> omega
            · subst k6
              exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (Or.inr (by omega))))))))
          · subst k5
            rcases h6 with hh | hh | hh
            · subst k6
              exfalso
              clear hs hfirst
              simp at hcount <;> omega
            · subst k6
              exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by omega))))))))
            · subst k6
              exfalso
              clear hs hfirst
              simp at hcount <;> omega
          · subst k5
            rcases h6 with hh | hh | hh
            · subst k6
              exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by omega)))))))))
            · subst k6
              exfalso
              clear hs hfirst
              simp at hcount <;> omega
            · subst k6
              exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (by omega)))))))))
