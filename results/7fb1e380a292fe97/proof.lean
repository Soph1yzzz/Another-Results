import Mathlib.Data.Nat.Bitwise
import Mathlib.Data.List.Basic

namespace OddBadMasks

theorem andFoldTrue (xs : List ℕ) (initial i : ℕ)
    (h : (xs.foldl (fun a b => a &&& b) initial).testBit i = true) :
    initial.testBit i = true ∧ ∀ x ∈ xs, x.testBit i = true := by
  induction xs generalizing initial with
  | nil =>
    exact ⟨h, by simp⟩
  | cons a xs ih =>
    change (xs.foldl (fun a b => a &&& b) (initial &&& a)).testBit i = true at h
    obtain ⟨hh, ht⟩ := ih (initial &&& a) h
    rw [Nat.testBit_and] at hh
    have ha : initial.testBit i = true ∧ a.testBit i = true :=
      by
        cases hi : initial.testBit i <;> cases hj : a.testBit i <;> simp_all
    refine ⟨ha.1, ?_⟩
    intro x hx
    rcases List.mem_cons.mp hx with e | e
    · subst x
      exact ha.2
    · exact ht x e

theorem oneStepFalse (req i : ℕ) (children : List ℕ)
    (h : req.testBit i = true → ∃ x ∈ children, x.testBit i = false) :
    (children.foldl (fun a b => a &&& b) req).testBit i = false := by
  cases e : (children.foldl (fun a b => a &&& b) req).testBit i with
  | false => rfl
  | true =>
    obtain ⟨hr, hchildren⟩ := andFoldTrue children req i e
    obtain ⟨x, hx, hfalse⟩ := h hr
    rw [hchildren x hx] at hfalse
    contradiction

theorem foldBadFalse (localBad i : ℕ) (steps : List (ℕ × List ℕ))
    (hl : localBad.testBit i = false)
    (hs : ∀ s ∈ steps, s.1.testBit i = true → ∃ x ∈ s.2, x.testBit i = false) :
    (steps.foldl (fun a s => a ||| s.2.foldl (fun b c => b &&& c) s.1) localBad).testBit i = false := by
  induction steps generalizing localBad with
  | nil => exact hl
  | cons a xs ih =>
    change (xs.foldl (fun a s => a ||| s.2.foldl (fun b c => b &&& c) s.1)
      (localBad ||| a.2.foldl (fun b c => b &&& c) a.1)).testBit i = false
    apply ih
    · rw [Nat.testBit_or, hl, oneStepFalse a.1 i a.2 (hs a List.mem_cons_self)]
      rfl
    · intro s h
      exact hs s (List.mem_cons_of_mem _ h)

end OddBadMasks

theorem oddBadMaskCover (localBad full i : ℕ) (steps : List (ℕ × List ℕ))
    (hl : localBad.testBit i = false)
    (hs : ∀ s ∈ steps, s.1.testBit i = true → ∃ x ∈ s.2, x.testBit i = false)
    (hfull : full.testBit i = true)
    (hcheck : steps.foldl (fun a s => a ||| s.2.foldl (fun b c => b &&& c) s.1) localBad = full) : False := by
  have h := OddBadMasks.foldBadFalse localBad i steps hl hs
  rw [hcheck, hfull] at h
  contradiction
