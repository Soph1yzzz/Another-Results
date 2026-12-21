import Mathlib.Data.List.Basic
import Mathlib.Tactic

abbrev RL := Nat × Bool
abbrev RC := List RL
abbrev RF := List RC

def rneg (l : RL) : RL := (l.1, !l.2)
def holds (v : Nat → Bool) (l : RL) : Prop := v l.1 = l.2
def satC (v : Nat → Bool) (c : RC) : Prop := ∃ l ∈ c, holds v l
def satF (v : Nat → Bool) (f : RF) : Prop := ∀ c ∈ f, satC v c

def unitOK (f : RF) (known c : RC) (u : RL) : Bool :=
  decide (c ∈ f) && c.all (fun l => decide (l = u ∨ rneg l ∈ known))

def conflictOK (f : RF) (known c : RC) : Bool :=
  decide (c ∈ f) && c.all (fun l => decide (rneg l ∈ known))

def rupRun (f : RF) (known : RC) (steps : List (RC × RL)) (last : RC) : Bool :=
  steps.foldr (fun step rec k => unitOK f k step.1 step.2 && rec (step.2::k))
    (fun k => conflictOK f k last) known

def rupCheck (f : RF) (target : RC) (steps : List (RC × RL)) (last : RC) : Bool :=
  rupRun f (target.map rneg) steps last

private theorem rneg_false (v : Nat → Bool) (l : RL) :
    holds v (rneg l) → ¬ holds v l := by
  rcases l with ⟨n,b⟩
  cases b <;> simp [holds,rneg]

private theorem false_rneg (v : Nat → Bool) (l : RL) :
    ¬ holds v l → holds v (rneg l) := by
  rcases l with ⟨n,b⟩
  cases b <;> cases h : v n <;> simp [holds,rneg,h]

private theorem rupRun_sound (f : RF) (known : RC) (steps : List (RC × RL))
    (last : RC) (v : Nat → Bool)
    (hf : satF v f) (hk : ∀ l ∈ known, holds v l)
    (hc : rupRun f known steps last = true) : False := by
  induction steps generalizing known with
  | nil =>
    simp only [rupRun,List.foldr_nil,conflictOK,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true] at hc
    obtain ⟨l,hl,ht⟩ := hf last hc.1
    exact rneg_false v l (hk _ (hc.2 l hl)) ht
  | cons step tail ih =>
    rcases step with ⟨c,u⟩
    simp only [rupRun,List.foldr_cons,Bool.and_eq_true] at hc
    have hu0 := hc.1
    simp only [unitOK,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true] at hu0
    obtain ⟨l,hl,ht⟩ := hf c hu0.1
    have hu : holds v u := by
      rcases hu0.2 l hl with h | h
      · simpa [h] using ht
      · exact False.elim (rneg_false v l (hk _ h) ht)
    apply ih (u::known) ?_ hc.2
    intro x hx
    rcases List.mem_cons.mp hx with he | he
    · simpa [he] using hu
    · exact hk x he

theorem boolean_rup_sound (f : RF) (target : RC) (steps : List (RC × RL))
    (last : RC) (h : rupCheck f target steps last = true) :
    ∀ v : Nat → Bool, satF v f → satC v target := by
  intro v hf
  by_contra hn
  have hk : ∀ l ∈ target.map rneg, holds v l := by
    intro l hl
    obtain ⟨a,ha,he⟩ := List.mem_map.mp hl
    rw [← he]
    exact false_rneg v a (fun ht => hn ⟨a,ha,ht⟩)
  exact rupRun_sound f _ steps last v hf hk h
