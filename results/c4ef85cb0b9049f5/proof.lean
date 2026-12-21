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

abbrev RStep := RC × List (Nat × RL) × Nat

def satArr (v : Nat → Bool) (f : Array RC) : Prop :=
  ∀ (i : Nat) (c : RC), f[i]? = some c → satC v c

def unitIdxOK (f : Array RC) (known : RC) (i : Nat) (u : RL) : Bool :=
  match f[i]? with
  | none => false
  | some c => c.all (fun l => decide (l = u ∨ rneg l ∈ known))

def conflictIdxOK (f : Array RC) (known : RC) (i : Nat) : Bool :=
  match f[i]? with
  | none => false
  | some c => c.all (fun l => decide (rneg l ∈ known))

def rupIdxRun (f : Array RC) (known : RC) (steps : List (Nat × RL)) (last : Nat) : Bool :=
  steps.foldr (fun step rec k => unitIdxOK f k step.1 step.2 && rec (step.2::k))
    (fun k => conflictIdxOK f k last) known

def rupIdxCheck (f : Array RC) (s : RStep) : Bool :=
  rupIdxRun f (s.1.map rneg) s.2.1 s.2.2

private theorem rupIdxRun_sound (f : Array RC) (known : RC) (steps : List (Nat × RL))
    (last : Nat) (v : Nat → Bool)
    (hf : satArr v f) (hk : ∀ l ∈ known, holds v l)
    (hc : rupIdxRun f known steps last = true) : False := by
  induction steps generalizing known with
  | nil =>
    simp only [rupIdxRun,List.foldr_nil,conflictIdxOK] at hc
    cases he : f[last]? with
    | none => simp [he] at hc
    | some c =>
      simp only [he,List.all_eq_true,decide_eq_true_eq] at hc
      obtain ⟨l,hl,ht⟩ := hf last c he
      exact rneg_false v l (hk _ (hc l hl)) ht
  | cons step tail ih =>
    rcases step with ⟨i,u⟩
    simp only [rupIdxRun,List.foldr_cons,Bool.and_eq_true] at hc
    have hu0 := hc.1
    unfold unitIdxOK at hu0
    cases he : f[i]? with
    | none => simp [he] at hu0
    | some c =>
      simp only [he,List.all_eq_true,decide_eq_true_eq] at hu0
      obtain ⟨l,hl,ht⟩ := hf i c he
      have hu : holds v u := by
        rcases hu0 l hl with h | h
        · simpa [h] using ht
        · exact False.elim (rneg_false v l (hk _ h) ht)
      apply ih (u::known) ?_ hc.2
      intro x hx
      rcases List.mem_cons.mp hx with he | he
      · simpa [he] using hu
      · exact hk x he

theorem rupIdxCheck_sound (f : Array RC) (s : RStep) (h : rupIdxCheck f s = true) :
    ∀ v : Nat → Bool, satArr v f → satC v s.1 := by
  intro v hf
  by_contra hn
  have hk : ∀ l ∈ s.1.map rneg, holds v l := by
    intro l hl
    obtain ⟨a,ha,he⟩ := List.mem_map.mp hl
    rw [← he]
    exact false_rneg v a (fun ht => hn ⟨a,ha,ht⟩)
  exact rupIdxRun_sound f _ _ _ v hf hk h

private theorem satArr_push (v : Nat → Bool) (f : Array RC) (c : RC)
    (hf : satArr v f) (hc : satC v c) : satArr v (f.push c) := by
  intro i a hi
  rw [Array.getElem?_push] at hi
  split at hi
  · have he : c = a := Option.some.inj hi
    rwa [← he]
  · exact hf _ _ hi

def rupTraceCheck (f : Array RC) (steps : List RStep) : Bool :=
  match steps with
  | [] => false
  | s :: tail =>
    rupIdxCheck f s && (if tail.isEmpty then s.1.isEmpty else rupTraceCheck (f.push s.1) tail)

theorem indexed_rup_trace_sound (f : Array RC) (steps : List RStep)
    (h : rupTraceCheck f steps = true) :
    ¬ ∃ v : Nat → Bool, satArr v f := by
  intro hv
  obtain ⟨v,hv⟩ := hv
  induction steps generalizing f with
  | nil => simp [rupTraceCheck] at h
  | cons s tail ih =>
    simp only [rupTraceCheck,Bool.and_eq_true] at h
    have hs := rupIdxCheck_sound f s h.1 v hv
    cases tail with
    | nil =>
      have he : s.1 = [] := by simpa using h.2
      obtain ⟨l,hl,_⟩ := hs
      simp [he] at hl
    | cons t ts =>
      have hnext : rupTraceCheck (f.push s.1) (t::ts) = true := by
        simpa using h.2
      exact ih (f.push s.1) hnext (satArr_push v f s.1 hv hs)

def rupTraceFold (f : Array RC) (steps : List RStep) : Bool :=
  steps.foldr (fun s rec ff => rupIdxCheck ff s && (s.1.isEmpty || rec (ff.push s.1)))
    (fun _ => false) f

private theorem rupTraceFold_sound (f : Array RC) (steps : List RStep)
    (h : rupTraceFold f steps = true) :
    ¬ ∃ v : Nat → Bool, satArr v f := by
  intro hv
  obtain ⟨v,hv⟩ := hv
  induction steps generalizing f with
  | nil => simp [rupTraceFold] at h
  | cons s tail ih =>
    simp only [rupTraceFold,List.foldr_cons,Bool.and_eq_true,Bool.or_eq_true] at h
    have hs := rupIdxCheck_sound f s h.1 v hv
    rcases h.2 with he | hh
    · have hE : s.1 = [] := by simpa using he
      obtain ⟨l,hl,_⟩ := hs
      simp [hE] at hl
    · exact ih (f.push s.1) hh (satArr_push v f s.1 hv hs)

theorem indexed_rup_trace_sound_expanded
    (f : Array (List (Nat × Bool)))
    (steps : List (List (Nat × Bool) × List (Nat × (Nat × Bool)) × Nat))
    (h : steps.foldr (fun s rec (ff : Array (List (Nat × Bool))) =>
      (s.2.1.foldr (fun step next (known : List (Nat × Bool)) =>
        (match ff[step.1]? with
        | none => false
        | some c => c.all (fun l => decide (l=step.2 ∨ (l.1,!l.2) ∈ known))) && next (step.2::known))
        (fun known => match ff[s.2.2]? with
          | none => false
          | some c => c.all (fun l => decide ((l.1,!l.2) ∈ known)))
        (s.1.map (fun l => (l.1,!l.2)))) && (s.1.isEmpty || rec (ff.push s.1)))
        (fun _ => false) f = true) :
    ¬ ∃ v : Nat → Bool, ∀ (i : Nat) (c : List (Nat × Bool)), f[i]? = some c → ∃ l ∈ c, v l.1 = l.2 := by
  exact rupTraceFold_sound f steps h


abbrev ITrace := RC × List Nat × Nat

def inferIdxUnit (f : Array RC) (known : RC) (i : Nat) : Option RL :=
  match f[i]? with
  | none => none
  | some c => c.find? (fun l => !(decide (rneg l ∈ known)))

def inferIdxRun (f : Array RC) (known : RC) (steps : List Nat) (last : Nat) : Bool :=
  steps.foldr (fun i rec k =>
      match inferIdxUnit f k i with
      | none => false
      | some u => unitIdxOK f k i u && rec (u::k))
    (fun k => conflictIdxOK f k last) known

def inferIdxCheck (f : Array RC) (s : ITrace) : Bool :=
  inferIdxRun f (s.1.map rneg) s.2.1 s.2.2

private theorem inferIdxRun_sound (f : Array RC) (known : RC) (steps : List Nat)
    (last : Nat) (v : Nat → Bool)
    (hf : satArr v f) (hk : ∀ l ∈ known, holds v l)
    (hc : inferIdxRun f known steps last = true) : False := by
  induction steps generalizing known with
  | nil =>
    have hh : rupIdxRun f known [] last = true := by
      simpa [rupIdxRun,inferIdxRun] using hc
    exact rupIdxRun_sound f known [] last v hf hk hh
  | cons i tail ih =>
    simp only [inferIdxRun,List.foldr_cons] at hc
    cases he : inferIdxUnit f known i with
    | none => simp [he] at hc
    | some u =>
      simp only [he,Bool.and_eq_true] at hc
      have hu0 := hc.1
      unfold unitIdxOK at hu0
      cases hi : f[i]? with
      | none => simp [hi] at hu0
      | some c =>
        simp only [hi,List.all_eq_true,decide_eq_true_eq] at hu0
        obtain ⟨l,hl,ht⟩ := hf i c hi
        have hu : holds v u := by
          rcases hu0 l hl with h | h
          · simpa [h] using ht
          · exact False.elim (rneg_false v l (hk _ h) ht)
        apply ih (u::known) ?_ hc.2
        intro x hx
        rcases List.mem_cons.mp hx with h | h
        · simpa [h] using hu
        · exact hk x h

private theorem inferIdxCheck_sound (f : Array RC) (s : ITrace) (h : inferIdxCheck f s = true) :
    ∀ v : Nat → Bool, satArr v f → satC v s.1 := by
  intro v hf
  by_contra hn
  have hk : ∀ l ∈ s.1.map rneg, holds v l := by
    intro l hl
    obtain ⟨a,ha,he⟩ := List.mem_map.mp hl
    rw [← he]
    exact false_rneg v a (fun ht => hn ⟨a,ha,ht⟩)
  exact inferIdxRun_sound f _ _ _ v hf hk h

def inferTraceFold (f : Array RC) (steps : List ITrace) : Bool :=
  steps.foldr (fun s rec ff => inferIdxCheck ff s && (s.1.isEmpty || rec (ff.push s.1)))
    (fun _ => false) f

private theorem inferTraceFold_sound (f : Array RC) (steps : List ITrace)
    (h : inferTraceFold f steps = true) :
    ¬ ∃ v : Nat → Bool, satArr v f := by
  intro hv
  obtain ⟨v,hv⟩ := hv
  induction steps generalizing f with
  | nil => simp [inferTraceFold] at h
  | cons s tail ih =>
    simp only [inferTraceFold,List.foldr_cons,Bool.and_eq_true,Bool.or_eq_true] at h
    have hs := inferIdxCheck_sound f s h.1 v hv
    rcases h.2 with he | hh
    · have hE : s.1 = [] := by simpa using he
      obtain ⟨l,hl,_⟩ := hs
      simp [hE] at hl
    · exact ih (f.push s.1) hh (satArr_push v f s.1 hv hs)

theorem index_only_rup_trace_sound
 (f : Array (List (Nat × Bool))) (steps : List (List (Nat × Bool) × List Nat × Nat))
 (h : steps.foldr (fun s rec (ff : Array (List (Nat × Bool))) =>
   (s.2.1.foldr (fun (i : Nat) next (known : List (Nat × Bool)) =>
     match (match ff[i]? with
       | none => none
       | some c => c.find? (fun l => !(decide ((l.1,!l.2) ∈ known)))) with
     | none => false
     | some u =>
       (match ff[i]? with
         | none => false
         | some c => c.all (fun l => decide (l=u ∨ (l.1,!l.2) ∈ known))) && next (u::known))
    (fun known => match ff[s.2.2]? with
          | none => false
          | some c => c.all (fun l => decide ((l.1,!l.2) ∈ known)))
    (s.1.map (fun l => (l.1,!l.2)))) &&
    (s.1.isEmpty || rec (ff.push s.1)))
    (fun _ => false) f = true) :
 ¬ ∃ v : Nat → Bool, ∀ (i : Nat) (c : List (Nat × Bool)), f[i]? = some c → ∃ l ∈ c, v l.1 = l.2 := by
  exact inferTraceFold_sound f steps h
