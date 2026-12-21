import Mathlib.Data.Finset.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Tactic

namespace Odd15DagBitmaskBridge

/-!
# Multi-State Topological Odd15 DAG Soundness & Exact `Nat` Bitmask Bridge

This file formalizes three composable pure-kernel pillars bridging finite `Finset (Fin n)`
exclusion/transition systems (such as the multi-state Odd15 elimination DAG for Erdős Problem #963)
to fast, kernel-checkable `Nat` bitmask decision-tree certificates:

1. **Abstract Bottom-Up Topological Multi-State DAG Elimination Soundness**:
   Any finite list of states `(s, clauses)` ordered bottom-up so that every child-transition
   clause `(some (c, f), P)` points strictly to an earlier state `c`, and where every domain
   configuration is covered by a semantically sound local-exclusion or child-transition clause,
   eliminates all surviving configurations at every state in the DAG.
2. **Exact `Nat` Bitmask <-> `Finset (Fin n)` Bijection & Clause/Transition Equivalence**:
   Proves that `finsetOfMask` and `maskOfFinset` form an exact bijection between `Finset (Fin n)`
   and `n`-bounded `Nat` bitmasks, and that bitwise `&&&`, `|||`, and `m &&& (m ^^^ kill)`
   exactly decide subset (`req ⊆ M`), disjointness (`Disjoint forbid M`), union (`M ∪ add`),
   and set difference (`M \ kill`).
3. **Scalable `O(leaves)` Branching Decision-Tree Bitmask DAG Replay Engine & Per-State Partial Bad-Mask Soundness**:
   Provides a computable `Bool` verifier `checkBitTreeDag` that checks structural bit-split
   coverage, mask boundedness, and strict topological acyclicity in `O(leaves)` time
   (independent of `2^n`), proves `checkBitTreeDag_sound`, and proves
   `bitmask_partial_bad_dag_sound` for context-sensitive per-state partial `Bad` mask DAGs
   where intermediate nodes need not close all masks.
-/

/-! ## Section 1: Abstract Bottom-Up Topological Multi-State DAG Soundness -/

/-- Bottom-up topological elimination soundness for an arbitrary multi-state finite DAG.
Each node `(s, clauses)` has clauses of the form `(none, P)` (local exclusion) or
`(some (c, f), P)` (transition to an earlier node `c` in `nodes` via `f`). -/
theorem topological_dag_elimination_sound
    {σ α : Type*}
    (Actual : σ → α → Prop)
    (Domain : σ → α → Prop)
    (nodes : List (σ × List (Option (σ × (α → α)) × (α → Prop))))
    (hsound : ∀ p ∈ nodes, ∀ cl ∈ p.2,
      match cl.1 with
      | none => ∀ m, Domain p.1 m → Actual p.1 m → ¬ cl.2 m
      | some (c, f) =>
          ∀ m, Domain p.1 m → Actual p.1 m → cl.2 m → Domain c (f m) ∧ Actual c (f m))
    (htopo : ∀ (pre : List (σ × List (Option (σ × (α → α)) × (α → Prop))))
        (node : σ × List (Option (σ × (α → α)) × (α → Prop)))
        (post : List (σ × List (Option (σ × (α → α)) × (α → Prop)))),
      nodes = pre ++ node :: post →
      ∀ cl ∈ node.2, ∀ c f, cl.1 = some (c, f) → c ∈ pre.map Prod.fst)
    (hcover : ∀ p ∈ nodes, ∀ m, Domain p.1 m → ∃ cl ∈ p.2, cl.2 m) :
    ∀ p ∈ nodes, ∀ m, Domain p.1 m → ¬ Actual p.1 m := by
  induction nodes using List.reverseRecOn with
  | nil =>
    intro p hp
    cases hp
  | append_singleton pre node ih =>
    have hsound_pre : ∀ p ∈ pre, ∀ cl ∈ p.2,
        match cl.1 with
        | none => ∀ m, Domain p.1 m → Actual p.1 m → ¬ cl.2 m
        | some (c, f) =>
            ∀ m, Domain p.1 m → Actual p.1 m → cl.2 m → Domain c (f m) ∧ Actual c (f m) := by
      intro p hp cl hcl
      exact hsound p (List.mem_append_left [node] hp) cl hcl
    have htopo_pre : ∀ (pre1 : List (σ × List (Option (σ × (α → α)) × (α → Prop))))
        (nd : σ × List (Option (σ × (α → α)) × (α → Prop)))
        (post1 : List (σ × List (Option (σ × (α → α)) × (α → Prop)))),
        pre = pre1 ++ nd :: post1 →
        ∀ cl ∈ nd.2, ∀ c f, cl.1 = some (c, f) → c ∈ pre1.map Prod.fst := by
      intro pre1 nd post1 hpre cl hcl c f hcf
      have hfull : pre ++ [node] = pre1 ++ nd :: (post1 ++ [node]) := by
        rw [hpre]
        simp [List.append_assoc]
      exact htopo pre1 nd (post1 ++ [node]) hfull cl hcl c f hcf
    have hcover_pre : ∀ p ∈ pre, ∀ m, Domain p.1 m → ∃ cl ∈ p.2, cl.2 m := by
      intro p hp m hm
      exact hcover p (List.mem_append_left [node] hp) m hm
    have hpre_closed := ih hsound_pre htopo_pre hcover_pre
    intro p hp m hdom hact
    rcases List.mem_append.mp hp with hp_pre | hp_node
    · exact hpre_closed p hp_pre m hdom hact
    · have hp_eq : p = node := List.mem_singleton.mp hp_node
      rw [hp_eq] at hdom hact
      have hnode_mem : node ∈ pre ++ [node] := List.mem_append_right pre (List.mem_singleton_self node)
      rcases hcover node hnode_mem m hdom with ⟨cl, hcl_mem, hcl_sat⟩
      have hcl_sound := hsound node hnode_mem cl hcl_mem
      cases hcl1 : cl.1 with
      | none =>
        rw [hcl1] at hcl_sound
        exact hcl_sound m hdom hact hcl_sat
      | some cf =>
        rcases cf with ⟨c, f⟩
        rw [hcl1] at hcl_sound
        rcases hcl_sound m hdom hact hcl_sat with ⟨hdom_c, hact_c⟩
        have hc_mem : c ∈ pre.map Prod.fst :=
          htopo pre node [] rfl cl hcl_mem c f hcl1
        rcases List.mem_map.mp hc_mem with ⟨q, hq_pre, hq_eq⟩
        rw [← hq_eq] at hdom_c hact_c
        exact hpre_closed q hq_pre (f m) hdom_c hact_c

/-! ## Section 2: Exact `Nat` Bitmask <-> `Finset (Fin n)` Bijection & Operations -/

/-- Decode a `Nat` bitmask into a subset of `Fin n`. -/
def finsetOfMask (n : Nat) (m : Nat) : Finset (Fin n) :=
  Finset.univ.filter (fun i : Fin n => m.testBit i.val = true)

private lemma mem_finsetOfMask (n m : Nat) (i : Fin n) :
    i ∈ finsetOfMask n m ↔ m.testBit i.val = true := by
  simp [finsetOfMask]

/-- Recursive helper encoding a `Finset (Fin n)` into a `Nat` bitmask using bitwise OR. -/
def maskOfFinsetAux (n : Nat) (S : Finset (Fin n)) : Nat → Nat
  | 0 => 0
  | k + 1 =>
    if h : k < n then
      if (⟨k, h⟩ : Fin n) ∈ S then maskOfFinsetAux n S k ||| (2 ^ k)
      else maskOfFinsetAux n S k
    else maskOfFinsetAux n S k

/-- Encode a `Finset (Fin n)` as an `n`-bounded `Nat` bitmask. -/
def maskOfFinset (n : Nat) (S : Finset (Fin n)) : Nat :=
  maskOfFinsetAux n S n

private lemma testBit_eq_false_of_lt_two_pow {m j : Nat} (h : m < 2 ^ j) :
    m.testBit j = false := by
  simp [Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.div_eq_of_lt h]

/-- Any `m < 2 ^ n` has all bits at index `j ≥ n` equal to `false`. -/
theorem testBit_eq_false_of_lt_two_pow_ge {n m j : Nat} (hm : m < 2 ^ n) (hj : n ≤ j) :
    m.testBit j = false := by
  have hpow : 2 ^ n ≤ 2 ^ j := Nat.pow_le_pow_right (by omega) hj
  exact testBit_eq_false_of_lt_two_pow (Nat.lt_of_lt_of_le hm hpow)

private lemma testBit_maskOfFinsetAux (n : Nat) (S : Finset (Fin n)) (k j : Nat) :
    (maskOfFinsetAux n S k).testBit j =
      if h : j < k ∧ j < n then decide ((⟨j, h.2⟩ : Fin n) ∈ S) else false := by
  induction k with
  | zero =>
    simp [maskOfFinsetAux]
  | succ k ih =>
    by_cases hkn : k < n
    · by_cases hmem : (⟨k, hkn⟩ : Fin n) ∈ S
      · have hstep : maskOfFinsetAux n S (k + 1) = maskOfFinsetAux n S k ||| 2 ^ k := by
          simp [maskOfFinsetAux, hkn, hmem]
        rw [hstep, Nat.testBit_or, ih, Nat.testBit_two_pow]
        by_cases hkj : k = j
        · subst hkj
          have h2 : k < k + 1 ∧ k < n := ⟨Nat.lt_succ_self k, hkn⟩
          simp [h2, hmem]
        · by_cases h1 : j < k ∧ j < n
          · have h2 : j < k + 1 ∧ j < n := ⟨by omega, h1.2⟩
            simp [h1, h2, hkj]
          · have h2 : ¬ (j < k + 1 ∧ j < n) := fun ⟨hjk1, hjn⟩ => h1 ⟨by omega, hjn⟩
            rw [dif_neg h1, dif_neg h2]; simp [hkj]
      · have hstep : maskOfFinsetAux n S (k + 1) = maskOfFinsetAux n S k := by
          simp [maskOfFinsetAux, hkn, hmem]
        rw [hstep, ih]
        by_cases hkj : j = k
        · subst hkj
          have h1 : ¬ (j < j ∧ j < n) := fun h => Nat.lt_irrefl j h.1
          have h2 : j < j + 1 ∧ j < n := ⟨Nat.lt_succ_self j, hkn⟩
          rw [dif_neg h1, dif_pos h2]; simp [hmem]
        · by_cases h1 : j < k ∧ j < n
          · have h2 : j < k + 1 ∧ j < n := ⟨by omega, h1.2⟩
            simp [h1, h2]
          · have h2 : ¬ (j < k + 1 ∧ j < n) := fun ⟨hjk1, hjn⟩ => h1 ⟨by omega, hjn⟩
            rw [dif_neg h1, dif_neg h2]
    · have hstep : maskOfFinsetAux n S (k + 1) = maskOfFinsetAux n S k := by
        simp [maskOfFinsetAux, hkn]
      rw [hstep, ih]
      by_cases h1 : j < k ∧ j < n
      · have h2 : j < k + 1 ∧ j < n := ⟨by omega, h1.2⟩
        simp [h1, h2]
      · have h2 : ¬ (j < k + 1 ∧ j < n) := fun ⟨hjk1, hjn⟩ => h1 ⟨by omega, hjn⟩
        rw [dif_neg h1, dif_neg h2]

theorem testBit_maskOfFinset (n : Nat) (S : Finset (Fin n)) (j : Nat) :
    (maskOfFinset n S).testBit j =
      if h : j < n then decide ((⟨j, h⟩ : Fin n) ∈ S) else false := by
  rw [maskOfFinset, testBit_maskOfFinsetAux]
  by_cases h : j < n
  · simp [h]
  · simp [h]

theorem finsetOfMask_maskOfFinset (n : Nat) (S : Finset (Fin n)) :
    finsetOfMask n (maskOfFinset n S) = S := by
  ext i
  rw [mem_finsetOfMask, testBit_maskOfFinset]
  simp [i.isLt]

theorem maskOfFinset_finsetOfMask (n m : Nat) (hbound : ∀ j, n ≤ j → m.testBit j = false) :
    maskOfFinset n (finsetOfMask n m) = m := by
  apply Nat.eq_of_testBit_eq
  intro j
  rw [testBit_maskOfFinset]
  by_cases hjn : j < n
  · simp [hjn, mem_finsetOfMask]
  · have hge : n ≤ j := by omega
    simp [hjn, hbound j hge]

theorem and_eq_iff_subset (n m req : Nat) (hreq : ∀ j, n ≤ j → req.testBit j = false) :
    (m &&& req) = req ↔ finsetOfMask n req ⊆ finsetOfMask n m := by
  constructor
  · intro h i hi
    rw [mem_finsetOfMask] at hi ⊢
    have htb := congrArg (fun x => x.testBit i.val) h
    rw [Nat.testBit_and, hi, Bool.and_true] at htb
    exact htb
  · intro hsub
    apply Nat.eq_of_testBit_eq
    intro j
    rw [Nat.testBit_and]
    by_cases hjn : j < n
    · cases hr : req.testBit j
      · simp
      · have hi : (⟨j, hjn⟩ : Fin n) ∈ finsetOfMask n req := by
          rw [mem_finsetOfMask]
          exact hr
        have hm := hsub hi
        rw [mem_finsetOfMask] at hm
        simp [hm]
    · have hr := hreq j (by omega)
      simp [hr]

theorem and_eq_zero_iff_disjoint (n m forbid : Nat)
    (hforb : ∀ j, n ≤ j → forbid.testBit j = false) :
    (m &&& forbid) = 0 ↔ Disjoint (finsetOfMask n forbid) (finsetOfMask n m) := by
  constructor
  · intro h
    rw [Finset.disjoint_left]
    intro i hif him
    rw [mem_finsetOfMask] at hif him
    have htb := congrArg (fun x => x.testBit i.val) h
    rw [Nat.testBit_and, Nat.zero_testBit, him, hif] at htb
    cases htb
  · intro hdisj
    apply Nat.eq_of_testBit_eq
    intro j
    rw [Nat.testBit_and, Nat.zero_testBit]
    by_cases hjn : j < n
    · cases hf : forbid.testBit j
      · simp
      · cases hm : m.testBit j
        · simp
        · exfalso
          have hif : (⟨j, hjn⟩ : Fin n) ∈ finsetOfMask n forbid := by
            rw [mem_finsetOfMask]; exact hf
          have him : (⟨j, hjn⟩ : Fin n) ∈ finsetOfMask n m := by
            rw [mem_finsetOfMask]; exact hm
          exact Finset.disjoint_left.mp hdisj hif him
    · have hf := hforb j (by omega)
      simp [hf]

theorem finsetOfMask_sdiff (n m kill : Nat) :
    finsetOfMask n (m &&& (m ^^^ kill)) = finsetOfMask n m \ finsetOfMask n kill := by
  ext i
  simp only [finsetOfMask, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_sdiff,
    Nat.testBit_and, Nat.testBit_xor]
  cases m.testBit i.val <;> cases kill.testBit i.val <;> simp

theorem finsetOfMask_union (n m add : Nat) :
    finsetOfMask n (m ||| add) = finsetOfMask n m ∪ finsetOfMask n add := by
  ext i
  simp only [finsetOfMask, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union,
    Nat.testBit_or]
  cases m.testBit i.val <;> cases add.testBit i.val <;> simp

/-! ## Section 3: Scalable `O(leaves)` Branching Decision-Tree Bitmask DAG Verifier -/

/-- A branching bit-decision tree for one node of a multi-state bitmask elimination DAG.
Each leaf either asserts a local exclusion (`childIdx = none`) or transitions to a strictly
earlier node (`childIdx = some c`) by deleting `kill` bits from the surviving mask. -/
inductive BitTree where
  | leaf (req forbid kill : Nat) (childIdx : Option Nat)
  | split (bit : Nat) (ifPresent ifAbsent : BitTree)

/-- Total index lookup on a list without version-sensitive `List` indexing APIs. -/
def listAt {α : Type*} : List α → Nat → Option α
  | [], _ => none
  | a :: _, 0 => some a
  | _ :: rest, k + 1 => listAt rest k

/-- Computable `O(leaves)` checker verifying that every path in a `BitTree` at node `idx`
forces the leaf's `(req, forbid)` masks, keeps all masks `< 2^n`, and only references
strictly earlier nodes `c < idx`. -/
def checkBitTree (n idx knownPresent knownAbsent : Nat) : BitTree → Bool
  | .leaf req forbid kill childIdx =>
      decide (req < 2 ^ n) &&
      decide (forbid < 2 ^ n) &&
      decide (kill < 2 ^ n) &&
      ((knownPresent &&& req) == req) &&
      ((knownAbsent &&& forbid) == forbid) &&
      match childIdx with
      | none => true
      | some c => decide (c < idx)
  | .split bit ifPresent ifAbsent =>
      decide (bit < n) &&
      checkBitTree n idx (knownPresent ||| (2 ^ bit)) knownAbsent ifPresent &&
      checkBitTree n idx knownPresent (knownAbsent ||| (2 ^ bit)) ifAbsent

def checkBitTreeDagAux (n : Nat) : Nat → List BitTree → Bool
  | _, [] => true
  | idx, t :: rest => checkBitTree n idx 0 0 t && checkBitTreeDagAux n (idx + 1) rest

/-- Computable verifier for an entire bottom-up topological list of `BitTree` DAG nodes. -/
def checkBitTreeDag (n : Nat) (nodes : List BitTree) : Bool :=
  checkBitTreeDagAux n 0 nodes

/-- Semantic soundness of all leaves of a `BitTree` at node `idx` with respect to `Actual`. -/
def BitTreeSound (n : Nat) (Actual : Nat → Finset (Fin n) → Prop) (idx : Nat) : BitTree → Prop
  | .leaf req forbid _ none =>
      ∀ M : Finset (Fin n), Actual idx M →
        finsetOfMask n req ⊆ M → Disjoint (finsetOfMask n forbid) M → False
  | .leaf req forbid kill (some c) =>
      ∀ M : Finset (Fin n), Actual idx M →
        finsetOfMask n req ⊆ M → Disjoint (finsetOfMask n forbid) M →
        Actual c (M \ finsetOfMask n kill)
  | .split _ ifPresent ifAbsent =>
      BitTreeSound n Actual idx ifPresent ∧ BitTreeSound n Actual idx ifAbsent

private lemma and_eq_trans {m kp req : Nat}
    (h1 : (m &&& kp) = kp) (h2 : (kp &&& req) = req) : (m &&& req) = req := by
  apply Nat.eq_of_testBit_eq
  intro j
  rw [Nat.testBit_and]
  have h1j := congrArg (fun x => x.testBit j) h1
  have h2j := congrArg (fun x => x.testBit j) h2
  rw [Nat.testBit_and] at h1j h2j
  cases hr : req.testBit j
  · simp
  · rw [hr, Bool.and_true] at h2j
    rw [h2j, Bool.and_true] at h1j
    simp [h1j]

private lemma and_eq_zero_of_subset {m ka forbid : Nat}
    (h1 : (m &&& ka) = 0) (h2 : (ka &&& forbid) = forbid) : (m &&& forbid) = 0 := by
  apply Nat.eq_of_testBit_eq
  intro j
  rw [Nat.testBit_and, Nat.zero_testBit]
  have h1j := congrArg (fun x => x.testBit j) h1
  have h2j := congrArg (fun x => x.testBit j) h2
  rw [Nat.testBit_and, Nat.zero_testBit] at h1j
  rw [Nat.testBit_and] at h2j
  cases hf : forbid.testBit j
  · simp
  · rw [hf, Bool.and_true] at h2j
    rw [h2j, Bool.and_true] at h1j
    simp [h1j]

private lemma and_or_two_pow_eq {m kp bit : Nat}
    (hkp : (m &&& kp) = kp) (hb : m.testBit bit = true) :
    (m &&& (kp ||| 2 ^ bit)) = (kp ||| 2 ^ bit) := by
  apply Nat.eq_of_testBit_eq
  intro j
  rw [Nat.testBit_and, Nat.testBit_or, Nat.testBit_two_pow]
  have hkpj := congrArg (fun x => x.testBit j) hkp
  rw [Nat.testBit_and] at hkpj
  by_cases hbj : bit = j
  · subst hbj
    simp [hb]
  · simp [hbj, hkpj]

private lemma and_or_two_pow_eq_zero {m ka bit : Nat}
    (hka : (m &&& ka) = 0) (hb : m.testBit bit = false) :
    (m &&& (ka ||| 2 ^ bit)) = 0 := by
  apply Nat.eq_of_testBit_eq
  intro j
  rw [Nat.testBit_and, Nat.testBit_or, Nat.testBit_two_pow, Nat.zero_testBit]
  have hkaj := congrArg (fun x => x.testBit j) hka
  rw [Nat.testBit_and, Nat.zero_testBit] at hkaj
  by_cases hbj : bit = j
  · subst hbj
    simp [hb]
  · simp [hbj, hkaj]

private lemma checkBitTree_elim
    (n idx : Nat) (Actual : Nat → Finset (Fin n) → Prop)
    (hclosed : ∀ c < idx, ∀ M : Finset (Fin n), ¬ Actual c M) :
    ∀ (t : BitTree) (kp ka : Nat),
      checkBitTree n idx kp ka t = true →
      BitTreeSound n Actual idx t →
      ∀ m : Nat, (m &&& kp) = kp → (m &&& ka) = 0 →
      ¬ Actual idx (finsetOfMask n m) := by
  intro t
  induction t with
  | leaf req forbid kill childIdx =>
    intro kp ka hchk hsound m hkp hka hact
    simp only [checkBitTree, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, and_assoc] at hchk
    rcases hchk with ⟨hreq_lt, hforb_lt, _hkill_lt, hkpr, hkaf, hchild⟩
    have hreq_b : ∀ j, n ≤ j → req.testBit j = false :=
      fun j hj => testBit_eq_false_of_lt_two_pow_ge hreq_lt hj
    have hforb_b : ∀ j, n ≤ j → forbid.testBit j = false :=
      fun j hj => testBit_eq_false_of_lt_two_pow_ge hforb_lt hj
    have hsub : finsetOfMask n req ⊆ finsetOfMask n m :=
      (and_eq_iff_subset n m req hreq_b).mp (and_eq_trans hkp hkpr)
    have hdisj : Disjoint (finsetOfMask n forbid) (finsetOfMask n m) :=
      (and_eq_zero_iff_disjoint n m forbid hforb_b).mp (and_eq_zero_of_subset hka hkaf)
    cases childIdx with
    | none =>
      exact hsound (finsetOfMask n m) hact hsub hdisj
    | some c =>
      simp only [decide_eq_true_eq] at hchild
      have hact_c : Actual c (finsetOfMask n m \ finsetOfMask n kill) :=
        hsound (finsetOfMask n m) hact hsub hdisj
      exact hclosed c hchild (finsetOfMask n m \ finsetOfMask n kill) hact_c
  | split bit ifPresent ifAbsent ihP ihA =>
    intro kp ka hchk hsound m hkp hka hact
    simp only [checkBitTree, Bool.and_eq_true, decide_eq_true_eq, and_assoc] at hchk
    rcases hchk with ⟨_hbit_lt, hchkP, hchkA⟩
    rcases hsound with ⟨hsP, hsA⟩
    cases hb : m.testBit bit with
    | true =>
      exact ihP (kp ||| 2 ^ bit) ka hchkP hsP m (and_or_two_pow_eq hkp hb) hka hact
    | false =>
      exact ihA kp (ka ||| 2 ^ bit) hchkA hsA m hkp (and_or_two_pow_eq_zero hka hb) hact

private lemma checkBitTreeDagAux_at (n : Nat) :
    ∀ (base : Nat) (L : List BitTree) (k : Nat) (t : BitTree),
      checkBitTreeDagAux n base L = true →
      listAt L k = some t →
      checkBitTree n (base + k) 0 0 t = true
  | _, [], _, _, _, h => by simp [listAt] at h
  | base, a :: rest, 0, t, hchk, hat => by
    simp only [listAt, Option.some.injEq] at hat
    subst hat
    simp only [checkBitTreeDagAux, Bool.and_eq_true] at hchk
    simpa using hchk.1
  | base, a :: rest, k + 1, t, hchk, hat => by
    simp only [listAt] at hat
    simp only [checkBitTreeDagAux, Bool.and_eq_true] at hchk
    have ih := checkBitTreeDagAux_at n (base + 1) rest k t hchk.2 hat
    have hidx : base + 1 + k = base + (k + 1) := by omega
    rw [hidx] at ih
    exact ih

private lemma listAt_isSome_of_lt {α : Type*} :
    ∀ (L : List α) (idx : Nat), idx < L.length → ∃ t, listAt L idx = some t
  | [], _, h => by simp at h
  | a :: _, 0, _ => ⟨a, rfl⟩
  | _ :: rest, k + 1, h => by
    have hk : k < rest.length := by simp at h; omega
    exact listAt_isSome_of_lt rest k hk

/-- Master soundness theorem for the computable `BitTree` DAG verifier:
if `checkBitTreeDag n nodes = true` and every node's `BitTree` is semantically sound for `Actual`,
then NO node `idx < nodes.length` admits any surviving `M : Finset (Fin n)`. -/
theorem checkBitTreeDag_sound
    (n : Nat) (Actual : Nat → Finset (Fin n) → Prop) (nodes : List BitTree)
    (hchk : checkBitTreeDag n nodes = true)
    (hsound : ∀ idx t, listAt nodes idx = some t → BitTreeSound n Actual idx t) :
    ∀ idx, idx < nodes.length → ∀ M : Finset (Fin n), ¬ Actual idx M := by
  intro idx
  induction idx using Nat.strong_induction_on with
  | ind idx ih =>
    intro hlt M
    rcases listAt_isSome_of_lt nodes idx hlt with ⟨t, ht⟩
    have hchk_t : checkBitTree n idx 0 0 t = true := by
      have h0 := checkBitTreeDagAux_at n 0 nodes idx t hchk ht
      simpa using h0
    have hs_t : BitTreeSound n Actual idx t := hsound idx t ht
    have hclosed : ∀ c < idx, ∀ M' : Finset (Fin n), ¬ Actual c M' :=
      fun c hc => ih c hc (Nat.lt_trans hc hlt)
    have hzero : (maskOfFinset n M &&& 0) = 0 := by simp
    have helim := checkBitTree_elim n idx Actual hclosed t 0 0 hchk_t hs_t
      (maskOfFinset n M) hzero hzero
    rw [finsetOfMask_maskOfFinset] at helim
    exact helim

/-! ## Section 4: Concrete Kernel-Checked 3-State Multi-Node DAG Witness (`n = 5`) -/

/-- A concrete 3-node DAG on `Fin 5` (`n = 5`):
- Node 0: closes via bit-0 split (local exclusions `req={0}` and `forbid={0}`).
- Node 1: splits on bit 1; if bit 1 is present, kills bit 1 and transitions to Node 0;
  if bit 1 is absent, closes via local exclusion `forbid={1}`.
- Node 2 (root): splits on bit 2; if bit 2 is present, transitions to Node 1 (killing bit 2);
  if bit 2 is absent, transitions to Node 0 (killing nothing). -/
def demoDagNodes : List BitTree :=
  [ .split 0 (.leaf 1 0 0 none) (.leaf 0 1 0 none),
    .split 1 (.leaf 2 0 2 (some 0)) (.leaf 0 2 0 none),
    .split 2 (.leaf 4 0 4 (some 1)) (.leaf 0 4 0 (some 0)) ]

theorem demoDagNodes_verified : checkBitTreeDag 5 demoDagNodes = true := rfl

/-! ## Section 5: Partial-Bad-Mask Bitmask DAG Soundness & Bundled Master Theorem -/

private lemma maskOfFinsetAux_lt_two_pow (n : Nat) (S : Finset (Fin n)) (k : Nat) :
    maskOfFinsetAux n S k < 2 ^ k := by
  induction k with
  | zero =>
    simp [maskOfFinsetAux]
  | succ k ih =>
    by_cases hkn : k < n
    · by_cases hmem : (⟨k, hkn⟩ : Fin n) ∈ S
      · have hstep : maskOfFinsetAux n S (k + 1) = maskOfFinsetAux n S k ||| 2 ^ k := by
          simp [maskOfFinsetAux, hkn, hmem]
        rw [hstep]
        have h1 : maskOfFinsetAux n S k < 2 ^ (k + 1) :=
          Nat.lt_of_lt_of_le ih (Nat.pow_le_pow_right (by omega) (Nat.le_succ k))
        have h2 : 2 ^ k < 2 ^ (k + 1) := Nat.pow_lt_pow_right (by omega) (Nat.lt_succ_self k)
        exact Nat.or_lt_two_pow h1 h2
      · have hstep : maskOfFinsetAux n S (k + 1) = maskOfFinsetAux n S k := by
          simp [maskOfFinsetAux, hkn, hmem]
        rw [hstep]
        exact Nat.lt_of_lt_of_le ih (Nat.pow_le_pow_right (by omega) (Nat.le_succ k))
    · have hstep : maskOfFinsetAux n S (k + 1) = maskOfFinsetAux n S k := by
        simp [maskOfFinsetAux, hkn]
      rw [hstep]
      exact Nat.lt_of_lt_of_le ih (Nat.pow_le_pow_right (by omega) (Nat.le_succ k))

theorem maskOfFinset_lt_two_pow (n : Nat) (S : Finset (Fin n)) :
    maskOfFinset n S < 2 ^ n :=
  maskOfFinsetAux_lt_two_pow n S n

/-- Per-state partial-bad-mask bitmask DAG elimination soundness:
intermediate nodes need only eliminate configurations in their required `Bad idx` subset
(not all masks), and child transitions need only map `Bad idx` into `Bad c` for `c < idx`.
Setting `Bad root = fun _ => True` yields total elimination at the root. -/
theorem bitmask_partial_bad_dag_sound
    (n : Nat) (Actual Bad : Nat → Finset (Fin n) → Prop)
    (nodes : List (List (Nat × Nat × Nat × Option Nat)))
    (hsound : ∀ idx, idx < nodes.length → ∀ cl ∈ nodes.getD idx [],
      cl.1 < 2 ^ n ∧ cl.2.1 < 2 ^ n ∧ cl.2.2.1 < 2 ^ n ∧
      match cl.2.2.2 with
      | none =>
          ∀ M : Finset (Fin n), Bad idx M → Actual idx M →
            Finset.univ.filter (fun i : Fin n => cl.1.testBit i.val = true) ⊆ M →
            Disjoint (Finset.univ.filter (fun i : Fin n => cl.2.1.testBit i.val = true)) M → False
      | some c =>
          c < idx ∧
          ∀ M : Finset (Fin n), Bad idx M → Actual idx M →
            Finset.univ.filter (fun i : Fin n => cl.1.testBit i.val = true) ⊆ M →
            Disjoint (Finset.univ.filter (fun i : Fin n => cl.2.1.testBit i.val = true)) M →
            Bad c (M \ Finset.univ.filter (fun i : Fin n => cl.2.2.1.testBit i.val = true)) ∧
            Actual c (M \ Finset.univ.filter (fun i : Fin n => cl.2.2.1.testBit i.val = true)))
    (hcover : ∀ idx, idx < nodes.length → ∀ m : Nat, m < 2 ^ n →
      Bad idx (Finset.univ.filter (fun i : Fin n => m.testBit i.val = true)) →
      ∃ cl ∈ nodes.getD idx [], (m &&& cl.1) = cl.1 ∧ (m &&& cl.2.1) = 0) :
    ∀ idx, idx < nodes.length → ∀ M : Finset (Fin n), Bad idx M → ¬ Actual idx M := by
  intro idx
  induction idx using Nat.strong_induction_on with
  | ind idx ih =>
    intro hlt M hbad hact
    let m := maskOfFinset n M
    have hm_lt : m < 2 ^ n := maskOfFinset_lt_two_pow n M
    have hdec : Finset.univ.filter (fun i : Fin n => m.testBit i.val = true) = M :=
      finsetOfMask_maskOfFinset n M
    have hbad_m : Bad idx (Finset.univ.filter (fun i : Fin n => m.testBit i.val = true)) := by
      rw [hdec]; exact hbad
    rcases hcover idx hlt m hm_lt hbad_m with ⟨cl, hcl_mem, hreq_and, hforb_and⟩
    rcases hsound idx hlt cl hcl_mem with ⟨hreq_lt, hforb_lt, _hkill_lt, hcl_sem⟩
    have hreq_b : ∀ j, n ≤ j → cl.1.testBit j = false :=
      fun j hj => testBit_eq_false_of_lt_two_pow_ge hreq_lt hj
    have hforb_b : ∀ j, n ≤ j → cl.2.1.testBit j = false :=
      fun j hj => testBit_eq_false_of_lt_two_pow_ge hforb_lt hj
    have hsub : Finset.univ.filter (fun i : Fin n => cl.1.testBit i.val = true) ⊆ M := by
      have h := (and_eq_iff_subset n m cl.1 hreq_b).mp hreq_and
      simpa [finsetOfMask, hdec] using h
    have hdisj : Disjoint (Finset.univ.filter (fun i : Fin n => cl.2.1.testBit i.val = true)) M := by
      have h := (and_eq_zero_iff_disjoint n m cl.2.1 hforb_b).mp hforb_and
      simpa [finsetOfMask, hdec] using h
    cases hch : cl.2.2.2 with
    | none =>
      rw [hch] at hcl_sem
      exact hcl_sem M hbad hact hsub hdisj
    | some c =>
      rw [hch] at hcl_sem
      rcases hcl_sem with ⟨hc_lt, htrans⟩
      rcases htrans M hbad hact hsub hdisj with ⟨hbad_c, hact_c⟩
      exact ih c hc_lt (Nat.lt_trans hc_lt hlt)
        (M \ Finset.univ.filter (fun i : Fin n => cl.2.2.1.testBit i.val = true)) hbad_c hact_c

/-- Bundled pure-kernel theorem (stated in pure Lean/Mathlib primitives) combining:
(1) abstract bottom-up topological multi-state partial-domain/bad-mask DAG soundness,
(2) surjectivity and injectivity of the `Nat` bitmask <-> `Finset (Fin n)` encoding on `< 2^n`,
(3) exact bitwise equivalences for subset (`&&&`), disjointness (`&&& = 0`), sdiff (`m &&& (m ^^^ kill)`),
    and union (`|||`), and
(4) per-state partial-bad-mask bitmask DAG elimination soundness (`bitmask_partial_bad_dag_sound`). -/
theorem dag_and_bitmask_bridge :
    (∀ {σ α : Type} (Actual Domain : σ → α → Prop)
        (nodes : List (σ × List (Option (σ × (α → α)) × (α → Prop)))),
      (∀ p ∈ nodes, ∀ cl ∈ p.2,
        match cl.1 with
        | none => ∀ m, Domain p.1 m → Actual p.1 m → ¬ cl.2 m
        | some (c, f) =>
            ∀ m, Domain p.1 m → Actual p.1 m → cl.2 m → Domain c (f m) ∧ Actual c (f m)) →
      (∀ (pre : List (σ × List (Option (σ × (α → α)) × (α → Prop))))
          (node : σ × List (Option (σ × (α → α)) × (α → Prop)))
          (post : List (σ × List (Option (σ × (α → α)) × (α → Prop)))),
        nodes = pre ++ node :: post →
        ∀ cl ∈ node.2, ∀ c f, cl.1 = some (c, f) → c ∈ pre.map Prod.fst) →
      (∀ p ∈ nodes, ∀ m, Domain p.1 m → ∃ cl ∈ p.2, cl.2 m) →
      ∀ p ∈ nodes, ∀ m, Domain p.1 m → ¬ Actual p.1 m) ∧
    (∀ (n : Nat) (S : Finset (Fin n)),
      ∃ m : Nat, m < 2 ^ n ∧ Finset.univ.filter (fun i : Fin n => m.testBit i.val = true) = S) ∧
    (∀ (n m₁ m₂ : Nat),
      (∀ j, n ≤ j → m₁.testBit j = false) →
      (∀ j, n ≤ j → m₂.testBit j = false) →
      Finset.univ.filter (fun i : Fin n => m₁.testBit i.val = true) =
        Finset.univ.filter (fun i : Fin n => m₂.testBit i.val = true) →
      m₁ = m₂) ∧
    (∀ (n m req : Nat), (∀ j, n ≤ j → req.testBit j = false) →
      ((m &&& req) = req ↔
        Finset.univ.filter (fun i : Fin n => req.testBit i.val = true) ⊆
          Finset.univ.filter (fun i : Fin n => m.testBit i.val = true))) ∧
    (∀ (n m forbid : Nat), (∀ j, n ≤ j → forbid.testBit j = false) →
      ((m &&& forbid) = 0 ↔
        Disjoint (Finset.univ.filter (fun i : Fin n => forbid.testBit i.val = true))
          (Finset.univ.filter (fun i : Fin n => m.testBit i.val = true)))) ∧
    (∀ (n m kill : Nat),
      Finset.univ.filter (fun i : Fin n => (m &&& (m ^^^ kill)).testBit i.val = true) =
        Finset.univ.filter (fun i : Fin n => m.testBit i.val = true) \
          Finset.univ.filter (fun i : Fin n => kill.testBit i.val = true)) ∧
    (∀ (n m add : Nat),
      Finset.univ.filter (fun i : Fin n => (m ||| add).testBit i.val = true) =
        Finset.univ.filter (fun i : Fin n => m.testBit i.val = true) ∪
          Finset.univ.filter (fun i : Fin n => add.testBit i.val = true)) ∧
    (∀ (n : Nat) (Actual Bad : Nat → Finset (Fin n) → Prop)
        (nodes : List (List (Nat × Nat × Nat × Option Nat))),
      (∀ idx, idx < nodes.length → ∀ cl ∈ nodes.getD idx [],
        cl.1 < 2 ^ n ∧ cl.2.1 < 2 ^ n ∧ cl.2.2.1 < 2 ^ n ∧
        match cl.2.2.2 with
        | none =>
            ∀ M : Finset (Fin n), Bad idx M → Actual idx M →
              Finset.univ.filter (fun i : Fin n => cl.1.testBit i.val = true) ⊆ M →
              Disjoint (Finset.univ.filter (fun i : Fin n => cl.2.1.testBit i.val = true)) M → False
        | some c =>
            c < idx ∧
            ∀ M : Finset (Fin n), Bad idx M → Actual idx M →
              Finset.univ.filter (fun i : Fin n => cl.1.testBit i.val = true) ⊆ M →
              Disjoint (Finset.univ.filter (fun i : Fin n => cl.2.1.testBit i.val = true)) M →
              Bad c (M \ Finset.univ.filter (fun i : Fin n => cl.2.2.1.testBit i.val = true)) ∧
              Actual c (M \ Finset.univ.filter (fun i : Fin n => cl.2.2.1.testBit i.val = true))) →
      (∀ idx, idx < nodes.length → ∀ m : Nat, m < 2 ^ n →
        Bad idx (Finset.univ.filter (fun i : Fin n => m.testBit i.val = true)) →
        ∃ cl ∈ nodes.getD idx [], (m &&& cl.1) = cl.1 ∧ (m &&& cl.2.1) = 0) →
      ∀ idx, idx < nodes.length → ∀ M : Finset (Fin n), Bad idx M → ¬ Actual idx M) := by
  refine ⟨fun Actual Domain nodes hs ht hc => topological_dag_elimination_sound Actual Domain nodes hs ht hc,
    fun n S => ⟨maskOfFinset n S, maskOfFinset_lt_two_pow n S, finsetOfMask_maskOfFinset n S⟩,
    ?_,
    and_eq_iff_subset,
    and_eq_zero_iff_disjoint,
    finsetOfMask_sdiff,
    finsetOfMask_union,
    bitmask_partial_bad_dag_sound⟩
  intro n m₁ m₂ hm₁ hm₂ heq
  have h1 := maskOfFinset_finsetOfMask n m₁ hm₁
  have h2 := maskOfFinset_finsetOfMask n m₂ hm₂
  have hdec : finsetOfMask n m₁ = finsetOfMask n m₂ := heq
  rw [← h1, ← h2, hdec]

end Odd15DagBitmaskBridge
