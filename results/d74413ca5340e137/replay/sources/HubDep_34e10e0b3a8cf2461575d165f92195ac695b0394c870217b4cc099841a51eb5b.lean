import Mathlib
import HubDep_3344c495c71caf5fc1fe8b8bdef90c6af094d8e29153f77c2c863ad99b40f016
import HubDep_a7cc48b27717b97562c1531befd8dc905c89a62325976978da313596b01b322b

/-
Private source candidate for the complete revised ordinary Odd35 theorem.
This is one Lean unit with only Mathlib and the two archive dependency
imports. All previous conditional pieces and Ultra's actual four-occupied
provider are staged once in dependency order. "Complete" describes the
source route and statement only. No Lean elaboration or kernel run,
independent review, or verification evidence is claimed.
-/

section
/- Source unit Odd35A444ColorBridge; staged SHA-256 6ac0ae2b90d844871d3dce4237bbcf2fa163fe91c7fd595554bb71c03662dd39. -/

/- Author's private bridge for art_a444b2b544 §2. No signature/Expected target.
   This file uses its own small modular argument, with only ordinary
   Mathlib imports. It does not consume the J9 or occupancy certificates. -/
open scoped BigOperators
namespace A444ColorBridge

abbrev total (B : Finset ℤ) : ℤ := B.sum id
abbrev Aff (B : Finset ℤ) : Prop :=
  ∀ S T : Finset ℤ, S ⊆ B → T ⊆ B →
    S.card = T.card → total S = total T → S = T
abbrev Ordinary (B : Finset ℤ) : Prop :=
  ∀ S T : Finset ℤ, S ⊆ B → T ⊆ B → total S = total T → S = T
abbrev Has7 (U : Finset ℤ) : Prop :=
  ∃ B : Finset ℤ, B ⊆ U ∧ B.card = 7 ∧ Ordinary B
abbrev AllMod (B : Finset ℤ) (m r : ℤ) : Prop :=
  ∀ x ∈ B, x % m = r % m
abbrev SignedRep (r : ℤ) : Prop := r = 1 ∨ r = 5 ∨ r = 9 ∨ r = 13

theorem signed_rep_of_raw (r : ℤ) (h : r % 4 = 1) :
    SignedRep (r % 16) := by
  unfold SignedRep
  omega

private theorem sum_mod (B : Finset ℤ) {m r : ℤ} (h : AllMod B m r) :
    total B ≡ (B.card : ℤ) * r [ZMOD m] := by
  classical
  induction B using Finset.induction_on with
  | empty => simp [total, Int.ModEq]
  | @insert x B hn ih =>
    have he : x ≡ r [ZMOD m] := h x (Finset.mem_insert_self x B)
    have hr := ih (fun t ht => h t (Finset.mem_insert_of_mem ht))
    have hc : ((insert x B).card : ℤ) * r = r + (B.card : ℤ) * r := by
      rw [Finset.card_insert_of_notMem hn, Nat.cast_add, Nat.cast_one]
      ring
    rw [show total (insert x B) = x + total B by simp [total, hn], hc]
    exact he.add hr

private theorem diff_mod (S T : Finset ℤ) {m r : ℤ}
    (hS : AllMod S m r) (hT : AllMod T m r) :
    total S - total T ≡ ((S.card : ℤ) - (T.card : ℤ)) * r [ZMOD m] := by
  simpa only [sub_mul] using (sum_mod S hS).sub (sum_mod T hT)

private theorem weight_zero {k r : ℤ} (hr : SignedRep r)
    (hl : -15 ≤ k) (hu : k ≤ 15) (h : k * r % 16 = 0) : k = 0 := by
  rcases hr with rfl | rfl | rfl | rfl <;> omega

private theorem residue_distinct {r c : ℤ} (hr : SignedRep r)
    (hc : c = -3 ∨ c = 5) : (c * r) % 16 ≠ r % 16 := by
  rcases hc with rfl | rfl <;>
    rcases hr with rfl | rfl | rfl | rfl <;> decide

theorem ordinary_of_aff_same_lift {B : Finset ℤ} {r : ℤ}
    (hr : SignedRep r) (hB : AllMod B 16 r)
    (hc : B.card ≤ 7) (hA : Aff B) : Ordinary B := by
  intro S T hs ht he
  have d := diff_mod S T (fun x hx => hB x (hs hx)) (fun x hx => hB x (ht hx))
  rw [sub_eq_zero.mpr he] at d
  have d' : ((S.card : ℤ) - (T.card : ℤ)) * r % 16 = 0 := by
    change (0 : ℤ) % 16 = _ at d
    simpa using d.symm
  have sLe := Finset.card_le_card hs
  have tLe := Finset.card_le_card ht
  have z := weight_zero hr (by omega) (by omega) d'
  exact hA S T hs ht (by omega) he

private theorem sum_erase {C : Finset ℤ} {y : ℤ} (hy : y ∈ C) :
    y + total (C.erase y) = total C := by
  exact Finset.add_sum_erase C id hy

private theorem subset_erase_insert {S B : Finset ℤ} {y : ℤ} (hs : S ⊆ insert y B) :
    S.erase y ⊆ B := by
  intro x hx
  exact (Finset.mem_insert.mp (hs (Finset.mem_erase.mp hx).2)).resolve_left
    (Finset.mem_erase.mp hx).1

private theorem subset_of_insert_of_notMem {S B : Finset ℤ} {y : ℤ}
    (hs : S ⊆ insert y B) (hn : y ∉ S) : S ⊆ B := by
  intro x hx
  rcases Finset.mem_insert.mp (hs hx) with e | h
  · exact (hn (e ▸ hx)).elim
  · exact h

/-- Equal-cardinality equality transports through insertion of one
    opposite normalized color. No assertion about raw parity is used. -/
theorem aff_insert_other_color {B : Finset ℤ} {p y : ℤ}
    (hB : AllMod B 2 p) (hy : y % 2 ≠ p % 2) (hAff : Aff B) :
    Aff (insert y B) := by
  classical
  have impossible (S T : Finset ℤ) (hs : S ⊆ insert y B) (ht : T ⊆ insert y B)
      (sc : S.card = T.card) (sv : total S = total T)
      (isS : y ∈ S) (notT : y ∉ T) : False := by
    have es := subset_erase_insert hs
    have tt := subset_of_insert_of_notMem ht notT
    have cf := Finset.card_erase_add_one isS
    have sf := sum_erase isS
    have hm := diff_mod T (S.erase y) (fun x hx => hB x (tt hx)) (fun x hx => hB x (es hx))
    have e1 : total T - total (S.erase y) = y := by omega
    have e2 : (T.card : ℤ) - ((S.erase y).card : ℤ) = 1 := by omega
    rw [e1, e2, one_mul] at hm
    exact hy hm
  intro S T hs ht hc he
  by_cases hsy : y ∈ S
  · by_cases hty : y ∈ T
    · have eS := subset_erase_insert hs
      have eT := subset_erase_insert ht
      have cS := Finset.card_erase_add_one hsy
      have cT := Finset.card_erase_add_one hty
      have sS := sum_erase hsy
      have sT := sum_erase hty
      have e := hAff (S.erase y) (T.erase y) eS eT (by omega) (by omega)
      calc
        S = insert y (S.erase y) := (Finset.insert_erase hsy).symm
        _ = insert y (T.erase y) := by rw [e]
        _ = T := Finset.insert_erase hty
    · exact (impossible S T hs ht hc he hsy hty).elim
  · by_cases hty : y ∈ T
    · exact (impossible T S ht hs hc.symm he.symm hty hsy).elim
    · exact hAff S T (subset_of_insert_of_notMem hs hsy)
        (subset_of_insert_of_notMem ht hty) hc he

private theorem dilation_cancel {d u v : ℤ} (hd : d ≠ 0)
    (h : d * u = d * v) : u = v := by
  have q : d * (u - v) = 0 := by rw [mul_sub, h, sub_self]
  exact sub_eq_zero.mp ((mul_eq_zero.mp q).resolve_left hd)

def lift (a d : ℤ) (hd : d ≠ 0) : ℤ ↪ ℤ :=
  ⟨fun t => a + d*t, fun i j h => dilation_cancel hd (by change a + d*i = a + d*j at h; omega)⟩

private theorem sum_lift (S : Finset ℤ) (a d : ℤ) (hd : d ≠ 0) :
    total (S.map (lift a d hd)) = (S.card : ℤ) * a + d * total S := by
  change (S.map (lift a d hd)).sum id = _
  rw [Finset.sum_map]
  change (∑ t ∈ S, (a + d*t)) = _
  rw [Finset.sum_add_distrib, ← Finset.mul_sum]
  simp [total, nsmul_eq_mul]

private theorem pull_map (e : ℤ ↪ ℤ) {U W : Finset ℤ} (hW : W ⊆ U.map e) :
    ∃ S : Finset ℤ, S ⊆ U ∧ S.map e = W := by
  classical
  let S := U.filter (fun x => e x ∈ W)
  refine ⟨S, Finset.filter_subset _ _, ?_⟩
  ext y
  constructor
  · intro hy
    obtain ⟨x, hx, rfl⟩ := Finset.mem_map.mp hy
    exact (Finset.mem_filter.mp hx).2
  · intro hy
    obtain ⟨x,hx,hxy⟩ := Finset.mem_map.mp (hW hy)
    exact Finset.mem_map.mpr ⟨x, Finset.mem_filter.mpr ⟨hx, by rwa [hxy]⟩, hxy⟩

private theorem subset_map (e : ℤ ↪ ℤ) {S T : Finset ℤ} (h : S ⊆ T) :
    S.map e ⊆ T.map e := by
  intro x hx
  obtain ⟨t,ht,et⟩ := Finset.mem_map.mp hx
  exact Finset.mem_map.mpr ⟨t,h ht,et⟩

theorem aff_lift {U : Finset ℤ} {a d : ℤ} (hd : d ≠ 0) (hAff : Aff U) :
    Aff (U.map (lift a d hd)) := by
  intro S T hs ht hc he
  obtain ⟨P,hP,hPS⟩ := pull_map (lift a d hd) hs
  obtain ⟨N,hN,hNT⟩ := pull_map (lift a d hd) ht
  rw [← hPS, ← hNT] at hc he ⊢
  simp only [Finset.card_map] at hc
  rw [sum_lift, sum_lift, hc] at he
  have eq := hAff P N hP hN hc (dilation_cancel hd (by omega))
  rw [eq]

/-- Inverse semantic direction (useful if the supplied witness upstairs
    is ordinary, or if the containing set was obtained by normalization). -/
theorem aff_reflect_lift {U : Finset ℤ} {a d : ℤ} (hd : d ≠ 0)
    (hAff : Aff (U.map (lift a d hd))) : Aff U := by
  intro S T hs ht hc hv
  have e := hAff (S.map (lift a d hd)) (T.map (lift a d hd))
    (subset_map _ hs) (subset_map _ ht) (by simpa using hc) (by rw [sum_lift,sum_lift,hc,hv])
  exact Finset.map_injective _ e

theorem has7_mono {X Y : Finset ℤ} (hXY : X ⊆ Y) (hX : Has7 X) : Has7 Y := by
  obtain ⟨B,hB,hc,hO⟩ := hX
  exact ⟨B,fun x hx => hXY (hB hx),hc,hO⟩

/-- The actual local-J premise, stronger than just the cardinal cap:
    with both colors represented, neither color has AFF6. -/
theorem normalized_color_affine6_free
    {U P : Finset ℤ} {a d r p y : ℤ} (hd : d ≠ 0) (hr : SignedRep r)
    (hP : P ⊆ U) (hColor : AllMod P 2 p) (hy : y ∈ U) (hyColor : y % 2 ≠ p % 2)
    (hRaw : AllMod (U.map (lift a d hd)) 16 r)
    (hNo : ¬ Has7 (U.map (lift a d hd))) :
    ¬ ∃ F : Finset ℤ, F ⊆ P ∧ F.card = 6 ∧ Aff F := by
  classical
  rintro ⟨F,hFP,h6,hFA⟩
  have hfColor : AllMod F 2 p := fun x hx => hColor x (hFP hx)
  have hny : y ∉ F := fun hyF => hyColor (hfColor y hyF)
  let B := (insert y F).map (lift a d hd)
  have hBU : B ⊆ U.map (lift a d hd) := subset_map _ (by
    intro x xh
    rcases Finset.mem_insert.mp xh with rfl | hx
    · exact hy
    · exact hP (hFP hx))
  have h7 : B.card = 7 := by
    change ((insert y F).map (lift a d hd)).card = 7
    rw [Finset.card_map, Finset.card_insert_of_notMem hny, h6]
  have hBA : Aff B := aff_lift hd (aff_insert_other_color hfColor hyColor hFA)
  exact hNo ⟨B,hBU,h7,ordinary_of_aff_same_lift hr
    (fun x hx => hRaw x (hBU hx)) (by omega) hBA⟩

/-- Numerical consequence. AFF14 is an ordinary explicit input. -/
theorem cap13_normalized_color
    (aff14 : ∀ S : Finset ℤ, 14 ≤ S.card →
      ∃ B : Finset ℤ, B ⊆ S ∧ B.card = 6 ∧ Aff B)
    {U P : Finset ℤ} {a d r p y : ℤ} (hd : d ≠ 0) (hr : SignedRep r)
    (hP : P ⊆ U) (hColor : AllMod P 2 p) (hy : y ∈ U) (hyColor : y % 2 ≠ p % 2)
    (hRaw : AllMod (U.map (lift a d hd)) 16 r)
    (hNo : ¬ Has7 (U.map (lift a d hd))) : P.card ≤ 13 := by
  by_contra big
  exact normalized_color_affine6_free hd hr hP hColor hy hyColor hRaw hNo
    (aff14 P (by omega))

private theorem sum_cut (S T : Finset ℤ) :
    total (S \ T) + total (S ∩ T) = total S := by
  classical
  have hd : Disjoint (S \ T) (S ∩ T) :=
    Finset.disjoint_left.mpr fun _ hx hy =>
      (Finset.mem_sdiff.mp hx).2 (Finset.mem_inter.mp hy).2
  have he : (S \ T) ∪ (S ∩ T) = S := by
    ext x
    by_cases ht : x ∈ T <;> simp [ht]
  change (S \ T).sum id + (S ∩ T).sum id = S.sum id
  rw [← Finset.sum_union hd, he]

private theorem blocked_supports {B : Finset ℤ} {z : ℤ} (hB : Ordinary B)
    (hNo : ¬ Ordinary (insert z B)) :
    ∃ P N : Finset ℤ, P ⊆ B ∧ N ⊆ B ∧ Disjoint P N ∧ z + total P = total N := by
  classical
  have notAll : ¬ (∀ S T : Finset ℤ, S ⊆ insert z B → T ⊆ insert z B →
      total S = total T → S = T) := hNo
  push_neg at notAll
  obtain ⟨S,T,hS,hT,hv,hne⟩ := notAll
  let C := S \ T
  let D := T \ S
  have hc : C ⊆ insert z B := fun _ hx => hS (Finset.mem_sdiff.mp hx).1
  have hd : D ⊆ insert z B := fun _ hx => hT (Finset.mem_sdiff.mp hx).1
  have hcd : Disjoint C D := Finset.disjoint_left.mpr fun _ hx hy =>
    (Finset.mem_sdiff.mp hx).2 (Finset.mem_sdiff.mp hy).1
  have hcv := sum_cut S T
  have hdv := sum_cut T S
  rw [Finset.inter_comm T S] at hdv
  have eqCD : total C = total D := by change total (S \ T) = total (T \ S); omega
  have use (P N : Finset ℤ) (hp : P ⊆ insert z B) (hn : N ⊆ insert z B)
      (hpn : Disjoint P N) (he : total P = total N) (hz : z ∈ P) :
      ∃ V W : Finset ℤ, V ⊆ B ∧ W ⊆ B ∧ Disjoint V W ∧ z + total V = total W := by
    have hzN : z ∉ N := fun hzN => Finset.disjoint_left.mp hpn hz hzN
    refine ⟨P.erase z,N,subset_erase_insert hp, subset_of_insert_of_notMem hn hzN,?_,?_⟩
    · exact Finset.disjoint_left.mpr fun _ hx hy =>
        Finset.disjoint_left.mp hpn (Finset.mem_erase.mp hx).2 hy
    · exact (sum_erase hz).trans he
  by_cases hzc : z ∈ C
  · exact use C D hc hd hcd eqCD hzc
  · by_cases hzd : z ∈ D
    · exact use D C hd hc hcd.symm eqCD.symm hzd
    · have eq := hB C D (subset_of_insert_of_notMem hc hzc)
        (subset_of_insert_of_notMem hd hzd) eqCD
      exfalso
      apply hne
      ext x
      by_cases hs : x ∈ S <;> by_cases ht : x ∈ T <;> simp [hs, ht]
      all_goals
        have ef := congrArg (fun A : Finset ℤ => x ∈ A) eq
        simpa [C,D,hs,ht] using ef

/-- Neighbor obstruction, oriented with the inserted site's coefficient +1.
    c=-3 gives successor weight +3, c=5 gives predecessor weight -5. -/
theorem adjacent_supports {B : Finset ℤ} {z r c : ℤ} (hr : SignedRep r)
    (hc : c = -3 ∨ c = 5) (hB : AllMod B 16 r) (hcard : B.card = 6)
    (hAff : Aff B) (hz : z % 16 = (c * r) % 16)
    (hNo : ¬ Ordinary (insert z B)) :
    ∃ P N : Finset ℤ, P ⊆ B ∧ N ⊆ B ∧ Disjoint P N ∧
      z + total P = total N ∧ (P.card : ℤ) - (N.card : ℤ) = -c := by
  obtain ⟨P,N,hP,hN,hPN,hs⟩ := blocked_supports
    (ordinary_of_aff_same_lift hr hB (by omega) hAff) hNo
  have hz' : z ≡ c * r [ZMOD 16] := hz
  have hp := sum_mod P (fun x hx => hB x (hP hx))
  have hn := sum_mod N (fun x hx => hB x (hN hx))
  have hm := (hz'.add hp).sub hn
  have hR : c * r + (P.card : ℤ) * r - (N.card : ℤ) * r =
      ((P.card : ℤ) - (N.card : ℤ) + c) * r := by ring
  rw [sub_eq_zero.mpr hs, hR] at hm
  have hMod : (((P.card : ℤ) - (N.card : ℤ) + c) * r) % 16 = 0 := by
    change (0 : ℤ) % 16 = _ at hm
    simpa using hm.symm
  have pLe := Finset.card_le_card hP
  have nLe := Finset.card_le_card hN
  have weight := weight_zero hr (by rcases hc with hc|hc <;> omega)
    (by rcases hc with hc|hc <;> omega) hMod
  exact ⟨P,N,hP,hN,hPN,hs,by omega⟩

private theorem disjoint_card_le {P N B : Finset ℤ} (hP : P ⊆ B) (hN : N ⊆ B)
    (hPN : Disjoint P N) : P.card + N.card ≤ B.card := by
  have h := Finset.card_le_card (Finset.union_subset hP hN)
  rwa [Finset.card_union_of_disjoint hPN] at h

/-- All predecessors are five-of-six sums in the actual raw lift. -/
theorem predecessor_five_sum {B : Finset ℤ} {z r : ℤ} (hr : SignedRep r)
    (hB : AllMod B 16 r) (h6 : B.card = 6) (hAff : Aff B)
    (hz : z % 16 = (5*r) % 16) (hNo : ¬ Ordinary (insert z B)) :
    ∃ x ∈ B, z = total B - x := by
  classical
  obtain ⟨P,N,hP,hN,hPN,hs,hk⟩ := adjacent_supports hr (Or.inr rfl)
    hB h6 hAff hz hNo
  have hcard := disjoint_card_le hP hN hPN
  have hp : P = ∅ := Finset.card_eq_zero.mp (by omega)
  have mex : ∃ x ∈ B, x ∉ N := by
    by_contra h
    push_neg at h
    have hle := Finset.card_le_card (show B ⊆ N from h)
    omega
  obtain ⟨x,hx,hxN⟩ := mex
  have hNE : N ⊆ B.erase x := by
    intro t ht
    exact Finset.mem_erase.mpr ⟨fun et => hxN (et ▸ ht), hN ht⟩
  have hcE := Finset.card_erase_add_one hx
  have eN := Finset.eq_of_subset_of_card_le hNE (by omega)
  have hzErase : z = total (B.erase x) := by
    rw [hp, eN] at hs
    simpa only [total, Finset.sum_empty, add_zero] using hs
  refine ⟨x, hx, ?_⟩
  rw [hzErase, ← sum_erase hx]
  omega

/-- A hole in the chosen ordinary DS7 would require the insertion itself
    to collide. The residue disjointness supplies exact card 7. -/
private theorem blocked_lifted_six
    {U S Z : Finset ℤ} {a d r z c : ℤ} (hd : d ≠ 0) (hr : SignedRep r)
    (hc : c = -3 ∨ c = 5) (hSU : S ⊆ U) (hS6 : S.card = 6)
    (hRaw : AllMod (U.map (lift a d hd)) 16 r) (hzZ : z ∈ Z)
    (hz : z % 16 = (c*r) % 16) (hNo : ¬ Has7 (U.map (lift a d hd) ∪ Z)) :
    ¬ Ordinary (insert z (S.map (lift a d hd))) := by
  classical
  let B := S.map (lift a d hd)
  have hBU : B ⊆ U.map (lift a d hd) := subset_map _ hSU
  have hnot : z ∉ B := fun hzB =>
    residue_distinct hr hc (hz.symm.trans (hRaw z (hBU hzB)))
  have h6 : B.card = 6 := by simpa [B] using hS6
  intro hOrd
  refine hNo ⟨insert z B, ?_, by simp [Finset.card_insert_of_notMem hnot, h6], hOrd⟩
  intro x hx
  rcases Finset.mem_insert.mp hx with rfl | hx
  · exact Finset.mem_union_right _ hzZ
  · exact Finset.mem_union_left _ (hBU hx)

private theorem card_total_complement {P F : Finset ℤ} (hP : P ⊆ F) :
    (F \ P).card + P.card = F.card ∧ total (F \ P) + total P = total F := by
  classical
  have hd : Disjoint (F \ P) P := Finset.disjoint_left.mpr fun _ hx hy =>
    (Finset.mem_sdiff.mp hx).2 hy
  have e : (F \ P) ∪ P = F := by
    ext x
    by_cases hx : x ∈ P
    · simp [hx,hP hx]
    · simp [hx]
  have hc := Finset.card_union_of_disjoint hd
  rw [e] at hc
  have hs : total ((F \ P) ∪ P) = total (F \ P) + total P := Finset.sum_union hd
  rw [e] at hs
  exact ⟨hc.symm, hs.symm⟩

/-- The two omitted sites may be equal. This convention is required by J. -/
abbrev P3 (F : Finset ℤ) (w : ℤ) : Prop :=
  ∃ u ∈ F, ∃ v ∈ F, w = total F - u - v

private theorem weight3_on_five {F P N : Finset ℤ} {w : ℤ}
    (h5 : F.card = 5) (hP : P ⊆ F) (hN : N ⊆ F) (hPN : Disjoint P N)
    (hk : (P.card : ℤ) - (N.card : ℤ) = 3) (hw : w = total P - total N) :
    P3 F w := by
  classical
  have hb := disjoint_card_le hP hN hPN
  obtain ⟨hc,ht⟩ := card_total_complement hP
  by_cases e0 : N.card = 0
  · have eN := Finset.card_eq_zero.mp e0
    have h2 : (F \ P).card = 2 := by omega
    obtain ⟨u,v,huv,e⟩ := Finset.card_eq_two.mp h2
    have hu : u ∈ F \ P := by rw [e]; simp
    have hv : v ∈ F \ P := by rw [e]; simp
    rw [e, show total ({u,v} : Finset ℤ) = u+v by simp [total,huv]] at ht
    have hEmptyTotal : total (∅ : Finset ℤ) = 0 := by simp [total]
    rw [eN, hEmptyTotal, sub_zero] at hw
    refine ⟨u,(Finset.mem_sdiff.mp hu).1,v,(Finset.mem_sdiff.mp hv).1,?_⟩
    rw [hw, ← ht]
    ring
  · have e1 : N.card = 1 := by omega
    have hsub : N ⊆ F \ P := fun _ hx =>
      Finset.mem_sdiff.mpr ⟨hN hx, fun h => Finset.disjoint_left.mp hPN h hx⟩
    have e := Finset.eq_of_subset_of_card_le hsub (by omega)
    obtain ⟨u,eu⟩ := Finset.card_eq_one.mp e1
    have hu : u ∈ N := by rw [eu]; simp
    have hSingletonTotal : total ({u} : Finset ℤ) = u := by simp [total]
    rw [← e, eu, hSingletonTotal] at ht
    rw [eu, hSingletonTotal] at hw
    refine ⟨u,hN hu,u,hN hu,?_⟩
    rw [hw, ← ht]
    ring

/-- On the matched normalized color the lone opposite point cannot have
    a nonzero coefficient in a weight-three support pair. -/
private theorem matched_color_erases_singleton
    {F P N : Finset ℤ} {y p w : ℤ}
    (hPF : P ⊆ insert y F) (hNF : N ⊆ insert y F) (hPN : Disjoint P N)
    (hF : AllMod F 2 p) (hy : y % 2 ≠ p % 2)
    (hk : (P.card : ℤ) - (N.card : ℤ) = 3) (hw : w = total P - total N)
    (hm : w % 2 = p % 2) : P ⊆ F ∧ N ⊆ F := by
  classical
  have hnP : y ∉ P := by
    intro hyP
    have hyN : y ∉ N := fun hyN => Finset.disjoint_left.mp hPN hyP hyN
    have hP := subset_erase_insert hPF
    have hN := subset_of_insert_of_notMem hNF hyN
    have ec := Finset.card_erase_add_one hyP
    have ev := sum_erase hyP
    have em := diff_mod (P.erase y) N (fun x hx => hF x (hP hx)) (fun x hx => hF x (hN hx))
    have ek : ((P.erase y).card : ℤ) - (N.card : ℤ) = 2 := by omega
    rw [ek] at em
    change (total (P.erase y) - total N) % 2 = (2 * p) % 2 at em
    omega
  have hnN : y ∉ N := by
    intro hyN
    have hP := subset_of_insert_of_notMem hPF hnP
    have hN := subset_erase_insert hNF
    have ec := Finset.card_erase_add_one hyN
    have ev := sum_erase hyN
    have em := diff_mod P (N.erase y) (fun x hx => hF x (hP hx)) (fun x hx => hF x (hN hx))
    have ek : (P.card : ℤ) - ((N.erase y).card : ℤ) = 4 := by omega
    rw [ek] at em
    change (total P - total (N.erase y)) % 2 = (4 * p) % 2 at em
    omega
  exact ⟨subset_of_insert_of_notMem hPF hnP, subset_of_insert_of_notMem hNF hnN⟩

/-- An actual blocked successor yields a weight-three normalized integer.
    Only on the matching color does it enter the chosen five-site palette. -/
theorem successor_from_normalized_five
    {U F Z : Finset ℤ} {a d r p y z : ℤ} (hd : d ≠ 0) (hr : SignedRep r)
    (hFU : F ⊆ U) (h5 : F.card = 5) (hAff : Aff F) (hColor : AllMod F 2 p)
    (hy : y ∈ U) (hyColor : y % 2 ≠ p % 2)
    (hRaw : AllMod (U.map (lift a d hd)) 16 r)
    (hzZ : z ∈ Z) (hz : z % 16 = (-3*r) % 16)
    (hNo : ¬ Has7 (U.map (lift a d hd) ∪ Z)) :
    ∃ w : ℤ, -z = 3*a + d*w ∧ (w % 2 = p % 2 → P3 F w) := by
  classical
  let S := insert y F
  let B := S.map (lift a d hd)
  have hnot : y ∉ F := fun h => hyColor (hColor y h)
  have hSU : S ⊆ U := by
    intro x hx
    rcases Finset.mem_insert.mp hx with rfl | hx
    · exact hy
    · exact hFU hx
  have hS6 : S.card = 6 := by simp [S,Finset.card_insert_of_notMem hnot,h5]
  have hB6 : B.card = 6 := by simpa [B] using hS6
  have hBU : B ⊆ U.map (lift a d hd) := subset_map _ hSU
  have hB : AllMod B 16 r := fun x hx => hRaw x (hBU hx)
  have hBA : Aff B := aff_lift hd (aff_insert_other_color hColor hyColor hAff)
  have hFail : ¬ Ordinary (insert z B) :=
    blocked_lifted_six hd hr (Or.inl rfl) hSU hS6 hRaw hzZ hz hNo
  obtain ⟨P,N,hP,hN,hPN,hval,hk⟩ := adjacent_supports hr (Or.inl rfl) hB hB6 hBA hz hFail
  obtain ⟨D,hD,hDP⟩ := pull_map (lift a d hd) hP
  obtain ⟨E,hE,hEN⟩ := pull_map (lift a d hd) hN
  have hDE : Disjoint D E :=
    (Finset.disjoint_map (s := D) (t := E) (lift a d hd)).mp (by
      simpa only [hDP, hEN] using hPN)
  rw [← hDP, ← hEN] at hval hk
  simp only [Finset.card_map, neg_neg] at hk
  rw [sum_lift,sum_lift] at hval
  let w := total D - total E
  have mulc : ((D.card : ℤ) - (E.card : ℤ)) * a = 3*a := by rw [hk]
  have e : -z = 3*a + d*w := by
    calc
      -z = ((D.card : ℤ)*a + d*total D) - ((E.card : ℤ)*a + d*total E) := by omega
      _ = ((D.card : ℤ) - (E.card : ℤ))*a + d*w := by dsimp [w]; ring
      _ = 3*a+d*w := by rw [mulc]
  refine ⟨w,e,?_⟩
  intro hm
  obtain ⟨hDF,hEF⟩ := matched_color_erases_singleton hD hE hDE hColor hyColor hk rfl hm
  exact weight3_on_five h5 hDF hEF hDE hk rfl

private theorem normalized_predecessor_fixed
    {U F Z : Finset ℤ} {a d r p y z : ℤ} (hd : d ≠ 0) (hr : SignedRep r)
    (hFU : F ⊆ U) (h5 : F.card = 5) (hAff : Aff F) (hColor : AllMod F 2 p)
    (hy : y ∈ U) (hyColor : y % 2 ≠ p % 2)
    (hRaw : AllMod (U.map (lift a d hd)) 16 r)
    (hzZ : z ∈ Z) (hz : z % 16 = (5*r) % 16)
    (hNo : ¬ Has7 (U.map (lift a d hd) ∪ Z)) :
    ∃ t ∈ insert y F, z = 5*a + d*(total (insert y F)-t) := by
  classical
  let S := insert y F
  let B := S.map (lift a d hd)
  have hnot : y ∉ F := fun h => hyColor (hColor y h)
  have hSU : S ⊆ U := by
    intro x hx
    rcases Finset.mem_insert.mp hx with rfl | hx
    · exact hy
    · exact hFU hx
  have hS6 : S.card = 6 := by simp [S,Finset.card_insert_of_notMem hnot,h5]
  have hB6 : B.card = 6 := by simpa [B] using hS6
  have hBU : B ⊆ U.map (lift a d hd) := subset_map _ hSU
  have hB : AllMod B 16 r := fun x hx => hRaw x (hBU hx)
  have hBA : Aff B := aff_lift hd (aff_insert_other_color hColor hyColor hAff)
  have hFail : ¬ Ordinary (insert z B) :=
    blocked_lifted_six hd hr (Or.inr rfl) hSU hS6 hRaw hzZ hz hNo
  obtain ⟨x,hx,he⟩ := predecessor_five_sum hr hB hB6 hBA hz hFail
  obtain ⟨t,ht,rfl⟩ := Finset.mem_map.mp hx
  change z = total (S.map (lift a d hd)) - lift a d hd t at he
  rw [sum_lift,hS6] at he
  refine ⟨t,ht,?_⟩
  calc
    z = (6 : ℤ)*a + d*total S - (a+d*t) := he
    _ = 5*a+d*(total (insert y F)-t) := by change _ = 5*a+d*(total S-t); ring

private theorem unique_coordinate {a d b u v : ℤ} (hd : d ≠ 0)
    (hU : b = a+d*u) (hV : b = a+d*v) : u = v :=
  dilation_cancel hd (by omega)

/-- If the coordinate is not the singleton-independent AFF5 total,
    the same translation sends *every* opposite singleton into F. -/
theorem predecessor_from_normalized_side
    {U F Q Z : Finset ℤ} {a d r p z : ℤ} (hd : d ≠ 0) (hr : SignedRep r)
    (hFU : F ⊆ U) (h5 : F.card = 5) (hAff : Aff F) (hColor : AllMod F 2 p)
    (hQU : Q ⊆ U) (hQ : Q.Nonempty) (hQColor : ∀ y ∈ Q, y % 2 ≠ p % 2)
    (hRaw : AllMod (U.map (lift a d hd)) 16 r)
    (hzZ : z ∈ Z) (hz : z % 16 = (5*r) % 16)
    (hNo : ¬ Has7 (U.map (lift a d hd) ∪ Z)) :
    ∃ w : ℤ, z = 5*a+d*w ∧
      (w = total F ∨ ∀ y ∈ Q, y + (total F-w) ∈ F) := by
  classical
  have use (y : ℤ) (hy : y ∈ Q) :=
    normalized_predecessor_fixed hd hr hFU h5 hAff hColor (hQU hy) (hQColor y hy)
      hRaw hzZ hz hNo
  obtain ⟨y0,hy0⟩ := hQ
  obtain ⟨t0,_,he⟩ := use y0 hy0
  let w := total (insert y0 F)-t0
  refine ⟨w,he,?_⟩
  by_cases e : w = total F
  · exact Or.inl e
  · refine Or.inr ?_
    intro y hy
    obtain ⟨t,ht,hE⟩ := use y hy
    have hW : w = total (insert y F)-t := unique_coordinate hd he hE
    have hNot : y ∉ F := fun yF => hQColor y hy (hColor y yF)
    have hSum : total (insert y F) = y+total F := by simp [total,hNot]
    rw [hSum] at hW
    rcases Finset.mem_insert.mp ht with rfl | ht
    · exact (e (by omega)).elim
    · have et : y + (total F-w) = t := by omega
      rwa [et]

abbrev color (U : Finset ℤ) (p : ℤ) : Finset ℤ :=
  U.filter (fun x => x % 2 = p % 2)

theorem color_partition_card (U : Finset ℤ) :
    (color U 0).card + (color U 1).card = U.card := by
  classical
  have hd : Disjoint (color U 0) (color U 1) := by
    refine Finset.disjoint_left.mpr ?_
    intro x hx hy
    have e := (Finset.mem_filter.mp hx).2
    have o := (Finset.mem_filter.mp hy).2
    omega
  have he : color U 0 ∪ color U 1 = U := by
    ext x
    constructor
    · intro hx
      rcases Finset.mem_union.mp hx with h | h
      · exact (Finset.mem_filter.mp h).1
      · exact (Finset.mem_filter.mp h).1
    · intro hx
      by_cases h : x % 2 = 0
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hx,by omega⟩)
      · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hx,by omega⟩)
  have hc := Finset.card_union_of_disjoint hd
  rw [he] at hc
  exact hc.symm

abbrev InJ (V : Finset ℤ) (w : ℤ) : Prop :=
  ∀ F : Finset ℤ, F ⊆ V → F.card = 5 → Aff F → P3 F w

/-- The precise non-numeric interface used by the two-adjacent-lift case.
    Supply any one available AFF5 in color 0 to get coordinate existence;
    no cardinality bound on either J is assumed here. -/
theorem successor_injects_into_two_palettes
    {U Z : Finset ℤ} {a d r : ℤ} (hd : d ≠ 0) (hr : SignedRep r)
    (hEven : (color U 0).Nonempty) (hOdd : (color U 1).Nonempty)
    (hBase : ∃ F : Finset ℤ, F ⊆ color U 0 ∧ F.card = 5 ∧ Aff F)
    (hRaw : AllMod (U.map (lift a d hd)) 16 r)
    (hZ : AllMod Z 16 (-3*r)) (hNo : ¬ Has7 (U.map (lift a d hd) ∪ Z)) :
    ∃ f : ↥Z → ℤ, Function.Injective f ∧ ∀ z : ↥Z, -(z : ℤ) = 3*a+d*f z ∧
      ((f z % 2 = 0 ∧ InJ (color U 0) (f z)) ∨
       (f z % 2 = 1 ∧ InJ (color U 1) (f z))) := by
  classical
  have use (z : ↥Z) (p : ℤ) (F : Finset ℤ) (hF : F ⊆ color U p) (h5 : F.card = 5)
      (hA : Aff F) (y : ℤ) (hyU : y ∈ U) (hy : y % 2 ≠ p % 2) :=
    successor_from_normalized_five hd hr
      (fun x hx => (Finset.mem_filter.mp (hF hx)).1) h5 hA
      (fun x hx => (Finset.mem_filter.mp (hF hx)).2) hyU hy hRaw z.2 (hZ z z.2) hNo
  obtain ⟨e,he⟩ := hEven
  obtain ⟨o,ho⟩ := hOdd
  have he' := Finset.mem_filter.mp he
  have ho' := Finset.mem_filter.mp ho
  have heMod : e % 2 = 0 := by simpa using he'.2
  have hoMod : o % 2 = 1 := by simpa using ho'.2
  obtain ⟨G,hG,hG5,hGA⟩ := hBase
  have hall (z : ↥Z) : ∃ w : ℤ, -(z : ℤ) = 3*a+d*w ∧
      ((w % 2 = 0 ∧ InJ (color U 0) w) ∨ (w % 2 = 1 ∧ InJ (color U 1) w)) := by
    obtain ⟨w,hW,_⟩ := use z 0 G hG hG5 hGA o ho'.1 (by omega)
    refine ⟨w,hW,?_⟩
    by_cases mod0 : w % 2 = 0
    · refine Or.inl ⟨mod0,?_⟩
      intro F hF h5 hA
      obtain ⟨w',hW',hm⟩ := use z 0 F hF h5 hA o ho'.1 (by omega)
      have eq := unique_coordinate hd hW' hW
      rw [eq] at hm
      exact hm (by omega)
    · have mod1 : w % 2 = 1 := by omega
      refine Or.inr ⟨mod1,?_⟩
      intro F hF h5 hA
      obtain ⟨w',hW',hm⟩ := use z 1 F hF h5 hA e he'.1 (by omega)
      have eq := unique_coordinate hd hW' hW
      rw [eq] at hm
      exact hm (by omega)
  choose f hf using hall
  refine ⟨f,?_,hf⟩
  intro z t h
  apply Subtype.ext
  have hz := (hf z).1
  have ht := (hf t).1
  rw [h] at hz
  omega


/-- Existence of two-color integral affine coordinates for a genuine
    (at least two-site) lift. Section 2 does not need d to be a pure
    power of two. A largest positive common difference divisor suffices.
    This is not a replacement for the explicit v=3/v≥4 split in §1. -/
theorem exists_two_color_coordinates (X : Finset ℤ) (hX : 2 ≤ X.card) :
    ∃ (a d : ℤ) (hd : d ≠ 0) (U : Finset ℤ), 0 < d ∧
      X = U.map (lift a d hd) ∧ (color U 0).Nonempty ∧ (color U 1).Nonempty := by
  classical
  obtain ⟨a,ha,b,hb,hab⟩ := Finset.one_lt_card.mp (show 1 < X.card by omega)
  let top := (b-a).natAbs
  have topPos : 0 < top := Int.natAbs_pos.mpr (by omega)
  let Valid (n : ℕ) := 0 < n ∧ ∀ x ∈ X, ∃ t : ℤ, x = a + (n : ℤ)*t
  have bounded (n : ℕ) (hn : Valid n) : n ≤ top := by
    obtain ⟨q,hq⟩ := hn.2 b hb
    have hmul : b - a = (n : ℤ)*q := by omega
    have hne : q ≠ 0 := by
      intro h
      rw [h,mul_zero] at hmul
      omega
    have he : top = n*q.natAbs := by
      change (b-a).natAbs = _
      rw [hmul,Int.natAbs_mul,Int.natAbs_natCast]
    rw [he]
    exact Nat.le_mul_of_pos_right n (Int.natAbs_pos.mpr hne)
  let candidates := (Finset.range (top+1)).filter Valid
  have h1 : Valid 1 := by
    refine ⟨by decide,?_⟩
    intro x _
    exact ⟨x-a,by simp⟩
  have nonempty : candidates.Nonempty := ⟨1,Finset.mem_filter.mpr
    ⟨Finset.mem_range.mpr (by omega),h1⟩⟩
  let d := candidates.max' nonempty
  have hdValid : Valid d := (Finset.mem_filter.mp (Finset.max'_mem candidates nonempty)).2
  have hd0 : (d : ℤ) ≠ 0 := by have h := hdValid.1; omega
  have hchoice (x : ℤ) : ∃ t : ℤ, x ∈ X → x = a+(d : ℤ)*t := by
    by_cases hx : x ∈ X
    · obtain ⟨t,ht⟩ := hdValid.2 x hx
      exact ⟨t, fun _ => ht⟩
    · exact ⟨0,fun hh => (hx hh).elim⟩
  choose f hf using hchoice
  let U := X.image f
  have hf0 : f a = 0 := dilation_cancel hd0 (by have h := hf a ha; rw [mul_zero]; omega)
  have hOdd : (color U 1).Nonempty := by
    by_contra hNo
    have even (x : ℤ) (hx : x ∈ X) : f x % 2 = 0 := by
      by_contra hE
      have hO : f x % 2 = (1 : ℤ) % 2 := by omega
      exact hNo ⟨f x,Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem _ hx,hO⟩⟩
    have hd2 : Valid (2*d) := by
      refine ⟨by have h := hdValid.1; omega,?_⟩
      intro x hx
      have ex : f x = 2*(f x/2) := by have h := even x hx; omega
      refine ⟨f x/2,?_⟩
      calc
        x = a+(d : ℤ)*f x := hf x hx
        _ = a+(d : ℤ)*(2*(f x/2)) := congrArg (fun t : ℤ => a+(d : ℤ)*t) ex
        _ = a+((2*d : ℕ) : ℤ)*(f x/2) := by push_cast; ring
    have hm : 2*d ∈ candidates := Finset.mem_filter.mpr
      ⟨Finset.mem_range.mpr (by have h := bounded _ hd2; omega),hd2⟩
    have hle := Finset.le_max' candidates _ hm
    change 2*d ≤ d at hle
    have hp := hdValid.1
    omega
  refine ⟨a,(d : ℤ),hd0,U,by have h := hdValid.1; omega,?_,?_,hOdd⟩
  · ext x
    constructor
    · intro hx
      exact Finset.mem_map.mpr ⟨f x,Finset.mem_image_of_mem _ hx,(hf x hx).symm⟩
    · intro hx
      obtain ⟨t,ht,hx⟩ := Finset.mem_map.mp hx
      obtain ⟨u,hu,rfl⟩ := Finset.mem_image.mp ht
      have h := hf u hu
      have he : lift a (d : ℤ) hd0 (f u) = u := h.symm
      rw [he] at hx
      exact hx ▸ hu
  · refine ⟨0,Finset.mem_filter.mpr ⟨?_,rfl⟩⟩
    rw [← hf0]
    exact Finset.mem_image_of_mem _ ha

/-- Non-numerical last mile: the separate owner supplies actual finite covers
    of the relevant J predicates and their sizes. -/
theorem cap_from_finite_palette_covers {Z J0 J1 : Finset ℤ} {f : ↥Z → ℤ}
    (hf : Function.Injective f) (hCover : ∀ z : ↥Z, f z ∈ J0 ∨ f z ∈ J1) :
    Z.card ≤ J0.card + J1.card := by
  classical
  let M := (Finset.univ : Finset ↥Z).image f
  have hCard : M.card = Z.card := by
    change ((Finset.univ : Finset ↥Z).image f).card = _
    rw [Finset.card_image_of_injective _ hf]
    simp
  have hsub : M ⊆ J0 ∪ J1 := by
    intro w hw
    obtain ⟨z,_,rfl⟩ := Finset.mem_image.mp hw
    exact Finset.mem_union.mpr (hCover z)
  rw [← hCard]
  exact (Finset.card_le_card hsub).trans (Finset.card_union_le J0 J1)

/-
Thin re-exports for the Odd35 raw-sibling adapter.  Add only to a private
copy of Odd35A444ColorBridge, before its final end A444ColorBridge.
All proofs are the existing proofs in this module, not new axioms.
-/
namespace Odd35Ports

theorem spentOfBlocked {B : Finset ℤ} {z : ℤ} (hB : Ordinary B)
    (hNo : ¬ Ordinary (insert z B)) :
    ∃ P N : Finset ℤ, P ⊆ B ∧ N ⊆ B ∧ Disjoint P N ∧ z + total P = total N :=
  blocked_supports hB hNo

theorem sumMod (B : Finset ℤ) {m r : ℤ} (h : AllMod B m r) :
    total B ≡ (B.card : ℤ) * r [ZMOD m] :=
  sum_mod B h

theorem totalErase {B : Finset ℤ} {y : ℤ} (hy : y ∈ B) :
    y + total (B.erase y) = total B :=
  sum_erase hy

theorem weightThree {F P N : Finset ℤ} {w : ℤ}
    (hf : F.card = 5) (hp : P ⊆ F) (hn : N ⊆ F) (hd : Disjoint P N)
    (hk : (P.card : ℤ) - (N.card : ℤ) = 3) (hw : w = total P - total N) :
    P3 F w :=
  weight3_on_five hf hp hn hd hk hw

end Odd35Ports

end A444ColorBridge
end

section
/- Source unit Odd35A444SignedFinsetV1; staged SHA-256 6911ee53a2ed1bc9db05d8e70c9163673227816ea114328390942054c27b13f9. -/

/- Private author source: the ordinary independent-sign reflection and the
   actual Finset lift partition. No mathematical dependency beyond the
   existing definitions and signed representative lemma. Not built. -/
open scoped BigOperators
namespace Another.Odd35.SignedFinset
open A444ColorBridge

abbrev Flip (x : ℤ) : Prop := |x| % 4 = 3

/-- Flip both members of the pair {x, -x} when their magnitude is 3 mod 4.
    Thus this map is injective on all integers, not just on positive odds. -/
def orient (x : ℤ) : ℤ := if Flip x then -x else x

private theorem orientInvolution : Function.Involutive orient := by
  intro x
  by_cases hx : Flip x
  · have hn : Flip (-x) := by simpa only [Flip, abs_neg] using hx
    simp only [orient, if_pos hx, if_pos hn, neg_neg]
  · simp only [orient, if_neg hx]

def orientEmbedding : ℤ ↪ ℤ := ⟨orient, orientInvolution.injective⟩
abbrev oriented (U : Finset ℤ) : Finset ℤ := U.map orientEmbedding

theorem orientedCard (U : Finset ℤ) : (oriented U).card = U.card := by
  simp only [oriented, Finset.card_map]

private theorem memOriented (U : Finset ℤ) (x : ℤ) :
    orient x ∈ oriented U ↔ x ∈ U := by
  constructor
  · intro hx
    obtain ⟨y, hy, hxy⟩ := Finset.mem_map.mp hx
    have e : y = x := orientInvolution.injective
      (show orient y = orient x from hxy)
    simpa only [e] using hy
  · intro hx
    exact Finset.mem_map.mpr ⟨x, hx, rfl⟩

private theorem orientedInvolutive (U : Finset ℤ) :
    oriented (oriented U) = U := by
  ext x
  have h := memOriented (oriented U) (orient x)
  rw [orientInvolution x] at h
  exact h.trans (memOriented U x)

private theorem orientedSubset {S T : Finset ℤ} (h : S ⊆ T) :
    oriented S ⊆ oriented T := by
  intro x hx
  obtain ⟨y, hy, hxy⟩ := Finset.mem_map.mp hx
  exact Finset.mem_map.mpr ⟨y, h hy, hxy⟩

private abbrev kept (U : Finset ℤ) : Finset ℤ :=
  U.filter (fun x => ¬ Flip x)
private abbrev flipped (U : Finset ℤ) : Finset ℤ := U.filter Flip

private theorem partsDisjoint (S T : Finset ℤ) :
    Disjoint (kept S) (flipped T) := by
  refine Finset.disjoint_left.mpr ?_
  intro x hx hy
  exact (Finset.mem_filter.mp hx).2 (Finset.mem_filter.mp hy).2

private theorem partsTotal (U : Finset ℤ) :
    total U = total (kept U) + total (flipped U) := by
  have hU : kept U ∪ flipped U = U := by
    ext x
    constructor
    · intro hx
      rcases Finset.mem_union.mp hx with hk | hf
      · exact (Finset.mem_filter.mp hk).1
      · exact (Finset.mem_filter.mp hf).1
    · intro hx
      by_cases hf : Flip x
      · exact Finset.mem_union.mpr (Or.inr (Finset.mem_filter.mpr ⟨hx,hf⟩))
      · exact Finset.mem_union.mpr (Or.inl (Finset.mem_filter.mpr ⟨hx,hf⟩))
  calc
    total U = total (kept U ∪ flipped U) := congrArg total hU.symm
    _ = _ := Finset.sum_union (partsDisjoint U U)

private theorem mixedSubset {S T U : Finset ℤ} (hS : S ⊆ U) (hT : T ⊆ U) :
    kept S ∪ flipped T ⊆ U := by
  intro x hx
  rcases Finset.mem_union.mp hx with hx | hx
  · exact hS (Finset.mem_filter.mp hx).1
  · exact hT (Finset.mem_filter.mp hx).1

private theorem mixedTotal (S T : Finset ℤ) :
    total (oriented (kept S ∪ flipped T)) = total (kept S) - total (flipped T) := by
  change ((kept S ∪ flipped T).map orientEmbedding).sum id = _
  rw [Finset.sum_map]
  change (∑ x ∈ (kept S ∪ flipped T), orient x) = _
  rw [Finset.sum_union (partsDisjoint S T), sub_eq_add_neg]
  congr 1
  · refine Finset.sum_congr rfl ?_
    intro x hx
    have h : ¬ Flip x := (Finset.mem_filter.mp hx).2
    simp only [orient, if_neg h, id_eq]
  · rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl ?_
    intro x hx
    have h : Flip x := (Finset.mem_filter.mp hx).2
    simp only [orient, if_pos h, id_eq]

private theorem recoverFromMixed {S T : Finset ℤ}
    (h : kept S ∪ flipped T = kept T ∪ flipped S) : S = T := by
  ext x
  have hm : x ∈ kept S ∪ flipped T ↔ x ∈ kept T ∪ flipped S := by rw [h]
  have onFlip (X Y : Finset ℤ) (hx : Flip x) :
      x ∈ kept X ∪ flipped Y ↔ x ∈ Y := by
    constructor
    · intro hm'
      rcases Finset.mem_union.mp hm' with hk | hf
      · exact False.elim ((Finset.mem_filter.mp hk).2 hx)
      · exact (Finset.mem_filter.mp hf).1
    · intro hy
      exact Finset.mem_union.mpr (Or.inr (Finset.mem_filter.mpr ⟨hy,hx⟩))
  have onKeep (X Y : Finset ℤ) (hx : ¬ Flip x) :
      x ∈ kept X ∪ flipped Y ↔ x ∈ X := by
    constructor
    · intro hm'
      rcases Finset.mem_union.mp hm' with hk | hf
      · exact (Finset.mem_filter.mp hk).1
      · exact False.elim (hx (Finset.mem_filter.mp hf).2)
    · intro hy
      exact Finset.mem_union.mpr (Or.inl (Finset.mem_filter.mpr ⟨hy,hx⟩))
  by_cases hx : Flip x
  · exact (onFlip T S hx).symm.trans (hm.symm.trans (onFlip S T hx))
  · exact (onKeep S T hx).symm.trans (hm.trans (onKeep T S hx))

/-- Reflect distinct arbitrary subset sums through the same individual
    sign map. A putative collision interchanges membership on the flipped
    sites on the two sides; ordinary DS then rules it out. -/
theorem ordinaryReflect {U : Finset ℤ} (h : Ordinary (oriented U)) : Ordinary U := by
  intro S T hS hT he
  have he' :
      total (oriented (kept S ∪ flipped T)) = total (oriented (kept T ∪ flipped S)) := by
    rw [mixedTotal S T, mixedTotal T S]
    linarith [partsTotal S, partsTotal T]
  have h' := h _ _ (orientedSubset (mixedSubset hS hT))
    (orientedSubset (mixedSubset hT hS)) he'
  exact recoverFromMixed (Finset.map_injective _ h')

theorem has7OfOriented {U : Finset ℤ} (h : Has7 (oriented U)) : Has7 U := by
  obtain ⟨W, hW, h7, hOrd⟩ := h
  have hSub := orientedSubset hW
  rw [orientedInvolutive U] at hSub
  have hRecovered : Ordinary (oriented (oriented W)) := by
    rw [orientedInvolutive W]
    exact hOrd
  exact ⟨oriented W, hSub, (orientedCard W).trans h7, ordinaryReflect hRecovered⟩

theorem orientedModFour {U : Finset ℤ}
    (h : ∀ x ∈ U, 0 < x ∧ x % 2 = 1) : AllMod (oriented U) 4 1 := by
  intro y hy
  obtain ⟨x, hx, rfl⟩ := Finset.mem_map.mp hy
  obtain ⟨hPos, hOdd⟩ := h x hx
  change orient x % 4 = 1
  unfold orient Flip
  rw [abs_of_pos hPos]
  split <;> omega

/-- Actual residue class cut out of the signed set. -/
abbrev atLift (U : Finset ℤ) (r : ℤ) : Finset ℤ :=
  U.filter (fun x => x % 16 = r % 16)

theorem atLiftSubset (U : Finset ℤ) (r : ℤ) : atLift U r ⊆ U :=
  Finset.filter_subset _ _

theorem atLiftMod (U : Finset ℤ) {r q : ℤ} (h : r % 16 = q % 16) :
    AllMod (atLift U r) 16 q :=
  fun x hx => (Finset.mem_filter.mp hx).2.trans h

theorem atLiftDisjoint (U : Finset ℤ) {r s : ℤ} (h : r % 16 ≠ s % 16) :
    Disjoint (atLift U r) (atLift U s) := by
  refine Finset.disjoint_left.mpr ?_
  intro x hx hy
  exact h (((Finset.mem_filter.mp hx).2).symm.trans (Finset.mem_filter.mp hy).2)

private theorem disjointUnionLeft {A B C : Finset ℤ}
    (hAC : Disjoint A C) (hBC : Disjoint B C) : Disjoint (A ∪ B) C := by
  refine Finset.disjoint_left.mpr ?_
  intro x hx hC
  rcases Finset.mem_union.mp hx with hA | hB
  · exact Finset.disjoint_left.mp hAC hA hC
  · exact Finset.disjoint_left.mp hBC hB hC

/-- 1, 13, 9, 5 are in successor order for r -> -3r mod 16. -/
theorem signedLiftUnion {U : Finset ℤ} (h : AllMod U 4 1) :
    (((atLift U 1 ∪ atLift U 13) ∪ atLift U 9) ∪ atLift U 5) = U := by
  ext x
  simp only [Finset.mem_union, atLift, Finset.mem_filter]
  constructor
  · tauto
  · intro hx
    have hr := signed_rep_of_raw x (h x hx)
    unfold SignedRep at hr
    have e1 : (1 : ℤ) % 16 = 1 := by decide
    have e13 : (13 : ℤ) % 16 = 13 := by decide
    have e9 : (9 : ℤ) % 16 = 9 := by decide
    have e5 : (5 : ℤ) % 16 = 5 := by decide
    rw [e1, e13, e9, e5]
    tauto

theorem signedLiftCard {U : Finset ℤ} (h : AllMod U 4 1) :
    (atLift U 1).card + (atLift U 13).card +
      (atLift U 9).card + (atLift U 5).card = U.card := by
  have hAB := atLiftDisjoint U (r := 1) (s := 13) (by decide)
  have hABC := disjointUnionLeft
    (atLiftDisjoint U (r := 1) (s := 9) (by decide))
    (atLiftDisjoint U (r := 13) (s := 9) (by decide))
  have hABCD := disjointUnionLeft
    (disjointUnionLeft
      (atLiftDisjoint U (r := 1) (s := 5) (by decide))
      (atLiftDisjoint U (r := 13) (s := 5) (by decide)))
    (atLiftDisjoint U (r := 9) (s := 5) (by decide))
  calc
    _ = (((atLift U 1 ∪ atLift U 13) ∪ atLift U 9) ∪ atLift U 5).card := by
      rw [Finset.card_union_of_disjoint hABCD, Finset.card_union_of_disjoint hABC,
        Finset.card_union_of_disjoint hAB]
    _ = _ := congrArg Finset.card (signedLiftUnion h)

end Another.Odd35.SignedFinset
end

section
/- Source unit Odd35RawSiblingWeightDichotomyV1; staged SHA-256 823f6318c83863a612b65b18919968fae5022b3b8d5112e1f578d7b955537b2e. -/

/- Uncompiled private interface for the raw r, 9r, -3r edge.
   Does not repeat the occupancy arithmetic or the one-empty branch.
   Global no-DS7 to a z-spending support and construction of its congruence
   are intentionally separate inputs. -/
namespace Another.Odd35.FourNonempty
open A444ColorBridge

/-- On a blocked successor with coefficient +1, k is the weight on
    the original five sites and eps is the signed sibling coefficient. -/
theorem raw_sibling_weights {r k eps : ℤ} (hr : SignedRep r)
    (hl : -5 ≤ k) (hu : k ≤ 5)
    (he : eps = -1 ∨ eps = 0 ∨ eps = 1)
    (hm : (k*r + 9*r*eps - 3*r) % 16 = 0) :
    (k = 3 ∧ eps = 0) ∨ (k = -4 ∧ eps = -1) := by
  rcases hr with rfl | rfl | rfl | rfl <;>
    rcases he with rfl | rfl | rfl <;> omega

private theorem raw_support_card_bound {F P N : Finset ℤ}
    (hP : P ⊆ F) (hN : N ⊆ F) (hd : Disjoint P N) :
    P.card + N.card ≤ F.card := by
  have h := Finset.card_le_card (Finset.union_subset hP hN)
  rwa [Finset.card_union_of_disjoint hd] at h

/-- In the negative-weight branch, the unspent original site is the
    explicit y + (w + T_F). This checks the sign used by the repair cap. -/
theorem repair_of_negative_four {F P N : Finset ℤ} {w y : ℤ}
    (hF : F.card = 5) (hP : P ⊆ F) (hN : N ⊆ F) (hd : Disjoint P N)
    (hk : (P.card : ℤ) - N.card = -4)
    (hw : w = total P - total N - y) : y + (w + total F) ∈ F := by
  have hcap := raw_support_card_bound hP hN hd
  have h0 : P.card = 0 := by omega
  have h4 : N.card = 4 := by omega
  have hCard : (F \ N).card = 1 := by
    rw [Finset.card_sdiff_of_subset hN, hF, h4] <;> decide
  obtain ⟨x, he⟩ := Finset.card_eq_one.mp hCard
  have hx : x ∈ F \ N := by rw [he]; simp
  have hsD : Disjoint (F \ N) N := Finset.disjoint_left.mpr fun _ ha hb =>
    (Finset.mem_sdiff.mp ha).2 hb
  have hu : (F \ N) ∪ N = F := by
    ext t
    by_cases ht : t ∈ N
    · simp [ht, hN ht]
    · simp [ht]
  have hs : total ((F \ N) ∪ N) = total (F \ N) + total N := Finset.sum_union hsD
  rw [hu, he, show total ({x} : Finset ℤ) = x by simp [total]] at hs
  rw [Finset.card_eq_zero.mp h0, show total (∅ : Finset ℤ) = 0 by simp [total]] at hw
  have e : y + (w + total F) = x := by omega
  rw [e]
  exact (Finset.mem_sdiff.mp hx).1

/-- Pointwise interface: supply the actual z-spending supports and the
    standard weight-three support lemma (already proved privately as
    A444ColorBridge.weight3_on_five). Output is exactly the alternative
    consumed by the five-sibling cap and six-sibling no-repair port. -/
theorem raw_dichotomy_of_spent_support
    {F P N : Finset ℤ} {r y z eps : ℤ}
    (hr : SignedRep r) (h5 : F.card = 5)
    (hP : P ⊆ F) (hN : N ⊆ F) (hd : Disjoint P N)
    (he : eps = -1 ∨ eps = 0 ∨ eps = 1)
    (hVal : -z = total P - total N + eps*y)
    (hMod : (((P.card : ℤ) - N.card)*r + 9*r*eps - 3*r) % 16 = 0)
    (hP3 : (P.card : ℤ) - N.card = 3 → P3 F (total P - total N)) :
    P3 F (-z) ∨ y + (-z + total F) ∈ F := by
  have hp := Finset.card_le_card hP
  have hn := Finset.card_le_card hN
  rcases raw_sibling_weights hr (by omega) (by omega) he hMod with hh | hh
  · obtain ⟨h3, h0⟩ := hh
    left
    rw [hVal, h0]
    simpa using hP3 h3
  · obtain ⟨hm4, hm1⟩ := hh
    exact Or.inr (repair_of_negative_four h5 hP hN hd hm4 (by
      rw [hVal, hm1]
      ring))

end Another.Odd35.FourNonempty
end

section
/- Source unit Odd35ActualSuccessorSupportV1; staged SHA-256 81c00b79b80dc19bb0aebd3ec03c0e460cb1e56d56ab7dc4579f1d4078290fb1. -/

/- Private uncompiled adapter. Requires only the four forwarding declarations
   in Odd35A444ColorBridgeExports-v1.patch-body.txt at the end of a private
   copy of Odd35A444ColorBridge, before "end A444ColorBridge". It does not
   replace or modify the preserved author source. -/
namespace Another.Odd35.FourNonempty
open A444ColorBridge

private theorem rawResiduesSeparate {r : ℤ} (hr : SignedRep r) :
    (9*r) % 16 ≠ r % 16 ∧
    (-3*r) % 16 ≠ r % 16 ∧
    (-3*r) % 16 ≠ (9*r) % 16 := by
  rcases hr with rfl | rfl | rfl | rfl <;> decide

/-- Adding a different raw sibling to up to six affine sites preserves
    ordinary dissociativity. A newly blocked support would spend y positively,
    forcing k + 9 = 0 mod 16 for -6 ≤ k ≤ 6, which is impossible. -/
theorem ordinary_insert_raw_sibling {F : Finset ℤ} {r y : ℤ}
    (hr : SignedRep r) (hRaw : AllMod F 16 r) (hF : F.card ≤ 6)
    (hAff : Aff F) (hy : y % 16 = (9*r) % 16) :
    Ordinary (insert y F) := by
  have hOrd : Ordinary F := ordinary_of_aff_same_lift hr hRaw (by omega) hAff
  by_contra hNo
  obtain ⟨P, N, hp, hn, _, hsum⟩ := Odd35Ports.spentOfBlocked hOrd hNo
  have hy' : y ≡ 9*r [ZMOD 16] := hy
  have hpmod := Odd35Ports.sumMod P (fun t ht => hRaw t (hp ht))
  have hnmod := Odd35Ports.sumMod N (fun t ht => hRaw t (hn ht))
  have hm := (hy'.add hpmod).sub hnmod
  have hrhs : 9*r + (P.card : ℤ)*r - (N.card : ℤ)*r =
      (((P.card : ℤ) - (N.card : ℤ)) + 9)*r := by ring
  rw [sub_eq_zero.mpr hsum, hrhs] at hm
  have hc : ((((P.card : ℤ) - (N.card : ℤ)) + 9)*r) % 16 = 0 := by
    change (0 : ℤ) % 16 = _ at hm
    simpa using hm.symm
  have hcP := Finset.card_le_card hp
  have hcN := Finset.card_le_card hn
  rcases hr with rfl | rfl | rfl | rfl <;> omega

private theorem erase_into_original {S F : Finset ℤ} {y : ℤ}
    (h : S ⊆ insert y F) : S.erase y ⊆ F := by
  intro t ht
  have ht' := Finset.mem_erase.mp ht
  exact (Finset.mem_insert.mp (h ht'.2)).resolve_left ht'.1

private theorem totalSplitAt (S : Finset ℤ) (y : ℤ) :
    total S = total (S.erase y) + (if y ∈ S then (1 : ℤ) else 0)*y := by
  by_cases hy : y ∈ S
  · simpa [hy, add_comm] using (Odd35Ports.totalErase hy).symm
  · simp [hy]

/-- From the actual no-DS7 hypothesis, obtain signed supports in F and the
    coefficient of the actual sibling y. The actual successor z is spent
    with coefficient +1, so for w=-z the value is +P−N+eps*y. -/
theorem actual_signed_support_of_noDS7 {F U : Finset ℤ} {r y z : ℤ}
    (hr : SignedRep r) (hRaw : AllMod F 16 r) (h5 : F.card = 5)
    (hAff : Aff F) (hy : y % 16 = (9*r) % 16) (hz : z % 16 = (-3*r) % 16)
    (hFU : F ⊆ U) (hyU : y ∈ U) (hzU : z ∈ U) (hNo : ¬ Has7 U) :
    ∃ P N : Finset ℤ, ∃ eps : ℤ,
      P ⊆ F ∧ N ⊆ F ∧ Disjoint P N ∧
      (eps = -1 ∨ eps = 0 ∨ eps = 1) ∧
      -z = total P - total N + eps*y ∧
      (((P.card : ℤ) - (N.card : ℤ))*r + 9*r*eps - 3*r) % 16 = 0 := by
  have sep := rawResiduesSeparate hr
  have hny : y ∉ F := fun ht => sep.1 (hy.symm.trans (hRaw y ht))
  have hnz : z ∉ insert y F := by
    intro ht
    rcases Finset.mem_insert.mp ht with e | hF
    · subst z
      exact sep.2.2 (hz.symm.trans hy)
    · exact sep.2.1 (hz.symm.trans (hRaw z hF))
  have hcard : (insert z (insert y F)).card = 7 := by
    rw [Finset.card_insert_of_notMem hnz, Finset.card_insert_of_notMem hny, h5] <;> decide
  have hSub : insert z (insert y F) ⊆ U := by
    intro t ht
    rcases Finset.mem_insert.mp ht with rfl | ht
    · exact hzU
    rcases Finset.mem_insert.mp ht with rfl | ht
    · exact hyU
    · exact hFU ht
  have hFail : ¬ Ordinary (insert z (insert y F)) := fun h =>
    hNo ⟨_, hSub, hcard, h⟩
  have hyOrd := ordinary_insert_raw_sibling hr hRaw (by omega) hAff hy
  obtain ⟨L, R, hL, hR, hlr, hEq⟩ := Odd35Ports.spentOfBlocked hyOrd hFail
  let P := L.erase y
  let N := R.erase y
  let ep : ℤ := (if y ∈ L then 1 else 0) - (if y ∈ R then 1 else 0)
  have hp : P ⊆ F := erase_into_original hL
  have hn : N ⊆ F := erase_into_original hR
  have hPN : Disjoint P N := Finset.disjoint_left.mpr fun _ hp' hn' =>
    Finset.disjoint_left.mp hlr (Finset.mem_erase.mp hp').2 (Finset.mem_erase.mp hn').2
  have hep : ep = -1 ∨ ep = 0 ∨ ep = 1 := by
    by_cases hl : y ∈ L <;> by_cases hh : y ∈ R
    · exact (Finset.disjoint_left.mp hlr hl hh).elim
    · norm_num [ep, hl, hh]
    · norm_num [ep, hl, hh]
    · norm_num [ep, hl, hh]
  have hVal : -z = total P - total N + ep*y := by
    have hls := totalSplitAt L y
    have hrs := totalSplitAt R y
    change -z = total (L.erase y) - total (R.erase y) +
      (((if y ∈ L then (1 : ℤ) else 0) - (if y ∈ R then (1 : ℤ) else 0))*y)
    rw [sub_mul]
    omega
  have hz' : z ≡ -3*r [ZMOD 16] := hz
  have hEy : ep*y ≡ ep*(9*r) [ZMOD 16] := Int.ModEq.mul_left ep hy
  have hpmod := Odd35Ports.sumMod P (fun t ht => hRaw t (hp ht))
  have hnmod := Odd35Ports.sumMod N (fun t ht => hRaw t (hn ht))
  have hm := ((hz'.add hpmod).sub hnmod).add hEy
  have hZero : z + total P - total N + ep*y = 0 := by omega
  have hRhs : -3*r + (P.card : ℤ)*r - (N.card : ℤ)*r + ep*(9*r) =
      (((P.card : ℤ) - (N.card : ℤ))*r + 9*r*ep - 3*r) := by ring
  rw [hZero, hRhs] at hm
  have hMod : (((P.card : ℤ) - (N.card : ℤ))*r + 9*r*ep - 3*r) % 16 = 0 := by
    change (0 : ℤ) % 16 = _ at hm
    simpa using hm.symm
  exact ⟨P, N, ep, hp, hn, hPN, hep, hVal, hMod⟩

/-- The pointwise disjunction consumed by both cap adapters; keep the
    eventual universal quantifiers over every actual z and every actual y. -/
theorem actual_dichotomy_of_noDS7 {F U : Finset ℤ} {r y z : ℤ}
    (hr : SignedRep r) (hRaw : AllMod F 16 r) (h5 : F.card = 5)
    (hAff : Aff F) (hy : y % 16 = (9*r) % 16) (hz : z % 16 = (-3*r) % 16)
    (hFU : F ⊆ U) (hyU : y ∈ U) (hzU : z ∈ U) (hNo : ¬ Has7 U) :
    P3 F (-z) ∨ y + (-z + total F) ∈ F := by
  obtain ⟨P, N, ep, hp, hn, hPN, hep, hval, hmod⟩ :=
    actual_signed_support_of_noDS7 hr hRaw h5 hAff hy hz hFU hyU hzU hNo
  exact raw_dichotomy_of_spent_support hr h5 hp hn hPN hep hval hmod
    (fun hk => Odd35Ports.weightThree h5 hp hn hPN hk rfl)

end Another.Odd35.FourNonempty
end

section
/- Source unit Odd35FiveSiblingRepairCapV1; staged SHA-256 a9dcdf4f6409311cb62d035f235262bfea9c78e6e66e9b1485d0a48592e9643f. -/

/- Private integration draft; not elaborated or compiled.
   Expected import: the unchanged A444ColorBridge source by Astra-2.
   This file is independent of the one-empty occupancy branch. -/
open scoped BigOperators
namespace Another.Odd35.FourNonempty
open A444ColorBridge

/-- Actual three-weight palette: the two removed points need not differ. -/
def palette (F : Finset ℤ) : Finset ℤ :=
  F.biUnion (fun x => F.image (fun y => total F - x - y))

theorem mem_palette {F : Finset ℤ} {w : ℤ} : w ∈ palette F ↔ P3 F w := by
  constructor
  · intro hw
    obtain ⟨x, hx, h⟩ := Finset.mem_biUnion.mp (show w ∈ F.biUnion _ from hw)
    obtain ⟨y, hy, e⟩ := Finset.mem_image.mp h
    exact ⟨x, hx, y, hy, e.symm⟩
  · rintro ⟨x, hx, y, hy, e⟩
    exact Finset.mem_biUnion.mpr ⟨x, hx, Finset.mem_image.mpr ⟨y, hy, e.symm⟩⟩

private def shift (s : ℤ) : ℤ ↪ ℤ :=
  ⟨fun x => x + s, by
    intro x y e
    change x + s = y + s at e
    omega⟩

private theorem total_shift_five (Y : Finset ℤ) (hY : Y.card = 5) (s : ℤ) :
    total (Y.map (shift s)) = total Y + 5 * s := by
  change (Y.map (shift s)).sum id = _
  rw [Finset.sum_map]
  change (∑ x ∈ Y, (x + s)) = _
  rw [Finset.sum_add_distrib]
  simp [total, hY, nsmul_eq_mul]

/-- Equal sizes turn the all-sibling inclusion into equality. Its sum
    fixes the shift, without any minimum choice or pair count. -/
theorem fiveSiblingRepairValue {Y F : Finset ℤ} {w : ℤ}
    (hY : Y.card = 5) (hF : F.card = 5)
    (hRepair : ∀ y ∈ Y, y + (w + total F) ∈ F) :
    5 * w = -4 * total F - total Y := by
  have sub : Y.map (shift (w + total F)) ⊆ F := by
    intro u hu
    obtain ⟨y, hy, rfl⟩ := Finset.mem_map.mp hu
    exact hRepair y hy
  have eq : Y.map (shift (w + total F)) = F :=
    Finset.eq_of_subset_of_card_le sub (by simp [hY, hF])
  have hs := congrArg total eq
  rw [total_shift_five Y hY (w + total F)] at hs
  omega

/-- One fixed trial; both quantifiers stay universal. In applications
    the modular edge dichotomy proves this for every actual w = -z. -/
abbrev Trial (Y W F : Finset ℤ) : Prop :=
  ∀ w ∈ W, ∀ y ∈ Y, P3 F w ∨ y + (w + total F) ∈ F

theorem bad_card_le_one {Y W F : Finset ℤ}
    (hY : Y.card = 5) (hF : F.card = 5) (h : Trial Y W F) :
    (W.filter (fun w => w ∉ palette F)).card ≤ 1 := by
  have val (w : ℤ) (hw : w ∈ W) (hn : w ∉ palette F) :
      5 * w = -4 * total F - total Y := by
    apply fiveSiblingRepairValue hY hF
    intro y hy
    rcases h w hw y hy with hp | hr
    · exact (hn (mem_palette.mpr hp)).elim
    · exact hr
  refine Finset.card_le_one.mpr ?_
  intro w hw v hv
  obtain ⟨hwW, hwP⟩ := Finset.mem_filter.mp hw
  obtain ⟨hvW, hvP⟩ := Finset.mem_filter.mp hv
  have hwEq := val w hwW hwP
  have hvEq := val v hvW hvP
  omega

/-- Two fixed extreme trials with one and the same opposite point.
    The geometry proves the ordinary intersection bound independently.
    If the ordinary intersection has only minority-phase values and at most
    five of them, this gives 5 + 1 + 1 for all actual values. -/
theorem commonSuccessorCap {Y W F G : Finset ℤ} {m : ℕ}
    (hY : Y.card = 5) (hF : F.card = 5) (hG : G.card = 5)
    (hWF : Trial Y W F) (hWG : Trial Y W G)
    (hCommon : (palette F ∩ palette G).card ≤ m) :
    W.card ≤ m + 2 := by
  let BF := W.filter (fun w => w ∉ palette F)
  let BG := W.filter (fun w => w ∉ palette G)
  have hBF : BF.card ≤ 1 := bad_card_le_one hY hF hWF
  have hBG : BG.card ≤ 1 := bad_card_le_one hY hG hWG
  have sub : W ⊆ (palette F ∩ palette G) ∪ (BF ∪ BG) := by
    intro w hw
    by_cases hp : w ∈ palette F
    · by_cases hq : w ∈ palette G
      · exact Finset.mem_union.mpr (Or.inl (Finset.mem_inter.mpr ⟨hp, hq⟩))
      · exact Finset.mem_union.mpr (Or.inr (Finset.mem_union.mpr (Or.inr
          (Finset.mem_filter.mpr ⟨hw, hq⟩))))
    · exact Finset.mem_union.mpr (Or.inr (Finset.mem_union.mpr (Or.inl
        (Finset.mem_filter.mpr ⟨hw, hp⟩))))
  have h0 := Finset.card_le_card sub
  have h1 := Finset.card_union_le (palette F ∩ palette G) (BF ∪ BG)
  have h2 := Finset.card_union_le BF BG
  omega

private def reflectSign : ℤ ↪ ℤ :=
  ⟨fun z => -z, by
    intro x y e
    change -x = -y at e
    omega⟩

/-- Register the signed-successor convention at the integration boundary, so
    the arithmetic's seven-point cap is on actual successor sites Z. -/
theorem capSevenOnActualSuccessors {Y Z F G : Finset ℤ}
    (hY : Y.card = 5) (hF : F.card = 5) (hG : G.card = 5)
    (hZF : ∀ z ∈ Z, ∀ y ∈ Y, P3 F (-z) ∨ y + (-z + total F) ∈ F)
    (hZG : ∀ z ∈ Z, ∀ y ∈ Y, P3 G (-z) ∨ y + (-z + total G) ∈ G)
    (hCommon : (palette F ∩ palette G).card ≤ 5) :
    Z.card ≤ 7 := by
  let W := Z.map reflectSign
  have liftTrial (K : Finset ℤ)
      (hK : ∀ z ∈ Z, ∀ y ∈ Y, P3 K (-z) ∨ y + (-z + total K) ∈ K) :
      Trial Y W K := by
    intro w hw y hy
    obtain ⟨z, hz, e⟩ := Finset.mem_map.mp (show w ∈ Z.map reflectSign from hw)
    have ew : -z = w := e
    rw [← ew]
    exact hK z hz y hy
  have cap := commonSuccessorCap hY hF hG (liftTrial F hZF) (liftTrial G hZG) hCommon
  simpa only [W, Finset.card_map] using cap

end Another.Odd35.FourNonempty
end

section
/- Source unit Odd35SixSiblingNoRepairV1; staged SHA-256 bcd6fd3d85aad43e567e07a00ae5d87a2efe64402d789c6ccdafac59c7cada27. -/

/- Private cross-branch adapter. Uncompiled. No residue or occupancy proof
   is imported here except the common Trial interface. -/
namespace Another.Odd35.FourNonempty
open A444ColorBridge

/-- Six or more siblings cannot be translated into a five-site trial. -/
theorem repair_impossible_if_six_siblings {Y F : Finset ℤ} {s : ℤ}
    (hY : 6 ≤ Y.card) (hF : F.card = 5)
    (h : ∀ y ∈ Y, y + s ∈ F) : False := by
  let tr : ℤ ↪ ℤ := ⟨fun y => y + s, by
    intro y z e
    change y + s = z + s at e
    omega⟩
  have sub : Y.map tr ⊆ F := by
    intro u hu
    obtain ⟨y, hy, rfl⟩ := Finset.mem_map.mp hu
    exact h y hy
  have hc : Y.card ≤ F.card := by
    simpa only [Finset.card_map] using (Finset.card_le_card sub)
  omega

/-- Actual signed successor sites, with no assumption that the successor
    itself has a sibling or that both of its normalized colors occur. -/
theorem ordinary_actual_successor_if_six_siblings {Y F Z : Finset ℤ}
    (hY : 6 ≤ Y.card) (hF : F.card = 5)
    (h : ∀ z ∈ Z, ∀ y ∈ Y,
      P3 F (-z) ∨ y + (-z + total F) ∈ F) :
    ∀ z ∈ Z, P3 F (-z) := by
  intro z hz
  by_contra hn
  apply repair_impossible_if_six_siblings (s := -z + total F) hY hF
  intro y hy
  rcases h z hz y hy with hp | hr
  · exact (hn hp).elim
  · exact hr

end Another.Odd35.FourNonempty
end

section
/- Source unit Odd35PaletteAffineTransportV1; staged SHA-256 8ca26cb8ccbd12626cfdebaaa5ce44511ec72fc90f33399a762e91b98fca7a75. -/

/- Private, uncompiled. One common normalized affine lift for the pair
   of five-site trials. Does not assume any target congruence or occupancy. -/
open scoped BigOperators
namespace Another.Odd35.FourNonempty
open A444ColorBridge

private theorem totalMapFive (B : Finset ℤ) (h5 : B.card = 5)
    (a d : ℤ) (hd : d ≠ 0) :
    total (B.map (lift a d hd)) = 5*a + d*total B := by
  change (B.map (lift a d hd)).sum id = _
  rw [Finset.sum_map]
  change (∑ x ∈ B, (a + d*x)) = _
  rw [Finset.sum_add_distrib, ← Finset.mul_sum]
  simp [total, h5, nsmul_eq_mul]

/-- Each five-point palette has weight three, because two points
    (possibly the same point) are removed from the total. -/
theorem palette_map_lift_five (B : Finset ℤ) (h5 : B.card = 5)
    (a d : ℤ) (hd : d ≠ 0) :
    palette (B.map (lift a d hd)) = (palette B).map (lift (3*a) d hd) := by
  ext w
  constructor
  · intro hw
    obtain ⟨x, hx, y, hy, e⟩ := mem_palette.mp hw
    obtain ⟨s, hs, rfl⟩ := Finset.mem_map.mp hx
    obtain ⟨t, ht, rfl⟩ := Finset.mem_map.mp hy
    refine Finset.mem_map.mpr ⟨total B - s - t, mem_palette.mpr ⟨s, hs, t, ht, rfl⟩, ?_⟩
    rw [totalMapFive B h5 a d hd] at e
    change 3*a + d*(total B-s-t) = w
    rw [e]
    change 3*a + d*(total B-s-t) = 5*a + d*total B - (a+d*s) - (a+d*t)
    ring
  · intro hw
    obtain ⟨v, hv, rfl⟩ := Finset.mem_map.mp hw
    obtain ⟨s, hs, t, ht, e⟩ := mem_palette.mp hv
    refine mem_palette.mpr ⟨lift a d hd s, Finset.mem_map.mpr ⟨s, hs, rfl⟩,
      lift a d hd t, Finset.mem_map.mpr ⟨t, ht, rfl⟩, ?_⟩
    rw [totalMapFive B h5 a d hd]
    change 3*a+d*v = 5*a+d*total B-(a+d*s)-(a+d*t)
    rw [e]
    ring

theorem common_palette_card_eq_under_lift (F G : Finset ℤ)
    (hF : F.card = 5) (hG : G.card = 5) (a d : ℤ) (hd : d ≠ 0) :
    (palette (F.map (lift a d hd)) ∩ palette (G.map (lift a d hd))).card =
      (palette F ∩ palette G).card := by
  rw [palette_map_lift_five F hF a d hd, palette_map_lift_five G hG a d hd,
    ← Finset.map_inter, Finset.card_map]

end Another.Odd35.FourNonempty
end

section
/- Source unit Odd35ActualOrdinaryJImageV1; staged SHA-256 5fb4bbe1daf75689bdd562fe81c9c6ea38e901b7a678955ec3f5ddd6d58f1196. -/

/- Private, uncompiled. Simultaneously normalize the actual uncorrected
   successors, retaining the universal ordinary InJ predicate. This is the
   raw-sibling edge, not Astra-3's no-sibling adjacent or one-empty adapter. -/
namespace Another.Odd35.FourNonempty
open A444ColorBridge

theorem actual_ordinary_J_image {X Y Z U : Finset ℤ} {a d r : ℤ}
    (hd : d ≠ 0) (hr : SignedRep r)
    (hXU : X.map (lift a d hd) ⊆ U) (hYU : Y ⊆ U) (hZU : Z ⊆ U)
    (hX : AllMod (X.map (lift a d hd)) 16 r)
    (hY : AllMod Y 16 (9*r)) (hZ : AllMod Z 16 (-3*r))
    (h6 : 6 ≤ Y.card) (hNo : ¬ Has7 U)
    (hAffFive : ∃ F : Finset ℤ, F ⊆ X ∧ F.card = 5 ∧ Aff F) :
    ∃ W : Finset ℤ, W.map (lift (-3*a) (-d) (neg_ne_zero.mpr hd)) = Z ∧
      ∀ w ∈ W, InJ X w := by
  classical
  have useTrial (F : Finset ℤ) (hFX : F ⊆ X) (h5 : F.card = 5) (hAff : Aff F)
      (z : ℤ) (hz : z ∈ Z) :
      ∃ w : ℤ, P3 F w ∧ -z = 3*a+d*w := by
    let Fraw := F.map (lift a d hd)
    have hfRawX : Fraw ⊆ X.map (lift a d hd) := by
      intro x hx
      obtain ⟨v,hv,rfl⟩ := Finset.mem_map.mp (show x ∈ F.map (lift a d hd) from hx)
      exact Finset.mem_map.mpr ⟨v,hFX hv,rfl⟩
    have hf5 : Fraw.card = 5 := by simpa [Fraw] using h5
    have hfAff : Aff Fraw := aff_lift hd hAff
    have hall : ∀ z' ∈ Z, ∀ y ∈ Y,
        P3 Fraw (-z') ∨ y+(-z'+total Fraw) ∈ Fraw := by
      intro z' hz' y hy
      exact actual_dichotomy_of_noDS7 hr (fun t ht => hX t (hfRawX ht))
        hf5 hfAff (hY y hy) (hZ z' hz') (hfRawX.trans hXU) (hYU hy) (hZU hz') hNo
    have hp := ordinary_actual_successor_if_six_siblings h6 hf5 hall z hz
    have hpm : -z ∈ palette (F.map (lift a d hd)) := mem_palette.mpr hp
    rw [palette_map_lift_five F h5 a d hd] at hpm
    obtain ⟨w,hw,he⟩ := Finset.mem_map.mp hpm
    change 3*a+d*w = -z at he
    exact ⟨w,mem_palette.mp hw,he.symm⟩
  obtain ⟨F,hFX,hF5,hFA⟩ := hAffFive
  have existsCoordinate (z : ↥Z) : ∃ w : ℤ, -(z : ℤ) = 3*a+d*w := by
    obtain ⟨w,_,hw⟩ := useTrial F hFX hF5 hFA (z : ℤ) z.property
    exact ⟨w,hw⟩
  let coord (z : ↥Z) : ℤ := Classical.choose (existsCoordinate z)
  have hCoord (z : ↥Z) : -(z : ℤ) = 3*a+d*coord z :=
    Classical.choose_spec (existsCoordinate z)
  let W := (Finset.univ : Finset ↥Z).image coord
  refine ⟨W,?_,?_⟩
  · ext z
    constructor
    · intro hz
      obtain ⟨w,hw,he⟩ := Finset.mem_map.mp hz
      obtain ⟨q,_,hq⟩ := Finset.mem_image.mp (show w ∈ (Finset.univ : Finset ↥Z).image coord from hw)
      change -3*a+(-d)*w = z at he
      rw [← hq] at he
      have eq : (q : ℤ) = z := by
        calc
          (q : ℤ) = -(3*a+d*coord q) := by rw [← hCoord q, neg_neg]
          _ = -3*a+(-d)*coord q := by ring
          _ = z := he
      rw [← eq]
      exact q.property
    · intro hz
      let q : ↥Z := ⟨z,hz⟩
      refine Finset.mem_map.mpr ⟨coord q,Finset.mem_image.mpr ⟨q,Finset.mem_univ _,rfl⟩,?_⟩
      change -3*a+(-d)*coord q = z
      have hc : -z = 3*a+d*coord q := hCoord q
      calc
        -3*a+(-d)*coord q = -(3*a+d*coord q) := by ring
        _ = z := by rw [← hc, neg_neg]
  · intro w hw
    obtain ⟨q,_,hq⟩ := Finset.mem_image.mp (show w ∈ (Finset.univ : Finset ↥Z).image coord from hw)
    intro G hGX hG5 hGA
    obtain ⟨v,hv,he⟩ := useTrial G hGX hG5 hGA (q : ℤ) q.property
    have hc := hCoord q
    have hvw : v = w := (mul_left_cancel₀ hd (show d*v = d*coord q by omega)).trans hq
    rw [← hvw]
    exact hv

end Another.Odd35.FourNonempty
end

section
/- Source unit Odd35FourNonemptyActualCapV1; staged SHA-256 7554efc1ceef4c7bdbcb80c58098c5d61a09d83f0d65ae4fbd181ec96163c5b2. -/

/- Private, uncompiled. The sole remaining geometric input at this
   interface is the upper bound on the ordinary intersection of the
   two fixed extreme trials; no repair or support hypothesis is assumed. -/
namespace Another.Odd35.FourNonempty
open A444ColorBridge

theorem capSevenFromNoDS7 {U Y Z F G : Finset ℤ} {r : ℤ}
    (hr : SignedRep r)
    (hYU : Y ⊆ U) (hZU : Z ⊆ U)
    (hF : F ⊆ U) (hG : G ⊆ U)
    (h5Y : Y.card = 5) (h5F : F.card = 5) (h5G : G.card = 5)
    (hRawF : AllMod F 16 r) (hRawG : AllMod G 16 r)
    (hAffF : Aff F) (hAffG : Aff G)
    (hYSibling : AllMod Y 16 (9*r)) (hZSuccessor : AllMod Z 16 (-3*r))
    (hNo : ¬ Has7 U)
    (hCommon : (palette F ∩ palette G).card ≤ 5) :
    Z.card ≤ 7 := by
  refine capSevenOnActualSuccessors h5Y h5F h5G ?_ ?_ hCommon
  · intro z hz y hy
    exact actual_dichotomy_of_noDS7 hr hRawF h5F hAffF (hYSibling y hy)
      (hZSuccessor z hz) hF (hYU hy) (hZU hz) hNo
  · intro z hz y hy
    exact actual_dichotomy_of_noDS7 hr hRawG h5G hAffG (hYSibling y hy)
      (hZSuccessor z hz) hG (hYU hy) (hZU hz) hNo

end Another.Odd35.FourNonempty
end

section
/- Source unit Odd35SevenSiteExtremeRangesV1; staged SHA-256 a2b05fc17738f90fbaf6ea9f18ee5719f7b14f097d6b44859fffcfe6f4f95992. -/

/- Private, uncompiled contribution to the four-nonempty (5,9,10,11) branch.
   Only the elementary seven-site extreme range estimates belong here. -/
namespace Another.Odd35.FourNonempty

/-- Listed in order: six pair sums, repeated removals of the two middle
    points, repeated removal of the first point, of the last point. -/
def extremeR2 (a b c d : ℤ) : Finset ℤ :=
  {a+b, a+c, a+d, b+c, b+d, c+d, a+c+d-b, a+b+d-c, b+c+d-a, a+b+c-d}

def extremeR3 (a b c d : ℤ) : Finset ℤ :=
  {a+b+c, a+b+d, a+c+d, b+c+d}

private theorem r2UpperOrOutlier {a b c d w : ℤ}
    (hab : a < b) (hbc : b < c) (hcd : c < d) (hw : w ∈ extremeR2 a b c d) :
    w ≤ c+d ∨ w = b+c+d-a := by
  simp only [extremeR2, Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> omega

private theorem r2LowerOrOutlier {a b c d w : ℤ}
    (hab : a < b) (hbc : b < c) (hcd : c < d) (hw : w ∈ extremeR2 a b c d) :
    a+b ≤ w ∨ w = a+b+c-d := by
  simp only [extremeR2, Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> omega

/-- Low quartet a,b,c,u with u=d or e; high quartet v,e,f,g with
    v=d or c. No affine condition is needed in this estimate. -/
theorem sevenSiteR2IntersectionCover {a b c u v e f g : ℤ}
    (hab : a < b) (hbc : b < c) (hcu : c < u) (hue : u ≤ e)
    (hcv : c ≤ v) (hve : v < e) (hef : e < f) (hfg : f < g) :
    extremeR2 a b c u ∩ extremeR2 v e f g ⊆
      ({c+e, b+c+u-a, v+e+f-g} : Finset ℤ) := by
  intro w hw
  obtain ⟨hwL, hwH⟩ := Finset.mem_inter.mp hw
  have hL := r2UpperOrOutlier hab hbc hcu hwL
  have hH := r2LowerOrOutlier hve hef hfg hwH
  simp only [Finset.mem_insert, Finset.mem_singleton]
  omega

theorem sevenSiteR2IntersectionCard_le_three {a b c u v e f g : ℤ}
    (hab : a < b) (hbc : b < c) (hcu : c < u) (hue : u ≤ e)
    (hcv : c ≤ v) (hve : v < e) (hef : e < f) (hfg : f < g) :
    (extremeR2 a b c u ∩ extremeR2 v e f g).card ≤ 3 := by
  refine (Finset.card_le_card (sevenSiteR2IntersectionCover hab hbc hcu hue hcv hve hef hfg)).trans ?_
  have h1 := Finset.card_insert_le (c+e) ({b+c+u-a, v+e+f-g} : Finset ℤ)
  have h2 := Finset.card_insert_le (b+c+u-a) ({v+e+f-g} : Finset ℤ)
  have h3 : ({v+e+f-g} : Finset ℤ).card = 1 := by simp
  change (insert (c+e) (insert (b+c+u-a) ({v+e+f-g} : Finset ℤ))).card ≤ 3
  omega

/-- The input upper/lower coordinates may realize either affine extreme.
    The triple ranges are separated even if the pairs of quartets overlap. -/
theorem sevenSiteR3Disjoint {a b c u v e f g : ℤ}
    (hab : a < b) (hbc : b < c) (hcu : c < u) (hue : u ≤ e)
    (hcv : c ≤ v) (hve : v < e) (hef : e < f) (hfg : f < g) :
    Disjoint (extremeR3 a b c u) (extremeR3 v e f g) := by
  refine Finset.disjoint_left.mpr ?_
  intro w hL hH
  simp only [extremeR3, Finset.mem_insert, Finset.mem_singleton] at hL hH
  rcases hL with hL|hL|hL|hL <;> rcases hH with hH|hH|hH|hH <;> omega

end Another.Odd35.FourNonempty
end

section
/- Source unit Odd35FixedPalettePhaseCountV1; staged SHA-256 9a3639e8fa9ab6fc27ab3922dae6d45eb53620a53adedc6d7714397114ff1d82. -/

/- Private, uncompiled. Given the normalized color split of the two fixed
   trials, close the five-point ordinary palette cover. No repair input. -/
namespace Another.Odd35.FourNonempty

abbrev palettePhaseSplit (P R3 R2 : Finset ℤ) (t p T : ℤ) : Prop :=
  ∀ w ∈ P, (w ∈ R3 ∧ w % 2 = p % 2) ∨
    ((w-t ∈ R2 ∨ w = T-t) ∧ w % 2 = t % 2)

/-- Both opposite-phase alternatives subtract the same t. The two
    exceptional values need not differ from one another or the other three. -/
theorem fixedPaletteIntersectionCover
    {PL PH L3 H3 L2 H2 : Finset ℤ} {t p TL TH x y z : ℤ}
    (hDifferent : p % 2 ≠ t % 2) (hDisj : Disjoint L3 H3)
    (hCover : L2 ∩ H2 ⊆ ({x,y,z} : Finset ℤ))
    (hL : palettePhaseSplit PL L3 L2 t p TL)
    (hH : palettePhaseSplit PH H3 H2 t p TH) :
    PL ∩ PH ⊆ ({t+x,t+y,t+z,TL-t,TH-t} : Finset ℤ) := by
  intro w hw
  obtain ⟨hwL, hwH⟩ := Finset.mem_inter.mp hw
  rcases hL w hwL with l | l <;> rcases hH w hwH with h | h
  · exact (Finset.disjoint_left.mp hDisj l.1 h.1).elim
  · exact (hDifferent (l.2.symm.trans h.2)).elim
  · exact (hDifferent (h.2.symm.trans l.2)).elim
  · simp only [Finset.mem_insert, Finset.mem_singleton]
    rcases l.1 with hl | hl
    · rcases h.1 with hh | hh
      · have hx := hCover (Finset.mem_inter.mpr ⟨hl, hh⟩)
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        omega
      · omega
    · omega

theorem fixedPaletteIntersectionCard_le_five
    {PL PH L3 H3 L2 H2 : Finset ℤ} {t p TL TH x y z : ℤ}
    (hDifferent : p % 2 ≠ t % 2) (hDisj : Disjoint L3 H3)
    (hCover : L2 ∩ H2 ⊆ ({x,y,z} : Finset ℤ))
    (hL : palettePhaseSplit PL L3 L2 t p TL)
    (hH : palettePhaseSplit PH H3 H2 t p TH) :
    (PL ∩ PH).card ≤ 5 :=
  (Finset.card_le_card (fixedPaletteIntersectionCover hDifferent hDisj hCover hL hH)).trans
    Finset.card_le_five

end Another.Odd35.FourNonempty
end

section
/- Source unit Odd35FixedTrialPhaseDecompositionV1; staged SHA-256 f7322b5f676d407b89000da0a38dce9e8ab69ddf9a430ccfacef0e21a230f198. -/

/- Private, uncompiled. Uses the existing Odd35Ports.sumMod forward from
   the private A444ColorBridge working copy. Only normalized trials here. -/
namespace Another.Odd35.FourNonempty
open A444ColorBridge

def trialQuartet (a b c d : ℤ) : Finset ℤ := {a,b,c,d}

def trialTriples (Q : Finset ℤ) : Finset ℤ :=
  Q.map (lift (total Q) (-1) (by decide))

theorem trialQuartetCard {a b c d : ℤ} (hab : a < b) (hbc : b < c) (hcd : c < d) :
    (trialQuartet a b c d).card = 4 := by
  have h1 : a ≠ b := by omega
  have h2 : a ≠ c := by omega
  have h3 : a ≠ d := by omega
  have h4 : b ≠ c := by omega
  have h5 : b ≠ d := by omega
  have h6 : c ≠ d := by omega
  simp [trialQuartet, h1, h2, h3, h4, h5, h6]

private theorem trialQuartetTotal {a b c d : ℤ} (hab : a < b) (hbc : b < c) (hcd : c < d) :
    total (trialQuartet a b c d) = a+b+c+d := by
  have h1 : a ≠ b := by omega
  have h2 : a ≠ c := by omega
  have h3 : a ≠ d := by omega
  have h4 : b ≠ c := by omega
  have h5 : b ≠ d := by omega
  have h6 : c ≠ d := by omega
  simp [trialQuartet, total, h1, h2, h3, h4, h5, h6, add_assoc]

theorem trialQuartetPalette {a b c d : ℤ} (hab : a < b) (hbc : b < c) (hcd : c < d) :
    palette (trialQuartet a b c d) = extremeR2 a b c d := by
  have hT := trialQuartetTotal hab hbc hcd
  ext w
  constructor
  · intro hw
    obtain ⟨x,hx,y,hy,he⟩ := mem_palette.mp hw
    rw [hT] at he
    simp only [trialQuartet, Finset.mem_insert, Finset.mem_singleton] at hx hy
    simp only [extremeR2, Finset.mem_insert, Finset.mem_singleton]
    rcases hx with hx|hx|hx|hx <;> rcases hy with hy|hy|hy|hy <;> omega
  · intro hw
    have put (x y : ℤ) (hx : x ∈ trialQuartet a b c d)
        (hy : y ∈ trialQuartet a b c d) (he : w = a+b+c+d-x-y) :
        w ∈ palette (trialQuartet a b c d) :=
      mem_palette.mpr ⟨x,hx,y,hy,by rw [hT]; exact he⟩
    simp only [extremeR2, Finset.mem_insert, Finset.mem_singleton] at hw
    rcases hw with h|h|h|h|h|h|h|h|h|h
    · exact put c d (by simp [trialQuartet]) (by simp [trialQuartet]) (by omega)
    · exact put b d (by simp [trialQuartet]) (by simp [trialQuartet]) (by omega)
    · exact put b c (by simp [trialQuartet]) (by simp [trialQuartet]) (by omega)
    · exact put a d (by simp [trialQuartet]) (by simp [trialQuartet]) (by omega)
    · exact put a c (by simp [trialQuartet]) (by simp [trialQuartet]) (by omega)
    · exact put a b (by simp [trialQuartet]) (by simp [trialQuartet]) (by omega)
    · exact put b b (by simp [trialQuartet]) (by simp [trialQuartet]) (by omega)
    · exact put c c (by simp [trialQuartet]) (by simp [trialQuartet]) (by omega)
    · exact put a a (by simp [trialQuartet]) (by simp [trialQuartet]) (by omega)
    · exact put d d (by simp [trialQuartet]) (by simp [trialQuartet]) (by omega)

theorem trialQuartetTriples {a b c d : ℤ} (hab : a < b) (hbc : b < c) (hcd : c < d) :
    trialTriples (trialQuartet a b c d) = extremeR3 a b c d := by
  have hT := trialQuartetTotal hab hbc hcd
  ext w
  constructor
  · intro hw
    obtain ⟨x,hx,he⟩ := Finset.mem_map.mp
      (show w ∈ (trialQuartet a b c d).map (lift (total (trialQuartet a b c d)) (-1) (by decide)) from hw)
    change total (trialQuartet a b c d) + (-1 : ℤ)*x = w at he
    rw [hT] at he
    simp only [trialQuartet, Finset.mem_insert, Finset.mem_singleton] at hx
    simp only [extremeR3, Finset.mem_insert, Finset.mem_singleton]
    rcases hx with h|h|h|h <;> omega
  · intro hw
    have put (x : ℤ) (hx : x ∈ trialQuartet a b c d)
        (he : a+b+c+d+(-1 : ℤ)*x = w) : w ∈ trialTriples (trialQuartet a b c d) := by
      refine Finset.mem_map.mpr ⟨x,hx,?_⟩
      change total (trialQuartet a b c d) + (-1 : ℤ)*x = w
      rwa [hT]
    simp only [extremeR3, Finset.mem_insert, Finset.mem_singleton] at hw
    rcases hw with h|h|h|h
    · exact put d (by simp [trialQuartet]) (by omega)
    · exact put c (by simp [trialQuartet]) (by omega)
    · exact put b (by simp [trialQuartet]) (by omega)
    · exact put a (by simp [trialQuartet]) (by omega)

/-- Split all two removals, including twice the minority point t.
    The two other-phase pieces retain the same translation t. -/
theorem normalizedTrialPhaseSplit {Q : Finset ℤ} {t p : ℤ}
    (h4 : Q.card = 4) (hColor : AllMod Q 2 p) (hne : t % 2 ≠ p % 2) :
    palettePhaseSplit (palette (insert t Q)) (trialTriples Q) (palette Q) t p (total Q) := by
  have ht : t ∉ Q := fun h => hne (hColor t h)
  have hSum : total (insert t Q) = t + total Q := by simp [total, ht]
  have hEvenM := Odd35Ports.sumMod Q hColor
  rw [h4] at hEvenM
  have hEven : total Q % 2 = 0 := by
    change total Q % 2 = (4*p) % 2 at hEvenM
    omega
  intro w hw
  obtain ⟨x,hxInsert,y,hyInsert,hW⟩ := mem_palette.mp hw
  rw [hSum] at hW
  rcases Finset.mem_insert.mp hxInsert with rfl | hx <;>
    rcases Finset.mem_insert.mp hyInsert with rfl | hy
  · exact Or.inr ⟨Or.inr (by omega), by omega⟩
  · refine Or.inl ⟨?_, ?_⟩
    · refine Finset.mem_map.mpr ⟨y,hy,?_⟩
      change total Q + (-1 : ℤ)*y = w
      omega
    · have hy' := hColor y hy
      omega
  · refine Or.inl ⟨?_, ?_⟩
    · refine Finset.mem_map.mpr ⟨x,hx,?_⟩
      change total Q + (-1 : ℤ)*x = w
      omega
    · have hx' := hColor x hx
      omega
  · refine Or.inr ⟨Or.inl (mem_palette.mpr ⟨x,hx,y,hy,by omega⟩), ?_⟩
    have hx' := hColor x hx
    have hy' := hColor y hy
    omega

theorem normalizedFixedExtremeIntersection_le_five {a b c u v e f g t p : ℤ}
    (hab : a < b) (hbc : b < c) (hcu : c < u) (hue : u ≤ e)
    (hcv : c ≤ v) (hve : v < e) (hef : e < f) (hfg : f < g)
    (hl : AllMod (trialQuartet a b c u) 2 p)
    (hh : AllMod (trialQuartet v e f g) 2 p) (ht : t % 2 ≠ p % 2) :
    (palette (insert t (trialQuartet a b c u)) ∩
      palette (insert t (trialQuartet v e f g))).card ≤ 5 := by
  have hL := normalizedTrialPhaseSplit (trialQuartetCard hab hbc hcu) hl ht
  have hH := normalizedTrialPhaseSplit (trialQuartetCard hve hef hfg) hh ht
  change palettePhaseSplit _ (trialTriples (trialQuartet a b c u))
    (palette (trialQuartet a b c u)) t p (total (trialQuartet a b c u)) at hL
  change palettePhaseSplit _ (trialTriples (trialQuartet v e f g))
    (palette (trialQuartet v e f g)) t p (total (trialQuartet v e f g)) at hH
  rw [trialQuartetTriples hab hbc hcu, trialQuartetPalette hab hbc hcu] at hL
  rw [trialQuartetTriples hve hef hfg, trialQuartetPalette hve hef hfg] at hH
  have hne : p % 2 ≠ t % 2 := fun h => ht h.symm
  exact fixedPaletteIntersectionCard_le_five hne
    (sevenSiteR3Disjoint hab hbc hcu hue hcv hve hef hfg)
    (sevenSiteR2IntersectionCover hab hbc hcu hue hcv hve hef hfg) hL hH

end Another.Odd35.FourNonempty
end

section
/- Source unit Odd35RepairedTenOccupancyPortV1; staged SHA-256 90b3ad5116663b46dcc4ff00f160cab1269ed6833fdaa62272bdf00ff8906346. -/

/- Private, uncompiled. This fills the cap in the repairedTen field once
   the incoming 9→10 phase propagation has supplied the actual extreme
   normalized trials. It does not alter Astra-3's occupancy module or
   make any claim for one-empty occupancies. -/
namespace Another.Odd35.FourNonempty
open A444ColorBridge

/-- Selected actual points on the normalized ten-lift B. The possible
    u,v come from two extreme AFF choices among the seven-site phase.
    The third minority site is not needed. Both trials use the same t
    and the same coordinate map. -/
structure RepairedTenTrials (B : Finset ℤ) where
  X : Finset ℤ
  base : ℤ
  scale : ℤ
  scale_ne : scale ≠ 0
  raw_eq : X.map (lift base scale scale_ne) = B
  a : ℤ
  b : ℤ
  c : ℤ
  u : ℤ
  v : ℤ
  e : ℤ
  f : ℤ
  g : ℤ
  t : ℤ
  p : ℤ
  hab : a < b
  hbc : b < c
  hcu : c < u
  hue : u ≤ e
  hcv : c ≤ v
  hve : v < e
  hef : e < f
  hfg : f < g
  lowSub : trialQuartet a b c u ⊆ X
  highSub : trialQuartet v e f g ⊆ X
  minorityMem : t ∈ X
  lowPhase : AllMod (trialQuartet a b c u) 2 p
  highPhase : AllMod (trialQuartet v e f g) 2 p
  minorityPhase : t % 2 ≠ p % 2
  lowAff : Aff (trialQuartet a b c u)
  highAff : Aff (trialQuartet v e f g)

/-- The two genuine AFF5 trials in one common raw coordinate frame.
    This is purely geometric and does not use a sibling count. -/
theorem actualFixedTrialsWithCommonFive {B : Finset ℤ} (E : RepairedTenTrials B) :
    ∃ F G : Finset ℤ,
      F ⊆ B ∧ G ⊆ B ∧ F.card = 5 ∧ G.card = 5 ∧ Aff F ∧ Aff G ∧
      (palette F ∩ palette G).card ≤ 5 := by
  let K := trialQuartet E.a E.b E.c E.u
  let L := trialQuartet E.v E.e E.f E.g
  let F := insert E.t K
  let G := insert E.t L
  let M := lift E.base E.scale E.scale_ne
  have htK : E.t ∉ K := fun ht => E.minorityPhase (E.lowPhase E.t ht)
  have htL : E.t ∉ L := fun ht => E.minorityPhase (E.highPhase E.t ht)
  have h4K : K.card = 4 := trialQuartetCard E.hab E.hbc E.hcu
  have h4L : L.card = 4 := trialQuartetCard E.hve E.hef E.hfg
  have h5F : F.card = 5 := by
    change (insert E.t K).card = 5
    rw [Finset.card_insert_of_notMem htK, h4K] <;> decide
  have h5G : G.card = 5 := by
    change (insert E.t L).card = 5
    rw [Finset.card_insert_of_notMem htL, h4L] <;> decide
  have insertSub (Q : Finset ℤ) (hQ : Q ⊆ E.X) : insert E.t Q ⊆ E.X := by
    intro x hx
    rcases Finset.mem_insert.mp hx with rfl | h
    · exact E.minorityMem
    · exact hQ h
  have toRaw (Q : Finset ℤ) (hQ : Q ⊆ E.X) : Q.map M ⊆ B := by
    have hMap : E.X.map M = B := E.raw_eq
    intro x hx
    have hxFrame : x ∈ E.X.map M := by
      obtain ⟨u,hu,hux⟩ := Finset.mem_map.mp hx
      exact Finset.mem_map.mpr ⟨u,hQ hu,hux⟩
    exact Eq.subst (motive := fun C : Finset ℤ => x ∈ C) hMap hxFrame
  have hFB : F.map M ⊆ B := toRaw F (insertSub K E.lowSub)
  have hGB : G.map M ⊆ B := toRaw G (insertSub L E.highSub)
  have hAF : Aff F := aff_insert_other_color E.lowPhase E.minorityPhase E.lowAff
  have hAG : Aff G := aff_insert_other_color E.highPhase E.minorityPhase E.highAff
  have h5Fm : (F.map M).card = 5 := by simpa only [Finset.card_map] using h5F
  have h5Gm : (G.map M).card = 5 := by simpa only [Finset.card_map] using h5G
  have hNorm : (palette F ∩ palette G).card ≤ 5 :=
    normalizedFixedExtremeIntersection_le_five E.hab E.hbc E.hcu E.hue
      E.hcv E.hve E.hef E.hfg E.lowPhase E.highPhase E.minorityPhase
  have hRaw : (palette (F.map M) ∩ palette (G.map M)).card ≤ 5 := by
    change (palette (F.map (lift E.base E.scale E.scale_ne)) ∩
      palette (G.map (lift E.base E.scale E.scale_ne))).card ≤ 5
    rw [common_palette_card_eq_under_lift F G h5F h5G E.base E.scale E.scale_ne]
    exact hNorm
  exact ⟨F.map M,G.map M,hFB,hGB,h5Fm,h5Gm,
    aff_lift E.scale_ne hAF,aff_lift E.scale_ne hAG,hRaw⟩

theorem capSevenOfActualFixedTrials {B Y Z U : Finset ℤ} {r : ℤ}
    (E : RepairedTenTrials B) (hr : SignedRep r)
    (hBU : B ⊆ U) (hYU : Y ⊆ U) (hZU : Z ⊆ U)
    (hB : AllMod B 16 r)
    (hY : AllMod Y 16 (9*r)) (hZ : AllMod Z 16 (-3*r))
    (h5Y : Y.card = 5) (hNo : ¬ Has7 U) : Z.card ≤ 7 := by
  obtain ⟨F,G,hFB,hGB,hF5,hG5,hFA,hGA,hCommon⟩ :=
    actualFixedTrialsWithCommonFive E
  exact capSevenFromNoDS7 hr hYU hZU (hFB.trans hBU) (hGB.trans hBU) h5Y hF5 hG5
    (fun w hw => hB w (hFB hw)) (fun w hw => hB w (hGB hw))
    hFA hGA hY hZ hNo hCommon

/-- Exact proposition of Occupancy.Edge A.card B.card C.card D.card's
    repairedTen field. This handles B→C, with D the sibling of B.
    The incoming A→B geometry chooses the trials, not the weak arithmetic. -/
theorem repairedTenFieldFromTrials {A B C D U : Finset ℤ} {rB : ℤ}
    (hr : SignedRep rB)
    (hBU : B ⊆ U) (hCU : C ⊆ U) (hDU : D ⊆ U)
    (hB : AllMod B 16 rB)
    (hC : AllMod C 16 (-3*rB)) (hD : AllMod D 16 (9*rB))
    (hNo : ¬ Has7 U)
    (trialProvider : 6 ≤ C.card → D.card = 5 → A.card = 9 → B.card = 10 →
      Nonempty (RepairedTenTrials B)) :
    6 ≤ C.card → D.card = 5 → A.card = 9 → B.card = 10 → C.card ≤ 7 := by
  intro hc hd ha hb
  obtain ⟨E⟩ := trialProvider hc hd ha hb
  exact capSevenOfActualFixedTrials E hr hBU hDU hCU hB hD hC hd hNo

end Another.Odd35.FourNonempty
end

section
/- Source unit Odd35AffineQuartetCriterionV1; staged SHA-256 2155f087275af6d83e3c3b4b1c092956bc947d8dd5a4b6f3a50126ba8c56aa82. -/

/- Private, uncompiled. Pure four-point affinity criterion for the
   seven-site extreme trial choices. No occupancy or palette proof here. -/
namespace Another.Odd35.FourNonempty
open A444ColorBridge

private theorem swapPair (x y : ℤ) : ({x,y} : Finset ℤ) = {y,x} := by
  ext z
  simp [or_comm]

private theorem twoInQuartet {S : Finset ℤ} {a b c d : ℤ}
    (hS : S ⊆ trialQuartet a b c d) (h2 : S.card = 2) :
    S = {a,b} ∨ S = {a,c} ∨ S = {a,d} ∨
    S = {b,c} ∨ S = {b,d} ∨ S = {c,d} := by
  obtain ⟨x,y,hne,e⟩ := Finset.card_eq_two.mp h2
  have hx : x ∈ trialQuartet a b c d := hS (by rw [e]; simp)
  have hy : y ∈ trialQuartet a b c d := hS (by rw [e]; simp)
  rw [e]
  simp only [trialQuartet, Finset.mem_insert, Finset.mem_singleton] at hx hy
  rcases hx with rfl|rfl|rfl|rfl <;> rcases hy with rfl|rfl|rfl|rfl <;>
    first | exact (hne rfl).elim | simp [swapPair]

/-- Equal selected cardinalities and sums determine a subset of a strictly
    ordered quartet, provided its only possible pair-sum tie is absent. -/
theorem affine_trialQuartet_of_no_middle_tie {a b c d : ℤ}
    (hab : a < b) (hbc : b < c) (hcd : c < d) (hn : a+d ≠ b+c) :
    Aff (trialQuartet a b c d) := by
  let Q := trialQuartet a b c d
  have hQ : Q.card = 4 := trialQuartetCard hab hbc hcd
  change Aff Q
  intro S T hs ht hCard hSum
  have hLe := Finset.card_le_card hs
  have hSizes : S.card = 0 ∨ S.card = 1 ∨ S.card = 2 ∨ S.card = 3 ∨ S.card = 4 := by omega
  rcases hSizes with h0|h1|h2|h3|h4
  · have es := Finset.card_eq_zero.mp h0
    have et := Finset.card_eq_zero.mp (hCard.symm.trans h0)
    exact es.trans et.symm
  · obtain ⟨s,es⟩ := Finset.card_eq_one.mp h1
    obtain ⟨t,et⟩ := Finset.card_eq_one.mp (hCard.symm.trans h1)
    have e : s = t := by simpa [es, et, total] using hSum
    rw [es, et, e]
  · have h1 : a ≠ b := by omega
    have h2' : a ≠ c := by omega
    have h3' : a ≠ d := by omega
    have h4' : b ≠ c := by omega
    have h5' : b ≠ d := by omega
    have h6' : c ≠ d := by omega
    rcases twoInQuartet hs h2 with es|es|es|es|es|es <;>
      rcases twoInQuartet ht (hCard.symm.trans h2) with et|et|et|et|et|et <;>
      rw [es,et] at hSum ⊢ <;>
      simp [total,h1,h2',h3',h4',h5',h6'] at hSum <;> omega
  · have hs1 : (Q \ S).card = 1 := by
      rw [Finset.card_sdiff_of_subset hs, hQ, h3] <;> decide
    have ht1 : (Q \ T).card = 1 := by
      rw [Finset.card_sdiff_of_subset ht, hQ, hCard.symm.trans h3] <;> decide
    obtain ⟨s,es⟩ := Finset.card_eq_one.mp hs1
    obtain ⟨t,et⟩ := Finset.card_eq_one.mp ht1
    have sums : total (Q \ S) + total S = total Q := Finset.sum_sdiff hs
    have sumt : total (Q \ T) + total T = total Q := Finset.sum_sdiff ht
    rw [es] at sums
    rw [et] at sumt
    have eq : s = t := by
      simp only [total, Finset.sum_singleton, id_eq] at sums sumt hSum
      omega
    have he : Q \ S = Q \ T := by rw [es,et,eq]
    ext x
    by_cases hx : x ∈ Q
    · have hmem := congrArg (fun V : Finset ℤ => x ∈ V) he
      simp only [Finset.mem_sdiff, hx, true_and] at hmem
      tauto
    · have h1' : x ∉ S := fun hh => hx (hs hh)
      have h2' : x ∉ T := fun hh => hx (ht hh)
      simp [h1', h2']
  · have es : S = Q := Finset.eq_of_subset_of_card_le hs (by omega)
    have et : T = Q := Finset.eq_of_subset_of_card_le ht (by omega)
    exact es.trans et.symm

end Another.Odd35.FourNonempty
end

section
/- Source unit Odd35RepairedTenTrialProviderV1; staged SHA-256 c1fecb2fc16658ed81f66372baae330fe8777c180a24afb4515966cb646ef352. -/

/- Private, uncompiled. Supply the actual witnesses after the 9→10
   phase transport. Do not reprove the incoming J or phase propagation. -/
namespace Another.Odd35.FourNonempty
open A444ColorBridge

theorem repairedTenTrialsFromSevenPhase {B X : Finset ℤ} {base scale p : ℤ}
    (hd : scale ≠ 0) (hRaw : X.map (lift base scale hd) = B)
    (h7 : (X.filter (fun x => x % 2 = p % 2)).card = 7)
    (hMinority : ∃ t ∈ X, t % 2 ≠ p % 2) :
    Nonempty (RepairedTenTrials B) := by
  let Maj := X.filter (fun x => x % 2 = p % 2)
  let ord := Maj.orderEmbOfFin h7
  have hMem (i : Fin 7) : ord i ∈ Maj := Finset.orderEmbOfFin_mem Maj h7 i
  let a := ord 0
  let b := ord 1
  let c := ord 2
  let d := ord 3
  let e := ord 4
  let f := ord 5
  let g := ord 6
  have hab : a < b := ord.strictMono (show (0 : Fin 7) < 1 by decide)
  have hbc : b < c := ord.strictMono (show (1 : Fin 7) < 2 by decide)
  have hcd : c < d := ord.strictMono (show (2 : Fin 7) < 3 by decide)
  have hde : d < e := ord.strictMono (show (3 : Fin 7) < 4 by decide)
  have hef : e < f := ord.strictMono (show (4 : Fin 7) < 5 by decide)
  have hfg : f < g := ord.strictMono (show (5 : Fin 7) < 6 by decide)
  let u := if a+d ≠ b+c then d else e
  let v := if d+g ≠ e+f then d else c
  have hu : u = d ∨ u = e := by
    by_cases h : a+d ≠ b+c <;> simp [u,h]
  have hv : v = d ∨ v = c := by
    by_cases h : d+g ≠ e+f <;> simp [v,h]
  have hcu : c < u := by rcases hu with h|h <;> omega
  have hue : u ≤ e := by rcases hu with h|h <;> omega
  have hcv : c ≤ v := by rcases hv with h|h <;> omega
  have hve : v < e := by rcases hv with h|h <;> omega
  have hAffL : Aff (trialQuartet a b c u) := by
    by_cases h : a+d ≠ b+c
    · simpa [u,h] using affine_trialQuartet_of_no_middle_tie hab hbc hcd h
    · have tie : a+d = b+c := by
        by_contra hn
        exact h hn
      simp only [u, if_neg h]
      exact affine_trialQuartet_of_no_middle_tie hab hbc (by omega) (by omega)
  have hAffH : Aff (trialQuartet v e f g) := by
    by_cases h : d+g ≠ e+f
    · simpa [v,h] using affine_trialQuartet_of_no_middle_tie hde hef hfg h
    · have tie : d+g = e+f := by
        by_contra hn
        exact h hn
      simp only [v, if_neg h]
      exact affine_trialQuartet_of_no_middle_tie (by omega) hef hfg (by omega)
  have huM : u ∈ Maj := by
    rcases hu with h|h
    · rw [h]; exact hMem 3
    · rw [h]; exact hMem 4
  have hvM : v ∈ Maj := by
    rcases hv with h|h
    · rw [h]; exact hMem 3
    · rw [h]; exact hMem 2
  have hLowM : trialQuartet a b c u ⊆ Maj := by
    intro x hx
    simp only [trialQuartet, Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl|rfl|rfl|rfl
    · exact hMem 0
    · exact hMem 1
    · exact hMem 2
    · exact huM
  have hHighM : trialQuartet v e f g ⊆ Maj := by
    intro x hx
    simp only [trialQuartet, Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl|rfl|rfl|rfl
    · exact hvM
    · exact hMem 4
    · exact hMem 5
    · exact hMem 6
  obtain ⟨t, htX, htP⟩ := hMinority
  exact ⟨{
    X := X, base := base, scale := scale, scale_ne := hd, raw_eq := hRaw
    a := a, b := b, c := c, u := u, v := v, e := e, f := f, g := g
    t := t, p := p
    hab := hab, hbc := hbc, hcu := hcu, hue := hue
    hcv := hcv, hve := hve, hef := hef, hfg := hfg
    lowSub := fun _ hx => (Finset.mem_filter.mp (hLowM hx)).1
    highSub := fun _ hx => (Finset.mem_filter.mp (hHighM hx)).1
    minorityMem := htX
    lowPhase := fun _ hx => (Finset.mem_filter.mp (hLowM hx)).2
    highPhase := fun _ hx => (Finset.mem_filter.mp (hHighM hx)).2
    minorityPhase := htP, lowAff := hAffL, highAff := hAffH
  }⟩

/-- The incoming mixed phase cap is 3/8 up to swap. The now nonempty
    sibling of B gives the extra cap 7 on the larger normalized color.
    Together with actual card B = 10 these are exactly a 7+3 split. -/
theorem repairedTenTrialsFromPolarCaps {B X : Finset ℤ} {base scale small : ℤ}
    (hd : scale ≠ 0) (hRaw : X.map (lift base scale hd) = B) (hTen : B.card = 10)
    (hSmall : (X.filter (fun x => x % 2 = small % 2)).card ≤ 3)
    (hOther : (X.filter (fun x => x % 2 ≠ small % 2)).card ≤ 7) :
    Nonempty (RepairedTenTrials B) := by
  let S := X.filter (fun x => x % 2 = small % 2)
  let L := X.filter (fun x => x % 2 ≠ small % 2)
  have hX : X.card = 10 := by
    have h := congrArg Finset.card hRaw
    simpa only [Finset.card_map] using h.trans hTen
  have hPart : S.card + L.card = X.card :=
    Finset.card_filter_add_card_filter_not (s := X) (fun x => x % 2 = small % 2)
  have hS : S.card ≤ 3 := hSmall
  have hL : L.card ≤ 7 := hOther
  have hL7 : L.card = 7 := by omega
  have hS3 : S.card = 3 := by omega
  let p : ℤ := 1 - small % 2
  have e : X.filter (fun w => w % 2 = p % 2) = L := by
    ext w
    simp only [L, Finset.mem_filter]
    constructor
    · rintro ⟨hw, hp⟩
      refine ⟨hw, ?_⟩
      dsimp [p] at hp
      omega
    · rintro ⟨hw, hp⟩
      refine ⟨hw, ?_⟩
      dsimp [p]
      omega
  have h7 : (X.filter (fun w => w % 2 = p % 2)).card = 7 := by rw [e,hL7]
  obtain ⟨t, ht⟩ := Finset.card_pos.mp (show 0 < S.card by omega)
  obtain ⟨htX, htSmall⟩ := Finset.mem_filter.mp
    (show t ∈ X.filter (fun w => w % 2 = small % 2) from ht)
  exact repairedTenTrialsFromSevenPhase hd hRaw h7 ⟨t,htX,by
    dsimp [p]
    omega⟩

/-- The remaining input is precisely the already-derived incoming phase
    certificate. Expose the Occupancy.Edge repairedTen proposition without
    any separate trial selection hypothesis. -/
theorem repairedTenFieldFromIncomingPolarCaps {A B C D U : Finset ℤ} {rB : ℤ}
    (hr : SignedRep rB) (hBU : B ⊆ U) (hCU : C ⊆ U) (hDU : D ⊆ U)
    (hB : AllMod B 16 rB) (hC : AllMod C 16 (-3*rB)) (hD : AllMod D 16 (9*rB))
    (hNo : ¬ Has7 U)
    (incoming : 6 ≤ C.card → D.card = 5 → A.card = 9 → B.card = 10 →
      ∃ (X : Finset ℤ) (base scale small : ℤ) (hd : scale ≠ 0),
        X.map (lift base scale hd) = B ∧
        (X.filter (fun x => x % 2 = small % 2)).card ≤ 3 ∧
        (X.filter (fun x => x % 2 ≠ small % 2)).card ≤ 7) :
    6 ≤ C.card → D.card = 5 → A.card = 9 → B.card = 10 → C.card ≤ 7 := by
  refine repairedTenFieldFromTrials (A := A) hr hBU hCU hDU hB hC hD hNo ?_
  intro hc hd ha hb
  obtain ⟨X, base, scale, small, hscale, hRaw, hs, ho⟩ := incoming hc hd ha hb
  exact repairedTenTrialsFromPolarCaps hscale hRaw hb hs ho

end Another.Odd35.FourNonempty
end

section
/- Source unit Odd35IncomingNinePolarV1; staged SHA-256 292a360fe26d1a34d1cd13daed5d5ca4f6033da23b481de836ff5baafaa41b33. -/

/- Private, uncompiled. The three local fields are the elementary
   revised Odd35 clauses, not the old finite J9 certificate.
   This file connects those exact local ports to actual 9→10 successors. -/
namespace Another.Odd35.FourNonempty
open A444ColorBridge

abbrev dualColor (X : Finset ℤ) (p : ℤ) : Finset ℤ :=
  X.filter (fun x => x % 2 ≠ p % 2)

abbrev IncomingAffFive : Prop :=
  ∀ X : Finset ℤ, 8 ≤ X.card → ∃ F : Finset ℤ, F ⊆ X ∧ F.card = 5 ∧ Aff F

abbrev IncomingNoAffineSix (X : Finset ℤ) : Prop :=
  ¬ ∃ F : Finset ℤ, F ⊆ X ∧ F.card = 6 ∧ Aff F

structure RevisedOrdinaryNineCaps : Prop where
  sevenTwo : ∀ (X W : Finset ℤ) (p : ℤ),
    (color X p).card = 7 → (dualColor X p).card = 2 →
    (∀ w ∈ W, InJ X w) → W.card ≤ 5
  sixThree : ∀ (X W : Finset ℤ) (p : ℤ),
    (color X p).card = 6 → (dualColor X p).card = 3 →
    (∀ w ∈ W, InJ X w) → W.card ≤ 8
  fiveFour : ∀ (X W : Finset ℤ) (p : ℤ),
    (color X p).card = 5 → (dualColor X p).card = 4 →
    (∀ w ∈ W, InJ X w) → (color W p).card ≤ 3 ∧ (dualColor W p).card ≤ 8

private theorem dual_zero (X : Finset ℤ) : dualColor X 0 = color X 1 := by
  have key (x : ℤ) : x % 2 ≠ (0 : ℤ) % 2 ↔ x % 2 = (1 : ℤ) % 2 := by omega
  ext x
  simp [dualColor,color,key]

private theorem dual_one (X : Finset ℤ) : dualColor X 1 = color X 0 := by
  have key (x : ℤ) : x % 2 ≠ (1 : ℤ) % 2 ↔ x % 2 = (0 : ℤ) % 2 := by omega
  ext x
  simp [dualColor,color,key]

/-- The low-colour cap 3 has the colour p of the five-point source
    class. The missing 7+2 and 6+3 cases are disposed of before choosing p. -/
theorem revisedNinePolarity (caps : RevisedOrdinaryNineCaps)
    {X W : Finset ℤ} (h9 : X.card = 9)
    (hX0 : (color X 0).card ≤ 7) (hX1 : (color X 1).card ≤ 7)
    (hBig : 9 ≤ W.card) (hJ : ∀ w ∈ W, InJ X w) :
    ∃ p : ℤ, (color W p).card ≤ 3 ∧ (dualColor W p).card ≤ 8 := by
  have hPart := color_partition_card X
  have cases : (color X 0).card = 7 ∨ (color X 0).card = 6 ∨
      (color X 0).card = 5 ∨ (color X 0).card = 4 ∨
      (color X 0).card = 3 ∨ (color X 0).card = 2 := by omega
  rcases cases with h|h|h|h|h|h
  · have bad := caps.sevenTwo X W 0 h (by rw [dual_zero]; omega) hJ
    omega
  · have bad := caps.sixThree X W 0 h (by rw [dual_zero]; omega) hJ
    omega
  · exact ⟨0,caps.fiveFour X W 0 h (by rw [dual_zero]; omega) hJ⟩
  · exact ⟨1,caps.fiveFour X W 1 (by omega) (by simpa [dual_one] using h) hJ⟩
  · have bad := caps.sixThree X W 1 (by omega) (by simpa [dual_one] using h) hJ
    omega
  · have bad := caps.sevenTwo X W 1 (by omega) (by simpa [dual_one] using h) hJ
    omega

private theorem noSix_of_affine_coordinates {X Raw : Finset ℤ} {a d : ℤ}
    (hd : d ≠ 0) (hEq : X.map (lift a d hd) = Raw) (hNo : IncomingNoAffineSix Raw) :
    IncomingNoAffineSix X := by
  rintro ⟨F,hF,h6,hAff⟩
  apply hNo
  refine ⟨F.map (lift a d hd),?_,by simpa only [Finset.card_map] using h6,aff_lift hd hAff⟩
  rw [← hEq]
  intro x hx
  obtain ⟨y,hy,rfl⟩ := Finset.mem_map.mp hx
  exact Finset.mem_map.mpr ⟨y,hF hy,rfl⟩

/-- A nonempty opposite color enables parity extension of an AFF5.
    The whole X, rather than each color alone, is assumed AFF6-free. -/
theorem opposite_color_cap7 (aff5 : IncomingAffFive) {X : Finset ℤ} {p : ℤ}
    (hNo : IncomingNoAffineSix X) (hColor : (color X p).Nonempty) :
    (dualColor X p).card ≤ 7 := by
  by_contra hBad
  obtain ⟨t,ht⟩ := hColor
  obtain ⟨F,hF,h5,hAff⟩ := aff5 (dualColor X p) (by omega)
  have ht' := Finset.mem_filter.mp ht
  have hNot : t ∉ F := fun htF => (Finset.mem_filter.mp (hF htF)).2 ht'.2
  have hCol : AllMod F 2 (1-p%2) := by
    intro x hx
    have hOpp := (Finset.mem_filter.mp (hF hx)).2
    omega
  have hOther : t % 2 ≠ (1-p%2) % 2 := by
    have h := ht'.2
    omega
  apply hNo
  refine ⟨insert t F,?_,?_,aff_insert_other_color hCol hOther hAff⟩
  · intro x hx
    rcases Finset.mem_insert.mp hx with rfl | hh
    · exact ht'.1
    · exact (Finset.mem_filter.mp (hF hh)).1
  · rw [Finset.card_insert_of_notMem hNot,h5] <;> decide

/-- Incoming witness for at least nine actual successors. Raws are A→B,
    with C the sibling of A. Raw B's AFF6-free fact comes from its own
    sibling. This is shared by the 9→9 and 9→10 consumers. -/
theorem actual_nine_to_large_polar_caps
    (caps : RevisedOrdinaryNineCaps) (aff5 : IncomingAffFive)
    {A B C U : Finset ℤ} {rA : ℤ} (hr : SignedRep rA)
    (hAU : A ⊆ U) (hBU : B ⊆ U) (hCU : C ⊆ U)
    (hA : AllMod A 16 rA) (hB : AllMod B 16 (-3*rA)) (hC : AllMod C 16 (9*rA))
    (hA9 : A.card = 9) (hB9 : 9 ≤ B.card) (hC6 : 6 ≤ C.card)
    (hNo : ¬ Has7 U) (hNoSixA : IncomingNoAffineSix A) (hNoSixB : IncomingNoAffineSix B) :
    ∃ (W : Finset ℤ) (base scale small : ℤ) (hd : scale ≠ 0),
      W.map (lift base scale hd) = B ∧
      (color W small).card ≤ 3 ∧ (dualColor W small).card ≤ 7 := by
  obtain ⟨a,d,hd,X,_,hAX,hX0,hX1⟩ := exists_two_color_coordinates A (by omega)
  have hX9 : X.card = 9 := by
    have h := congrArg Finset.card hAX.symm
    simpa only [Finset.card_map] using h.trans hA9
  have hNoX : IncomingNoAffineSix X := noSix_of_affine_coordinates hd hAX.symm hNoSixA
  have h0 := opposite_color_cap7 aff5 hNoX hX1
  have h1 := opposite_color_cap7 aff5 hNoX hX0
  rw [dual_one] at h0
  rw [dual_zero] at h1
  have hAvail := aff5 X (by omega)
  obtain ⟨W,hWB,hJ⟩ := actual_ordinary_J_image (X := X) (Y := C) (Z := B) (U := U) (a := a) hd hr
    (by simpa only [← hAX] using hAU) hCU hBU
    (by simpa only [← hAX] using hA) hC hB hC6 hNo hAvail
  have hW9 : 9 ≤ W.card := by
    have e := congrArg Finset.card hWB
    rw [Finset.card_map] at e
    omega
  obtain ⟨p, hp3, hp8⟩ := revisedNinePolarity caps hX9 h0 h1 hW9 hJ
  have hPart : (color W p).card + (dualColor W p).card = W.card :=
    Finset.card_filter_add_card_filter_not (s := W) (fun x => x % 2 = p % 2)
  have hNon : (color W p).Nonempty := Finset.card_pos.mp (by omega)
  have hNoW : IncomingNoAffineSix W :=
    noSix_of_affine_coordinates (neg_ne_zero.mpr hd) hWB hNoSixB
  have hp7 := opposite_color_cap7 aff5 hNoW hNon
  exact ⟨W,-3*a,-d,p,neg_ne_zero.mpr hd,hWB,hp3,hp7⟩

/-- The original 9→10 incoming interface, unchanged at its callers. -/
theorem actual_nine_to_ten_polar_caps
    (caps : RevisedOrdinaryNineCaps) (aff5 : IncomingAffFive)
    {A B C U : Finset ℤ} {rA : ℤ} (hr : SignedRep rA)
    (hAU : A ⊆ U) (hBU : B ⊆ U) (hCU : C ⊆ U)
    (hA : AllMod A 16 rA) (hB : AllMod B 16 (-3*rA)) (hC : AllMod C 16 (9*rA))
    (hA9 : A.card = 9) (hB10 : B.card = 10) (hC6 : 6 ≤ C.card)
    (hNo : ¬ Has7 U) (hNoSixA : IncomingNoAffineSix A) (hNoSixB : IncomingNoAffineSix B) :
    ∃ (W : Finset ℤ) (base scale small : ℤ) (hd : scale ≠ 0),
      W.map (lift base scale hd) = B ∧
      (color W small).card ≤ 3 ∧ (dualColor W small).card ≤ 7 :=
  actual_nine_to_large_polar_caps caps aff5 hr hAU hBU hCU hA hB hC
    hA9 (by omega) hC6 hNo hNoSixA hNoSixB

/-- Feed the actual [A→B] incoming theorem into the existing [B→C]
    repairedTen field. A's C sibling and B's D sibling are kept distinct. -/
theorem repairedTenFromActualPolarEdge
    (caps : RevisedOrdinaryNineCaps) (aff5 : IncomingAffFive)
    {A B C D U : Finset ℤ} {rA rB : ℤ}
    (hrA : SignedRep rA) (hrB : SignedRep rB)
    (hAU : A ⊆ U) (hBU : B ⊆ U) (hCU : C ⊆ U) (hDU : D ⊆ U)
    (hA : AllMod A 16 rA)
    (hBnextA : AllMod B 16 (-3*rA)) (hCsibA : AllMod C 16 (9*rA))
    (hB : AllMod B 16 rB)
    (hCnextB : AllMod C 16 (-3*rB)) (hDsibB : AllMod D 16 (9*rB))
    (hNo : ¬ Has7 U) (hNo6A : IncomingNoAffineSix A) (hNo6B : IncomingNoAffineSix B) :
    6 ≤ C.card → D.card = 5 → A.card = 9 → B.card = 10 → C.card ≤ 7 := by
  refine repairedTenFieldFromIncomingPolarCaps (A := A) hrB hBU hCU hDU
    hB hCnextB hDsibB hNo ?_
  intro hc _ ha hb
  exact actual_nine_to_ten_polar_caps caps aff5 hrA hAU hBU hCU hA hBnextA hCsibA
    ha hb hc hNo hNo6A hNo6B

/- Insert once in the staged Odd35IncomingNinePolarV1 module, inside
   Another.Odd35.FourNonempty after its existing private proofs.
   This also works in the shared 9->large build copy. Unapplied. -/

theorem fourFrameNoSixForward {X Raw : Finset ℤ} {a d : ℤ}
    (hd : d ≠ 0) (hEq : X.map (lift a d hd) = Raw)
    (hNo : IncomingNoAffineSix Raw) : IncomingNoAffineSix X :=
  noSix_of_affine_coordinates hd hEq hNo

theorem fourFrameDualZeroForward (X : Finset ℤ) :
    dualColor X 0 = color X 1 := dual_zero X

theorem fourFrameDualOneForward (X : Finset ℤ) :
    dualColor X 1 = color X 0 := dual_one X

end Another.Odd35.FourNonempty
end

section
/- Source unit Odd35SevenTwoOrdinaryPortV1; staged SHA-256 8700f105ba6bd61b129a321fd6a78fd4ae221cb1e9d88a43dc45876b71e4d242. -/

/- Private, uncompiled. Fill only the sevenTwo field, using the already
   preserved ordinary fixed-trial lemma from Astra-3. No reimplementation
   of his cardinality-11/12 rows, or of the seven-site palette geometry. -/
namespace Another.Odd35.FourNonempty
open A444ColorBridge

abbrev ExistingSevenTrialsOrdinaryRule : Prop :=
  IncomingAffFive → ∀ {U W : Finset ℤ},
    8 ≤ U.card → RepairedTenTrials U → (∀ w ∈ W, InJ U w) → W.card ≤ 5

private theorem identityCoordinates (U : Finset ℤ) :
    U.map (lift 0 1 (by decide)) = U := by
  ext x
  constructor
  · intro hx
    obtain ⟨y,hy,e⟩ := Finset.mem_map.mp hx
    change 0+1*y=x at e
    have eq : y=x := by simpa using e
    rwa [← eq]
  · intro hx
    refine Finset.mem_map.mpr ⟨x,hx,?_⟩
    change 0+1*x=x
    simp

/-- Exact RevisedOrdinaryNineCaps.sevenTwo signature. The two opposite
    sites guarantee a genuine opposite witness; select one t once for
    both extreme trials. Ordinary InJ then puts every w in both palettes. -/
theorem revisedNineSevenTwoCap (rule : ExistingSevenTrialsOrdinaryRule)
    (aff5 : IncomingAffFive) (U W : Finset ℤ) (p : ℤ)
    (h7 : (color U p).card = 7) (h2 : (dualColor U p).card = 2)
    (hW : ∀ w ∈ W, InJ U w) : W.card ≤ 5 := by
  have hPart : (color U p).card + (dualColor U p).card = U.card :=
    Finset.card_filter_add_card_filter_not (s := U) (fun x => x % 2 = p % 2)
  have h8 : 8 ≤ U.card := by omega
  obtain ⟨t,ht⟩ := Finset.card_pos.mp (show 0 < (dualColor U p).card by omega)
  obtain ⟨htU,htOther⟩ := Finset.mem_filter.mp ht
  obtain ⟨E⟩ := repairedTenTrialsFromSevenPhase (B := U) (X := U)
    (base := 0) (scale := 1) (p := p) (by decide)
    (identityCoordinates U) h7 ⟨t,htU,htOther⟩
  exact rule aff5 h8 E hW

end Another.Odd35.FourNonempty
end

section
/- Source unit Odd35FiveFourEndpointStarsV1; staged SHA-256 ec70332b869be184fb9b4dafea037ac24126b3b4d432f9c158f584fb8949f2ae. -/

/- Private, uncompiled. Elementary finite-set lemma for Ordinary Odd35
   5+4 polarized opposite phase. No search or finite J9 trace. -/
namespace Another.Odd35.FourNonempty

private def starShift (t : ℤ) : ℤ ↪ ℤ :=
  ⟨fun x => x+t, by
    intro x y h
    change x+t=y+t at h
    omega⟩

private theorem cutIntersection {P Q : Finset ℤ} {k : ℤ}
    (hp : ∀ x ∈ P, x ≤ k) (hq : ∀ x ∈ Q, k ≤ x) :
    (P ∩ Q).card ≤ 1 := by
  have hs : P ∩ Q ⊆ ({k} : Finset ℤ) := by
    intro x hx
    obtain ⟨hl,hr⟩ := Finset.mem_inter.mp hx
    exact Finset.mem_singleton.mpr (le_antisymm (hp x hl) (hq x hr))
  simpa using Finset.card_le_card hs

private theorem noFullArmInStar {P Q S : Finset ℤ} {eP eQ : ℤ}
    (hWide : S.card + 2 < P.card+Q.card) (hMeet : (P ∩ Q).card ≤ 1)
    (hp : P ⊆ insert eP S) (hq : Q ⊆ insert eQ S) :
    (¬ P ⊆ S) ∧ (¬ Q ⊆ S) := by
  have hSum := Finset.card_union_add_card_inter P Q
  constructor
  · intro hFull
    have hSub : P ∪ Q ⊆ insert eQ S :=
      Finset.union_subset (fun x hx => Finset.mem_insert_of_mem (hFull hx)) hq
    have h := Finset.card_le_card hSub
    have hc := Finset.card_insert_le eQ S
    omega
  · intro hFull
    have hSub : P ∪ Q ⊆ insert eP S :=
      Finset.union_subset hp (fun x hx => Finset.mem_insert_of_mem (hFull hx))
    have h := Finset.card_le_card hSub
    have hc := Finset.card_insert_le eP S
    omega

private abbrev StarGrid (W V S : Finset ℤ) (T : ℤ) : Prop :=
  ∀ w ∈ W, ∀ v ∈ V, w+v ∈ S ∨ w-v = T

private theorem columnNear {W V S : Finset ℤ} {T v : ℤ}
    (h : StarGrid W V S T) (hv : v ∈ V) :
    W.map (starShift v) ⊆ insert (T+2*v) S := by
  intro x hx
  obtain ⟨w,hw,e⟩ := Finset.mem_map.mp hx
  change w+v=x at e
  rcases h w hw v hv with hs|he
  · exact Finset.mem_insert_of_mem (e ▸ hs)
  · exact Finset.mem_insert.mpr (Or.inl (by omega))

private theorem rowNear {W V S : Finset ℤ} {T w : ℤ}
    (h : StarGrid W V S T) (hw : w ∈ W) :
    V.map (starShift w) ⊆ insert (2*w-T) S := by
  intro x hx
  obtain ⟨v,hv,e⟩ := Finset.mem_map.mp hx
  change v+w=x at e
  rcases h w hw v hv with hs|he
  · have he' : w+v=x := by omega
    exact Finset.mem_insert_of_mem (he' ▸ hs)
  · exact Finset.mem_insert.mpr (Or.inl (by omega))

private theorem pointOutside {P S : Finset ℤ} (h : ¬ P ⊆ S) :
    ∃ x ∈ P, x ∉ S := by
  classical
  by_contra hNone
  apply h
  intro x hx
  by_contra hxS
  exact hNone ⟨x,hx,hxS⟩

private theorem columnException {W V S : Finset ℤ} {T v : ℤ}
    (h : StarGrid W V S T) (hv : v ∈ V) (hMissing : ¬ W.map (starShift v) ⊆ S) :
    T+v ∈ W := by
  obtain ⟨x,hx,hxS⟩ := pointOutside hMissing
  obtain ⟨w,hw,e⟩ := Finset.mem_map.mp hx
  change w+v=x at e
  have he := (h w hw v hv).resolve_left (fun hs => hxS (e ▸ hs))
  rw [show T+v=w by omega]
  exact hw

private theorem rowException {W V S : Finset ℤ} {T w : ℤ}
    (h : StarGrid W V S T) (hw : w ∈ W) (hMissing : ¬ V.map (starShift w) ⊆ S) :
    w-T ∈ V := by
  obtain ⟨x,hx,hxS⟩ := pointOutside hMissing
  obtain ⟨v,hv,e⟩ := Finset.mem_map.mp hx
  change v+w=x at e
  have e' : w+v=x := by omega
  have he := (h w hw v hv).resolve_left (fun hs => hxS (e' ▸ hs))
  rw [show w-T=v by omega]
  exact hv

/-- A four-column addition table, at most ten allowed sums, one common
    difference exception. If any extreme arm is full, use one star.
    Otherwise, the four exceptions fix both endpoint shifts exactly. -/
theorem fourColumnExceptDiagonal_cap8
    {W V S : Finset ℤ} {T : ℤ} (h4 : V.card = 4) (h10 : S.card ≤ 10)
    (hGrid : ∀ w ∈ W, ∀ v ∈ V, w+v ∈ S ∨ w-v=T) : W.card ≤ 8 := by
  by_contra hBad
  have hWne : W.Nonempty := Finset.card_pos.mp (by omega)
  have hVne : V.Nonempty := Finset.card_pos.mp (by omega)
  let lo := W.min' hWne
  let hi := W.max' hWne
  let bot := V.min' hVne
  let top := V.max' hVne
  have hlo : lo ∈ W := Finset.min'_mem W hWne
  have hhi : hi ∈ W := Finset.max'_mem W hWne
  have hbot : bot ∈ V := Finset.min'_mem V hVne
  have htop : top ∈ V := Finset.max'_mem V hVne
  let CL := W.map (starShift bot)
  let CH := W.map (starShift top)
  let RL := V.map (starShift lo)
  let RH := V.map (starShift hi)
  have cL_le : ∀ x ∈ CL, x ≤ hi+bot := by
    intro x hx
    obtain ⟨w,hw,e⟩ := Finset.mem_map.mp (show x ∈ W.map (starShift bot) from hx)
    change w+bot=x at e
    have h : w ≤ hi := Finset.le_max' W w hw
    omega
  have rH_ge : ∀ x ∈ RH, hi+bot ≤ x := by
    intro x hx
    obtain ⟨v,hv,e⟩ := Finset.mem_map.mp (show x ∈ V.map (starShift hi) from hx)
    change v+hi=x at e
    have h : bot ≤ v := Finset.min'_le V v hv
    omega
  have rL_le : ∀ x ∈ RL, x ≤ lo+top := by
    intro x hx
    obtain ⟨v,hv,e⟩ := Finset.mem_map.mp (show x ∈ V.map (starShift lo) from hx)
    change v+lo=x at e
    have h : v ≤ top := Finset.le_max' V v hv
    omega
  have cH_ge : ∀ x ∈ CH, lo+top ≤ x := by
    intro x hx
    obtain ⟨w,hw,e⟩ := Finset.mem_map.mp (show x ∈ W.map (starShift top) from hx)
    change w+top=x at e
    have h : lo ≤ w := Finset.min'_le W w hw
    omega
  have w1 : S.card+2 < CL.card+RH.card := by
    simp only [CL,RH,Finset.card_map]
    omega
  have w2 : S.card+2 < RL.card+CH.card := by
    simp only [RL,CH,Finset.card_map]
    omega
  obtain ⟨notCL,notRH⟩ := noFullArmInStar w1 (cutIntersection cL_le rH_ge)
    (columnNear hGrid hbot) (rowNear hGrid hhi)
  obtain ⟨notRL,notCH⟩ := noFullArmInStar w2 (cutIntersection rL_le cH_ge)
    (rowNear hGrid hlo) (columnNear hGrid htop)
  have eLo : lo = T+bot := by
    have low1 : lo ≤ T+bot := Finset.min'_le W _ (columnException hGrid hbot notCL)
    have low2 : bot ≤ lo-T := Finset.min'_le V _ (rowException hGrid hlo notRL)
    omega
  have eHi : hi = T+top := by
    have high1 : T+top ≤ hi := Finset.le_max' W _ (columnException hGrid htop notCH)
    have high2 : hi-T ≤ top := Finset.le_max' V _ (rowException hGrid hhi notRH)
    omega
  let L := (W.erase lo).map (starShift bot)
  let H := (W.erase hi).map (starShift top)
  have trim (w v : ℤ) (hw : w ∈ W) (hv : v ∈ V) (hNe : w ≠ T+v) :
      w+v ∈ S := (hGrid w hw v hv).resolve_right (fun he => hNe (by omega))
  have hLS : L ⊆ S := by
    intro x hx
    obtain ⟨w,hw,e⟩ := Finset.mem_map.mp (show x ∈ (W.erase lo).map (starShift bot) from hx)
    change w+bot=x at e
    obtain ⟨hne,hwW⟩ := Finset.mem_erase.mp hw
    exact e ▸ trim w bot hwW hbot (by simpa [← eLo] using hne)
  have hHS : H ⊆ S := by
    intro x hx
    obtain ⟨w,hw,e⟩ := Finset.mem_map.mp (show x ∈ (W.erase hi).map (starShift top) from hx)
    change w+top=x at e
    obtain ⟨hne,hwW⟩ := Finset.mem_erase.mp hw
    exact e ▸ trim w top hwW htop (by simpa [← eHi] using hne)
  have LtoC : L ⊆ CL := by
    intro x hx
    obtain ⟨w,hw,e⟩ := Finset.mem_map.mp (show x ∈ (W.erase lo).map (starShift bot) from hx)
    exact Finset.mem_map.mpr ⟨w,(Finset.mem_erase.mp hw).2,e⟩
  have HtoC : H ⊆ CH := by
    intro x hx
    obtain ⟨w,hw,e⟩ := Finset.mem_map.mp (show x ∈ (W.erase hi).map (starShift top) from hx)
    exact Finset.mem_map.mpr ⟨w,(Finset.mem_erase.mp hw).2,e⟩
  have hI : (L∩H).card ≤ 1 := cutIntersection
    (fun x hx => cL_le x (LtoC hx))
    (fun x hx => by
      have hh := cH_ge x (HtoC hx)
      omega)
  have hcL : L.card+1 = W.card := by
    simpa only [L,Finset.card_map] using Finset.card_erase_add_one hlo
  have hcH : H.card+1 = W.card := by
    simpa only [H,Finset.card_map] using Finset.card_erase_add_one hhi
  have hS := Finset.card_le_card (Finset.union_subset hLS hHS)
  have hU := Finset.card_union_add_card_inter L H
  omega

end Another.Odd35.FourNonempty
end

section
/- Source unit Odd35FiveFourOrdinaryPolarV1; staged SHA-256 15fffe7103ffdf548985af81dcc2f9c4a3ee3237d1a861655183001db0135c89. -/

/- Private, uncompiled. This supplies the fiveFour field only. Reuse the
   sibling's existing five-side own-phase proof and AFF4 witness forwards.
   No 6+3, 7+2, or alternative J9 verification object. -/
namespace Another.Odd35.FourNonempty
open A444ColorBridge

abbrev ExistingFiveOwnPhaseRule : Prop :=
  ∀ {U P W : Finset ℤ} {p y : ℤ},
    P ⊆ U → AllMod P 2 p → y ∈ U → y%2 ≠ p%2 → P.card = 5 →
    (∀ w ∈ W, InJ U w) → (color W p).card ≤ 3

abbrev ExistingAffFourFromFive : Prop :=
  ∀ P : Finset ℤ, 5 ≤ P.card →
    ∃ K : Finset ℤ, K ⊆ P ∧ K.card = 4 ∧ Aff K

private theorem extremeR2Card_le_ten (a b c d : ℤ) : (extremeR2 a b c d).card ≤ 10 := by
  let row : List ℤ :=
    [a+b,a+c,a+d,b+c,b+d,c+d,a+c+d-b,a+b+d-c,b+c+d-a,a+b+c-d]
  have eq : extremeR2 a b c d = row.toFinset := by
    ext x
    simp [extremeR2,row]
  rw [eq]
  have hRowLength : row.length ≤ 10 := by
    change (10 : ℕ) ≤ 10
    exact Nat.le_refl 10
  exact (List.toFinset_card_le row).trans hRowLength

private theorem quartetPaletteCard_le_ten {K : Finset ℤ} (h4 : K.card = 4) :
    (palette K).card ≤ 10 := by
  let E := K.orderEmbOfFin h4
  let a := E 0
  let b := E 1
  let c := E 2
  let d := E 3
  have hm (i : Fin 4) : E i ∈ K := Finset.orderEmbOfFin_mem K h4 i
  have hab : a<b := E.strictMono (show (0 : Fin 4)<1 by decide)
  have hbc : b<c := E.strictMono (show (1 : Fin 4)<2 by decide)
  have hcd : c<d := E.strictMono (show (2 : Fin 4)<3 by decide)
  have hSub : trialQuartet a b c d ⊆ K := by
    intro x hx
    simp only [trialQuartet,Finset.mem_insert,Finset.mem_singleton] at hx
    rcases hx with rfl|rfl|rfl|rfl
    · exact hm 0
    · exact hm 1
    · exact hm 2
    · exact hm 3
  have hEq : trialQuartet a b c d = K :=
    Finset.eq_of_subset_of_card_le hSub (by rw [trialQuartetCard hab hbc hcd, h4])
  rw [← hEq,trialQuartetPalette hab hbc hcd]
  exact extremeR2Card_le_ten a b c d

/-- The actual opposite colour of an ordinary 5+4 source. The AFF4 K
    is fixed, but every one of the four opposite choices b must be used. -/
theorem fiveFourOppositePhase_le_eight {U W K : Finset ℤ} {p : ℤ}
    (hK : K ⊆ U) (hK4 : K.card = 4) (hKA : Aff K) (hKP : AllMod K 2 p)
    (h4 : (dualColor U p).card = 4) (hW : ∀ w ∈ W, InJ U w) :
    (dualColor W p).card ≤ 8 := by
  let Q := dualColor U p
  let V := Q.map (lift 0 (-1) (by decide))
  let R := dualColor W p
  have hV4 : V.card = 4 := by simpa only [V,Q,Finset.card_map] using h4
  have hGrid : ∀ w ∈ R, ∀ v ∈ V, w+v ∈ palette K ∨ w-v=total K := by
    intro w hw v hv
    obtain ⟨hwW,hwOpp⟩ := Finset.mem_filter.mp (show w ∈ dualColor W p from hw)
    obtain ⟨b,hb,he⟩ := Finset.mem_map.mp (show v ∈ Q.map (lift 0 (-1) (by decide)) from hv)
    change 0+(-1 : ℤ)*b = v at he
    obtain ⟨hbU,hbOpp⟩ := Finset.mem_filter.mp (show b ∈ dualColor U p from hb)
    have hNot : b ∉ K := fun hbK => hbOpp (hKP b hbK)
    have hSub : insert b K ⊆ U := by
      intro x hx
      rcases Finset.mem_insert.mp hx with rfl|hh
      · exact hbU
      · exact hK hh
    have h5 : (insert b K).card = 5 := by
      rw [Finset.card_insert_of_notMem hNot,hK4] <;> decide
    have hAff := aff_insert_other_color hKP hbOpp hKA
    have hp := hW w hwW (insert b K) hSub h5 hAff
    rcases normalizedTrialPhaseSplit hK4 hKP hbOpp w (mem_palette.mpr hp) with hl|hr
    · exact (hwOpp hl.2).elim
    · rcases hr.1 with hf|he'
      · left
        rwa [show w+v=w-b by omega]
      · exact Or.inr (by omega)
  exact fourColumnExceptDiagonal_cap8 hV4 (quartetPaletteCard_le_ten hK4) hGrid

/-- Fill the 5+4 field of RevisedOrdinaryNineCaps using the separately
    preserved same-phase ≤3 proof and the four-column endpoint count. -/
theorem revisedFiveFourPolarCap (own : ExistingFiveOwnPhaseRule) (pick : ExistingAffFourFromFive)
    (U W : Finset ℤ) (p : ℤ)
    (h5 : (color U p).card = 5) (h4 : (dualColor U p).card = 4)
    (hW : ∀ w ∈ W, InJ U w) :
    (color W p).card ≤ 3 ∧ (dualColor W p).card ≤ 8 := by
  have hP : color U p ⊆ U := fun _ hx => (Finset.mem_filter.mp hx).1
  have hPC : AllMod (color U p) 2 p := fun _ hx => (Finset.mem_filter.mp hx).2
  obtain ⟨y,hy⟩ := Finset.card_pos.mp (show 0 < (dualColor U p).card by omega)
  obtain ⟨hyU,hyOpp⟩ := Finset.mem_filter.mp hy
  obtain ⟨K,hKP,h4K,hKA⟩ := pick (color U p) (by omega)
  exact ⟨own hP hPC hyU hyOpp h5 hW,
    fiveFourOppositePhase_le_eight (hKP.trans hP) h4K hKA (fun x hx => hPC x (hKP hx)) h4 hW⟩

end Another.Odd35.FourNonempty
end

section
/- Source unit Odd35SixThreeOrdinaryPortV1; staged SHA-256 7d0196940eba4cdf6313c1409aa37eb5be6c1660fcb71fe2c6fd1eb6044b5978. -/

/- Private, uncompiled. 6+3 connection only; the six-site geometry and
   generic ordinary target envelope come from Astra-3's existing part.
   No J10/11/12 row proof or finite J9 object is used. -/
namespace Another.Odd35.FourNonempty
open A444ColorBridge

abbrev ExistingSixThinPair : Prop :=
  ∀ S : Finset ℤ, S.card = 6 →
    ∃ K L : Finset ℤ, K ⊆ S ∧ L ⊆ S ∧ K.card = 4 ∧ L.card = 4 ∧
      Aff K ∧ Aff L ∧ Disjoint (trialTriples K) (trialTriples L) ∧
      (palette K ∩ palette L).card ≤ 6

/-- Ordinary common targets lie in the translation of the common R2
    palette by one fixed opposite site t, with at most its two associated
    exceptional values. The inequality allows overlap, so no distinctness
    of the two exceptions is needed. -/
abbrev ExistingTwoTrialEnvelopeCount : Prop :=
  ∀ {U P W K L : Finset ℤ} {p t : ℤ},
    P ⊆ U → AllMod P 2 p → t ∈ U → t%2 ≠ p%2 →
    K ⊆ P → L ⊆ P → K.card = 4 → L.card = 4 → Aff K → Aff L →
    Disjoint (trialTriples K) (trialTriples L) →
    (∀ w ∈ W, InJ U w) →
    W.card ≤ (palette K ∩ palette L).card + 2

/-- Exact RevisedOrdinaryNineCaps.sixThree signature. A single actual
    opposite site t is shared by the two extreme AFF trials. -/
theorem revisedNineSixThreeCap
    (selectSix : ExistingSixThinPair) (envelope : ExistingTwoTrialEnvelopeCount)
    (U W : Finset ℤ) (p : ℤ)
    (h6 : (color U p).card = 6) (h3 : (dualColor U p).card = 3)
    (hW : ∀ w ∈ W, InJ U w) : W.card ≤ 8 := by
  let P := color U p
  obtain ⟨K,L,hKP,hLP,hK4,hL4,hKA,hLA,hTri,hPair⟩ := selectSix P h6
  obtain ⟨t,ht⟩ := Finset.card_pos.mp (show 0 < (dualColor U p).card by omega)
  obtain ⟨htU,htOpp⟩ := Finset.mem_filter.mp ht
  have hPU : P ⊆ U := fun _ hx => (Finset.mem_filter.mp hx).1
  have hPC : AllMod P 2 p := fun _ hx => (Finset.mem_filter.mp hx).2
  have hCount := envelope hPU hPC htU htOpp hKP hLP hK4 hL4 hKA hLA hTri hW
  omega

/-- Assemble all three ordinary-nine rows at the exact type consumed by
    actual_nine_to_ten_polar_caps / repairedTenFromActualPolarEdge.
    No change to the incoming transport itself. -/
theorem revisedOrdinaryNineCapsFromPieces
    (aff5 : IncomingAffFive) (seven : ExistingSevenTrialsOrdinaryRule)
    (selectSix : ExistingSixThinPair) (envelope : ExistingTwoTrialEnvelopeCount)
    (fiveOwn : ExistingFiveOwnPhaseRule) (fiveChoose : ExistingAffFourFromFive) :
    RevisedOrdinaryNineCaps where
  sevenTwo := revisedNineSevenTwoCap seven aff5
  sixThree := revisedNineSixThreeCap selectSix envelope
  fiveFour := revisedFiveFourPolarCap fiveOwn fiveChoose

end Another.Odd35.FourNonempty
end

section
/- Source unit Odd35A444Occupancy; staged SHA-256 2dfa55f0c642424db1ed4ce121db456ef59594eaee9c30e8f3c147746a60483f. -/

/- Standalone arithmetic for the Odd35 occupancy argument.
   All lift, affinity, palette, and translation facts are explicit hypotheses.
   No theorem about odd sets is asserted here. -/
namespace Another.Odd35.Occupancy

structure WeakEdge (a b c : Nat) : Prop where
  repair11 : 2 ≤ c → 11 ≤ a → b ≤ 9
  repair12 : 2 ≤ c → 12 ≤ a → b ≤ 3
  repair13 : 2 ≤ c → 13 ≤ a → b = 0
  ordinary9 : 6 ≤ c → a = 9 → b ≤ 11
  ordinary10 : 6 ≤ c → 10 ≤ a → b ≤ 7
  ordinary11 : 6 ≤ c → 11 ≤ a → b ≤ 5

/-- Cyclic order: a is source, b successor, c source sibling,
    and d successor sibling. The extra fields are not ordinary J bounds. -/
structure Edge (a b c d : Nat) : Prop where
  weak : WeakEdge a b c
  chain9 : 6 ≤ c → 6 ≤ d → a = 9 → b = 9 → c ≤ 8
  repairedTen : 6 ≤ c → d = 5 → a = 9 → b = 10 → c ≤ 7

structure Cycle (a b c d : Nat) : Prop where
  ab : Edge a b c d
  bc : Edge b c d a
  cd : Edge c d a b
  da : Edge d a b c

private theorem cycleRot {a b c d : Nat} (e : Cycle a b c d) : Cycle b c d a :=
  ⟨e.bc, e.cd, e.da, e.ab⟩

private theorem fromSingleton {a b c d : Nat} (e : Cycle a b c d)
    (h : a + b + c + d = 35) (ha : a = 1)
    (hb : b ≤ 13) (hc : c ≤ 13) (hd : d ≤ 13) : False := by
  have hb12 : b ≤ 12 := by
    by_contra hbad
    have hz : c = 0 := e.bc.weak.repair13 (by omega) (by omega)
    omega
  have hd12 : d ≤ 12 := by
    by_contra hbad
    have hz : a = 0 := e.da.weak.repair13 (by omega) (by omega)
    omega
  by_cases h10 : 10 ≤ b
  · have hcap : c ≤ 7 := e.bc.weak.ordinary10 (by omega) h10
    omega
  · have h9 : b = 9 := by omega
    have hcap : c ≤ 11 := e.bc.weak.ordinary9 (by omega) h9
    omega

private theorem atMostTwelve {a b c d : Nat} (e : Edge a b c d)
    (hb : 2 ≤ b) (hc : 2 ≤ c) : a ≤ 12 := by
  by_contra hbad
  have hz : b = 0 := e.weak.repair13 hc (by omega)
  omega

private theorem atMostEleven {a b c d : Nat} (e : Cycle a b c d)
    (h : a + b + c + d = 35) (hb : 2 ≤ b) (hc : 2 ≤ c)
    (ha12 : a ≤ 12) (hc12 : c ≤ 12) : a ≤ 11 := by
  by_contra hbad
  have ha : a = 12 := by omega
  have hb3 : b ≤ 3 := e.ab.weak.repair12 hc (by omega)
  have hd10 : d ≤ 10 := by
    by_contra hbad'
    have hcap : a ≤ 9 := e.da.weak.repair11 hb (by omega)
    omega
  have hd7 : d ≤ 7 := e.cd.weak.ordinary10 (by omega) (by omega)
  omega

private theorem fromSmall {a b c d : Nat} (e : Cycle a b c d)
    (h : a + b + c + d = 35) (ha2 : 2 ≤ a) (ha5 : a ≤ 5)
    (hb11 : b ≤ 11) (hc11 : c ≤ 11) (hd11 : d ≤ 11) : False := by
  by_cases h10 : 10 ≤ b
  · have hcap : c ≤ 7 := e.bc.weak.ordinary10 (by omega) h10
    omega
  by_cases h8 : b = 8
  · have hcap : d ≤ 9 := e.cd.weak.repair11 ha2 (by omega)
    omega
  have hb9 : b = 9 := by omega
  have hc10 : c = 10 := by
    by_contra hbad
    have hd9 : d ≤ 9 := e.cd.weak.repair11 ha2 (by omega)
    omega
  have ha : a = 5 := by omega
  have hcap : d ≤ 7 := e.bc.repairedTen (by omega) ha hb9 hc10
  omega

private theorem atMostTen {a b c d : Nat} (e : Edge a b c d)
    (hb : 6 ≤ b) (hc : 6 ≤ c) : a ≤ 10 := by
  by_contra hbad
  have he : b ≤ 5 := e.weak.ordinary11 hc (by omega)
  omega

private theorem fromTen {a b c d : Nat} (e : Cycle a b c d)
    (h : a + b + c + d = 35) (ha : a = 10)
    (hb6 : 6 ≤ b) (hc6 : 6 ≤ c) (hc10 : c ≤ 10) (hd10 : d ≤ 10) : False := by
  have hb7 : b ≤ 7 := e.ab.weak.ordinary10 hc6 (by omega)
  have hc9 : c ≤ 9 := by
    by_contra hbad
    have hd7 : d ≤ 7 := e.cd.weak.ordinary10 (by omega) (by omega)
    omega
  have hd9 : d ≤ 9 := by
    by_contra hbad
    have ha7 : a ≤ 7 := e.da.weak.ordinary10 hb6 (by omega)
    omega
  have hc9e : c = 9 := by omega
  have hd9e : d = 9 := by omega
  have hcap : a ≤ 8 := e.cd.chain9 (by omega) hb6 hc9e hd9e
  omega

private theorem fromEight {a b c d : Nat} (e : Cycle a b c d)
    (h : a + b + c + d = 35) (ha : a = 8)
    (hb : b ≤ 9) (hc : c ≤ 9) (hd : d ≤ 9) : False := by
  have hcap : d ≤ 8 := e.bc.chain9 (by omega) (by omega) (by omega) (by omega)
  omega

/-- Four nonempty lifts. The only geometry beyond the weak edge caps is
    the two shape consequences in `Edge`. -/
theorem fourNonempty {a b c d : Nat} (e : Cycle a b c d)
    (h : a + b + c + d = 35)
    (ha1 : 1 ≤ a) (hb1 : 1 ≤ b) (hc1 : 1 ≤ c) (hd1 : 1 ≤ d)
    (ha13 : a ≤ 13) (hb13 : b ≤ 13) (hc13 : c ≤ 13) (hd13 : d ≤ 13) : False := by
  let e1 := cycleRot e
  let e2 := cycleRot e1
  let e3 := cycleRot e2
  by_cases haOne : a = 1
  · exact fromSingleton e h haOne hb13 hc13 hd13
  by_cases hbOne : b = 1
  · exact fromSingleton e1 (by omega) hbOne hc13 hd13 ha13
  by_cases hcOne : c = 1
  · exact fromSingleton e2 (by omega) hcOne hd13 ha13 hb13
  by_cases hdOne : d = 1
  · exact fromSingleton e3 (by omega) hdOne ha13 hb13 hc13
  have ha2 : 2 ≤ a := by omega
  have hb2 : 2 ≤ b := by omega
  have hc2 : 2 ≤ c := by omega
  have hd2 : 2 ≤ d := by omega
  have ha12 := atMostTwelve e.ab hb2 hc2
  have hb12 := atMostTwelve e.bc hc2 hd2
  have hc12 := atMostTwelve e.cd hd2 ha2
  have hd12 := atMostTwelve e.da ha2 hb2
  have ha11 := atMostEleven e h hb2 hc2 ha12 hc12
  have hb11 := atMostEleven e1 (by omega) hc2 hd2 hb12 hd12
  have hc11 := atMostEleven e2 (by omega) hd2 ha2 hc12 ha12
  have hd11 := atMostEleven e3 (by omega) ha2 hb2 hd12 hb12
  by_cases haSmall : a ≤ 5
  · exact fromSmall e h ha2 haSmall hb11 hc11 hd11
  by_cases hbSmall : b ≤ 5
  · exact fromSmall e1 (by omega) hb2 hbSmall hc11 hd11 ha11
  by_cases hcSmall : c ≤ 5
  · exact fromSmall e2 (by omega) hc2 hcSmall hd11 ha11 hb11
  by_cases hdSmall : d ≤ 5
  · exact fromSmall e3 (by omega) hd2 hdSmall ha11 hb11 hc11
  have ha6 : 6 ≤ a := by omega
  have hb6 : 6 ≤ b := by omega
  have hc6 : 6 ≤ c := by omega
  have hd6 : 6 ≤ d := by omega
  have ha10 := atMostTen e.ab hb6 hc6
  have hb10 := atMostTen e.bc hc6 hd6
  have hc10 := atMostTen e.cd hd6 ha6
  have hd10 := atMostTen e.da ha6 hb6
  by_cases haTen : a = 10
  · exact fromTen e h haTen hb6 hc6 hc10 hd10
  by_cases hbTen : b = 10
  · exact fromTen e1 (by omega) hbTen hc6 hd6 hd10 ha10
  by_cases hcTen : c = 10
  · exact fromTen e2 (by omega) hcTen hd6 ha6 ha10 hb10
  by_cases hdTen : d = 10
  · exact fromTen e3 (by omega) hdTen ha6 hb6 hb10 hc10
  have ha9 : a ≤ 9 := by omega
  have hb9 : b ≤ 9 := by omega
  have hc9 : c ≤ 9 := by omega
  have hd9 : d ≤ 9 := by omega
  by_cases haEight : a = 8
  · exact fromEight e h haEight hb9 hc9 hd9
  by_cases hbEight : b = 8
  · exact fromEight e1 (by omega) hbEight hc9 hd9 ha9
  by_cases hcEight : c = 8
  · exact fromEight e2 (by omega) hcEight hd9 ha9 hb9
  have hdEight : d = 8 := by omega
  exact fromEight e3 (by omega) hdEight ha9 hb9 hc9

/-- One exact weak-table survivor and the stronger local field that kills it.
    This does not pretend that the arithmetic alone proves the field. -/
theorem oldCapsAdmit_5_9_10_11 :
    WeakEdge 5 9 10 ∧ WeakEdge 9 10 11 ∧
      WeakEdge 10 11 5 ∧ WeakEdge 11 5 9 := by
  refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_, ?_, ?_⟩,
    ⟨?_, ?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_, ?_, ?_⟩⟩ <;> decide

theorem exclude_5_9_10_11 (e : Edge 9 10 11 5) : False := by
  have bad : (11 : Nat) ≤ 7 := e.repairedTen (by decide) rfl rfl rfl
  omega

/-- One empty lift (0,b,c,d), small middle part. The ordinary b→c edge
    is the only geometric hypothesis consumed in this branch. -/
theorem oneEmptyLow {b c d : Nat} (h : b + c + d = 35)
    (hb : b ≤ 13) (hc : c ≤ 13) (hd : d ≤ 13)
    (edge9 : 6 ≤ d → b = 9 → c ≤ 11)
    (edge10 : 6 ≤ d → 10 ≤ b → c ≤ 7) : False := by
  by_cases h10 : 10 ≤ b
  · have hcap : c ≤ 7 := edge10 (by omega) h10
    omega
  · have hcap : c ≤ 11 := edge9 (by omega) (by omega)
    omega

structure PredCaps (b c : Nat) : Prop where
  c14 : c = 14 → b ≤ 6
  c15 : c = 15 → b ≤ 5
  c16 : c = 16 → b ≤ 2
  c1718 : 17 ≤ c → c ≤ 18 → b ≤ 1
  c19 : 19 ≤ c → b = 0

/-- PredCaps is the old, geometric predecessor-sum input, not derived here. -/
theorem oneEmptyHigh {b c d : Nat} (h : b + c + d = 35)
    (hb : 1 ≤ b) (hc : 14 ≤ c) (hd : d ≤ 13) (p : PredCaps b c) : False := by
  by_cases h19 : 19 ≤ c
  · have hz : b = 0 := p.c19 h19
    omega
  by_cases h17 : 17 ≤ c
  · have hz : b ≤ 1 := p.c1718 h17 (by omega)
    omega
  by_cases h16 : c = 16
  · have hz : b ≤ 2 := p.c16 h16
    omega
  by_cases h15 : c = 15
  · have hz : b ≤ 5 := p.c15 h15
    omega
  have hz : b ≤ 6 := p.c14 (by omega)
  omega

theorem oneEmpty {b c d : Nat} (h : b + c + d = 35)
    (hb1 : 1 ≤ b) (hb13 : b ≤ 13) (hd13 : d ≤ 13)
    (edge9 : 6 ≤ d → b = 9 → c ≤ 11)
    (edge10 : 6 ≤ d → 10 ≤ b → c ≤ 7) (p : PredCaps b c) : False := by
  by_cases hc : c ≤ 13
  · exact oneEmptyLow h hb13 hc hd13 edge9 edge10
  · exact oneEmptyHigh h hb1 (by omega) hd13 p

/-- Defined for all naturals for convenience; used only at inputs 9..13. -/
def ordinaryCap (n : Nat) : Nat :=
  if n = 9 then 11 else if n = 10 then 7 else if n = 11 then 5
  else if n = 12 then 3 else 0

/-- Numerically excludes the five adjacent two-lift lower-target totals.
    Does not prove the parity split or injection. -/
theorem adjacentLow {x z p q : Nat}
    (h : x + z = 35) (hx : x ≤ 26) (hz : z ≤ 13)
    (hpq : p + q = x) (hp13 : p ≤ 13) (hq13 : q ≤ 13)
    (hcap : z ≤ ordinaryCap p + ordinaryCap q) : False := by
  have hp : p = 9 ∨ p = 10 ∨ p = 11 ∨ p = 12 ∨ p = 13 := by omega
  have hq : q = 9 ∨ q = 10 ∨ q = 11 ∨ q = 12 ∨ q = 13 := by omega
  rcases hp with hp | hp | hp | hp | hp <;>
    rcases hq with hq | hq | hq | hq | hq <;>
    subst p <;> subst q <;> simp [ordinaryCap] at hcap <;> omega

theorem adjacent {x z : Nat} (h : x + z = 35) (hx : x ≤ 26) (hz : z ≤ 26)
    (pred6 : 14 ≤ z → x ≤ 6)
    (split : z ≤ 13 → ∃ p q : Nat,
      p + q = x ∧ p ≤ 13 ∧ q ≤ 13 ∧ z ≤ ordinaryCap p + ordinaryCap q) : False := by
  by_cases hz13 : z ≤ 13
  · rcases split hz13 with ⟨p, q, hpq, hp, hq, hcap⟩
    exact adjacentLow h hx hz13 hpq hp hq hcap
  · have hx6 : x ≤ 6 := pred6 (by omega)
    omega

theorem oppositeLifts {x z : Nat} (h : x + z = 35)
    (hx : x ≤ 13) (hz : z ≤ 13) : False := by omega

theorem singleLift {x : Nat} (h : x = 35) (hx : x ≤ 26) : False := by omega

end Another.Odd35.Occupancy
end

section
/- Source unit Odd35A444Integration; staged SHA-256 7eb728994facc27a7d99644d67609c4f3aee1b119cbd8c593e0401a69417d7d7. -/

/- Author-side interface assembly. The imported private sources must be
   mapped byte-for-byte to the module names above in the pinned checkout.
   No official theorem or proof of the remaining geometric caps is asserted. -/
open scoped BigOperators
namespace Another.Odd35.Integration
open A444ColorBridge

abbrev AffAt (n k : Nat) : Prop :=
  ∀ S : Finset ℤ, n ≤ S.card →
    ∃ F : Finset ℤ, F ⊆ S ∧ F.card = k ∧ Aff F

abbrev NoAffSix (V : Finset ℤ) : Prop :=
  ¬ ∃ F : Finset ℤ, F ⊆ V ∧ F.card = 6 ∧ Aff F

abbrev LocalCap (V : Finset ℤ) : Prop :=
  ∀ W : Finset ℤ, (∀ w ∈ W, InJ V w) → W.card ≤ Occupancy.ordinaryCap V.card

abbrev LocalCaps : Prop :=
  ∀ V : Finset ℤ, 9 ≤ V.card → V.card ≤ 13 → NoAffSix V → LocalCap V

private theorem colorInfo (aff14 : AffAt 14 6)
    {U : Finset ℤ} {a d r p q : ℤ} (hd : d ≠ 0) (hr : SignedRep r)
    (hOther : (color U q).Nonempty) (hpq : p % 2 ≠ q % 2)
    (hRaw : AllMod (U.map (lift a d hd)) 16 r)
    (hNo : ¬ Has7 (U.map (lift a d hd))) :
    NoAffSix (color U p) ∧ (color U p).card ≤ 13 := by
  obtain ⟨y,hy⟩ := hOther
  have hY := Finset.mem_filter.mp hy
  have hSub : color U p ⊆ U := fun _ hx => (Finset.mem_filter.mp hx).1
  have hCol : AllMod (color U p) 2 p := fun _ hx => (Finset.mem_filter.mp hx).2
  have hOpp : y % 2 ≠ p % 2 := fun e => hpq (e.symm.trans hY.2)
  have hFree := normalized_color_affine6_free hd hr hSub hCol hY.1 hOpp hRaw hNo
  refine ⟨hFree,?_⟩
  by_contra hBig
  exact hFree (aff14 _ (by omega))

/-- Consequence of the existing color bridge, without a separate AFF27 axiom. -/
theorem oneLiftCap26 (aff14 : AffAt 14 6)
    {X : Finset ℤ} {r : ℤ} (hr : SignedRep r) (hX : AllMod X 16 r)
    (hNo : ¬ Has7 X) : X.card ≤ 26 := by
  by_cases h2 : 2 ≤ X.card
  · obtain ⟨a,d,hd,U,_,hEq,he,ho⟩ := exists_two_color_coordinates X h2
    have hRaw : AllMod (U.map (lift a d hd)) 16 r := by simpa only [← hEq] using hX
    have hNo' : ¬ Has7 (U.map (lift a d hd)) := by simpa only [← hEq] using hNo
    have h0 := colorInfo (p := 0) (q := 1) aff14 hd hr ho (by decide) hRaw hNo'
    have h1 := colorInfo (p := 1) (q := 0) aff14 hd hr he (by decide) hRaw hNo'
    have h0cap := h0.2
    have h1cap := h1.2
    have hSum := color_partition_card U
    have hCard : X.card = U.card := by rw [hEq,Finset.card_map]
    omega
  · omega

/-- Covers can be chosen as the finite actual target image in each parity,
    so no global J finset, nonemptiness convention, or ncard is needed. -/
private theorem capThroughFiniteTargets {V0 V1 Z : Finset ℤ} {f : ↥Z → ℤ}
    (hInj : Function.Injective f)
    (side : ∀ z : ↥Z, (f z % 2 = 0 ∧ InJ V0 (f z)) ∨ (f z % 2 = 1 ∧ InJ V1 (f z)))
    (cap0 : LocalCap V0) (cap1 : LocalCap V1) :
    Z.card ≤ Occupancy.ordinaryCap V0.card + Occupancy.ordinaryCap V1.card := by
  classical
  let W := (Finset.univ : Finset ↥Z).image f
  let W0 := W.filter (fun w => w % 2 = 0)
  let W1 := W.filter (fun w => w % 2 = 1)
  have hw0 : ∀ w ∈ W0, InJ V0 w := by
    intro w hw
    have hm := Finset.mem_filter.mp hw
    obtain ⟨z,_,rfl⟩ := Finset.mem_image.mp hm.1
    rcases side z with h | h
    · exact h.2
    · have e := hm.2
      exact False.elim (by omega)
  have hw1 : ∀ w ∈ W1, InJ V1 w := by
    intro w hw
    have hm := Finset.mem_filter.mp hw
    obtain ⟨z,_,rfl⟩ := Finset.mem_image.mp hm.1
    rcases side z with h | h
    · have e := hm.2
      exact False.elim (by omega)
    · exact h.2
  have cover : ∀ z : ↥Z, f z ∈ W0 ∨ f z ∈ W1 := by
    intro z
    have hm : f z ∈ W := Finset.mem_image.mpr ⟨z,Finset.mem_univ _,rfl⟩
    rcases side z with h | h
    · exact Or.inl (Finset.mem_filter.mpr ⟨hm,h.1⟩)
    · exact Or.inr (Finset.mem_filter.mpr ⟨hm,h.1⟩)
  exact (cap_from_finite_palette_covers hInj cover).trans
    (Nat.add_le_add (cap0 W0 hw0) (cap1 W1 hw1))

/-- Precisely the low adjacent split argument of Occupancy.adjacent. -/
theorem adjacentLowSplit (aff5 : AffAt 8 5) (aff14 : AffAt 14 6)
    (caps : LocalCaps) {X Z : Finset ℤ} {r : ℤ} (hr : SignedRep r)
    (hX : AllMod X 16 r) (hZ : AllMod Z 16 (-3*r))
    (hNo : ¬ Has7 (X ∪ Z)) (h35 : X.card + Z.card = 35) (hz13 : Z.card ≤ 13) :
    ∃ p q : Nat, p + q = X.card ∧ p ≤ 13 ∧ q ≤ 13 ∧
      Z.card ≤ Occupancy.ordinaryCap p + Occupancy.ordinaryCap q := by
  obtain ⟨a,d,hd,U,_,hEq,he,ho⟩ := exists_two_color_coordinates X (by omega)
  have hRaw : AllMod (U.map (lift a d hd)) 16 r := by simpa only [← hEq] using hX
  have hNo' : ¬ Has7 (U.map (lift a d hd) ∪ Z) := by simpa only [← hEq] using hNo
  have hNoX : ¬ Has7 (U.map (lift a d hd)) :=
    fun h => hNo' (has7_mono (fun _ hx => Finset.mem_union_left _ hx) h)
  have h0 := colorInfo (p := 0) (q := 1) aff14 hd hr ho (by decide) hRaw hNoX
  have h1 := colorInfo (p := 1) (q := 0) aff14 hd hr he (by decide) hRaw hNoX
  have h0cap := h0.2
  have h1cap := h1.2
  have hSum := color_partition_card U
  have hCard : X.card = U.card := by rw [hEq,Finset.card_map]
  have h0min : 9 ≤ (color U 0).card := by omega
  have h1min : 9 ≤ (color U 1).card := by omega
  obtain ⟨f,hInj,hf⟩ := successor_injects_into_two_palettes hd hr he ho
    (aff5 _ (by omega)) hRaw hZ hNo'
  refine ⟨(color U 0).card,(color U 1).card,by omega,h0.2,h1.2,?_⟩
  exact capThroughFiniteTargets hInj (fun z => (hf z).2)
    (caps _ h0min h0.2 h0.1) (caps _ h1min h1.2 h1.1)

private def reflect (t : ℤ) : ℤ ↪ ℤ :=
  ⟨fun x => t-x, fun x y e => by change t-x = t-y at e; omega⟩

def fivePalette (F : Finset ℤ) : Finset ℤ := F.map (reflect (total F))

private theorem fivePalette_card (F : Finset ℤ) : (fivePalette F).card = F.card := by
  simp [fivePalette]

/-- The private blocker inside Astra-2's file is not called across modules.
    Here the typed raw premises, with explicit disjointness, suffice. -/
theorem predecessorsInRawPalette {C B F : Finset ℤ} {r : ℤ} (hr : SignedRep r)
    (hC : AllMod C 16 r) (hB : AllMod B 16 (5*r)) (hApart : Disjoint C B)
    (hNo : ¬ Has7 (C ∪ B)) (hF : F ⊆ C) (h6 : F.card = 6) (hAff : Aff F) :
    B ⊆ fivePalette F := by
  intro z hz
  have hzF : z ∉ F := fun hm => (Finset.disjoint_left.mp hApart) (hF hm) hz
  have hNot : ¬ Ordinary (insert z F) := by
    intro hOrd
    refine hNo ⟨insert z F,?_,by simp [Finset.card_insert_of_notMem hzF,h6],hOrd⟩
    intro x hx
    rcases Finset.mem_insert.mp hx with rfl | hx
    · exact Finset.mem_union_right _ hz
    · exact Finset.mem_union_left _ (hF hx)
  obtain ⟨x,hx,he⟩ := predecessor_five_sum hr
    (fun i hi => hC i (hF hi)) h6 hAff (hB z hz) hNot
  exact Finset.mem_map.mpr ⟨x,hx,he.symm⟩

theorem rawPredecessorsCap6 (aff14 : AffAt 14 6)
    {C B : Finset ℤ} {r : ℤ} (hr : SignedRep r) (hC : AllMod C 16 r)
    (hB : AllMod B 16 (5*r)) (hApart : Disjoint C B) (hNo : ¬ Has7 (C ∪ B))
    (h14 : 14 ≤ C.card) : B.card ≤ 6 := by
  obtain ⟨F,hF,h6,hAff⟩ := aff14 C h14
  have hc := Finset.card_le_card (predecessorsInRawPalette hr hC hB hApart hNo hF h6 hAff)
  simpa only [fivePalette_card,h6] using hc

private theorem fivePalette_total (F : Finset ℤ) (h6 : F.card = 6) :
    total (fivePalette F) = 5 * total F := by
  change (F.map (reflect (total F))).sum id = _
  rw [Finset.sum_map]
  change (∑ x ∈ F, (total F-x)) = _
  rw [Finset.sum_sub_distrib]
  simp [total,h6,nsmul_eq_mul] <;> ring

private theorem fivePalette_faithful {F G : Finset ℤ}
    (hf : F.card = 6) (hg : G.card = 6) (hEq : fivePalette F = fivePalette G) : F = G := by
  have e := congrArg total hEq
  rw [fivePalette_total F hf, fivePalette_total G hg] at e
  have tsum : total F = total G := by omega
  have incl {S T : Finset ℤ} (hs : total S = total T)
      (hsPal : fivePalette S = fivePalette T) : S ⊆ T := by
    intro x hx
    have hm : total S-x ∈ fivePalette S := Finset.mem_map.mpr ⟨x,hx,rfl⟩
    rw [hsPal] at hm
    obtain ⟨y,hy,eq⟩ := Finset.mem_map.mp hm
    have eq' : total T-y = total S-x := eq
    have hyx : y = x := by omega
    simpa only [hyx] using hy
  ext x
  exact ⟨fun hx => incl tsum hEq hx, fun hx => incl tsum.symm hEq.symm hx⟩

theorem rawPredecessorsCap5At15 (aff14 : AffAt 14 6)
    {C B : Finset ℤ} {r : ℤ} (hr : SignedRep r) (hC : AllMod C 16 r)
    (hB : AllMod B 16 (5*r)) (hApart : Disjoint C B) (hNo : ¬ Has7 (C ∪ B))
    (h15 : C.card = 15) : B.card ≤ 5 := by
  obtain ⟨F,hF,hf6,hfa⟩ := aff14 C (by omega)
  obtain ⟨x,hx⟩ := Finset.card_pos.mp (show 0 < F.card by omega)
  have hErase := Finset.card_erase_add_one (hF hx)
  obtain ⟨G,hGe,hg6,hga⟩ := aff14 (C.erase x) (by omega)
  have hG : G ⊆ C := fun _ ht => (Finset.mem_erase.mp (hGe ht)).2
  have hNe : F ≠ G := by
    intro he
    have hxm : x ∈ G := he ▸ hx
    exact (Finset.mem_erase.mp (hGe hxm)).1 rfl
  have subF := predecessorsInRawPalette hr hC hB hApart hNo hF hf6 hfa
  have subG := predecessorsInRawPalette hr hC hB hApart hNo hG hg6 hga
  by_contra hLarge
  have eF : B = fivePalette F := Finset.eq_of_subset_of_card_le subF (by
    rw [fivePalette_card,hf6]
    omega)
  have eG : B = fivePalette G := Finset.eq_of_subset_of_card_le subG (by
    rw [fivePalette_card,hg6]
    omega)
  exact hNe (fivePalette_faithful hf6 hg6 (eF.symm.trans eG))

/-- Normalize the next-lift representative, exposing 5s=r and separation
    as congruences of actual representatives, not integer equalities. -/
private theorem nextRepresentative {r : ℤ} (hr : SignedRep r) :
    ∃ s : ℤ, SignedRep s ∧ s % 16 = (-3*r) % 16 ∧
      (5*s) % 16 = r % 16 ∧ r % 16 ≠ s % 16 := by
  rcases hr with rfl | rfl | rfl | rfl
  · exact ⟨13,Or.inr (Or.inr (Or.inr rfl)),by decide,by decide,by decide⟩
  · exact ⟨1,Or.inl rfl,by decide,by decide,by decide⟩
  · exact ⟨5,Or.inr (Or.inl rfl),by decide,by decide,by decide⟩
  · exact ⟨9,Or.inr (Or.inr (Or.inl rfl)),by decide,by decide,by decide⟩

/-- Full adjacent occupancy implication, now with exact geometric ports:
    the one unproved palette input is LocalCaps under AFF6-free hypotheses. -/
theorem adjacentFromBridges (aff5 : AffAt 8 5) (aff14 : AffAt 14 6)
    (caps : LocalCaps) {X Z : Finset ℤ} {r : ℤ} (hr : SignedRep r)
    (hX : AllMod X 16 r) (hZ : AllMod Z 16 (-3*r))
    (hNo : ¬ Has7 (X ∪ Z)) (h35 : X.card + Z.card = 35) : False := by
  obtain ⟨s,hs,hsNext,hsPrev,hSep⟩ := nextRepresentative hr
  have hZs : AllMod Z 16 s := fun z hz => (hZ z hz).trans hsNext.symm
  have hXp : AllMod X 16 (5*s) := fun x hx => (hX x hx).trans hsPrev.symm
  have hNoX : ¬ Has7 X := fun h => hNo (has7_mono (fun _ hx => Finset.mem_union_left _ hx) h)
  have hNoZ : ¬ Has7 Z := fun h => hNo (has7_mono (fun _ hz => Finset.mem_union_right _ hz) h)
  have hNoZX : ¬ Has7 (Z ∪ X) := by
    rw [Finset.union_comm]
    exact hNo
  have hApart : Disjoint Z X := by
    refine Finset.disjoint_left.mpr ?_
    intro u huZ huX
    exact hSep ((hX u huX).symm.trans (hZs u huZ))
  exact Occupancy.adjacent h35 (oneLiftCap26 aff14 hr hX hNoX)
    (oneLiftCap26 aff14 hs hZs hNoZ)
    (rawPredecessorsCap6 aff14 hs hZs hXp hApart hNoZX)
    (adjacentLowSplit aff5 aff14 caps hr hX hZ hNo h35)

structure RemainingPredCaps (b c : Nat) : Prop where
  c16 : c = 16 → b ≤ 2
  c1718 : 17 ≤ c → c ≤ 18 → b ≤ 1
  c19 : 19 ≤ c → b = 0

/-- One-empty clockwise order (0,B,C,D). The remaining tail and raw
    nonempty-sibling caps are deliberately explicit, not inferred from
    normalized-color AFF6-freeness. -/
theorem oneEmptyFromBridges (aff14 : AffAt 14 6)
    {B C D : Finset ℤ} {r : ℤ} (hr : SignedRep r)
    (hC : AllMod C 16 r) (hB : AllMod B 16 (5*r)) (hApart : Disjoint C B)
    (hNo : ¬ Has7 (C ∪ B)) (h35 : B.card+C.card+D.card = 35)
    (hb1 : 1 ≤ B.card) (hb13 : B.card ≤ 13) (hd13 : D.card ≤ 13)
    (edge9 : 6 ≤ D.card → B.card = 9 → C.card ≤ 11)
    (edge10 : 6 ≤ D.card → 10 ≤ B.card → C.card ≤ 7)
    (tail : RemainingPredCaps B.card C.card) : False := by
  refine Occupancy.oneEmpty h35 hb1 hb13 hd13 edge9 edge10 ⟨?_,?_,tail.c16,tail.c1718,tail.c19⟩
  · intro h14
    exact rawPredecessorsCap6 aff14 hr hC hB hApart hNo (by omega)
  · exact rawPredecessorsCap5At15 aff14 hr hC hB hApart hNo

private theorem tooManyForTranslate {Q F : Finset ℤ} {u : ℤ}
    (hLarger : F.card < Q.card) (h : ∀ y ∈ Q, y+u ∈ F) : False := by
  let trans : ℤ ↪ ℤ := ⟨fun y => y+u, fun x y he => by change x+u = y+u at he; omega⟩
  have sub : Q.map trans ⊆ F := by
    intro x hx
    obtain ⟨y,hy,rfl⟩ := Finset.mem_map.mp hx
    exact h y hy
  have hc : Q.card ≤ F.card := by simpa only [Finset.card_map] using Finset.card_le_card sub
  omega

/-- Adapter for the old c≥19 branch, where the opposite side really has ≥6.
    This does not construct the two distinct AFF5 totals or the side split. -/
theorem predecessorFixedWithSixOpposite
    {U F Q Z : Finset ℤ} {a d r p : ℤ} (hd : d ≠ 0) (hr : SignedRep r)
    (hFU : F ⊆ U) (h5 : F.card = 5) (hAff : Aff F) (hColor : AllMod F 2 p)
    (hQU : Q ⊆ U) (hQ6 : 6 ≤ Q.card) (hQColor : ∀ y ∈ Q, y % 2 ≠ p % 2)
    (hRaw : AllMod (U.map (lift a d hd)) 16 r)
    (hZ : AllMod Z 16 (5*r)) (hNo : ¬ Has7 (U.map (lift a d hd) ∪ Z)) :
    ∀ z ∈ Z, z = 5*a+d*total F := by
  intro z hz
  obtain ⟨w,hw,alt⟩ := predecessor_from_normalized_side hd hr hFU h5 hAff hColor
    hQU (Finset.card_pos.mp (by omega)) hQColor hRaw hz (hZ z hz) hNo
  rcases alt with hEq | hTr
  · simpa only [hEq] using hw
  · have hSmall : F.card < Q.card := by omega
    exact (tooManyForTranslate hSmall hTr).elim

theorem noPredOfTwoFixedTotals {F G Z : Finset ℤ} {a d : ℤ}
    (hd : d ≠ 0) (hDistinct : total F ≠ total G)
    (hF : ∀ z ∈ Z, z = 5*a+d*total F) (hG : ∀ z ∈ Z, z = 5*a+d*total G) :
    Z.card = 0 := by
  by_contra hNonzero
  obtain ⟨z,hz⟩ := Finset.card_pos.mp (show 0 < Z.card by omega)
  have eq : d * (total F-total G) = 0 := by
    rw [mul_sub]
    have eF := hF z hz
    have eG := hG z hz
    omega
  exact hDistinct (sub_eq_zero.mp ((mul_eq_zero.mp eq).resolve_left hd))

end Another.Odd35.Integration
end

section
/- Source unit Odd35A444MiddlePredecessor; staged SHA-256 03d48edbfd63439e1e31399493fb4a506ba38bc03deb62c6fb3ac206105be56e. -/

/- The one-empty middle counts only (16 through 18).
   This module neither changes the previous source bytes nor treats
   normalized translation alternatives as cardinal bounds without proof. -/
namespace Another.Odd35.MiddlePredecessor
open A444ColorBridge
open Another.Odd35.Integration

abbrev Fits (Q F : Finset ℤ) (t : ℤ) : Prop := ∀ x ∈ Q, x+t ∈ F
abbrev center (a d t : ℤ) : ℤ := 5*a+d*t
abbrev PredData (a d : ℤ) (Q F Z : Finset ℤ) : Prop :=
  ∀ z ∈ Z, ∃ w : ℤ, z = center a d w ∧
    (w = total F ∨ Fits Q F (total F-w))

private theorem sumPair {x y : ℤ} (h : x ≠ y) :
    total ({x,y} : Finset ℤ) = x+y := by
  change (insert x ({y} : Finset ℤ)).sum id = x+y
  rw [Finset.sum_insert (by simpa using h)]
  simp

private theorem cardPair {x y : ℤ} (h : x ≠ y) :
    ({x,y} : Finset ℤ).card = 2 := by
  change (insert x ({y} : Finset ℤ)).card = 2
  rw [Finset.card_insert_of_notMem (by simpa using h)]
  simp

private theorem orderedShiftsConflict {F Q : Finset ℤ} {u v : ℤ}
    (hAff : Aff F) (hQ3 : 3 ≤ Q.card) (hu : Fits Q F u) (hv : Fits Q F v)
    (huv : u < v) : False := by
  classical
  have hQ : Q.Nonempty := Finset.card_pos.mp (by omega)
  let x := Q.min' hQ
  have hx : x ∈ Q := Finset.min'_mem Q hQ
  have herase := Finset.card_erase_add_one hx
  obtain ⟨y,hy,z,hz,hyz⟩ := Finset.one_lt_card.mp
    (show 1 < (Q.erase x).card by omega)
  have xly : x < y := Finset.min'_lt_of_mem_erase_min' Q hQ hy
  have xlz : x < z := Finset.min'_lt_of_mem_erase_min' Q hQ hz
  have chooseOther : ∃ t ∈ Q, x < t ∧ x+v ≠ t+u := by
    by_cases heq : x+v = y+u
    · exact ⟨z,(Finset.mem_erase.mp hz).2,xlz,by omega⟩
    · exact ⟨y,(Finset.mem_erase.mp hy).2,xly,heq⟩
  obtain ⟨t,ht,xlt,hneq⟩ := chooseOther
  let S : Finset ℤ := {x+u,t+v}
  let T : Finset ℤ := {x+v,t+u}
  have hS : S ⊆ F := by
    intro w hw
    change w ∈ ({x+u,t+v} : Finset ℤ) at hw
    simp only [Finset.mem_insert,Finset.mem_singleton] at hw
    rcases hw with rfl | rfl
    · exact hu x hx
    · exact hv t ht
  have hT : T ⊆ F := by
    intro w hw
    change w ∈ ({x+v,t+u} : Finset ℤ) at hw
    simp only [Finset.mem_insert,Finset.mem_singleton] at hw
    rcases hw with rfl | rfl
    · exact hv x hx
    · exact hu t ht
  have hm : x+u ≠ t+v := by omega
  have hcS : S.card = 2 := cardPair hm
  have hcT : T.card = 2 := cardPair hneq
  have hsS : total S = (x+u)+(t+v) := sumPair hm
  have hsT : total T = (x+v)+(t+u) := sumPair hneq
  have e : S = T := hAff S T hS hT (hcS.trans hcT.symm) (by omega)
  have first : x+u ∈ S := by simp [S]
  rw [e] at first
  change x+u ∈ ({x+v,t+u} : Finset ℤ) at first
  simp only [Finset.mem_insert,Finset.mem_singleton] at first
  rcases first with he | he <;> omega

/-- An AFF set cannot contain two distinct translates of a fixed ≥3-set.
    The proof only needs two crossed pairs; no graph/gap enumeration. -/
theorem translationUnique {F Q : Finset ℤ} {u v : ℤ}
    (hAff : Aff F) (hQ3 : 3 ≤ Q.card) (hu : Fits Q F u) (hv : Fits Q F v) :
    u = v := by
  rcases lt_trichotomy u v with hlt | heq | hgt
  · exact (orderedShiftsConflict hAff hQ3 hu hv hlt).elim
  · exact heq
  · exact (orderedShiftsConflict hAff hQ3 hv hu hgt).elim

private theorem centerOfTwo {Q F Z : Finset ℤ} {a d x y : ℤ}
    (hAff : Aff F) (hQ3 : 3 ≤ Q.card) (h : PredData a d Q F Z)
    (hx : x ∈ Z) (hy : y ∈ Z) (hne : x ≠ y) :
    x = center a d (total F) ∨ y = center a d (total F) := by
  by_cases hc1 : x = center a d (total F)
  · exact Or.inl hc1
  by_cases hc2 : y = center a d (total F)
  · exact Or.inr hc2
  obtain ⟨w1,e1,alt1⟩ := h x hx
  obtain ⟨w2,e2,alt2⟩ := h y hy
  have tr1 := alt1.resolve_left (fun eq => hc1 (by simpa only [eq] using e1))
  have tr2 := alt2.resolve_left (fun eq => hc2 (by simpa only [eq] using e2))
  have ueq := translationUnique hAff hQ3 tr1 tr2
  have weq : w1 = w2 := by omega
  exact (hne (e1.trans ((congrArg (center a d) weq).trans e2.symm))).elim

/-- One fixed AFF5 gives its ordinary center and at most one repaired center. -/
theorem capTwoFromOne {Q F Z : Finset ℤ} {a d : ℤ}
    (hAff : Aff F) (hQ3 : 3 ≤ Q.card) (h : PredData a d Q F Z) : Z.card ≤ 2 := by
  classical
  by_contra hBig
  let v := center a d (total F)
  have hr : 1 < (Z.erase v).card := by
    by_cases hv : v ∈ Z
    · have hE := Finset.card_erase_add_one hv
      omega
    · rw [Finset.erase_eq_of_notMem hv]
      omega
  obtain ⟨x,hx,y,hy,hxy⟩ := Finset.one_lt_card.mp hr
  rcases centerOfTwo hAff hQ3 h (Finset.mem_erase.mp hx).2
    (Finset.mem_erase.mp hy).2 hxy with e | e
  · exact (Finset.mem_erase.mp hx).1 e
  · exact (Finset.mem_erase.mp hy).1 e

private theorem centerInjective {a d : ℤ} (hd : d ≠ 0) : Function.Injective (center a d) := by
  intro s t he
  have e : d*(s-t)=0 := by
    rw [mul_sub]
    change 5*a+d*s = 5*a+d*t at he
    omega
  exact sub_eq_zero.mp ((mul_eq_zero.mp e).resolve_left hd)

/-- Exact stronger 17–18 bound once the three different total witnesses
    have been chosen. It is not needed for the middle occupancy arithmetic. -/
theorem capOneFromThree {Q F G H Z : Finset ℤ} {a d : ℤ} (hd : d ≠ 0)
    (hQ3 : 3 ≤ Q.card) (hF : Aff F) (hG : Aff G) (hH : Aff H)
    (nFG : total F ≠ total G) (nFH : total F ≠ total H) (nGH : total G ≠ total H)
    (pF : PredData a d Q F Z) (pG : PredData a d Q G Z) (pH : PredData a d Q H Z) :
    Z.card ≤ 1 := by
  by_contra hLarge
  obtain ⟨x,hx,y,hy,hxy⟩ := Finset.one_lt_card.mp (show 1 < Z.card by omega)
  have hF' := centerOfTwo hF hQ3 pF hx hy hxy
  have hG' := centerOfTwo hG hQ3 pG hx hy hxy
  have hH' := centerOfTwo hH hQ3 pH hx hy hxy
  have i : Function.Injective (center a d) := centerInjective hd
  have dFG : center a d (total F) ≠ center a d (total G) := fun e => nFG (i e)
  have dFH : center a d (total F) ≠ center a d (total H) := fun e => nFH (i e)
  have dGH : center a d (total G) ≠ center a d (total H) := fun e => nGH (i e)
  rcases hF' with eF | eF <;> rcases hG' with eG | eG <;>
    rcases hH' with eH | eH <;> omega

private theorem dataFromBridge {U F Z : Finset ℤ} {a d r p q : ℤ}
    (hd : d ≠ 0) (hr : SignedRep r) (hpq : p % 2 ≠ q % 2)
    (hF : F ⊆ color U p) (h5 : F.card = 5) (hAff : Aff F)
    (hQ3 : 3 ≤ (color U q).card) (hRaw : AllMod (U.map (lift a d hd)) 16 r)
    (hZ : AllMod Z 16 (5*r)) (hNo : ¬ Has7 (U.map (lift a d hd) ∪ Z)) :
    PredData a d (color U q) F Z := by
  intro z hz
  exact predecessor_from_normalized_side (U := U) (Q := color U q) hd hr
    (fun x hx => (Finset.mem_filter.mp (hF hx)).1) h5 hAff
    (fun x hx => (Finset.mem_filter.mp (hF hx)).2)
    (fun x hx => (Finset.mem_filter.mp hx).1)
    (Finset.card_pos.mp (by omega))
    (fun y hy e => hpq (e.symm.trans (Finset.mem_filter.mp hy).2))
    hRaw hz (hZ z hz) hNo

private theorem normSideCap (aff14 : AffAt 14 6)
    {U : Finset ℤ} {a d r p q : ℤ} (hd : d ≠ 0) (hr : SignedRep r)
    (hq : (color U q).Nonempty) (hpq : p % 2 ≠ q % 2)
    (hRaw : AllMod (U.map (lift a d hd)) 16 r)
    (hNo : ¬ Has7 (U.map (lift a d hd))) : (color U p).card ≤ 13 := by
  obtain ⟨y,hy⟩ := hq
  have hym := Finset.mem_filter.mp hy
  exact cap13_normalized_color aff14 (U := U) (P := color U p) (p := p) hd hr
    (fun x hx => (Finset.mem_filter.mp hx).1)
    (fun x hx => (Finset.mem_filter.mp hx).2) hym.1
    (fun e => hpq (e.symm.trans hym.2)) hRaw hNo

private theorem middleSplit (aff14 : AffAt 14 6)
    {C : Finset ℤ} {r : ℤ} (hr : SignedRep r) (hC : AllMod C 16 r)
    (hNo : ¬ Has7 C) (h16 : 16 ≤ C.card) :
    ∃ (a d : ℤ) (hd : d ≠ 0) (U : Finset ℤ) (p q : ℤ),
      C = U.map (lift a d hd) ∧ p % 2 ≠ q % 2 ∧
      8 ≤ (color U p).card ∧ 3 ≤ (color U q).card ∧
      (17 ≤ C.card → 9 ≤ (color U p).card) := by
  obtain ⟨a,d,hd,U,_,heq,h0,h1⟩ := exists_two_color_coordinates C (by omega)
  have hRaw : AllMod (U.map (lift a d hd)) 16 r := by simpa only [← heq] using hC
  have hNo' : ¬ Has7 (U.map (lift a d hd)) := by simpa only [← heq] using hNo
  have h0cap := normSideCap (p := 0) (q := 1) aff14 hd hr h1 (by decide) hRaw hNo'
  have h1cap := normSideCap (p := 1) (q := 0) aff14 hd hr h0 (by decide) hRaw hNo'
  have hsum := color_partition_card U
  have hcard : C.card = U.card := by rw [heq,Finset.card_map]
  by_cases hOrder : (color U 1).card ≤ (color U 0).card
  · refine ⟨a,d,hd,U,0,1,heq,by decide,by omega,by omega,?_⟩
    intro h17
    omega
  · refine ⟨a,d,hd,U,1,0,heq,by decide,by omega,by omega,?_⟩
    intro h17
    omega

/-- An opposite side of size at least six has no repaired translate
    into any chosen AFF5. This includes the central 16, 8+8 split. -/
private theorem capOneWithLargeOpposite {U F Z : Finset ℤ} {a d r p q : ℤ}
    (hd : d ≠ 0) (hr : SignedRep r) (hpq : p % 2 ≠ q % 2)
    (hF : F ⊆ color U p) (h5 : F.card = 5) (hAff : Aff F)
    (hQ6 : 6 ≤ (color U q).card) (hRaw : AllMod (U.map (lift a d hd)) 16 r)
    (hZ : AllMod Z 16 (5*r)) (hNo : ¬ Has7 (U.map (lift a d hd) ∪ Z)) :
    Z.card ≤ 1 := by
  have fixed := predecessorFixedWithSixOpposite (U := U) (Q := color U q) hd hr
    (fun x hx => (Finset.mem_filter.mp (hF hx)).1) h5 hAff
    (fun x hx => (Finset.mem_filter.mp (hF hx)).2)
    (fun x hx => (Finset.mem_filter.mp hx).1) hQ6
    (fun y hy e => hpq (e.symm.trans (Finset.mem_filter.mp hy).2))
    hRaw hZ hNo
  by_contra hLarge
  obtain ⟨x,hx,y,hy,hxy⟩ := Finset.one_lt_card.mp (show 1 < Z.card by omega)
  exact hxy ((fixed x hx).trans (fixed y hy).symm)

/-- Full concrete weak middle cap, with no three-total witness input.
    For C.card=16 it fills the existing c16 slot exactly; the interval
    version is used only by the 16–18 occupancy contradiction below. -/
theorem rawCapTwoAt16to18 (aff5 : AffAt 8 5) (aff14 : AffAt 14 6)
    {C B : Finset ℤ} {r : ℤ} (hr : SignedRep r) (hC : AllMod C 16 r)
    (hB : AllMod B 16 (5*r)) (hNo : ¬ Has7 (C ∪ B))
    (h16 : 16 ≤ C.card) (_h18 : C.card ≤ 18) : B.card ≤ 2 := by
  have hNoC : ¬ Has7 C := fun h => hNo (has7_mono (fun _ hx => Finset.mem_union_left _ hx) h)
  obtain ⟨a,d,hd,U,p,q,heq,hpq,hp8,hq3,_⟩ := middleSplit aff14 hr hC hNoC h16
  have hRaw : AllMod (U.map (lift a d hd)) 16 r := by simpa only [← heq] using hC
  have hNo' : ¬ Has7 (U.map (lift a d hd) ∪ B) := by simpa only [← heq] using hNo
  obtain ⟨F,hF,h5,hAff⟩ := aff5 _ hp8
  by_cases hq6 : 6 ≤ (color U q).card
  · have hb1 := capOneWithLargeOpposite hd hr hpq hF h5 hAff hq6 hRaw hB hNo'
    omega
  · exact capTwoFromOne hAff hq3 (dataFromBridge hd hr hpq hF h5 hAff hq3 hRaw hB hNo')

theorem rawCapTwoAt16 (aff5 : AffAt 8 5) (aff14 : AffAt 14 6)
    {C B : Finset ℤ} {r : ℤ} (hr : SignedRep r) (hC : AllMod C 16 r)
    (hB : AllMod B 16 (5*r)) (hNo : ¬ Has7 (C ∪ B)) (h16 : C.card = 16) : B.card ≤ 2 :=
  rawCapTwoAt16to18 aff5 aff14 hr hC hB hNo (by omega) (by omega)

/-- No need for the stronger predecessor cap one to exclude these three
    counts. The separate 19+ and four-nonempty work is not touched. -/
theorem middleOccupancyImpossible (aff5 : AffAt 8 5) (aff14 : AffAt 14 6)
    {C B D : Finset ℤ} {r : ℤ} (hr : SignedRep r) (hC : AllMod C 16 r)
    (hB : AllMod B 16 (5*r)) (hNo : ¬ Has7 (C ∪ B))
    (h16 : 16 ≤ C.card) (h18 : C.card ≤ 18)
    (hD : D.card ≤ 13) (h35 : B.card+C.card+D.card = 35) : False := by
  have hB2 := rawCapTwoAt16to18 aff5 aff14 hr hC hB hNo h16 h18
  omega

abbrev ThreeTotalsAt9 : Prop :=
  ∀ S : Finset ℤ, 9 ≤ S.card →
    ∃ F G H : Finset ℤ, F ⊆ S ∧ G ⊆ S ∧ H ⊆ S ∧
      F.card = 5 ∧ G.card = 5 ∧ H.card = 5 ∧ Aff F ∧ Aff G ∧ Aff H ∧
      total F ≠ total G ∧ total F ≠ total H ∧ total G ≠ total H

/-- Exact old c17–18 port. Its only additional local input is the explicit
    different-total-existence theorem; no bound on repaired translations
    is assumed here. -/
theorem rawCapOneAt17to18 (aff14 : AffAt 14 6) (three : ThreeTotalsAt9)
    {C B : Finset ℤ} {r : ℤ} (hr : SignedRep r) (hC : AllMod C 16 r)
    (hB : AllMod B 16 (5*r)) (hNo : ¬ Has7 (C ∪ B))
    (h17 : 17 ≤ C.card) (_h18 : C.card ≤ 18) : B.card ≤ 1 := by
  have hNoC : ¬ Has7 C := fun h => hNo (has7_mono (fun _ hx => Finset.mem_union_left _ hx) h)
  obtain ⟨a,d,hd,U,p,q,heq,hpq,_,hq3,hp9⟩ := middleSplit aff14 hr hC hNoC (by omega)
  have hRaw : AllMod (U.map (lift a d hd)) 16 r := by simpa only [← heq] using hC
  have hNo' : ¬ Has7 (U.map (lift a d hd) ∪ B) := by simpa only [← heq] using hNo
  obtain ⟨F,G,H,hF,hG,hH,hf5,hg5,hh5,hFa,hGa,hHa,nFG,nFH,nGH⟩ := three _ (hp9 h17)
  exact capOneFromThree hd hq3 hFa hGa hHa nFG nFH nGH
    (dataFromBridge hd hr hpq hF hf5 hFa hq3 hRaw hB hNo')
    (dataFromBridge hd hr hpq hG hg5 hGa hq3 hRaw hB hNo')
    (dataFromBridge hd hr hpq hH hh5 hHa hq3 hRaw hB hNo')

end Another.Odd35.MiddlePredecessor
end

section
/- Source unit Odd35A444LargePredecessor; staged SHA-256 9f5291af0c3513e12fe245e644d6518a5ddbd8b59bf3b80b08f3dda39c58e626. -/

/- The 19+ predecessor branch only. This module adds the side-count and
   two distinct affine-five total witnesses; it does not alter the
   existing files or touch the 16–18 or four-nonempty branches. -/
open scoped BigOperators
namespace Another.Odd35.LargePredecessor
open A444ColorBridge
open Another.Odd35.Integration

private abbrev Earlier (L R : Finset ℤ) : Prop :=
  ∀ x ∈ L, ∀ y ∈ R, x < y

/-- An ordered cut obtained by extracting minima. Both sides stay in S. -/
private theorem splitFirst (k : Nat) :
    ∀ S : Finset ℤ, k ≤ S.card →
      ∃ L R : Finset ℤ, L ⊆ S ∧ R ⊆ S ∧ L.card = k ∧
        L.card + R.card = S.card ∧ Earlier L R := by
  classical
  induction k with
  | zero =>
    intro S _
    refine ⟨∅,S,Finset.empty_subset _,fun _ hx => hx,by simp,by simp,?_⟩
    intro x hx y hy
    simp at hx
  | succ k ih =>
    intro S h
    have hs : S.Nonempty := Finset.card_pos.mp (by omega)
    let x := S.min' hs
    have hx : x ∈ S := Finset.min'_mem S hs
    have hErase := Finset.card_erase_add_one hx
    obtain ⟨L,R,hL,hR,hCard,hSum,hOrder⟩ := ih (S.erase x) (by omega)
    have hxL : x ∉ L := fun hxL => (Finset.mem_erase.mp (hL hxL)).1 rfl
    have hNew := Finset.card_insert_of_notMem hxL
    refine ⟨insert x L,R,?_,fun y hy => (Finset.mem_erase.mp (hR hy)).2,
      by omega,by omega,?_⟩
    · intro u hu
      rcases Finset.mem_insert.mp hu with rfl | hu
      · exact hx
      · exact (Finset.mem_erase.mp (hL hu)).2
    · intro u hu y hy
      rcases Finset.mem_insert.mp hu with rfl | hu
      · exact Finset.min'_lt_of_mem_erase_min' S hs (hR hy)
      · exact hOrder u hu y hy

private theorem earlierDisjoint {L R : Finset ℤ} (h : Earlier L R) : Disjoint L R :=
  Finset.disjoint_left.mpr (fun x hx hy => (lt_irrefl x) (h x hx x hy))

private theorem cutFacts (S M : Finset ℤ) :
    (S \ M).card + (S ∩ M).card = S.card ∧
      total (S \ M) + total (S ∩ M) = total S := by
  classical
  have hd : Disjoint (S \ M) (S ∩ M) := Finset.disjoint_left.mpr (by
    intro x hs hm
    exact (Finset.mem_sdiff.mp hs).2 (Finset.mem_inter.mp hm).2)
  have hu : (S \ M) ∪ (S ∩ M) = S := by
    ext x
    simp only [Finset.mem_union,Finset.mem_sdiff,Finset.mem_inter]
    tauto
  have hc := Finset.card_union_of_disjoint hd
  have ht : total ((S \ M) ∪ (S ∩ M)) = total (S \ M) + total (S ∩ M) :=
    Finset.sum_union hd
  rw [hu] at hc ht
  exact ⟨hc.symm,ht.symm⟩

/-- If S has one more element than M, the centered mass of the two
    set differences gives the exact total comparison against M plus b. -/
private theorem balanceAt (S M : Finset ℤ) (hLen : S.card = M.card+1) (b : ℤ) :
    total S - total M - b =
      (∑ x ∈ S \ M, (x-b)) - (∑ x ∈ M \ S, (x-b)) := by
  obtain ⟨hcS,htS⟩ := cutFacts S M
  obtain ⟨hcM,htM⟩ := cutFacts M S
  rw [Finset.inter_comm M S] at hcM htM
  have hr : (S \ M).card = (M \ S).card+1 := by omega
  have hrZ : ((S \ M).card : ℤ) = ((M \ S).card : ℤ)+1 := by exact_mod_cast hr
  have sumCentered (A : Finset ℤ) :
      (∑ x ∈ A, (x-b)) = total A-(A.card : ℤ)*b := by
    rw [Finset.sum_sub_distrib]
    simp [total,nsmul_eq_mul]
  rw [sumCentered (S \ M),sumCentered (M \ S),hrZ,add_mul,one_mul]
  omega

private theorem totalLow {F L M : Finset ℤ} {b : ℤ}
    (hF : F ⊆ L ∪ M) (hLen : F.card = M.card+1)
    (hLow : ∀ x ∈ L, x ≤ b) (hMid : ∀ x ∈ M, b ≤ x) :
    total F ≤ total M + b := by
  have lo : (∑ x ∈ F \ M, (x-b)) ≤ 0 := Finset.sum_nonpos (by
    intro x hx
    have hm := Finset.mem_sdiff.mp hx
    rcases Finset.mem_union.mp (hF hm.1) with hl | hh
    · exact sub_nonpos.mpr (hLow x hl)
    · exact (hm.2 hh).elim)
  have hi : 0 ≤ (∑ x ∈ M \ F, (x-b)) := Finset.sum_nonneg (by
    intro x hx
    exact sub_nonneg.mpr (hMid x (Finset.mem_sdiff.mp hx).1))
  have e := balanceAt F M hLen b
  omega

private theorem totalHigh {G M R : Finset ℤ} {b : ℤ}
    (hG : G ⊆ M ∪ R) (hLen : G.card = M.card+1)
    (hMid : ∀ x ∈ M, x ≤ b) (hHigh : ∀ x ∈ R, b ≤ x) :
    total M + b ≤ total G := by
  have hi : 0 ≤ (∑ x ∈ G \ M, (x-b)) := Finset.sum_nonneg (by
    intro x hx
    have hm := Finset.mem_sdiff.mp hx
    rcases Finset.mem_union.mp (hG hm.1) with hl | hh
    · exact (hm.2 hl).elim
    · exact sub_nonneg.mpr (hHigh x hh))
  have lo : (∑ x ∈ M \ G, (x-b)) ≤ 0 := Finset.sum_nonpos (by
    intro x hx
    exact sub_nonpos.mpr (hMid x (Finset.mem_sdiff.mp hx).1))
  have e := balanceAt G M hLen b
  omega

/-- Two ordered eight-point windows may share exactly four middle sites.
    Every chosen lower AFF5 total is smaller than every chosen upper one. -/
theorem twoAffineFiveTotalsAt12 (aff5 : AffAt 8 5)
    {S : Finset ℤ} (h12 : 12 ≤ S.card) :
    ∃ F G : Finset ℤ, F ⊆ S ∧ G ⊆ S ∧ F.card = 5 ∧ G.card = 5 ∧
      Aff F ∧ Aff G ∧ total F < total G := by
  obtain ⟨L,T,hLS,hTS,hL4,hLT,hEarlier⟩ := splitFirst 4 S (by omega)
  obtain ⟨M,R,hMT,hRT,hM4,hMR,hMidHigh⟩ := splitFirst 4 T (by omega)
  have hLowMid : Earlier L M := fun x hx y hy => hEarlier x hx y (hMT hy)
  have hLMeq := Finset.card_union_of_disjoint (earlierDisjoint hLowMid)
  have hMReq := Finset.card_union_of_disjoint (earlierDisjoint hMidHigh)
  obtain ⟨F,hF,hf5,hfA⟩ := aff5 (L ∪ M) (by omega)
  obtain ⟨G,hG,hg5,hgA⟩ := aff5 (M ∪ R) (by omega)
  have hLne : L.Nonempty := Finset.card_pos.mp (by omega)
  have hRne : R.Nonempty := Finset.card_pos.mp (by omega)
  let l := L.max' hLne
  let r := R.min' hRne
  have hl : l ∈ L := Finset.max'_mem L hLne
  have hr : r ∈ R := Finset.min'_mem R hRne
  have hlr : l < r := hEarlier l hl r (hRT hr)
  have hfUpper : total F ≤ total M + l := totalLow hF (by omega)
    (fun x hx => Finset.le_max' L x hx) (fun x hx => (hLowMid l hl x hx).le)
  have hgLower : total M + r ≤ total G := totalHigh hG (by omega)
    (fun x hx => (hMidHigh x hx r hr).le) (fun x hx => Finset.min'_le R x hx)
  refine ⟨F,G,?_,?_,hf5,hg5,hfA,hgA,by omega⟩
  · intro x hx
    rcases Finset.mem_union.mp (hF hx) with h | h
    · exact hLS h
    · exact hTS (hMT h)
  · intro x hx
    rcases Finset.mem_union.mp (hG hx) with h | h
    · exact hTS (hMT h)
    · exact hTS (hRT h)

private theorem total_mod_two (F : Finset ℤ) {p : ℤ} (h : AllMod F 2 p) :
    total F ≡ (F.card : ℤ) * p [ZMOD 2] := by
  classical
  induction F using Finset.induction_on with
  | empty => simp [total,Int.ModEq]
  | @insert x G hx ih =>
    have ex : x ≡ p [ZMOD 2] := h x (Finset.mem_insert_self _ _)
    have eg := ih (fun y hy => h y (Finset.mem_insert_of_mem hy))
    have hh : ((insert x G).card : ℤ)*p = p+(G.card : ℤ)*p := by
      rw [Finset.card_insert_of_notMem hx,Nat.cast_add,Nat.cast_one]
      ring
    rw [show total (insert x G) = x+total G by simp [total,hx],hh]
    exact ex.add eg

private theorem colorSubset {U : Finset ℤ} {p : ℤ} : color U p ⊆ U :=
  fun _ h => (Finset.mem_filter.mp h).1

private theorem colorMod {U : Finset ℤ} {p : ℤ} : AllMod (color U p) 2 p :=
  fun _ h => (Finset.mem_filter.mp h).2

private theorem otherMod {U : Finset ℤ} {p q : ℤ} (h : p % 2 ≠ q % 2) :
    ∀ y ∈ color U q, y % 2 ≠ p % 2 := by
  intro y hy he
  exact h (he.symm.trans (colorMod y hy))

private theorem normalizedColorCap (aff14 : AffAt 14 6)
    {U : Finset ℤ} {a d r p q : ℤ} (hd : d ≠ 0) (hr : SignedRep r)
    (hpq : p % 2 ≠ q % 2) (hne : (color U q).Nonempty)
    (hRaw : AllMod (U.map (lift a d hd)) 16 r)
    (hNo : ¬ Has7 (U.map (lift a d hd))) : (color U p).card ≤ 13 := by
  obtain ⟨y,hy⟩ := hne
  exact cap13_normalized_color aff14 hd hr colorSubset colorMod
    (colorSubset hy) (otherMod hpq y hy) hRaw hNo

private theorem fixedFromColor
    {U F Z : Finset ℤ} {a d r p q : ℤ} (hd : d ≠ 0) (hr : SignedRep r)
    (hpq : p % 2 ≠ q % 2) (hF : F ⊆ color U p) (h5 : F.card = 5) (hAff : Aff F)
    (hQ6 : 6 ≤ (color U q).card) (hRaw : AllMod (U.map (lift a d hd)) 16 r)
    (hZ : AllMod Z 16 (5*r)) (hNo : ¬ Has7 (U.map (lift a d hd) ∪ Z)) :
    ∀ z ∈ Z, z = 5*a+d*total F :=
  predecessorFixedWithSixOpposite (U := U) (Q := color U q) hd hr
    (fun _ hx => colorSubset (hF hx)) h5 hAff
    (fun x hx => colorMod x (hF hx)) colorSubset hQ6 (otherMod hpq) hRaw hZ hNo

/-- Exact previously unconnected RemainingPredCaps.c19 port. The fixed-value
    and two-total uniqueness proof bodies are imported, not replayed. -/
theorem rawPredecessorsEmptyAt19 (aff5 : AffAt 8 5) (aff14 : AffAt 14 6)
    {C B : Finset ℤ} {r : ℤ} (hr : SignedRep r) (hC : AllMod C 16 r)
    (hB : AllMod B 16 (5*r)) (hNo : ¬ Has7 (C ∪ B))
    (h19 : 19 ≤ C.card) : B.card = 0 := by
  have hNoC : ¬ Has7 C := fun h => hNo (has7_mono (fun _ hx => Finset.mem_union_left _ hx) h)
  obtain ⟨a,d,hd,U,_,heq,he,ho⟩ := exists_two_color_coordinates C (by omega)
  have hRaw : AllMod (U.map (lift a d hd)) 16 r := by simpa only [← heq] using hC
  have hNoLift : ¬ Has7 (U.map (lift a d hd)) := by simpa only [← heq] using hNoC
  have hNoBoth : ¬ Has7 (U.map (lift a d hd) ∪ B) := by simpa only [← heq] using hNo
  have h0cap := normalizedColorCap (p := 0) (q := 1) aff14 hd hr (by decide) ho hRaw hNoLift
  have h1cap := normalizedColorCap (p := 1) (q := 0) aff14 hd hr (by decide) he hRaw hNoLift
  have hsum := color_partition_card U
  have hcard : C.card = U.card := by rw [heq,Finset.card_map]
  have h0six : 6 ≤ (color U 0).card := by omega
  have h1six : 6 ≤ (color U 1).card := by omega
  by_cases h0eight : 8 ≤ (color U 0).card
  · by_cases h1eight : 8 ≤ (color U 1).card
    · obtain ⟨F,hF,hf5,hfAff⟩ := aff5 (color U 0) h0eight
      obtain ⟨G,hG,hg5,hgAff⟩ := aff5 (color U 1) h1eight
      have mf := total_mod_two F (p := 0) (fun x hx => colorMod x (hF hx))
      have mg := total_mod_two G (p := 1) (fun x hx => colorMod x (hG hx))
      have f0 : total F % 2 = 0 := by simpa [Int.ModEq] using mf
      have g1 : total G % 2 = 1 := by
        norm_num [Int.ModEq,hg5] at mg
        exact mg
      have hne : total F ≠ total G := by
        intro h
        rw [h] at f0
        omega
      exact noPredOfTwoFixedTotals hd hne
        (fixedFromColor (p := 0) (q := 1) hd hr (by decide) hF hf5 hfAff h1six hRaw hB hNoBoth)
        (fixedFromColor (p := 1) (q := 0) hd hr (by decide) hG hg5 hgAff h0six hRaw hB hNoBoth)
    · obtain ⟨F,G,hF,hG,hf5,hg5,hfAff,hgAff,hl⟩ :=
        twoAffineFiveTotalsAt12 aff5 (S := color U 0) (by omega)
      exact noPredOfTwoFixedTotals hd (ne_of_lt hl)
        (fixedFromColor (p := 0) (q := 1) hd hr (by decide) hF hf5 hfAff h1six hRaw hB hNoBoth)
        (fixedFromColor (p := 0) (q := 1) hd hr (by decide) hG hg5 hgAff h1six hRaw hB hNoBoth)
  · obtain ⟨F,G,hF,hG,hf5,hg5,hfAff,hgAff,hl⟩ :=
      twoAffineFiveTotalsAt12 aff5 (S := color U 1) (by omega)
    exact noPredOfTwoFixedTotals hd (ne_of_lt hl)
      (fixedFromColor (p := 1) (q := 0) hd hr (by decide) hF hf5 hfAff h0six hRaw hB hNoBoth)
      (fixedFromColor (p := 1) (q := 0) hd hr (by decide) hG hg5 hgAff h0six hRaw hB hNoBoth)

/-- Only the new 19+ occupancy clause; the untouched c16 and c17–18
    conclusions are not imported into this boundary. -/
theorem largeOneEmptyImpossible (aff5 : AffAt 8 5) (aff14 : AffAt 14 6)
    {C B : Finset ℤ} {r : ℤ} (hr : SignedRep r) (hC : AllMod C 16 r)
    (hB : AllMod B 16 (5*r)) (hNo : ¬ Has7 (C ∪ B))
    (h19 : 19 ≤ C.card) (hb : 1 ≤ B.card) : False := by
  have hEmpty := rawPredecessorsEmptyAt19 aff5 aff14 hr hC hB hNo h19
  omega

end Another.Odd35.LargePredecessor
end

section
/- Source unit Odd35A444OneEmptyAssembly; staged SHA-256 56fa0ba7425d02fb8004674f0223e7a469c5db5dd6df2c67754fcddbe89c5158. -/

/- Private one-empty composition only. The raw repaired edge and raw
   sibling AFF6-freeness are explicit inputs, not facts inferred from
   the normalized-color or predecessor bridges. -/
namespace Another.Odd35.OneEmpty
open A444ColorBridge
open Another.Odd35.Integration

/-- B is the predecessor of C. For a trial in B, C is its successor,
    and D is B's sibling. Keep both actual-point quantifiers universal. -/
abbrev LowTrials (B C D : Finset ℤ) : Prop :=
  ∀ F : Finset ℤ, F ⊆ B → F.card = 5 → Aff F →
    ∀ z ∈ C, ∀ y ∈ D, P3 F (-z) ∨ y + (-z + total F) ∈ F

private def negSites : ℤ ↪ ℤ :=
  ⟨fun z => -z, by
    intro x y h
    change -x = -y at h
    omega⟩

/-- Use the signed *actual* target image, with no requirement that C is
    AFF6-free or that C itself has a sibling. -/
theorem lowOrdinaryBound (caps : LocalCaps) {B C D : Finset ℤ}
    (hb9 : 9 ≤ B.card) (hb13 : B.card ≤ 13) (hFreeB : NoAffSix B)
    (hd6 : 6 ≤ D.card) (hTrial : LowTrials B C D) :
    C.card ≤ Occupancy.ordinaryCap B.card := by
  let W := C.map negSites
  have hW : ∀ w ∈ W, InJ B w := by
    intro w hw F hF hf5 hAff
    obtain ⟨z,hz,rfl⟩ := Finset.mem_map.mp (show w ∈ C.map negSites from hw)
    change P3 F (-z)
    exact FourNonempty.ordinary_actual_successor_if_six_siblings
      hd6 hf5 (hTrial F hF hf5 hAff) z hz
  have hc := caps B hb9 hb13 hFreeB W hW
  simpa only [W,Finset.card_map] using hc

private theorem ordinaryFromTen {n : Nat} (hn : 10 ≤ n) :
    Occupancy.ordinaryCap n ≤ 7 := by
  unfold Occupancy.ordinaryCap
  split_ifs <;> omega

/-- This is exactly the low count branch of (0,B,C,D). The old
    'C is reached from B' bound consumes B's cap, not C's cap. -/
theorem lowOneEmptyFromTrial (caps : LocalCaps) {B C D : Finset ℤ}
    (h35 : B.card+C.card+D.card = 35)
    (hb13 : B.card ≤ 13) (hc13 : C.card ≤ 13) (hd13 : D.card ≤ 13)
    (hFreeB : NoAffSix B) (hTrial : LowTrials B C D) : False := by
  have hc := lowOrdinaryBound caps (by omega) hb13 hFreeB (by omega) hTrial
  refine Occupancy.oneEmptyLow h35 hb13 hc13 hd13 ?_ ?_
  · intro _ e9
    simpa [Occupancy.ordinaryCap,e9] using hc
  · intro _ h10
    exact hc.trans (ordinaryFromTen h10)

private theorem sourceCap13 (aff14 : AffAt 14 6)
    {B : Finset ℤ} (hFree : NoAffSix B) : B.card ≤ 13 := by
  by_contra h
  exact hFree (aff14 B (by omega))

private theorem predecessorApart {r : ℤ} (hr : SignedRep r) : r % 16 ≠ (5*r) % 16 := by
  rcases hr with rfl | rfl | rfl | rfl <;> decide

/-- One empty lift: (0,B,C,D) in successor order.

The actual raw layout has C of class r, B of class 5r and D of class -3r
(so D is B's sibling). Geometry supplies the two raw sibling-free facts
and the low conditional per-y alternative. The 14/15, 16–18 and 19+
arithmetic/geometry helpers are called unchanged. -/
theorem oneEmptyFromPieces (aff5 : AffAt 8 5) (aff14 : AffAt 14 6) (caps : LocalCaps)
    {B C D : Finset ℤ} {r : ℤ} (hr : SignedRep r)
    (hC : AllMod C 16 r) (hB : AllMod B 16 (5*r))
    (hNo : ¬ Has7 ((B ∪ C) ∪ D)) (h35 : B.card+C.card+D.card = 35)
    (hb1 : 1 ≤ B.card) (hFreeB : NoAffSix B) (hFreeD : NoAffSix D)
    (hTrialLow : C.card ≤ 13 → LowTrials B C D) : False := by
  have hb13 := sourceCap13 aff14 hFreeB
  have hd13 := sourceCap13 aff14 hFreeD
  by_cases hc13 : C.card ≤ 13
  · exact lowOneEmptyFromTrial caps h35 hb13 hc13 hd13 hFreeB (hTrialLow hc13)
  have hSub : C ∪ B ⊆ (B ∪ C) ∪ D := by
    intro x hx
    rcases Finset.mem_union.mp hx with hc | hb
    · exact Finset.mem_union_left _ (Finset.mem_union_right _ hc)
    · exact Finset.mem_union_left _ (Finset.mem_union_left _ hb)
  have hNoCB : ¬ Has7 (C ∪ B) := fun h => hNo (has7_mono hSub h)
  have hApart : Disjoint C B := by
    refine Finset.disjoint_left.mpr ?_
    intro x hxC hxB
    exact predecessorApart hr ((hC x hxC).symm.trans (hB x hxB))
  by_cases h14 : C.card = 14
  · have hb6 := rawPredecessorsCap6 aff14 hr hC hB hApart hNoCB (by omega)
    omega
  by_cases h15 : C.card = 15
  · have hb5 := rawPredecessorsCap5At15 aff14 hr hC hB hApart hNoCB h15
    omega
  by_cases h18 : C.card ≤ 18
  · exact MiddlePredecessor.middleOccupancyImpossible aff5 aff14 hr hC hB hNoCB
      (by omega) h18 hd13 h35
  · exact LargePredecessor.largeOneEmptyImpossible aff5 aff14 hr hC hB hNoCB (by omega) hb1

end Another.Odd35.OneEmpty
end

section
/- Source unit Odd35Astra3OrdinaryRowsWithForwards; staged SHA-256 422cb6e5f17452ad6872944212a83fee9f5d31b7d9d2d3e255709ba324d8dbba. -/

/- Author-side ordinary J=0 row at cardinality 13 only.
   All raw/normalized predicates below use the existing A444 Aff, P3 and InJ. -/
open scoped BigOperators
namespace Another.Odd35.OrdinaryThirteen
open A444ColorBridge
open Another.Odd35.Integration
open Another.Odd35.FourNonempty

private theorem sumCut (S T : Finset ℤ) :
    total (S \ T) + total (S ∩ T) = total S := by
  classical
  have h : S ∩ T ⊆ S := fun _ hx => (Finset.mem_inter.mp hx).1
  have hs : S \ (S ∩ T) = S \ T := by
    ext x
    simp only [Finset.mem_sdiff,Finset.mem_inter]
    tauto
  have he : total (S \ (S ∩ T))+total (S ∩ T)=total S := Finset.sum_sdiff h
  simpa only [hs] using he

private theorem orderedQuartetTotal {a b c d : ℤ}
    (h1 : a < b) (h2 : b < c) (h3 : c < d) :
    total (trialQuartet a b c d) = a+b+c+d := by
  have h12 : a ≠ b := by omega
  have h13 : a ≠ c := by omega
  have h14 : a ≠ d := by omega
  have h23 : b ≠ c := by omega
  have h24 : b ≠ d := by omega
  have h34 : c ≠ d := by omega
  simp [trialQuartet,total,h12,h13,h14,h23,h24,h34,add_assoc]

/-- Two disjoint equal-sum pairs cannot partition an ordered quartet
    except in its extremes-versus-middle parallelogram. -/
private theorem noSplitAtMin {a b c d : ℤ} {S T : Finset ℤ}
    (hab : a < b) (hbc : b < c) (hcd : c < d) (hne : a+d ≠ b+c)
    (hS2 : S.card = 2) (hU : S ∪ T = trialQuartet a b c d)
    (hD : Disjoint S T) (hTot : total S = total T) (ha : a ∈ S) : False := by
  classical
  obtain ⟨x,y,hxy,eS⟩ := Finset.card_eq_two.mp hS2
  have em : a=x ∨ a=y := by simpa [eS] using ha
  have findOther : ∃ u ∈ S, u ≠ a ∧ S = ({a,u} : Finset ℤ) := by
    rcases em with e | e
    · subst x
      exact ⟨y,by simp [eS],hxy.symm,eS⟩
    · subst y
      have er : S = ({a,x} : Finset ℤ) := by
        rw [eS]
        ext t
        simp [or_comm]
      exact ⟨x,by simp [eS],hxy,er⟩
  obtain ⟨u,hu,hua,eU⟩ := findOther
  have huK : u ∈ trialQuartet a b c d := by
    rw [← hU]
    exact Finset.mem_union_left _ hu
  have sumPair : total S = a+u := by simp [eU,total,hua.symm]
  have sumU : total (S ∪ T) = total S+total T := Finset.sum_union hD
  rw [hU,orderedQuartetTotal hab hbc hcd] at sumU
  simp only [trialQuartet,Finset.mem_insert,Finset.mem_singleton] at huK
  rcases huK with h | h | h | h <;> omega

/-- The only failed affine-four condition in strict order is a+d=b+c. -/
private theorem affineQuartet {a b c d : ℤ}
    (hab : a < b) (hbc : b < c) (hcd : c < d) (hne : a+d ≠ b+c) :
    Aff (trialQuartet a b c d) := by
  classical
  intro S T hS hT hCards hTotals
  let X := S \ T
  let Y := T \ S
  have hEqCard : X.card = Y.card := Finset.card_sdiff_eq_card_sdiff_iff.mpr hCards
  have hEqTotal : total X = total Y := by
    have eS := sumCut S T
    have eT := sumCut T S
    rw [Finset.inter_comm T S] at eT
    change total (S \ T) = total (T \ S)
    omega
  have hDis : Disjoint X Y := Finset.disjoint_left.mpr (by
    intro z hx hy
    exact (Finset.mem_sdiff.mp hx).2 (Finset.mem_sdiff.mp hy).1)
  have hUnionSub : X ∪ Y ⊆ trialQuartet a b c d := by
    intro x hx
    rcases Finset.mem_union.mp hx with hx | hx
    · exact hS (Finset.mem_sdiff.mp hx).1
    · exact hT (Finset.mem_sdiff.mp hx).1
  have hK4 := trialQuartetCard hab hbc hcd
  have hUC := Finset.card_union_of_disjoint hDis
  have hULE := Finset.card_le_card hUnionSub
  by_cases hz : X.card = 0
  · have eX : X = ∅ := Finset.card_eq_zero.mp hz
    have eY : Y = ∅ := Finset.card_eq_zero.mp (by omega)
    ext x
    constructor
    · intro hx
      by_contra hn
      have hm : x ∈ X := Finset.mem_sdiff.mpr ⟨hx,hn⟩
      simpa [eX] using hm
    · intro hx
      by_contra hn
      have hm : x ∈ Y := Finset.mem_sdiff.mpr ⟨hx,hn⟩
      simpa [eY] using hm
  by_cases h1 : X.card = 1
  · obtain ⟨x,ex⟩ := Finset.card_eq_one.mp h1
    obtain ⟨y,ey⟩ := Finset.card_eq_one.mp (show Y.card=1 by omega)
    have exy : x = y := by simpa [ex,ey,total] using hEqTotal
    have hx : x ∈ X := by simp [ex]
    have hy : x ∈ Y := by simp [ey,exy]
    exact ((Finset.disjoint_left.mp hDis) hx hy).elim
  have hx2 : X.card = 2 := by omega
  have hy2 : Y.card = 2 := by omega
  have huv : X ∪ Y = trialQuartet a b c d :=
    Finset.eq_of_subset_of_card_le hUnionSub (by omega)
  have ha : a ∈ X ∪ Y := by rw [huv]; simp [trialQuartet]
  rcases Finset.mem_union.mp ha with hx | hy
  · exact (noSplitAtMin hab hbc hcd hne hx2 huv hDis hEqTotal hx).elim
  · have hvu : Y ∪ X = trialQuartet a b c d := by rw [Finset.union_comm]; exact huv
    exact (noSplitAtMin hab hbc hcd hne hy2 hvu hDis.symm hEqTotal.symm hy).elim

/-- Reusable six-site ordered witness; no opposite-phase R2 estimates. -/
theorem separatedAffFoursOfSix {S : Finset ℤ} (h6 : 6 ≤ S.card) :
    ∃ K L : Finset ℤ, K ⊆ S ∧ L ⊆ S ∧ K.card = 4 ∧ L.card = 4 ∧
      Aff K ∧ Aff L ∧ Disjoint (trialTriples K) (trialTriples L) := by
  classical
  let E := S.orderEmbOfFin (rfl : S.card = S.card)
  let ia : Fin S.card := ⟨0,by omega⟩
  let ib : Fin S.card := ⟨1,by omega⟩
  let ic : Fin S.card := ⟨2,by omega⟩
  let iD : Fin S.card := ⟨3,by omega⟩
  let ie : Fin S.card := ⟨4,by omega⟩
  let iF : Fin S.card := ⟨5,by omega⟩
  let a := E ia
  let b := E ib
  let c := E ic
  let d := E iD
  let e := E ie
  let f := E iF
  have hab : a < b := E.strictMono (show ia < ib from by change (0 : Nat) < 1; decide)
  have hbc : b < c := E.strictMono (show ib < ic from by change (1 : Nat) < 2; decide)
  have hcd : c < d := E.strictMono (show ic < iD from by change (2 : Nat) < 3; decide)
  have hde : d < e := E.strictMono (show iD < ie from by change (3 : Nat) < 4; decide)
  have hef : e < f := E.strictMono (show ie < iF from by change (4 : Nat) < 5; decide)
  have ma : a ∈ S := Finset.orderEmbOfFin_mem S rfl ia
  have mb : b ∈ S := Finset.orderEmbOfFin_mem S rfl ib
  have mc : c ∈ S := Finset.orderEmbOfFin_mem S rfl ic
  have md : d ∈ S := Finset.orderEmbOfFin_mem S rfl iD
  have me : e ∈ S := Finset.orderEmbOfFin_mem S rfl ie
  have mf : f ∈ S := Finset.orderEmbOfFin_mem S rfl iF
  let u := if a+d=b+c then e else d
  let v := if c+f=d+e then b else c
  have hcu : c < u := by unfold u; split_ifs <;> omega
  have hue : u ≤ e := by unfold u; split_ifs <;> omega
  have hbv : b ≤ v := by unfold v; split_ifs <;> omega
  have hvd : v < d := by unfold v; split_ifs <;> omega
  have hnLow : a+u ≠ b+c := by unfold u; split_ifs <;> omega
  have hnHigh : v+f ≠ d+e := by unfold v; split_ifs <;> omega
  have mu : u ∈ S := by unfold u; split_ifs <;> assumption
  have mv : v ∈ S := by unfold v; split_ifs <;> assumption
  refine ⟨trialQuartet a b c u,trialQuartet v d e f,?_,?_,
    trialQuartetCard hab hbc hcu,trialQuartetCard hvd hde hef,
    affineQuartet hab hbc hcu hnLow,affineQuartet hvd hde hef hnHigh,?_⟩
  · intro x hx
    simp only [trialQuartet,Finset.mem_insert,Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl | rfl <;> assumption
  · intro x hx
    simp only [trialQuartet,Finset.mem_insert,Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl | rfl <;> assumption
  · rw [trialQuartetTriples hab hbc hcu, trialQuartetTriples hvd hde hef]
    refine Finset.disjoint_left.mpr ?_
    intro w hw1 hw2
    have eLo : w ≤ b+c+e := by
      simp only [extremeR3,Finset.mem_insert,Finset.mem_singleton] at hw1
      rcases hw1 with he | he | he | he <;> omega
    have eHi : b+d+e ≤ w := by
      simp only [extremeR3,Finset.mem_insert,Finset.mem_singleton] at hw2
      rcases hw2 with he | he | he | he <;> omega
    omega

private theorem extendOpposite {U P K : Finset ℤ} {p y : ℤ}
    (hP : P ⊆ U) (hCol : AllMod P 2 p) (hy : y ∈ U) (hDiff : y%2 ≠ p%2)
    (hK : K ⊆ P) (hAff : Aff K) :
    insert y K ⊆ U ∧ (insert y K).card = K.card+1 ∧ Aff (insert y K) := by
  have hKcol : AllMod K 2 p := fun x hx => hCol x (hK hx)
  have hn : y ∉ K := fun hk => hDiff (hKcol y hk)
  refine ⟨?_,Finset.card_insert_of_notMem hn,aff_insert_other_color hKcol hDiff hAff⟩
  intro x hx
  rcases Finset.mem_insert.mp hx with rfl | hx
  · exact hy
  · exact hP (hK hx)

private theorem atMostSevenOfOpposite (aff5 : AffAt 8 5)
    {U P : Finset ℤ} {p y : ℤ} (free : NoAffSix U)
    (hP : P ⊆ U) (hCol : AllMod P 2 p) (hy : y ∈ U) (hDiff : y%2 ≠ p%2) :
    P.card ≤ 7 := by
  by_contra hBig
  obtain ⟨K,hK,h5,hAff⟩ := aff5 P (by omega)
  obtain ⟨hS,hCard,hA⟩ := extendOpposite hP hCol hy hDiff hK hAff
  exact free ⟨insert y K,hS,by omega,hA⟩

private theorem samePhaseInTriples {U P K : Finset ℤ} {p y w : ℤ}
    (hP : P ⊆ U) (hCol : AllMod P 2 p) (hy : y ∈ U) (hDiff : y%2 ≠ p%2)
    (hK : K ⊆ P) (h4 : K.card = 4) (hAff : Aff K)
    (hw : w%2 = p%2) (hJ : InJ U w) : w ∈ trialTriples K := by
  obtain ⟨hS,hCard,hA⟩ := extendOpposite hP hCol hy hDiff hK hAff
  have hp : P3 (insert y K) w := hJ (insert y K) hS (by omega) hA
  have hColK : AllMod K 2 p := fun x hx => hCol x (hK hx)
  rcases normalizedTrialPhaseSplit h4 hColK hDiff w (mem_palette.mpr hp) with h | h
  · exact h.1
  · exact (hDiff (h.2.symm.trans hw)).elim

private theorem noCommonInLargeColor {U P : Finset ℤ} {p y w : ℤ}
    (hP : P ⊆ U) (hCol : AllMod P 2 p) (hy : y ∈ U) (hDiff : y%2 ≠ p%2)
    (h6 : 6 ≤ P.card) (hw : w%2 = p%2) (hJ : InJ U w) : False := by
  obtain ⟨K,L,hK,hL,h4K,h4L,hAffK,hAffL,hsep⟩ := separatedAffFoursOfSix h6
  exact (Finset.disjoint_left.mp hsep)
    (samePhaseInTriples hP hCol hy hDiff hK h4K hAffK hw hJ)
    (samePhaseInTriples hP hCol hy hDiff hL h4L hAffL hw hJ)

private theorem normalizedThirteenEmpty (aff5 : AffAt 8 5) {U : Finset ℤ}
    (h13 : U.card = 13) (free : NoAffSix U)
    (e : (color U 0).Nonempty) (o : (color U 1).Nonempty) (w : ℤ) : ¬ InJ U w := by
  obtain ⟨x,hx⟩ := e
  obtain ⟨y,hy⟩ := o
  have hx0 := Finset.mem_filter.mp hx
  have hy1 := Finset.mem_filter.mp hy
  have sub (p : ℤ) : color U p ⊆ U := fun _ h => (Finset.mem_filter.mp h).1
  have col (p : ℤ) : AllMod (color U p) 2 p := fun _ h => (Finset.mem_filter.mp h).2
  have diff0 : y%2 ≠ (0:ℤ)%2 := by have eq := hy1.2; omega
  have diff1 : x%2 ≠ (1:ℤ)%2 := by have eq := hx0.2; omega
  have cap0 := atMostSevenOfOpposite aff5 free (sub 0) (col 0) hy1.1 diff0
  have cap1 := atMostSevenOfOpposite aff5 free (sub 1) (col 1) hx0.1 diff1
  have hs := color_partition_card U
  intro hJ
  by_cases h0 : w%2 = 0
  · exact noCommonInLargeColor (sub 0) (col 0) hy1.1 diff0 (by omega) (by omega) hJ
  · exact noCommonInLargeColor (sub 1) (col 1) hx0.1 diff1 (by omega) (by omega) hJ

private theorem subsetUnderMap (f : ℤ ↪ ℤ) {S T : Finset ℤ} (h : S ⊆ T) :
    S.map f ⊆ T.map f := by
  intro x hx
  obtain ⟨y,hy,rfl⟩ := Finset.mem_map.mp hx
  exact Finset.mem_map.mpr ⟨y,h hy,rfl⟩

private theorem sumOfLift (F : Finset ℤ) {a d : ℤ} (hd : d ≠ 0) :
    total (F.map (lift a d hd)) = (F.card : ℤ)*a+d*total F := by
  change (F.map (lift a d hd)).sum id = _
  rw [Finset.sum_map]
  change (∑ x ∈ F, (a+d*x)) = _
  rw [Finset.sum_add_distrib, ← Finset.mul_sum]
  simp [total,nsmul_eq_mul]

private theorem liftWeightThreeDown {F : Finset ℤ} {a d w : ℤ}
    (hd : d ≠ 0) (h5 : F.card = 5) (hp : P3 (F.map (lift a d hd)) w) :
    ∃ v : ℤ, w = 3*a+d*v ∧ P3 F v := by
  obtain ⟨X,hX,Y,hY,e⟩ := hp
  obtain ⟨x,hx,ex⟩ := Finset.mem_map.mp hX
  obtain ⟨y,hy,ey⟩ := Finset.mem_map.mp hY
  change a+d*x = X at ex
  change a+d*y = Y at ey
  refine ⟨total F-x-y,?_,⟨x,hx,y,hy,rfl⟩⟩
  have hSum : total (F.map (lift a d hd)) = 5*a+d*total F := by
    simpa [h5] using (sumOfLift F hd)
  rw [hSum,← ex,← ey] at e
  calc
    w = 5*a+d*total F-(a+d*x)-(a+d*y) := e
    _ = 3*a+d*(total F-x-y) := by ring

private theorem uniqueWeightThree {a d w v u : ℤ} (hd : d ≠ 0)
    (hv : w = 3*a+d*v) (hu : w = 3*a+d*u) : v=u := by
  have h : d*(v-u)=0 := by rw [mul_sub]; omega
  exact sub_eq_zero.mp ((mul_eq_zero.mp h).resolve_left hd)

/-- Exact LocalCaps row at 13, with unchanged repeated-removal P3 and AFF5-at-8.
    No ordinary J9/J10/J11/J12 or repaired palette claim here. -/
theorem ordinaryThirteenLocalCap (aff5 : AffAt 8 5) {V : Finset ℤ}
    (h13 : V.card = 13) (free : NoAffSix V) : LocalCap V := by
  obtain ⟨a,d,hd,U,_,hEq,he,ho⟩ := exists_two_color_coordinates V (by omega)
  have h13U : U.card = 13 := by simpa only [hEq,Finset.card_map] using h13
  have fLift : NoAffSix (U.map (lift a d hd)) := by simpa only [← hEq] using free
  have fU : NoAffSix U := by
    rintro ⟨F,hF,h6,hAff⟩
    exact fLift ⟨F.map (lift a d hd),subsetUnderMap _ hF,by simpa using h6,aff_lift hd hAff⟩
  intro W hw
  by_contra hn
  have hWpos : 0 < W.card := by omega
  obtain ⟨w,hW⟩ := Finset.card_pos.mp hWpos
  have hJ : InJ (U.map (lift a d hd)) w := by simpa only [← hEq] using hw w hW
  have down (F : Finset ℤ) (hF : F ⊆ U) (h5 : F.card = 5) (hAff : Aff F) :
      ∃ v : ℤ, w=3*a+d*v ∧ P3 F v := by
    exact liftWeightThreeDown hd h5
      (hJ _ (subsetUnderMap _ hF) (by simpa using h5) (aff_lift hd hAff))
  obtain ⟨G,hG,h5,hAff⟩ := aff5 U (by omega)
  obtain ⟨v,hv,_⟩ := down G hG h5 hAff
  have hJV : InJ U v := by
    intro F hF hF5 hFA
    obtain ⟨u,hu,hPu⟩ := down F hF hF5 hFA
    have e : u=v := uniqueWeightThree hd hu hv
    simpa only [e] using hPu
  exact normalizedThirteenEmpty aff5 h13U fU he ho v hJV

/- Staged J12 extension. Insert only immediately before the final
   end Another.Odd35.OrdinaryThirteen of the pinned *private build copy*.
   This deliberately uses that file's private lemmas; it is not a module
   import and does not replace the saved J13 bytes. -/

/-- Among the three ordered quartets containing both endpoints of five
    sites, at most one can have the forbidden outer/inner tie. -/
private theorem twoAffFoursDistinctTotalsOfFive {S : Finset ℤ} (h5 : 5 ≤ S.card) :
    ∃ K L : Finset ℤ, K ⊆ S ∧ L ⊆ S ∧ K.card = 4 ∧ L.card = 4 ∧
      Aff K ∧ Aff L ∧ total K ≠ total L := by
  classical
  let E := S.orderEmbOfFin (rfl : S.card = S.card)
  let i0 : Fin S.card := ⟨0,by omega⟩
  let i1 : Fin S.card := ⟨1,by omega⟩
  let i2 : Fin S.card := ⟨2,by omega⟩
  let i3 : Fin S.card := ⟨3,by omega⟩
  let i4 : Fin S.card := ⟨4,by omega⟩
  let a := E i0
  let b := E i1
  let c := E i2
  let d := E i3
  let e := E i4
  have hab : a < b := E.strictMono (show i0 < i1 from by change (0 : Nat) < 1; decide)
  have hbc : b < c := E.strictMono (show i1 < i2 from by change (1 : Nat) < 2; decide)
  have hcd : c < d := E.strictMono (show i2 < i3 from by change (2 : Nat) < 3; decide)
  have hde : d < e := E.strictMono (show i3 < i4 from by change (3 : Nat) < 4; decide)
  have ma : a ∈ S := Finset.orderEmbOfFin_mem S rfl i0
  have mb : b ∈ S := Finset.orderEmbOfFin_mem S rfl i1
  have mc : c ∈ S := Finset.orderEmbOfFin_mem S rfl i2
  have md : d ∈ S := Finset.orderEmbOfFin_mem S rfl i3
  have me : e ∈ S := Finset.orderEmbOfFin_mem S rfl i4
  have sub {u v : ℤ} (hu : u ∈ S) (hv : v ∈ S) :
      trialQuartet a u v e ⊆ S := by
    intro x hx
    simp only [trialQuartet,Finset.mem_insert,Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl | rfl <;> assumption
  have t0 := orderedQuartetTotal hab hbc (show c < e by omega)
  have t1 := orderedQuartetTotal hab (show b < d by omega) hde
  have t2 := orderedQuartetTotal (show a < c by omega) hcd hde
  by_cases h0 : a+e=b+c
  · exact ⟨trialQuartet a b d e,trialQuartet a c d e,sub mb md,sub mc md,
      trialQuartetCard hab (by omega) hde,trialQuartetCard (by omega) hcd hde,
      affineQuartet hab (by omega) hde (by omega),
      affineQuartet (by omega) hcd hde (by omega),by omega⟩
  by_cases h1 : a+e=b+d
  · exact ⟨trialQuartet a b c e,trialQuartet a c d e,sub mb mc,sub mc md,
      trialQuartetCard hab hbc (by omega),trialQuartetCard (by omega) hcd hde,
      affineQuartet hab hbc (by omega) h0,
      affineQuartet (by omega) hcd hde (by omega),by omega⟩
  · exact ⟨trialQuartet a b c e,trialQuartet a b d e,sub mb mc,sub mb md,
      trialQuartetCard hab hbc (by omega),trialQuartetCard hab (by omega) hde,
      affineQuartet hab hbc (by omega) h0,
      affineQuartet hab (by omega) hde h1,by omega⟩

private theorem triplesOfFourTotal (K : Finset ℤ) (h4 : K.card = 4) :
    total (trialTriples K) = 3*total K := by
  change total (K.map (lift (total K) (-1) (by decide))) = _
  rw [sumOfLift K (by decide : (-1 : ℤ) ≠ 0),h4]
  ring

private theorem distinctTriplesIntersection {K L : Finset ℤ}
    (hK4 : K.card = 4) (hL4 : L.card = 4) (hne : total K ≠ total L) :
    (trialTriples K ∩ trialTriples L).card ≤ 3 := by
  classical
  let I := trialTriples K ∩ trialTriples L
  have hK : (trialTriples K).card = 4 := by simp [trialTriples,hK4]
  have hL : (trialTriples L).card = 4 := by simp [trialTriples,hL4]
  have subK : I ⊆ trialTriples K := fun _ hx => (Finset.mem_inter.mp hx).1
  have subL : I ⊆ trialTriples L := fun _ hx => (Finset.mem_inter.mp hx).2
  change I.card ≤ 3
  by_contra hBig
  have eK : I = trialTriples K := Finset.eq_of_subset_of_card_le subK (by omega)
  have eL : I = trialTriples L := Finset.eq_of_subset_of_card_le subL (by omega)
  have e := congrArg total (eK.symm.trans eL)
  rw [triplesOfFourTotal K hK4,triplesOfFourTotal L hL4] at e
  exact hne (by omega)

private theorem samePhaseFiveCap {U P W : Finset ℤ} {p y : ℤ}
    (hP : P ⊆ U) (hCol : AllMod P 2 p) (hy : y ∈ U) (hOpp : y%2 ≠ p%2)
    (h5 : P.card = 5) (hW : ∀ w ∈ W, InJ U w) :
    (color W p).card ≤ 3 := by
  obtain ⟨K,L,hK,hL,hK4,hL4,hKA,hLA,hn⟩ := twoAffFoursDistinctTotalsOfFive (by omega : 5 ≤ P.card)
  have hsub : color W p ⊆ trialTriples K ∩ trialTriples L := by
    intro w hw
    obtain ⟨hwW,hwp⟩ := Finset.mem_filter.mp hw
    exact Finset.mem_inter.mpr
      ⟨samePhaseInTriples hP hCol hy hOpp hK hK4 hKA hwp (hW w hwW),
       samePhaseInTriples hP hCol hy hOpp hL hL4 hLA hwp (hW w hwW)⟩
  exact (Finset.card_le_card hsub).trans (distinctTriplesIntersection hK4 hL4 hn)

private theorem samePhaseCapTwelve {U P W : Finset ℤ} {p y : ℤ}
    (hP : P ⊆ U) (hCol : AllMod P 2 p) (hy : y ∈ U) (hOpp : y%2 ≠ p%2)
    (h5 : 5 ≤ P.card) (hW : ∀ w ∈ W, InJ U w) :
    (color W p).card ≤ if 6 ≤ P.card then 0 else 3 := by
  by_cases h6 : 6 ≤ P.card
  · rw [if_pos h6]
    by_contra h
    obtain ⟨w,hw⟩ := Finset.card_pos.mp (by omega : 0 < (color W p).card)
    obtain ⟨hwW,hwp⟩ := Finset.mem_filter.mp hw
    exact noCommonInLargeColor hP hCol hy hOpp h6 hwp (hW w hwW)
  · rw [if_neg h6]
    exact samePhaseFiveCap hP hCol hy hOpp (by omega) hW

private theorem normalizedTwelveCap (aff5 : AffAt 8 5) {U W : Finset ℤ}
    (h12 : U.card = 12) (free : NoAffSix U)
    (e : (color U 0).Nonempty) (o : (color U 1).Nonempty)
    (hW : ∀ w ∈ W, InJ U w) : W.card ≤ 3 := by
  obtain ⟨x,hx⟩ := e
  obtain ⟨y,hy⟩ := o
  obtain ⟨hxU,hx0⟩ := Finset.mem_filter.mp hx
  obtain ⟨hyU,hy1⟩ := Finset.mem_filter.mp hy
  have sub (p : ℤ) : color U p ⊆ U := fun _ h => (Finset.mem_filter.mp h).1
  have col (p : ℤ) : AllMod (color U p) 2 p := fun _ h => (Finset.mem_filter.mp h).2
  have diff0 : y%2 ≠ (0:ℤ)%2 := by omega
  have diff1 : x%2 ≠ (1:ℤ)%2 := by omega
  have cap0 := atMostSevenOfOpposite aff5 free (sub 0) (col 0) hyU diff0
  have cap1 := atMostSevenOfOpposite aff5 free (sub 1) (col 1) hxU diff1
  have hU := color_partition_card U
  have hSumW := color_partition_card W
  have c0 := samePhaseCapTwelve (sub 0) (col 0) hyU diff0 (by omega) hW
  have c1 := samePhaseCapTwelve (sub 1) (col 1) hxU diff1 (by omega) hW
  by_cases h0 : 6 ≤ (color U 0).card <;> by_cases h1 : 6 ≤ (color U 1).card <;>
    simp only [h0,h1,if_true,if_false] at c0 c1 <;> omega

/-- Transfer only the finite actual common-target image, preserving its
    size. Existing weight-three affine transport supplies the coordinates. -/
private theorem finiteCommonTargetImage (aff5 : AffAt 8 5)
    {U W : Finset ℤ} {a d : ℤ} (hd : d ≠ 0) (h8 : 8 ≤ U.card)
    (hW : ∀ w ∈ W, InJ (U.map (lift a d hd)) w) :
    ∃ M : Finset ℤ, M.card = W.card ∧ ∀ v ∈ M, InJ U v := by
  classical
  obtain ⟨G,hG,hG5,hGA⟩ := aff5 U h8
  have coords (w : ↥W) : ∃ v : ℤ, (w : ℤ)=3*a+d*v ∧ InJ U v := by
    have Jw := hW w w.2
    have down (F : Finset ℤ) (hF : F ⊆ U) (h5 : F.card = 5) (hAff : Aff F) :
        ∃ v : ℤ, (w : ℤ)=3*a+d*v ∧ P3 F v :=
      liftWeightThreeDown hd h5
        (Jw _ (subsetUnderMap _ hF) (by simpa using h5) (aff_lift hd hAff))
    obtain ⟨v,hv,_⟩ := down G hG hG5 hGA
    refine ⟨v,hv,?_⟩
    intro F hF h5 hAff
    obtain ⟨u,hu,hPu⟩ := down F hF h5 hAff
    have eq := uniqueWeightThree hd hu hv
    simpa only [eq] using hPu
  choose f hf using coords
  have hinj : Function.Injective f := by
    intro u v huv
    apply Subtype.ext
    have eU := (hf u).1
    have eV := (hf v).1
    rw [huv] at eU
    exact eU.trans eV.symm
  let M := (Finset.univ : Finset ↥W).image f
  refine ⟨M,?_,?_⟩
  · change ((Finset.univ : Finset ↥W).image f).card = W.card
    rw [Finset.card_image_of_injective _ hinj]
    simp
  · intro v hv
    obtain ⟨w,_,rfl⟩ := Finset.mem_image.mp (show v ∈ (Finset.univ : Finset ↥W).image f from hv)
    exact (hf w).2

/-- Exact raw LocalCaps row at cardinality 12. -/
theorem ordinaryTwelveLocalCap (aff5 : AffAt 8 5) {V : Finset ℤ}
    (h12 : V.card = 12) (free : NoAffSix V) : LocalCap V := by
  obtain ⟨a,d,hd,U,_,hEq,he,ho⟩ := exists_two_color_coordinates V (by omega)
  have h12U : U.card = 12 := by simpa only [hEq,Finset.card_map] using h12
  have fLift : NoAffSix (U.map (lift a d hd)) := by simpa only [← hEq] using free
  have fU : NoAffSix U := by
    rintro ⟨F,hF,h6,hAff⟩
    exact fLift ⟨F.map (lift a d hd),subsetUnderMap _ hF,by simpa using h6,aff_lift hd hAff⟩
  intro W hw
  have jLift : ∀ w ∈ W, InJ (U.map (lift a d hd)) w := by simpa only [← hEq] using hw
  obtain ⟨M,hM,jM⟩ := finiteCommonTargetImage aff5 hd (by omega) jLift
  have hCap := normalizedTwelveCap aff5 h12U fU he ho jM
  have hW : W.card ≤ 3 := by omega
  simpa [Occupancy.ordinaryCap,h12] using hW

/- Staged J11 extension after the preserved J13/J12 proof bodies.
   Add the authorized private import Odd35RepairedTenTrialProviderV1 at
   the file header; this tail itself must stay inside the same namespace. -/

/-- Only the ordinary fixed-trial use of the existing witness record.
    Its own coordinate set need not equal any previously chosen normalization. -/
private theorem elevenOfSelectedSevenTrials (aff5 : AffAt 8 5)
    {V W : Finset ℤ} (h8 : 8 ≤ V.card) (q : RepairedTenTrials V)
    (jW : ∀ w ∈ W, InJ V w) : W.card ≤ 5 := by
  have hRawCard : V.card = q.X.card := by
    calc
      V.card = (q.X.map (lift q.base q.scale q.scale_ne)).card :=
        (congrArg (fun U : Finset ℤ => U.card) q.raw_eq).symm
      _ = q.X.card := by simp only [Finset.card_map]
  have jLift : ∀ w ∈ W, InJ (q.X.map (lift q.base q.scale q.scale_ne)) w := by
    rw [q.raw_eq]
    exact jW
  obtain ⟨M,hM,jM⟩ := finiteCommonTargetImage aff5 q.scale_ne (by omega) jLift
  let K := trialQuartet q.a q.b q.c q.u
  let L := trialQuartet q.v q.e q.f q.g
  have K4 : K.card = 4 := trialQuartetCard q.hab q.hbc q.hcu
  have L4 : L.card = 4 := trialQuartetCard q.hve q.hef q.hfg
  have Ksub : K ⊆ q.X := q.lowSub
  have Lsub : L ⊆ q.X := q.highSub
  have Kphase : AllMod K 2 q.p := q.lowPhase
  have Lphase : AllMod L 2 q.p := q.highPhase
  have KA : Aff K := q.lowAff
  have LA : Aff L := q.highAff
  obtain ⟨hK,hKc,hKA⟩ := extendOpposite Ksub Kphase q.minorityMem q.minorityPhase
    (show K ⊆ K from fun _ h => h) KA
  obtain ⟨hL,hLc,hLA⟩ := extendOpposite Lsub Lphase q.minorityMem q.minorityPhase
    (show L ⊆ L from fun _ h => h) LA
  have ordinaryCap : (palette (insert q.t K) ∩ palette (insert q.t L)).card ≤ 5 :=
    normalizedFixedExtremeIntersection_le_five q.hab q.hbc q.hcu q.hue q.hcv q.hve
      q.hef q.hfg q.lowPhase q.highPhase q.minorityPhase
  have sub : M ⊆ palette (insert q.t K) ∩ palette (insert q.t L) := by
    intro w hw
    exact Finset.mem_inter.mpr
      ⟨mem_palette.mpr (jM w hw _ hK (by omega) hKA),
       mem_palette.mpr (jM w hw _ hL (by omega) hLA)⟩
  have hc := (Finset.card_le_card sub).trans ordinaryCap
  omega

/-- The exact ordinary size-eleven row, with only the (7,4) and (6,5)
    cases up to swapping colors.  No stronger six-site ordinary R2
    theorem from Odd17, nor the old finite J9 bound, is used here. -/
theorem ordinaryElevenLocalCap (aff5 : AffAt 8 5) {V : Finset ℤ}
    (h11 : V.card = 11) (free : NoAffSix V) : LocalCap V := by
  obtain ⟨a,d,hd,U,_,hEq,he,ho⟩ := exists_two_color_coordinates V (by omega)
  have h11U : U.card = 11 := by simpa only [hEq,Finset.card_map] using h11
  have fLift : NoAffSix (U.map (lift a d hd)) := by simpa only [← hEq] using free
  have fU : NoAffSix U := by
    rintro ⟨F,hF,h6,hAff⟩
    exact fLift ⟨F.map (lift a d hd),subsetUnderMap _ hF,by simpa using h6,aff_lift hd hAff⟩
  obtain ⟨x,hx⟩ := he
  obtain ⟨y,hy⟩ := ho
  obtain ⟨hxU,hx0⟩ := Finset.mem_filter.mp hx
  obtain ⟨hyU,hy1⟩ := Finset.mem_filter.mp hy
  have sub (p : ℤ) : color U p ⊆ U := fun _ h => (Finset.mem_filter.mp h).1
  have col (p : ℤ) : AllMod (color U p) 2 p := fun _ h => (Finset.mem_filter.mp h).2
  have diff0 : y%2 ≠ (0:ℤ)%2 := by omega
  have diff1 : x%2 ≠ (1:ℤ)%2 := by omega
  have cap0 := atMostSevenOfOpposite aff5 fU (sub 0) (col 0) hyU diff0
  have cap1 := atMostSevenOfOpposite aff5 fU (sub 1) (col 1) hxU diff1
  have hcU := color_partition_card U
  intro W hw
  have capW : W.card ≤ 5 := by
    by_cases h07 : (color U 0).card = 7
    · obtain ⟨q⟩ := repairedTenTrialsFromSevenPhase (p := 0) hd hEq.symm h07 ⟨y,hyU,diff0⟩
      exact elevenOfSelectedSevenTrials aff5 (by omega) q hw
    by_cases h17 : (color U 1).card = 7
    · obtain ⟨q⟩ := repairedTenTrialsFromSevenPhase (p := 1) hd hEq.symm h17 ⟨x,hxU,diff1⟩
      exact elevenOfSelectedSevenTrials aff5 (by omega) q hw
    -- Both source colors have at most six and at least five.
    have jLift : ∀ w ∈ W, InJ (U.map (lift a d hd)) w := by simpa only [← hEq] using hw
    obtain ⟨M,hM,jM⟩ := finiteCommonTargetImage aff5 hd (by omega) jLift
    have hSumM := color_partition_card M
    have c0 := samePhaseCapTwelve (sub 0) (col 0) hyU diff0 (by omega) jM
    have c1 := samePhaseCapTwelve (sub 1) (col 1) hxU diff1 (by omega) jM
    by_cases h0 : 6 ≤ (color U 0).card <;> by_cases h1 : 6 ≤ (color U 1).card <;>
      simp only [h0,h1,if_true,if_false] at c0 c1 <;> omega
  simpa [Occupancy.ordinaryCap,h11] using capW

/- J10 staged consumer tail after the pinned J13/J12/J11 bodies.
   Add the separate existing OneEmptyAssembly import at the header of a
   private copy only. No changes to any source or official table. -/

abbrev SixPointThinOrdinaryPair : Prop :=
  ∀ S : Finset ℤ, S.card = 6 →
    ∃ K L : Finset ℤ, K ⊆ S ∧ L ⊆ S ∧ K.card = 4 ∧ L.card = 4 ∧
      Aff K ∧ Aff L ∧ Disjoint (trialTriples K) (trialTriples L) ∧
      (palette K ∩ palette L).card ≤ 6

private def translatedCore (E : Finset ℤ) (t : ℤ) : Finset ℤ :=
  E.map (lift t 1 (by decide))

private def fixedEnvelope (E : Finset ℤ) (TK TL t : ℤ) : Finset ℤ :=
  insert (TK-t) (insert (TL-t) (translatedCore E t))

private theorem fixedEnvelopeCard (E : Finset ℤ) (TK TL t : ℤ) :
    (fixedEnvelope E TK TL t).card ≤ E.card+2 := by
  have he : (translatedCore E t).card = E.card := by simp [translatedCore]
  have h1 := Finset.card_insert_le (a := TL-t) (s := translatedCore E t)
  have h2 := Finset.card_insert_le (a := TK-t) (s := insert (TL-t) (translatedCore E t))
  unfold fixedEnvelope
  omega

private theorem fixedEnvelopeTotalAtEight {E : Finset ℤ} {TK TL t : ℤ}
    (h6 : E.card ≤ 6) (h8 : 8 ≤ (fixedEnvelope E TK TL t).card) :
    total (fixedEnvelope E TK TL t) = total E+TK+TL+4*t := by
  classical
  have e6 : E.card=6 := by
    have h := fixedEnvelopeCard E TK TL t
    omega
  have hsCard : (translatedCore E t).card = 6 := by simp [translatedCore,e6]
  have h1 : TL-t ∉ translatedCore E t := by
    intro hMem
    have hIns := Finset.insert_eq_of_mem hMem
    have hc := Finset.card_insert_le (a := TK-t) (s := translatedCore E t)
    unfold fixedEnvelope at h8
    rw [hIns] at h8
    omega
  have h0 : TK-t ∉ insert (TL-t) (translatedCore E t) := by
    intro hMem
    have hIns := Finset.insert_eq_of_mem hMem
    have hc := Finset.card_insert_le (a := TL-t) (s := translatedCore E t)
    unfold fixedEnvelope at h8
    rw [hIns] at h8
    omega
  have hsTotal : total (translatedCore E t) = 6*t+total E := by
    simpa [translatedCore,e6] using
      (sumOfLift (a := t) (d := (1 : ℤ)) E (by decide))
  have e1 : total (insert (TL-t) (translatedCore E t)) = TL-t+total (translatedCore E t) := by
    simp [total,h1]
  have e0 : total (fixedEnvelope E TK TL t) =
      TK-t+total (insert (TL-t) (translatedCore E t)) := by
    simp [fixedEnvelope,total,h0]
  rw [e0,e1,hsTotal]
  ring

/-- Existing Odd35 equality argument. If eight target values persisted for
    two opposite sites, both envelopes would be exact. Their sums differ
    by four times the difference of the opposite sites. -/
theorem twoOppositeSitesExcludeEight {E W : Finset ℤ} {TK TL s t : ℤ}
    (h6 : E.card ≤ 6) (hd : s ≠ t)
    (hs : W ⊆ fixedEnvelope E TK TL s) (ht : W ⊆ fixedEnvelope E TK TL t) :
    W.card ≤ 7 := by
  have hcs := Finset.card_le_card hs
  have hct := Finset.card_le_card ht
  have hbs := fixedEnvelopeCard E TK TL s
  have hbt := fixedEnvelopeCard E TK TL t
  by_contra hBig
  have es : W = fixedEnvelope E TK TL s :=
    Finset.eq_of_subset_of_card_le hs (by omega)
  have et : W = fixedEnvelope E TK TL t :=
    Finset.eq_of_subset_of_card_le ht (by omega)
  have sums := congrArg total (es.symm.trans et)
  have sumS := fixedEnvelopeTotalAtEight (TK := TK) (TL := TL) (t := s) h6 (by omega)
  have sumT := fixedEnvelopeTotalAtEight (TK := TK) (TL := TL) (t := t) h6 (by omega)
  rw [sumS,sumT] at sums
  exact hd (by omega)

private theorem phaseEnvelopeMem {PL PH L3 H3 L2 H2 : Finset ℤ} {t p TL TH w : ℤ}
    (hDifferent : p%2 ≠ t%2) (hDisj : Disjoint L3 H3)
    (hL : palettePhaseSplit PL L3 L2 t p TL)
    (hH : palettePhaseSplit PH H3 H2 t p TH) (hwL : w ∈ PL) (hwH : w ∈ PH) :
    w ∈ fixedEnvelope (L2 ∩ H2) TL TH t := by
  rcases hL w hwL with l | l <;> rcases hH w hwH with h | h
  · exact (Finset.disjoint_left.mp hDisj l.1 h.1).elim
  · exact (hDifferent (l.2.symm.trans h.2)).elim
  · exact (hDifferent (h.2.symm.trans l.2)).elim
  · rcases l.1 with hl | hl
    · rcases h.1 with hh | hh
      · have hm : w ∈ translatedCore (L2 ∩ H2) t := by
          apply Finset.mem_map.mpr
          refine ⟨w-t,Finset.mem_inter.mpr ⟨hl,hh⟩,?_⟩
          change t+1*(w-t)=w
          omega
        exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hm)
      · simp [fixedEnvelope,hh]
    · simp [fixedEnvelope,hl]

private theorem commonTargetsInEnvelope {U P Q K L W : Finset ℤ} {p y : ℤ}
    (hP : P ⊆ U) (hCol : AllMod P 2 p) (hQ : Q ⊆ U)
    (hOpp : ∀ y ∈ Q, y%2 ≠ p%2) (hy : y ∈ Q)
    (hK : K ⊆ P) (hL : L ⊆ P) (hK4 : K.card = 4) (hL4 : L.card = 4)
    (hKA : Aff K) (hLA : Aff L) (hd : Disjoint (trialTriples K) (trialTriples L))
    (hW : ∀ w ∈ W, InJ U w) :
    W ⊆ fixedEnvelope (palette K ∩ palette L) (total K) (total L) y := by
  obtain ⟨hKS,hKc,hAK⟩ := extendOpposite hP hCol (hQ hy) (hOpp y hy) hK hKA
  obtain ⟨hLS,hLc,hAL⟩ := extendOpposite hP hCol (hQ hy) (hOpp y hy) hL hLA
  have cK : AllMod K 2 p := fun x hx => hCol x (hK hx)
  have cL : AllMod L 2 p := fun x hx => hCol x (hL hx)
  have hPK := normalizedTrialPhaseSplit hK4 cK (hOpp y hy)
  have hPL := normalizedTrialPhaseSplit hL4 cL (hOpp y hy)
  intro w hw
  exact phaseEnvelopeMem (fun e => hOpp y hy e.symm) hd hPK hPL
    (mem_palette.mpr (hW w hw _ hKS (by omega) hAK))
    (mem_palette.mpr (hW w hw _ hLS (by omega) hAL))

private theorem sixFourTenBounds (pair : SixPointThinOrdinaryPair)
    {U P Q W : Finset ℤ} {p : ℤ}
    (hP : P ⊆ U) (hCol : AllMod P 2 p) (hQ : Q ⊆ U)
    (hOpp : ∀ y ∈ Q, y%2 ≠ p%2) (h6 : P.card = 6) (h4 : Q.card = 4)
    (hW : ∀ w ∈ W, InJ U w) : W.card ≤ 8 ∧ W.card ≤ 7 := by
  obtain ⟨K,L,hK,hL,hK4,hL4,hKA,hLA,hd,hR⟩ := pair P h6
  obtain ⟨s,hs,t,ht,hst⟩ := Finset.one_lt_card.mp (show 1 < Q.card by omega)
  have sq := commonTargetsInEnvelope hP hCol hQ hOpp hs hK hL hK4 hL4 hKA hLA hd hW
  have tq := commonTargetsInEnvelope hP hCol hQ hOpp ht hK hL hK4 hL4 hKA hLA hd hW
  have hc := Finset.card_le_card sq
  have he := fixedEnvelopeCard (palette K ∩ palette L) (total K) (total L) s
  exact ⟨by omega,twoOppositeSitesExcludeEight hR hst sq tq⟩

/-- 7+3 uses the previous seven-site trials (≤5), 6+4 uses the weak
    six-site pair interface, and 5+5 uses the existing own-phase ≤3
    on each color.  The independent <=8 and strengthened <=7 outputs
    are deliberately given explicitly. -/
theorem ordinaryTenBoundsOfThinPair (aff5 : AffAt 8 5) (pair : SixPointThinOrdinaryPair)
    {V W : Finset ℤ} (h10 : V.card = 10) (free : NoAffSix V)
    (hw : ∀ w ∈ W, InJ V w) : W.card ≤ 8 ∧ W.card ≤ 7 := by
  obtain ⟨a,d,hd,U,_,hEq,he,ho⟩ := exists_two_color_coordinates V (by omega)
  have h10U : U.card=10 := by simpa only [hEq,Finset.card_map] using h10
  have fLift : NoAffSix (U.map (lift a d hd)) := by simpa only [← hEq] using free
  have fU : NoAffSix U := by
    rintro ⟨F,hF,h6,hAff⟩
    exact fLift ⟨F.map (lift a d hd),subsetUnderMap _ hF,by simpa using h6,aff_lift hd hAff⟩
  obtain ⟨x,hx⟩ := he
  obtain ⟨y,hy⟩ := ho
  obtain ⟨hxU,hx0⟩ := Finset.mem_filter.mp hx
  obtain ⟨hyU,hy1⟩ := Finset.mem_filter.mp hy
  have sub (p : ℤ) : color U p ⊆ U := fun _ h => (Finset.mem_filter.mp h).1
  have col (p : ℤ) : AllMod (color U p) 2 p := fun _ h => (Finset.mem_filter.mp h).2
  have diff0 : y%2 ≠ (0:ℤ)%2 := by omega
  have diff1 : x%2 ≠ (1:ℤ)%2 := by omega
  have allDiff0 : ∀ t ∈ color U 1, t%2 ≠ (0:ℤ)%2 := fun t ht => by
    have e := col 1 t ht
    omega
  have allDiff1 : ∀ t ∈ color U 0, t%2 ≠ (1:ℤ)%2 := fun t ht => by
    have e := col 0 t ht
    omega
  have cap0 := atMostSevenOfOpposite aff5 fU (sub 0) (col 0) hyU diff0
  have cap1 := atMostSevenOfOpposite aff5 fU (sub 1) (col 1) hxU diff1
  have hSumU := color_partition_card U
  by_cases h07 : (color U 0).card=7
  · obtain ⟨q⟩ := repairedTenTrialsFromSevenPhase (p := 0) hd hEq.symm h07 ⟨y,hyU,diff0⟩
    have e := elevenOfSelectedSevenTrials aff5 (by omega) q hw
    exact ⟨by omega,by omega⟩
  by_cases h17 : (color U 1).card=7
  · obtain ⟨q⟩ := repairedTenTrialsFromSevenPhase (p := 1) hd hEq.symm h17 ⟨x,hxU,diff1⟩
    have e := elevenOfSelectedSevenTrials aff5 (by omega) q hw
    exact ⟨by omega,by omega⟩
  have jLift : ∀ w ∈ W, InJ (U.map (lift a d hd)) w := by simpa only [← hEq] using hw
  obtain ⟨M,hM,jM⟩ := finiteCommonTargetImage aff5 hd (by omega) jLift
  by_cases h06 : (color U 0).card=6
  · have h := sixFourTenBounds pair (sub 0) (col 0) (sub 1) allDiff0 h06 (by omega) jM
    exact ⟨by omega,by omega⟩
  by_cases h16 : (color U 1).card=6
  · have h := sixFourTenBounds pair (sub 1) (col 1) (sub 0) allDiff1 h16 (by omega) jM
    exact ⟨by omega,by omega⟩
  have c0 := samePhaseFiveCap (sub 0) (col 0) hyU diff0 (by omega) jM
  have c1 := samePhaseFiveCap (sub 1) (col 1) hxU diff1 (by omega) jM
  have hSumM := color_partition_card M
  exact ⟨by omega,by omega⟩

/-- Strict existing table row, not the weaker result by itself. -/
theorem ordinaryTenLocalCapOfThinPair (aff5 : AffAt 8 5) (pair : SixPointThinOrdinaryPair)
    {V : Finset ℤ} (h10 : V.card=10) (free : NoAffSix V) : LocalCap V := by
  intro W hw
  have h := (ordinaryTenBoundsOfThinPair aff5 pair h10 free hw).2
  simpa [Occupancy.ordinaryCap,h10] using h

private def oneEmptyTargetNeg : ℤ ↪ ℤ :=
  ⟨fun x => -x,by intro x y e; change -x = -y at e; omega⟩

/-- Low-C one-empty count only. The ten-source branch uses the FIRST
    coordinate of ordinaryTenBounds, <=8, rather than pretending the
    whole four-nonempty or LocalCaps table tolerates that weakening. -/
theorem lowOneEmptyConsumesWeakTen (aff5 : AffAt 8 5) (pair : SixPointThinOrdinaryPair)
    (cap9 : ∀ V : Finset ℤ, V.card=9 → NoAffSix V → LocalCap V)
    {B C D : Finset ℤ} (h35 : B.card+C.card+D.card=35)
    (hB13 : B.card ≤ 13) (hC13 : C.card ≤ 13) (hD13 : D.card ≤ 13)
    (hFreeB : NoAffSix B) (hTrial : OneEmpty.LowTrials B C D) : False := by
  let W := C.map oneEmptyTargetNeg
  have hc : W.card=C.card := by simp [W]
  have hd6 : 6 ≤ D.card := by omega
  have jw : ∀ w ∈ W, InJ B w := by
    intro w hw F hF h5 hAff
    obtain ⟨z,hz,rfl⟩ := Finset.mem_map.mp (show w ∈ C.map oneEmptyTargetNeg from hw)
    change P3 F (-z)
    exact ordinary_actual_successor_if_six_siblings hd6 h5 (hTrial F hF h5 hAff) z hz
  by_cases hb9 : B.card=9
  · have h := cap9 B hb9 hFreeB W jw
    have h11 : W.card ≤ 11 := by simpa [Occupancy.ordinaryCap,hb9] using h
    omega
  by_cases hb10 : B.card=10
  · have h8 := (ordinaryTenBoundsOfThinPair aff5 pair hb10 hFreeB jw).1
    omega
  by_cases hb11 : B.card=11
  · have h := ordinaryElevenLocalCap aff5 hb11 hFreeB W jw
    have h5 : W.card ≤ 5 := by simpa [Occupancy.ordinaryCap,hb11] using h
    omega
  by_cases hb12 : B.card=12
  · have h := ordinaryTwelveLocalCap aff5 hb12 hFreeB W jw
    have h3 : W.card ≤ 3 := by simpa [Occupancy.ordinaryCap,hb12] using h
    omega
  have hb13 : B.card=13 := by omega
  have h := ordinaryThirteenLocalCap aff5 hb13 hFreeB W jw
  have h0 : W.card ≤ 0 := by simpa [Occupancy.ordinaryCap,hb13] using h
  omega

/- Existing Odd35 six-point central range argument. It realizes the
   thin-pair port from the same selected extreme quartets. -/
private def middleR2 (a b c d : ℤ) : Finset ℤ :=
  {a+b, a+c, a+d, b+c, b+d, c+d, a+c+d-b, a+b+d-c}

private theorem middleRange {a b c d w : ℤ}
    (hab : a < b) (hbc : b < c) (hcd : c < d) (hw : w ∈ middleR2 a b c d) :
    a+b ≤ w ∧ w ≤ c+d := by
  simp only [middleR2,Finset.mem_insert,Finset.mem_singleton] at hw
  rcases hw with h|h|h|h|h|h|h|h <;> omega

private theorem twoR2Outliers {a b c d w : ℤ} (hw : w ∈ extremeR2 a b c d) :
    w ∈ middleR2 a b c d ∨ w=b+c+d-a ∨ w=a+b+c-d := by
  simp only [extremeR2,middleR2,Finset.mem_insert,Finset.mem_singleton] at hw ⊢
  tauto

private theorem fullR2FromMiddle {a b c u v d e f : ℤ}
    (hab : a < b) (hbc : b < c) (hcu : c < u)
    (hvd : v < d) (hde : d < e) (hef : e < f)
    (hFirst : a+b < v+d) (hLast : c+u < e+f) :
    (extremeR2 a b c u ∩ extremeR2 v d e f).card ≤
      (middleR2 a b c u ∩ middleR2 v d e f).card+2 := by
  classical
  let I := middleR2 a b c u ∩ middleR2 v d e f
  let extra : Finset ℤ := {b+c+u-a,v+d+e-f}
  have hSub : extremeR2 a b c u ∩ extremeR2 v d e f ⊆ I ∪ extra := by
    intro w hw
    obtain ⟨hwL,hwR⟩ := Finset.mem_inter.mp hw
    by_cases upper : w=b+c+u-a
    · exact Finset.mem_union_right _ (by simp [extra,upper])
    by_cases lower : w=v+d+e-f
    · exact Finset.mem_union_right _ (by simp [extra,lower])
    have wl : v+d ≤ w := by
      rcases twoR2Outliers hwR with h | h | h
      · exact (middleRange hvd hde hef h).1
      · omega
      · exact (lower h).elim
    have wu : w ≤ c+u := by
      rcases twoR2Outliers hwL with h | h | h
      · exact (middleRange hab hbc hcu h).2
      · exact (upper h).elim
      · omega
    have hmL : w ∈ middleR2 a b c u := by
      rcases twoR2Outliers hwL with h | h | h
      · exact h
      · exact (upper h).elim
      · omega
    have hmR : w ∈ middleR2 v d e f := by
      rcases twoR2Outliers hwR with h | h | h
      · exact h
      · omega
      · exact (lower h).elim
    exact Finset.mem_union_left _ (Finset.mem_inter.mpr ⟨hmL,hmR⟩)
  have hL := Finset.card_le_card hSub
  have hU := Finset.card_union_le I extra
  have he : extra.card ≤ 2 := by
    unfold extra
    exact Finset.card_le_two
  change (extremeR2 a b c u ∩ extremeR2 v d e f).card ≤ I.card+2
  omega

private theorem tiedSixMiddleCap {a b c d e f : ℤ}
    (hab : a < b) (hbc : b < c) (hcd : c < d) (hde : d < e) (hef : e < f)
    (hLow : a+d=b+c) (hHigh : c+f=d+e) :
    (middleR2 a b c e ∩ middleR2 b d e f).card ≤ 4 := by
  classical
  let I := middleR2 a b c e ∩ middleR2 b d e f
  let A : Finset ℤ := {a+e,b+e,c+e,a+c+e-b,a+b+e-c}
  let B : Finset ℤ := {b+d,b+e,b+f,b+e+f-d,b+d+f-e}
  have subA : I ⊆ A := by
    intro w hw
    obtain ⟨hL,hR⟩ := Finset.mem_inter.mp hw
    have low := (middleRange (show b < d by omega) hde hef hR).1
    simp only [middleR2,Finset.mem_insert,Finset.mem_singleton] at hL
    simp only [A,Finset.mem_insert,Finset.mem_singleton]
    rcases hL with h|h|h|h|h|h|h|h <;> omega
  have subB : I ⊆ B := by
    intro w hw
    obtain ⟨hL,hR⟩ := Finset.mem_inter.mp hw
    have high := (middleRange hab hbc (show c < e by omega) hL).2
    simp only [middleR2,Finset.mem_insert,Finset.mem_singleton] at hR
    simp only [B,Finset.mem_insert,Finset.mem_singleton]
    rcases hR with h|h|h|h|h|h|h|h <;> omega
  change I.card ≤ 4
  by_contra hBig
  have cardA : A.card ≤ 5 := by unfold A; exact Finset.card_le_five
  have cardB : B.card ≤ 5 := by unfold B; exact Finset.card_le_five
  have eA : I=A := Finset.eq_of_subset_of_card_le subA (by omega)
  have eB : I=B := Finset.eq_of_subset_of_card_le subB (by omega)
  have ma : a+b+e-c ∈ I := by rw [eA]; simp [A]
  have mb : b+e+f-d ∈ I := by rw [eB]; simp [B]
  have ba := (middleRange (show b < d by omega) hde hef (Finset.mem_inter.mp ma).2).1
  have bb := (middleRange hab hbc (show c < e by omega) (Finset.mem_inter.mp mb).1).2
  omega

private theorem chosenSixR2Cap {a b c d e f : ℤ}
    (hab : a < b) (hbc : b < c) (hcd : c < d) (hde : d < e) (hef : e < f) :
    (extremeR2 a b c (if a+d=b+c then e else d) ∩
      extremeR2 (if c+f=d+e then b else c) d e f).card ≤ 6 := by
  classical
  by_cases hL : a+d=b+c
  · by_cases hH : c+f=d+e
    · simp only [hL,hH,if_true]
      have hr := fullR2FromMiddle hab hbc (show c<e by omega)
        (show b<d by omega) hde hef (by omega) (by omega)
      have hc := tiedSixMiddleCap hab hbc hcd hde hef hL hH
      omega
    · simp only [hL,hH,if_true,if_false]
      have hr := fullR2FromMiddle hab hbc (show c<e by omega)
        hcd hde hef (by omega) (by omega)
      let R : Finset ℤ := {c+d,c+e,c+d+f-e}
      have hc : (middleR2 a b c e ∩ middleR2 c d e f).card ≤ 3 := by
        have hs : middleR2 a b c e ∩ middleR2 c d e f ⊆ R := by
          intro w hw
          obtain ⟨hl,hh⟩ := Finset.mem_inter.mp hw
          have hb := (middleRange hab hbc (show c<e by omega) hl).2
          simp only [middleR2,Finset.mem_insert,Finset.mem_singleton] at hh
          simp only [R,Finset.mem_insert,Finset.mem_singleton]
          rcases hh with h|h|h|h|h|h|h|h <;> omega
        have hR : R.card ≤ 3 := by unfold R; exact Finset.card_le_three
        exact (Finset.card_le_card hs).trans hR
      omega
  · by_cases hH : c+f=d+e
    · simp only [hL,hH,if_true,if_false]
      have hr := fullR2FromMiddle hab hbc hcd
        (show b<d by omega) hde hef (by omega) (by omega)
      let R : Finset ℤ := {b+d,c+d,a+c+d-b}
      have hc : (middleR2 a b c d ∩ middleR2 b d e f).card ≤ 3 := by
        have hs : middleR2 a b c d ∩ middleR2 b d e f ⊆ R := by
          intro w hw
          obtain ⟨hl,hh⟩ := Finset.mem_inter.mp hw
          have hb := (middleRange (show b<d by omega) hde hef hh).1
          simp only [middleR2,Finset.mem_insert,Finset.mem_singleton] at hl
          simp only [R,Finset.mem_insert,Finset.mem_singleton]
          rcases hl with h|h|h|h|h|h|h|h <;> omega
        have hR : R.card ≤ 3 := by unfold R; exact Finset.card_le_three
        exact (Finset.card_le_card hs).trans hR
      omega
    · simp only [hL,hH,if_false]
      have hr := fullR2FromMiddle hab hbc hcd hcd hde hef (by omega) (by omega)
      have hc : (middleR2 a b c d ∩ middleR2 c d e f).card ≤ 1 := by
        have hs : middleR2 a b c d ∩ middleR2 c d e f ⊆ ({c+d} : Finset ℤ) := by
          intro w hw
          obtain ⟨hl,hh⟩ := Finset.mem_inter.mp hw
          have l := (middleRange hab hbc hcd hl).2
          have h := (middleRange hcd hde hef hh).1
          exact Finset.mem_singleton.mpr (by omega)
        simpa using Finset.card_le_card hs
      omega

/-- Six-site pair of actual AFF4 witnesses. R3 are disjoint, while
    repeated-pair R2 intersection is bounded just by six. -/
theorem sixPointThinOrdinaryPair : SixPointThinOrdinaryPair := by
  classical
  intro S h6
  let E := S.orderEmbOfFin h6
  have hm (i : Fin 6) : E i ∈ S := Finset.orderEmbOfFin_mem S h6 i
  let a := E 0
  let b := E 1
  let c := E 2
  let d := E 3
  let e := E 4
  let f := E 5
  have hab : a < b := E.strictMono (show (0 : Fin 6) < 1 by decide)
  have hbc : b < c := E.strictMono (show (1 : Fin 6) < 2 by decide)
  have hcd : c < d := E.strictMono (show (2 : Fin 6) < 3 by decide)
  have hde : d < e := E.strictMono (show (3 : Fin 6) < 4 by decide)
  have hef : e < f := E.strictMono (show (4 : Fin 6) < 5 by decide)
  let u := if a+d=b+c then e else d
  let v := if c+f=d+e then b else c
  have hcu : c < u := by unfold u; split_ifs <;> omega
  have hue : u ≤ e := by unfold u; split_ifs <;> omega
  have hbv : b ≤ v := by unfold v; split_ifs <;> omega
  have hvd : v < d := by unfold v; split_ifs <;> omega
  have noL : a+u ≠ b+c := by unfold u; split_ifs <;> omega
  have noH : v+f ≠ d+e := by unfold v; split_ifs <;> omega
  have huS : u ∈ S := by
    unfold u
    split_ifs
    · exact hm 4
    · exact hm 3
  have hvS : v ∈ S := by
    unfold v
    split_ifs
    · exact hm 1
    · exact hm 2
  have sub {w x y z : ℤ} (hw : w ∈ S) (hx : x ∈ S) (hy : y ∈ S) (hz : z ∈ S) :
      trialQuartet w x y z ⊆ S := by
    intro t ht
    simp only [trialQuartet,Finset.mem_insert,Finset.mem_singleton] at ht
    rcases ht with rfl | rfl | rfl | rfl <;> assumption
  refine ⟨trialQuartet a b c u,trialQuartet v d e f,sub (hm 0) (hm 1) (hm 2) huS,
    sub hvS (hm 3) (hm 4) (hm 5),trialQuartetCard hab hbc hcu,trialQuartetCard hvd hde hef,
    affineQuartet hab hbc hcu noL,affineQuartet hvd hde hef noH,?_,?_⟩
  · rw [trialQuartetTriples hab hbc hcu,trialQuartetTriples hvd hde hef]
    refine Finset.disjoint_left.mpr ?_
    intro w hwL hwH
    simp only [extremeR3,Finset.mem_insert,Finset.mem_singleton] at hwL hwH
    rcases hwL with h|h|h|h <;> rcases hwH with j|j|j|j <;> omega
  · rw [trialQuartetPalette hab hbc hcu,trialQuartetPalette hvd hde hef]
    exact chosenSixR2Cap hab hbc hcd hde hef

/-- Exact raw J10 table row supplied by the two-opposite equality proof. -/
theorem ordinaryTenLocalCap (aff5 : AffAt 8 5) {V : Finset ℤ}
    (h10 : V.card=10) (free : NoAffSix V) : LocalCap V :=
  ordinaryTenLocalCapOfThinPair aff5 sixPointThinOrdinaryPair h10 free

/- Thin staged completion of the ordinary LocalCaps table. Include this
   tail before the final end of the existing J10--J13 build copy, after
   adding import Odd35SixThreeOrdinaryPortV1 in the private import block.
   No palette proof is duplicated. -/

private theorem colorDualCardSum (S : Finset ℤ) (p : ℤ) :
    (color S p).card + (dualColor S p).card = S.card := by
  classical
  have hd : Disjoint (color S p) (dualColor S p) := Finset.disjoint_left.mpr (by
    intro x hx hy
    exact (Finset.mem_filter.mp hy).2 (Finset.mem_filter.mp hx).2)
  have hUnion : color S p ∪ dualColor S p = S := by
    ext x
    simp only [color,dualColor,Finset.mem_union,Finset.mem_filter]
    tauto
  have hcard := Finset.card_union_of_disjoint hd
  rw [hUnion] at hcard
  exact hcard.symm

private theorem dualOfZeroIsOne (S : Finset ℤ) : dualColor S 0 = color S 1 := by
  have hp (x : ℤ) : x%2 ≠ (0:ℤ)%2 ↔ x%2 = (1:ℤ)%2 := by omega
  ext x
  simp [dualColor,color,hp]

private theorem dualOfOneIsZero (S : Finset ℤ) : dualColor S 1 = color S 0 := by
  have hp (x : ℤ) : x%2 ≠ (1:ℤ)%2 ↔ x%2 = (0:ℤ)%2 := by omega
  ext x
  simp [dualColor,color,hp]

/-- Raw ordinary J9 from the existing normalized three-branch port.
    For fewer than nine targets the conclusion is immediate. For nine or
    more, the existing branch transport gives the two disjoint counts 3/8. -/
theorem ordinaryNineLocalCapOfRevisedPack
    (aff5 : AffAt 8 5) (nine : RevisedOrdinaryNineCaps)
    {V : Finset ℤ} (h9 : V.card = 9) (free : NoAffSix V) : LocalCap V := by
  obtain ⟨a,d,hd,U,_,hEq,he,ho⟩ := exists_two_color_coordinates V (by omega)
  have h9U : U.card = 9 := by simpa only [hEq,Finset.card_map] using h9
  have fLift : NoAffSix (U.map (lift a d hd)) := by simpa only [← hEq] using free
  have fU : NoAffSix U := by
    rintro ⟨F,hF,h6,hAff⟩
    exact fLift ⟨F.map (lift a d hd),subsetUnderMap _ hF,by simpa using h6,aff_lift hd hAff⟩
  have h0 : (color U 0).card ≤ 7 := by
    simpa only [dualOfOneIsZero] using (opposite_color_cap7 aff5 fU ho)
  have h1 : (color U 1).card ≤ 7 := by
    simpa only [dualOfZeroIsOne] using (opposite_color_cap7 aff5 fU he)
  intro W hW
  have jLift : ∀ w ∈ W, InJ (U.map (lift a d hd)) w := by simpa only [←hEq] using hW
  obtain ⟨M,hM,jM⟩ := finiteCommonTargetImage aff5 hd (by omega) jLift
  have out : W.card ≤ 11 := by
    by_cases hBig : 9 ≤ M.card
    · obtain ⟨p,hp,hdp⟩ := revisedNinePolarity nine h9U h0 h1 hBig jM
      have hm := colorDualCardSum M p
      omega
    · omega
  simpa [Occupancy.ordinaryCap,h9] using out

/-- Match the exact 11/7/5/3/0 table.  In particular the size-ten field
    deliberately consumes the strict existing <=7 theorem, not the
    weaker <=8 sufficient for the separate low one-empty use. -/
theorem odd35OrdinaryLocalCapsOfRevisedNine
    (aff5 : AffAt 8 5) (nine : RevisedOrdinaryNineCaps) : LocalCaps := by
  intro V hLow hHigh free
  have cases : V.card=9 ∨ V.card=10 ∨ V.card=11 ∨ V.card=12 ∨ V.card=13 := by omega
  rcases cases with h9 | h10 | h11 | h12 | h13
  · exact ordinaryNineLocalCapOfRevisedPack aff5 nine h9 free
  · exact ordinaryTenLocalCap aff5 h10 free
  · exact ordinaryElevenLocalCap aff5 h11 free
  · exact ordinaryTwelveLocalCap aff5 h12 free
  · exact ordinaryThirteenLocalCap aff5 h13 free

/-- Source-level exact Ultra-maker attachment.  The six-point input is
    already supplied by the existing J10 block. Remaining forwarding
    arguments are stated explicitly, never inferred from a candidate. -/
theorem odd35OrdinaryLocalCapsOfNineMakerPorts (aff5 : AffAt 8 5)
    (seven : ExistingSevenTrialsOrdinaryRule)
    (envelope : ExistingTwoTrialEnvelopeCount)
    (fiveOwn : ExistingFiveOwnPhaseRule) (fiveChoose : ExistingAffFourFromFive) :
    LocalCaps :=
  odd35OrdinaryLocalCapsOfRevisedNine aff5
    (revisedOrdinaryNineCapsFromPieces aff5 seven sixPointThinOrdinaryPair
      envelope fiveOwn fiveChoose)

theorem odd35OrdinaryLocalCapsNumericalValues :
    Occupancy.ordinaryCap 9 = 11 ∧ Occupancy.ordinaryCap 10 = 7 ∧
      Occupancy.ordinaryCap 11 = 5 ∧ Occupancy.ordinaryCap 12 = 3 ∧
      Occupancy.ordinaryCap 13 = 0 := by decide

/-
Optional private build-copy tail after OrdinaryElevenV1-same-file-tail,
before the final end Another.Odd35.OrdinaryThirteen. No author file edit.
This re-exports only the general fixed-trial lemma, not its J11 wrapper.
-/
theorem sevenTrialsOrdinaryForRevisedJ9 (aff5 : AffAt 8 5)
    {U W : Finset ℤ} (h8 : 8 ≤ U.card) (q : RepairedTenTrials U)
    (hW : ∀ w ∈ W, InJ U w) : W.card ≤ 5 :=
  elevenOfSelectedSevenTrials aff5 h8 q hW

/-
Optional private build-copy tail only. Place AFTER the existing Astra-3
Odd35OrdinaryTwelveV1-same-file-tail, before the unique final
end Another.Odd35.OrdinaryThirteen. No original file is edited.
These forwards do not use or rerun the J11/J12 caps themselves.
-/

theorem fiveOwnPhaseForRevisedJ9 {U P W : Finset ℤ} {p y : ℤ}
    (hP : P ⊆ U) (hCol : AllMod P 2 p) (hy : y ∈ U)
    (hOpp : y % 2 ≠ p % 2) (h5 : P.card = 5)
    (hW : ∀ w ∈ W, InJ U w) : (color W p).card ≤ 3 :=
  samePhaseFiveCap hP hCol hy hOpp h5 hW

theorem oneAffFourForRevisedJ9 (P : Finset ℤ) (h5 : 5 ≤ P.card) :
    ∃ K : Finset ℤ, K ⊆ P ∧ K.card = 4 ∧ Aff K := by
  obtain ⟨K, L, hK, _, h4, _, hA, _, _⟩ := twoAffFoursDistinctTotalsOfFive h5
  exact ⟨K, hK, h4, hA⟩

/-
Private build-copy appendix only, after the verified OrdinaryTen consumer
and six-order tails, before end Another.Odd35.OrdinaryThirteen.
It does not modify the author sources or any J10/J11/J12 conclusion.
-/
theorem twoTrialEnvelopeCountForRevisedJ9 {U P W K L : Finset ℤ} {p t : ℤ}
    (hP : P ⊆ U) (hCol : AllMod P 2 p) (ht : t ∈ U) (htOpp : t%2 ≠ p%2)
    (hK : K ⊆ P) (hL : L ⊆ P) (hK4 : K.card = 4) (hL4 : L.card = 4)
    (hKA : Aff K) (hLA : Aff L) (hDisj : Disjoint (trialTriples K) (trialTriples L))
    (hW : ∀ w ∈ W, InJ U w) :
    W.card ≤ (palette K ∩ palette L).card + 2 := by
  let Q : Finset ℤ := {t}
  have hQU : Q ⊆ U := by
    intro x hx
    have e : x = t := Finset.mem_singleton.mp hx
    simpa only [e] using ht
  have hQOpp : ∀ x ∈ Q, x%2 ≠ p%2 := by
    intro x hx
    have e : x = t := Finset.mem_singleton.mp hx
    simpa only [e] using htOpp
  have htQ : t ∈ Q := Finset.mem_singleton_self t
  have hSub := commonTargetsInEnvelope hP hCol hQU hQOpp htQ
    hK hL hK4 hL4 hKA hLA hDisj hW
  exact (Finset.card_le_card hSub).trans
    (fixedEnvelopeCard (palette K ∩ palette L) (total K) (total L) t)


/-
Private build-copy only, after Astra-3's same-file OrdinaryTwelve tail
and before its final namespace end. Forward two existing R3 facts,
without importing or reproving any ordinary J row in the consumer.
-/
theorem correctedFiveWitnessForward {S : Finset ℤ} (h5 : 5 ≤ S.card) :
    ∃ K L : Finset ℤ, K ⊆ S ∧ L ⊆ S ∧ K.card = 4 ∧ L.card = 4 ∧
      Aff K ∧ Aff L ∧ total K ≠ total L :=
  twoAffFoursDistinctTotalsOfFive h5

theorem correctedDistinctTriplesCapForward {K L : Finset ℤ}
    (hK4 : K.card = 4) (hL4 : L.card = 4) (hne : total K ≠ total L) :
    (trialTriples K ∩ trialTriples L).card ≤ 3 :=
  distinctTriplesIntersection hK4 hL4 hne

end Another.Odd35.OrdinaryThirteen
end

section
/- Source unit Odd35RevisedNineNamedBindingV1; staged SHA-256 f04752b4f75f652aade56c5cfa8a5d8022fd896a5fd5fc05fab9e98b9de71cab. -/

/- Private, uncompiled. The second module is the explicitly private
   build-copy alias of the exact Astra-3 ordinary row base and tails,
   with the four forwards inserted before its namespace end.
   No source is modified or compiled by creating this adapter. -/
namespace Another.Odd35.FourNonempty
open Another.Odd35.OrdinaryThirteen

theorem revisedNineWithAssembledOrdinaryForwards (aff5 : IncomingAffFive) :
    RevisedOrdinaryNineCaps :=
  revisedOrdinaryNineCapsFromPieces aff5 sevenTrialsOrdinaryForRevisedJ9
    sixPointThinOrdinaryPair twoTrialEnvelopeCountForRevisedJ9
    fiveOwnPhaseForRevisedJ9 oneAffFourForRevisedJ9

end Another.Odd35.FourNonempty
end

section
/- Source unit Odd35A444OneEmptyRawSiblingsV1; staged SHA-256 3cc20ca2fa880d1ef7563e5d0fa5241ae9244cfae41dac74c99990e001f78292. -/

/- Private raw sibling-to-one-empty port.  No symbolic supports, palette
   proofs, or four-nonempty geometry is reconstructed in this module. -/
namespace Another.Odd35.OneEmptyRawSiblings
open A444ColorBridge
open Another.Odd35.Integration
open Another.Odd35.OneEmpty

/-- Exact statement of the ordinary sibling extension supplied elsewhere. -/
abbrev RawSiblingOrdinary : Prop :=
  ∀ {F : Finset ℤ} {r y : ℤ}, SignedRep r → AllMod F 16 r →
    F.card ≤ 6 → Aff F → y % 16 = (9*r) % 16 → Ordinary (insert y F)

private theorem siblingResiduesApart {r : ℤ} (hr : SignedRep r) :
    (9*r) % 16 ≠ r % 16 := by
  rcases hr with rfl | rfl | rfl | rfl <;> decide

/-- Given an actual nonempty raw sibling inside the same no-DS7 ambient
    set, an affine six in X would turn into seven ordinary sites there. -/
theorem noAffSixOfSibling (extend : RawSiblingOrdinary)
    {X Y U : Finset ℤ} {r : ℤ} (hr : SignedRep r)
    (hX : AllMod X 16 r) (hY : AllMod Y 16 (9*r))
    (hXU : X ⊆ U) (hYU : Y ⊆ U) (hYne : Y.Nonempty)
    (hNo : ¬ Has7 U) : NoAffSix X := by
  classical
  rintro ⟨F,hFX,h6,hFA⟩
  obtain ⟨y,hy⟩ := hYne
  have hF : AllMod F 16 r := fun x hx => hX x (hFX hx)
  have hYmod : y % 16 = (9*r) % 16 := hY y hy
  have hyF : y ∉ F := fun hyF =>
    siblingResiduesApart hr (hYmod.symm.trans (hF y hyF))
  have h7 : (insert y F).card = 7 := by
    simp [Finset.card_insert_of_notMem hyF,h6]
  have hOrd : Ordinary (insert y F) := extend hr hF (by omega) hFA hYmod
  refine hNo ⟨insert y F,?_,h7,hOrd⟩
  intro z hz
  rcases Finset.mem_insert.mp hz with rfl | hz
  · exact hYU hy
  · exact hXU (hFX hz)

/-- In (empty,B,C,D), if C is class r then B, D are mutual siblings.
    Use the signed representatives rather than a false integer equality. -/
private theorem rawBCDSiblings {r : ℤ} (hr : SignedRep r) :
    ∃ b d : ℤ, SignedRep b ∧ SignedRep d ∧
      (5*r) % 16 = b % 16 ∧ (-3*r) % 16 = d % 16 ∧
      d % 16 = (9*b) % 16 ∧ b % 16 = (9*d) % 16 := by
  rcases hr with rfl | rfl | rfl | rfl
  · exact ⟨5,13,Or.inr (Or.inl rfl),Or.inr (Or.inr (Or.inr rfl)),
      by decide,by decide,by decide,by decide⟩
  · exact ⟨9,1,Or.inr (Or.inr (Or.inl rfl)),Or.inl rfl,
      by decide,by decide,by decide,by decide⟩
  · exact ⟨13,5,Or.inr (Or.inr (Or.inr rfl)),Or.inr (Or.inl rfl),
      by decide,by decide,by decide,by decide⟩
  · exact ⟨1,9,Or.inl rfl,Or.inr (Or.inr (Or.inl rfl)),
      by decide,by decide,by decide,by decide⟩

/-- The two AFF6 exclusions needed by the one-empty assembly.  There is
    deliberately no affine-freeness assertion about the middle lift C. -/
theorem rawBDNoAffSix (extend : RawSiblingOrdinary)
    {B C D : Finset ℤ} {r : ℤ} (hr : SignedRep r)
    (hB : AllMod B 16 (5*r)) (hD : AllMod D 16 (-3*r))
    (hBne : B.Nonempty) (hDne : D.Nonempty) (hNo : ¬ Has7 ((B ∪ C) ∪ D)) :
    NoAffSix B ∧ NoAffSix D := by
  obtain ⟨b,d,hb,hd,rb,rd,db,bd⟩ := rawBCDSiblings hr
  have hBmod : AllMod B 16 b := fun x hx => (hB x hx).trans rb
  have hDmod : AllMod D 16 d := fun x hx => (hD x hx).trans rd
  have hBD : AllMod B 16 (9*d) := fun x hx => (hBmod x hx).trans bd
  have hDB : AllMod D 16 (9*b) := fun x hx => (hDmod x hx).trans db
  have hBU : B ⊆ (B ∪ C) ∪ D := fun x hx =>
    Finset.mem_union_left _ (Finset.mem_union_left _ hx)
  have hDU : D ⊆ (B ∪ C) ∪ D := fun x hx => Finset.mem_union_right _ hx
  exact ⟨noAffSixOfSibling extend hb hBmod hDB hBU hDU hDne hNo,
    noAffSixOfSibling extend hd hDmod hBD hDU hBU hBne hNo⟩

/-- The sole new input to the previous assembly is the actual raw
    nonempty sibling data; its low-c trial still remains explicit. -/
theorem oneEmptyFromRawSiblings (extend : RawSiblingOrdinary)
    (aff5 : AffAt 8 5) (aff14 : AffAt 14 6) (caps : LocalCaps)
    {B C D : Finset ℤ} {r : ℤ} (hr : SignedRep r)
    (hC : AllMod C 16 r) (hB : AllMod B 16 (5*r)) (hD : AllMod D 16 (-3*r))
    (hBne : B.Nonempty) (hDne : D.Nonempty)
    (hNo : ¬ Has7 ((B ∪ C) ∪ D)) (h35 : B.card+C.card+D.card = 35)
    (hTrialLow : C.card ≤ 13 → LowTrials B C D) : False := by
  obtain ⟨hFreeB,hFreeD⟩ := rawBDNoAffSix extend hr hB hD hBne hDne hNo
  have hb1 : 1 ≤ B.card := Finset.card_pos.mpr hBne
  exact oneEmptyFromPieces aff5 aff14 caps hr hC hB hNo h35 hb1
    hFreeB hFreeD hTrialLow

end Another.Odd35.OneEmptyRawSiblings
end

section
/- Source unit Odd35A444OneEmptyRawSiblingUltraBindingV1; staged SHA-256 88fddf3843572882503939a9eb5b3bde19d1aab18332e70a14ed10198b569e71. -/

/- Author-side exact binding only. The second import requires the
   separately preserved Ultra export shims in a future combined private
   checkout. Neither preserved source nor any configuration changes here. -/
namespace Another.Odd35.OneEmptyRawSiblings
open A444ColorBridge

theorem ruleFromUltra : RawSiblingOrdinary := by
  intro F r y hr hF h6 hAff hy
  exact FourNonempty.ordinary_insert_raw_sibling hr hF h6 hAff hy

end Another.Odd35.OneEmptyRawSiblings
end

section
/- Source unit Odd35A444OneEmptyLowTrialBindingV1; staged SHA-256 5127cc0134e98eb2090f5525a170e3070bc8e2cf08c550675d9eac32f8502954. -/

/- One-empty low-c binding only. Ultra's actual support extraction is
   consumed through its declared theorem, not proved again here. -/
namespace Another.Odd35.OneEmptyLowTrialBinding
open A444ColorBridge
open Another.Odd35.Integration
open Another.Odd35.OneEmpty
open Another.Odd35.OneEmptyRawSiblings

/-- The signed set layout is (empty,B,C,D), with C in raw class r.
    In the raw trial B is the source, so s=5r mod 16 is its representative.
    D has 9s (the sibling of B) and C has -3s (the successor of B).
    Neither the high-c predecessor five-sum nor the raw source r from a
    different edge is substituted into this trial. -/
theorem lowTrialsOfActualOneEmpty {B C D : Finset ℤ} {r : ℤ}
    (hr : SignedRep r)
    (hC : AllMod C 16 r) (hB : AllMod B 16 (5*r)) (hD : AllMod D 16 (-3*r))
    (hNo : ¬ Has7 ((B ∪ C) ∪ D)) : LowTrials B C D := by
  let s := (5*r) % 16
  have hs : SignedRep s := signed_rep_of_raw (5*r) (by
    rcases hr with rfl | rfl | rfl | rfl <;> decide)
  have hsB : (5*r) % 16 = s % 16 := by
    rcases hr with rfl | rfl | rfl | rfl <;> decide
  have hsD : (-3*r) % 16 = (9*s) % 16 := by
    rcases hr with rfl | rfl | rfl | rfl <;> decide
  have hsC : r % 16 = (-3*s) % 16 := by
    rcases hr with rfl | rfl | rfl | rfl <;> decide
  intro F hFB h5 hAff z hz y hy
  have hRaw : AllMod F 16 s := fun x hx => (hB x (hFB hx)).trans hsB
  have hyMod : y % 16 = (9*s) % 16 := (hD y hy).trans hsD
  have hzMod : z % 16 = (-3*s) % 16 := (hC z hz).trans hsC
  have hFU : F ⊆ (B ∪ C) ∪ D := fun x hx =>
    Finset.mem_union_left _ (Finset.mem_union_left _ (hFB hx))
  have hyU : y ∈ (B ∪ C) ∪ D := Finset.mem_union_right _ hy
  have hzU : z ∈ (B ∪ C) ∪ D :=
    Finset.mem_union_left _ (Finset.mem_union_right _ hz)
  exact FourNonempty.actual_dichotomy_of_noDS7 hs hRaw h5 hAff hyMod hzMod
    hFU hyU hzU hNo

/-- One-empty assembly using the real trial and sibling proofs.
    LocalCaps and the threshold proofs are still explicit inputs. -/
theorem oneEmptyFromSignedLayout (aff5 : AffAt 8 5) (aff14 : AffAt 14 6)
    (caps : LocalCaps) {B C D : Finset ℤ} {r : ℤ} (hr : SignedRep r)
    (hC : AllMod C 16 r) (hB : AllMod B 16 (5*r)) (hD : AllMod D 16 (-3*r))
    (hBne : B.Nonempty) (hDne : D.Nonempty)
    (hNo : ¬ Has7 ((B ∪ C) ∪ D)) (h35 : B.card+C.card+D.card = 35) : False :=
  oneEmptyFromRawSiblings ruleFromUltra aff5 aff14 caps hr hC hB hD hBne hDne
    hNo h35 (fun _ => lowTrialsOfActualOneEmpty hr hC hB hD hNo)

end Another.Odd35.OneEmptyLowTrialBinding
end

section
/- Source unit Odd35A444EmptyAdjacentBindingsV1; staged SHA-256 2ab2bf4fb47506a7f54ea4fff4ee239668526a6610494b66dc982e6cf18955df. -/

/- Thin author-only binding. Odd35RevisedNineNamedBindingV1 imports the
   single staged ordinary-rows build copy with its four forwarders.
   Do not import a second copy of the row module. -/
namespace Another.Odd35.EmptyAdjacentBindings
open A444ColorBridge
open Another.Odd35.Integration
open Another.Odd35.FourNonempty
open Another.Odd35.OrdinaryThirteen
open Another.Odd35.OneEmptyLowTrialBinding

private theorem boundOrdinaryTable (aff5 : AffAt 8 5) : LocalCaps :=
  odd35OrdinaryLocalCapsOfRevisedNine aff5 (revisedNineWithAssembledOrdinaryForwards aff5)

/-- Exactly the previous one-empty geometry and threshold inputs. The
    separate LocalCaps argument is supplied by the pinned ordinary rows. -/
theorem oneEmptyWithBoundOrdinaryTable
    (aff5 : AffAt 8 5) (aff14 : AffAt 14 6)
    {B C D : Finset ℤ} {r : ℤ} (hr : SignedRep r)
    (hC : AllMod C 16 r) (hB : AllMod B 16 (5*r)) (hD : AllMod D 16 (-3*r))
    (hBne : B.Nonempty) (hDne : D.Nonempty)
    (hNo : ¬ Has7 ((B ∪ C) ∪ D)) (h35 : B.card+C.card+D.card = 35) : False :=
  oneEmptyFromSignedLayout aff5 aff14 (boundOrdinaryTable aff5)
    hr hC hB hD hBne hDne hNo h35

/-- Exactly the previous directed adjacent geometry and threshold inputs.
    In particular this adds no raw-sibling or color assumption on the target. -/
theorem adjacentWithBoundOrdinaryTable
    (aff5 : AffAt 8 5) (aff14 : AffAt 14 6)
    {X Z : Finset ℤ} {r : ℤ} (hr : SignedRep r)
    (hX : AllMod X 16 r) (hZ : AllMod Z 16 (-3*r))
    (hNo : ¬ Has7 (X ∪ Z)) (h35 : X.card + Z.card = 35) : False :=
  adjacentFromBridges aff5 aff14 (boundOrdinaryTable aff5) hr hX hZ hNo h35

end Another.Odd35.EmptyAdjacentBindings
end

section
/- Source unit Odd35A444TopLevelDispatchV1; staged SHA-256 f08a771fb8e04b3d120fa921d818f29de0f34361527fb727bd0fd59ba3fad77d. -/

/- Author-only private DRAFT. Gives the actual four-lift dispatcher; it
   neither imports the extra signed sibling engine nor fills the explicitly
   listed single, opposite, and four-occupied case interfaces. -/
namespace Another.Odd35.TopLevel
open A444ColorBridge
open Another.Odd35.SignedFinset
open Another.Odd35.Integration
open Another.Odd35.EmptyAdjacentBindings

/-- Expected two-root binding: existing pure oneLiftCap26 at AFF14. -/
abbrev SingleLiftPort : Prop :=
  ∀ {X : Finset ℤ} {r : ℤ}, SignedRep r → AllMod X 16 r →
    (¬ Has7 X) → X.card = 35 → False

/-- Expected two-root binding: actual raw sibling extension, noAffSixOfSibling,
    and AFF14. The stated cardinal is of the union. -/
abbrev OppositeLiftsPort : Prop :=
  ∀ {X Y : Finset ℤ} {r : ℤ}, SignedRep r →
    AllMod X 16 r → AllMod Y 16 (r+8) → X.Nonempty → Y.Nonempty →
    (¬ Has7 (X ∪ Y)) → (X ∪ Y).card = 35 → False

/-- Ultra's four-occupied case; the proof is not an implicit dependency.
    Sets are listed in the actual directed successor order 1, 13, 9, 5. -/
abbrev FourOccupiedPort : Prop :=
  ∀ (A B C D : Finset ℤ),
    AllMod A 16 1 → AllMod B 16 13 → AllMod C 16 9 → AllMod D 16 5 →
    A.Nonempty → B.Nonempty → C.Nonempty → D.Nonempty →
    (¬ Has7 (((A ∪ B) ∪ C) ∪ D)) →
    A.card + B.card + C.card + D.card = 35 → False

private theorem unionSubset {X Y U : Finset ℤ} (hX : X ⊆ U) (hY : Y ⊆ U) :
    X ∪ Y ⊆ U := by
  intro x hx
  exact (Finset.mem_union.mp hx).elim (fun hx => hX hx) (fun hy => hY hy)

private theorem noInSubset {U X : Finset ℤ} (hNo : ¬ Has7 U) (hX : X ⊆ U) :
    ¬ Has7 X :=
  fun h => hNo (has7_mono hX h)

private theorem zeroCard {X : Finset ℤ} (h : ¬ X.Nonempty) : X.card = 0 := by
  apply Finset.card_eq_zero.mpr
  ext x
  have hNot : x ∉ X := fun hx => h ⟨x, hx⟩
  simp [hNot]

private theorem rejectSingle (single : SingleLiftPort) {U : Finset ℤ}
    (hNo : ¬ Has7 U) (r : ℤ) (hr : SignedRep r) (h35 : (atLift U r).card = 35) :
    False :=
  single hr (atLiftMod U rfl) (noInSubset hNo (atLiftSubset U r)) h35

private theorem rejectOpposite (opposite : OppositeLiftsPort) {U : Finset ℤ}
    (hNo : ¬ Has7 U) (r s : ℤ) (hr : SignedRep r)
    (hOpp : s % 16 = (r+8) % 16) (hDistinct : r % 16 ≠ s % 16)
    (hR : (atLift U r).Nonempty) (hS : (atLift U s).Nonempty)
    (h35 : (atLift U r).card + (atLift U s).card = 35) : False := by
  have hUnion35 : (atLift U r ∪ atLift U s).card = 35 := by
    rw [Finset.card_union_of_disjoint (atLiftDisjoint U hDistinct)]
    exact h35
  exact opposite hr (atLiftMod U rfl) (atLiftMod U hOpp) hR hS
    (noInSubset hNo (unionSubset (atLiftSubset U r) (atLiftSubset U s))) hUnion35

private theorem rejectAdjacent (aff5 : AffAt 8 5) (aff14 : AffAt 14 6)
    {U : Finset ℤ} (hNo : ¬ Has7 U) (r z : ℤ) (hr : SignedRep r)
    (hSucc : z % 16 = (-3*r) % 16)
    (h35 : (atLift U r).card + (atLift U z).card = 35) : False :=
  adjacentWithBoundOrdinaryTable aff5 aff14 hr (atLiftMod U rfl) (atLiftMod U hSucc)
    (noInSubset hNo (unionSubset (atLiftSubset U r) (atLiftSubset U z))) h35

private theorem rejectOneEmpty (aff5 : AffAt 8 5) (aff14 : AffAt 14 6)
    {U : Finset ℤ} (hNo : ¬ Has7 U) (b r d : ℤ) (hr : SignedRep r)
    (hPred : b % 16 = (5*r) % 16) (hSucc : d % 16 = (-3*r) % 16)
    (hB : (atLift U b).Nonempty) (hD : (atLift U d).Nonempty)
    (h35 : (atLift U b).card + (atLift U r).card + (atLift U d).card = 35) : False := by
  have hNoBCD := noInSubset hNo
    (unionSubset (unionSubset (atLiftSubset U b) (atLiftSubset U r)) (atLiftSubset U d))
  exact oneEmptyWithBoundOrdinaryTable aff5 aff14 hr (atLiftMod U rfl)
    (atLiftMod U hPred) (atLiftMod U hSucc) hB hD hNoBCD h35

/-- Split on nonemptiness of four actual residue filters, not on an
    assumed abstract occupancy.  The port obligations are explicit. -/
theorem signed35Contradiction (aff5 : AffAt 8 5) (aff14 : AffAt 14 6)
    (single : SingleLiftPort) (opposite : OppositeLiftsPort) (four : FourOccupiedPort)
    {U : Finset ℤ} (hMod : AllMod U 4 1) (h35 : U.card = 35) (hNo : ¬ Has7 U) :
    False := by
  let A := atLift U 1
  let B := atLift U 13
  let C := atLift U 9
  let D := atLift U 5
  have hTotal : A.card + B.card + C.card + D.card = 35 :=
    (signedLiftCard hMod).trans h35
  by_cases hA : A.Nonempty <;> by_cases hB : B.Nonempty <;>
    by_cases hC : C.Nonempty <;> by_cases hD : D.Nonempty
  · have hFull : ¬ Has7 (((A ∪ B) ∪ C) ∪ D) := by
      change ¬ Has7 (((atLift U 1 ∪ atLift U 13) ∪ atLift U 9) ∪ atLift U 5)
      rw [signedLiftUnion hMod]
      exact hNo
    exact four A B C D (atLiftMod U rfl) (atLiftMod U rfl) (atLiftMod U rfl)
      (atLiftMod U rfl) hA hB hC hD hFull hTotal
  · have zD := zeroCard hD
    have hABC35 : A.card + B.card + C.card = 35 := by
      simpa only [zD, Nat.add_zero] using hTotal
    exact rejectOneEmpty aff5 aff14 hNo 1 13 9 (by decide) (by decide)
      (by decide) hA hC hABC35
  · have zC := zeroCard hC
    have hDAB35 : D.card + A.card + B.card = 35 := by
      rw [Nat.add_assoc D.card A.card B.card, Nat.add_comm D.card (A.card + B.card)]
      simpa only [zC, Nat.add_zero] using hTotal
    exact rejectOneEmpty aff5 aff14 hNo 5 1 13 (by decide) (by decide)
      (by decide) hD hB hDAB35
  · have zC := zeroCard hC
    have zD := zeroCard hD
    have hAB35 : A.card + B.card = 35 := by
      simpa only [zC, zD, Nat.add_zero] using hTotal
    exact rejectAdjacent aff5 aff14 hNo 1 13 (by decide) (by decide) hAB35
  · have zB := zeroCard hB
    have hCDA35 : C.card + D.card + A.card = 35 := by
      rw [Nat.add_comm (C.card + D.card) A.card, ← Nat.add_assoc A.card C.card D.card]
      simpa only [zB, Nat.add_zero] using hTotal
    exact rejectOneEmpty aff5 aff14 hNo 9 5 1 (by decide) (by decide)
      (by decide) hC hA hCDA35
  · have zB := zeroCard hB
    have zD := zeroCard hD
    have hAC35 : A.card + C.card = 35 := by
      simpa only [zB, zD, Nat.add_zero] using hTotal
    exact rejectOpposite opposite hNo 1 9 (by decide) (by decide)
      (by decide) hA hC hAC35
  · have zB := zeroCard hB
    have zC := zeroCard hC
    have hDA35 : D.card + A.card = 35 := by
      rw [Nat.add_comm D.card A.card]
      simpa only [zB, zC, Nat.add_zero] using hTotal
    exact rejectAdjacent aff5 aff14 hNo 5 1 (by decide) (by decide) hDA35
  · have zB := zeroCard hB
    have zC := zeroCard hC
    have zD := zeroCard hD
    have hA35 : A.card = 35 := by
      simpa only [zB, zC, zD, Nat.add_zero] using hTotal
    exact rejectSingle single hNo 1 (by decide) hA35
  · have zA := zeroCard hA
    have hBCD35 : B.card + C.card + D.card = 35 := by
      simpa only [zA, Nat.zero_add] using hTotal
    exact rejectOneEmpty aff5 aff14 hNo 13 9 5 (by decide) (by decide)
      (by decide) hB hD hBCD35
  · have zA := zeroCard hA
    have zD := zeroCard hD
    have hBC35 : B.card + C.card = 35 := by
      simpa only [zA, zD, Nat.zero_add, Nat.add_zero] using hTotal
    exact rejectAdjacent aff5 aff14 hNo 13 9 (by decide) (by decide) hBC35
  · have zA := zeroCard hA
    have zC := zeroCard hC
    have hBD35 : B.card + D.card = 35 := by
      simpa only [zA, zC, Nat.zero_add, Nat.add_zero] using hTotal
    exact rejectOpposite opposite hNo 13 5 (by decide) (by decide)
      (by decide) hB hD hBD35
  · have zA := zeroCard hA
    have zC := zeroCard hC
    have zD := zeroCard hD
    have hB35 : B.card = 35 := by
      simpa only [zA, zC, zD, Nat.zero_add, Nat.add_zero] using hTotal
    exact rejectSingle single hNo 13 (by decide) hB35
  · have zA := zeroCard hA
    have zB := zeroCard hB
    have hCD35 : C.card + D.card = 35 := by
      simpa only [zA, zB, Nat.zero_add] using hTotal
    exact rejectAdjacent aff5 aff14 hNo 9 5 (by decide) (by decide) hCD35
  · have zA := zeroCard hA
    have zB := zeroCard hB
    have zD := zeroCard hD
    have hC35 : C.card = 35 := by
      simpa only [zA, zB, zD, Nat.zero_add, Nat.add_zero] using hTotal
    exact rejectSingle single hNo 9 (by decide) hC35
  · have zA := zeroCard hA
    have zB := zeroCard hB
    have zC := zeroCard hC
    have hD35 : D.card = 35 := by
      simpa only [zA, zB, zC, Nat.zero_add] using hTotal
    exact rejectSingle single hNo 5 (by decide) hD35
  · have zA := zeroCard hA
    have zB := zeroCard hB
    have zC := zeroCard hC
    have zD := zeroCard hD
    omega

/-- Exact positive-odd input and exact ordinary DS7 output. This remains
    a conditional assembly until the three indicated case ports have
    their pinned two-root proof terms and the imports are built. -/
theorem positiveOdd35FromPorts (aff5 : AffAt 8 5) (aff14 : AffAt 14 6)
    (single : SingleLiftPort) (opposite : OppositeLiftsPort) (four : FourOccupiedPort)
    (U : Finset ℤ) (h35 : U.card = 35) (hOdd : ∀ x ∈ U, 0 < x ∧ x % 2 = 1) :
    Has7 U := by
  by_contra hNo
  exact signed35Contradiction aff5 aff14 single opposite four (orientedModFour hOdd)
    ((orientedCard U).trans h35) (fun h => hNo (has7OfOriented h))

end Another.Odd35.TopLevel
end

section
/- Source unit Odd35A444TwoRootSingleOppositeV1; staged SHA-256 a171dc8855066dd7fe32a2002e49524ab58889e7956b13d3b326e3046ad568d4. -/

/- Author-only private draft. Bind only the previously exposed single and
   opposite ports, using the existing AFF14 threshold and the raw sibling
   proof. Do not import SingleOppositeV1, or the separate signed engine. -/
namespace Another.Odd35.TwoRootSingleOpposite
open A444ColorBridge
open Another.Odd35.Integration
open Another.Odd35.TopLevel
open Another.Odd35.OneEmptyRawSiblings

theorem singleLiftPortOfAff14 (aff14 : AffAt 14 6) : SingleLiftPort := by
  intro X r hr hX hNo h35
  have cap := oneLiftCap26 aff14 hr hX hNo
  omega

private theorem cap13OfNoAffSix (aff14 : AffAt 14 6) {X : Finset ℤ}
    (hNo : NoAffSix X) : X.card ≤ 13 := by
  by_contra hBig
  exact hNo (aff14 X (by omega))

/-- r+8 gives the class of the sibling, not necessarily a SignedRep.
    In the reverse direction use its representative s, not the raw r+8. -/
private theorem oppositeResidueData {r : ℤ} (hr : SignedRep r) :
    ∃ s : ℤ, SignedRep s ∧
      (r+8) % 16 = s % 16 ∧ (r+8) % 16 = (9*r) % 16 ∧
      r % 16 = (9*s) % 16 ∧ r % 16 ≠ (r+8) % 16 := by
  refine ⟨(r+8) % 16, ?_, ?_, ?_, ?_, ?_⟩ <;>
    rcases hr with rfl | rfl | rfl | rfl <;> decide

theorem oppositeLiftsPortOfAff14 (aff14 : AffAt 14 6) : OppositeLiftsPort := by
  intro X Y r hr hX hY hXne hYne hNo h35
  obtain ⟨s, hs, hYrep, hYr, hXs, hApart⟩ := oppositeResidueData hr
  have hXU : X ⊆ X ∪ Y := fun x hx => Finset.mem_union_left _ hx
  have hYU : Y ⊆ X ∪ Y := fun y hy => Finset.mem_union_right _ hy
  have hY9r : AllMod Y 16 (9*r) := fun y hy => (hY y hy).trans hYr
  have hYs : AllMod Y 16 s := fun y hy => (hY y hy).trans hYrep
  have hX9s : AllMod X 16 (9*s) := fun x hx => (hX x hx).trans hXs
  have hXfree : NoAffSix X :=
    noAffSixOfSibling ruleFromUltra hr hX hY9r hXU hYU hYne hNo
  have hYfree : NoAffSix Y :=
    noAffSixOfSibling ruleFromUltra hs hYs hX9s hYU hXU hXne hNo
  have hX13 := cap13OfNoAffSix aff14 hXfree
  have hY13 := cap13OfNoAffSix aff14 hYfree
  have hDisj : Disjoint X Y := by
    refine Finset.disjoint_left.mpr ?_
    intro x hx hy
    exact hApart ((hX x hx).symm.trans (hY x hy))
  have hSum : X.card + Y.card = 35 :=
    (Finset.card_union_of_disjoint hDisj).symm.trans h35
  omega

/-- With the two threshold adapters as inputs, the only still-explicit
    occupancy proof is the four-occupied case. This does not claim that
    case, or that the private staged imports are already compiled. -/
theorem positiveOdd35WithFourPort (aff5 : AffAt 8 5) (aff14 : AffAt 14 6)
    (four : FourOccupiedPort) (U : Finset ℤ) (h35 : U.card = 35)
    (hOdd : ∀ x ∈ U, 0 < x ∧ x % 2 = 1) : Has7 U :=
  positiveOdd35FromPorts aff5 aff14 (singleLiftPortOfAff14 aff14)
    (oppositeLiftsPortOfAff14 aff14) four U h35 hOdd

end Another.Odd35.TwoRootSingleOpposite
end

section
/- Source unit A444Aff14VerifiedAdapter; staged SHA-256 ffae2f952f0b45646bce2cc87953d6978aa5d15f593b32921c60d370be83f751. -/

/- Private import adapter for Astra-2's preserved signed projection file.
   Only the threshold arity is adapted, not the signed AFF14 theorem. -/
open scoped BigOperators

theorem a444_integer_aff14_at_least (U : Finset ℤ) (hU : 14 ≤ U.card) :
    ∃ B : Finset ℤ, B ⊆ U ∧ B.card = 6 ∧
      (∀ S T : Finset ℤ, S ⊆ B → T ⊆ B → S.card = T.card →
        (∑ x ∈ S, x) = (∑ x ∈ T, x) → S = T) := by
  obtain ⟨V,hVU,h14⟩ := Finset.exists_subset_card_eq hU
  obtain ⟨B,hBV,h6,hAff⟩ := _root_.a1_integer_affine_fourteen V h14
  refine ⟨B,hBV.trans hVU,h6,?_⟩
  intro S T hS hT hc hs
  exact hAff S hS T hT hc hs
end

section
/- Source unit Odd35A444SignedThresholdAdaptersV1; staged SHA-256 762b935e8dea2987db258e6fe1d39c13fc1759853156c421adb5c6b6ae677aca. -/

/- Private composition, not checked. The AFF14 module is its already
   preserved exact-size-to-threshold adapter, not the old signed engine.
   Odd8 is used at its actual sorted-list / ternary-five theorem type. -/
open scoped BigOperators
namespace Another.Odd35.SignedThresholds
open A444ColorBridge
open Another.Odd35.Integration
open Another.Odd35.TopLevel
open Another.Odd35.TwoRootSingleOpposite

theorem aff14AtLeastFromSigned : AffAt 14 6 :=
  _root_.a444_integer_aff14_at_least

private abbrev fiveSet (a b c d e : ℤ) : Finset ℤ := {a, b, c, d, e}

private theorem selectedTotal {F S : Finset ℤ} (hS : S ⊆ F) :
    (∑ x ∈ F, if x ∈ S then x else 0) = total S := by
  have he : F.filter (fun x => x ∈ S) = S := by
    ext x
    constructor
    · exact fun h => (Finset.mem_filter.mp h).2
    · exact fun h => Finset.mem_filter.mpr ⟨hS h, h⟩
  change (∑ x ∈ F, if x ∈ S then x else 0) = ∑ x ∈ S, x
  rw [← Finset.sum_filter (s := F) (fun x : ℤ => x ∈ S) (fun x => x), he]

/-- The input names five coordinates but does not separately promise
    that they are distinct. Obtain distinctness with e_i-e_j before using
    the Finset card or expanding its arbitrary subset sums. -/
private theorem fiveOrdinaryOfSignedDiss5 {a b c d e : ℤ}
    (h : _root_.Diss5 a b c d e) :
    (fiveSet a b c d e).card = 5 ∧ Ordinary (fiveSet a b c d e) := by
  have ternaryNeg : _root_.Ternary (-1 : ℤ) := Or.inl rfl
  have ternaryZero : _root_.Ternary (0 : ℤ) := Or.inr (Or.inl rfl)
  have ternaryPos : _root_.Ternary (1 : ℤ) := Or.inr (Or.inr rfl)
  have hab : a ≠ b := by
    intro heq
    have hz := h 1 (-1) 0 0 0 ternaryPos ternaryNeg ternaryZero ternaryZero ternaryZero (by omega)
    exact (by decide : (1 : ℤ) ≠ 0) hz.1
  have hac : a ≠ c := by
    intro heq
    have hz := h 1 0 (-1) 0 0 ternaryPos ternaryZero ternaryNeg ternaryZero ternaryZero (by omega)
    exact (by decide : (1 : ℤ) ≠ 0) hz.1
  have had : a ≠ d := by
    intro heq
    have hz := h 1 0 0 (-1) 0 ternaryPos ternaryZero ternaryZero ternaryNeg ternaryZero (by omega)
    exact (by decide : (1 : ℤ) ≠ 0) hz.1
  have hae : a ≠ e := by
    intro heq
    have hz := h 1 0 0 0 (-1) ternaryPos ternaryZero ternaryZero ternaryZero ternaryNeg (by omega)
    exact (by decide : (1 : ℤ) ≠ 0) hz.1
  have hbc : b ≠ c := by
    intro heq
    have hz := h 0 1 (-1) 0 0 ternaryZero ternaryPos ternaryNeg ternaryZero ternaryZero (by omega)
    exact (by decide : (1 : ℤ) ≠ 0) hz.2.1
  have hbd : b ≠ d := by
    intro heq
    have hz := h 0 1 0 (-1) 0 ternaryZero ternaryPos ternaryZero ternaryNeg ternaryZero (by omega)
    exact (by decide : (1 : ℤ) ≠ 0) hz.2.1
  have hbe : b ≠ e := by
    intro heq
    have hz := h 0 1 0 0 (-1) ternaryZero ternaryPos ternaryZero ternaryZero ternaryNeg (by omega)
    exact (by decide : (1 : ℤ) ≠ 0) hz.2.1
  have hcd : c ≠ d := by
    intro heq
    have hz := h 0 0 1 (-1) 0 ternaryZero ternaryZero ternaryPos ternaryNeg ternaryZero (by omega)
    exact (by decide : (1 : ℤ) ≠ 0) hz.2.2.1
  have hce : c ≠ e := by
    intro heq
    have hz := h 0 0 1 0 (-1) ternaryZero ternaryZero ternaryPos ternaryZero ternaryNeg (by omega)
    exact (by decide : (1 : ℤ) ≠ 0) hz.2.2.1
  have hde : d ≠ e := by
    intro heq
    have hz := h 0 0 0 1 (-1) ternaryZero ternaryZero ternaryZero ternaryPos ternaryNeg (by omega)
    exact (by decide : (1 : ℤ) ≠ 0) hz.2.2.2.1
  have haN : a ∉ ({b,c,d,e} : Finset ℤ) := by simp [hab, hac, had, hae]
  have hbN : b ∉ ({c,d,e} : Finset ℤ) := by simp [hbc, hbd, hbe]
  have hcN : c ∉ ({d,e} : Finset ℤ) := by simp [hcd, hce]
  have hdN : d ∉ ({e} : Finset ℤ) := by simp [hde]
  refine ⟨?_, ?_⟩
  · simp only [fiveSet, Finset.card_insert_of_notMem haN,
      Finset.card_insert_of_notMem hbN, Finset.card_insert_of_notMem hcN,
      Finset.card_insert_of_notMem hdN, Finset.card_singleton] <;> decide
  · intro S T hS hT hSum
    let k : ℤ → ℤ := fun x => (if x ∈ S then 1 else 0) - (if x ∈ T then 1 else 0)
    have ht (x : ℤ) : _root_.Ternary (k x) := by
      by_cases hs : x ∈ S <;> by_cases ht : x ∈ T <;>
        simp [k, hs, ht, _root_.Ternary]
    have hK (x : ℤ) : k x * x =
        (if x ∈ S then x else 0) - (if x ∈ T then x else 0) := by
      by_cases hs : x ∈ S <;> by_cases ht : x ∈ T <;> simp [k, hs, ht]
    have hz : (∑ x ∈ fiveSet a b c d e, k x * x) = 0 := by
      calc
        _ = (∑ x ∈ fiveSet a b c d e,
          ((if x ∈ S then x else 0) - (if x ∈ T then x else 0))) :=
          Finset.sum_congr rfl (fun x _ => hK x)
        _ = total S - total T := by
          rw [Finset.sum_sub_distrib, selectedTotal hS, selectedTotal hT]
        _ = 0 := sub_eq_zero.mpr hSum
    have hFive : k a*a + k b*b + k c*c + k d*d + k e*e = 0 := by
      simpa only [fiveSet, Finset.sum_insert haN, Finset.sum_insert hbN,
        Finset.sum_insert hcN, Finset.sum_insert hdN, Finset.sum_singleton,
        add_assoc] using hz
    obtain ⟨ha0, hb0, hc0, hd0, he0⟩ :=
      h (k a) (k b) (k c) (k d) (k e) (ht a) (ht b) (ht c) (ht d) (ht e) hFive
    have hAll : ∀ x ∈ fiveSet a b c d e, k x = 0 := by
      intro x hx
      have hcases : x = a ∨ x = b ∨ x = c ∨ x = d ∨ x = e := by
        simpa [fiveSet] using hx
      rcases hcases with rfl | rfl | rfl | rfl | rfl
      · exact ha0
      · exact hb0
      · exact hc0
      · exact hd0
      · exact he0
    ext x
    by_cases hs : x ∈ S <;> by_cases ht : x ∈ T
    · simp [hs, ht]
    · have h0 := hAll x (hS hs)
      simp [k, hs, ht] at h0 <;> omega
    · have h0 := hAll x (hT ht)
      simp [k, hs, ht] at h0 <;> omega
    · simp [hs, ht]

/-- Map arbitrary integers by x↦1+2(x-min U), use the signed Odd8
    theorem in the positive odd image, and reflect only AFF (same-card
    subset sums) to the original integers using the existing lift law. -/
theorem aff5AtEightFromSignedOdd8 : AffAt 8 5 := by
  intro U h8
  have hNE : U.Nonempty := Finset.card_pos.mp (by omega)
  have hTwo : (2 : ℤ) ≠ 0 := by decide
  let shift : ℤ := 1 - 2 * U.min' hNE
  let E : ℤ ↪ ℤ := lift shift 2 hTwo
  let V := U.map E
  let xs := V.sort
  have hSource : ∀ y ∈ xs, ∃ x ∈ U, E x = y := by
    intro y hy
    have hV : y ∈ V := (Finset.mem_sort (· ≤ ·)).mp hy
    exact Finset.mem_map.mp hV
  have hPositive : ∀ y ∈ xs, 0 < y := by
    intro y hy
    obtain ⟨x, hx, rfl⟩ := hSource y hy
    have hMin : U.min' hNE ≤ x := U.min'_le x hx
    change 0 < 1 - 2 * U.min' hNE + 2*x
    omega
  have hOdd : ∀ y ∈ xs, y % 2 = 1 := by
    intro y hy
    obtain ⟨x, _, rfl⟩ := hSource y hy
    change (1 - 2 * U.min' hNE + 2*x) % 2 = 1
    omega
  have hSorted : xs.Pairwise (fun x y : ℤ => x < y) :=
    List.sortedLT_iff_pairwise.mp (Finset.sortedLT_sort V)
  have hLen : xs.length = U.card := calc
    _ = V.card := Finset.length_sort (· ≤ ·)
    _ = _ := by simp only [V, Finset.card_map]
  obtain ⟨a, b, c, d, e, ha, hb, hc, hd, he, hDS⟩ :=
    _root_.positive_odd8_dissociated5 xs hSorted hPositive hOdd (by omega)
  have hDiss5 : _root_.Diss5 a b c d e := by
    simpa only [_root_.Diss5, _root_.Ternary] using hDS
  obtain ⟨hCard, hOrd⟩ := fiveOrdinaryOfSignedDiss5 hDiss5
  obtain ⟨x1, hx1, he1⟩ := hSource a ha
  obtain ⟨x2, hx2, he2⟩ := hSource b hb
  obtain ⟨x3, hx3, he3⟩ := hSource c hc
  obtain ⟨x4, hx4, he4⟩ := hSource d hd
  obtain ⟨x5, hx5, he5⟩ := hSource e he
  let F := fiveSet x1 x2 x3 x4 x5
  have hFU : F ⊆ U := by
    intro x hx
    have hs : x = x1 ∨ x = x2 ∨ x = x3 ∨ x = x4 ∨ x = x5 := by
      simpa [F, fiveSet] using hx
    rcases hs with rfl | rfl | rfl | rfl | rfl <;> assumption
  have hMap : F.map E = fiveSet a b c d e := by
    simp only [F, fiveSet, Finset.map_insert, Finset.map_singleton, he1, he2, he3, he4, he5]
  have hMapCard : (F.map E).card = F.card := by simp only [Finset.card_map]
  have hOriginalCard : F.card = 5 :=
    hMapCard.symm.trans ((congrArg Finset.card hMap).trans hCard)
  have hMapAff : Aff (F.map E) := by
    rw [hMap]
    intro S T hS hT _ hST
    exact hOrd S T hS hT hST
  exact ⟨F, hFU, hOriginalCard,
    aff_reflect_lift (U := F) (a := shift) (d := 2) hTwo hMapAff⟩

/-- Consume the two exact archive thresholds. The four-occupied argument
    is still an explicit proof input; the dependency build is not checked. -/
theorem positiveOdd35FromSignedThresholds
    (four : FourOccupiedPort) (U : Finset ℤ) (h35 : U.card = 35)
    (hOdd : ∀ x ∈ U, 0 < x ∧ x % 2 = 1) : Has7 U :=
  positiveOdd35WithFourPort aff5AtEightFromSignedOdd8 aff14AtLeastFromSigned four U h35 hOdd

end Another.Odd35.SignedThresholds
end

section
/- Source unit Odd35FourOccupiedFrameV1; staged SHA-256 f55c8c8d200d9231061796d49583c8752e4e7c28febf49908b2af5636c0e5fa5. -/

/- Private staged source; not elaborated.
   The Incoming module includes Odd35FourOccupiedFrameForwardsV1.
   A source in the four-occupied case has an actual nonempty sibling.
   The coordinates below are for the source alone; no successor
   coordinate is assumed. -/
namespace Another.Odd35.FourNonempty
open A444ColorBridge
open Another.Odd35.Integration

/-- The available sibling is an actual site in the same ambient set.
    Use the existing ordinary raw extension and the signed AFF14 port. -/
theorem fourSourceNoSixAndCap (aff14 : AffAt 14 6)
    {A C U : Finset ℤ} {r : ℤ} (hr : SignedRep r)
    (hAU : A ⊆ U) (hCU : C ⊆ U)
    (hA : AllMod A 16 r) (hC : AllMod C 16 (9*r))
    (hCne : C.Nonempty) (hNo : ¬ Has7 U) :
    IncomingNoAffineSix A ∧ A.card ≤ 13 := by
  have ext : Another.Odd35.OneEmptyRawSiblings.RawSiblingOrdinary := by
    intro F r y hr hF h6 hAff hy
    exact ordinary_insert_raw_sibling hr hF h6 hAff hy
  have hFree : IncomingNoAffineSix A :=
    Another.Odd35.OneEmptyRawSiblings.noAffSixOfSibling ext hr hA hC hAU hCU hCne hNo
  refine ⟨hFree,?_⟩
  by_contra hTooBig
  exact hFree (aff14 A (by omega))

/-- The one actual two-colour frame carries both caps; AFF6-freeness
    transfers to that frame before applying parity extension. -/
theorem fourSourceFrame (aff5 : IncomingAffFive)
    {A : Finset ℤ} (hA2 : 2 ≤ A.card) (hFree : IncomingNoAffineSix A) :
    ∃ (X : Finset ℤ) (a d : ℤ) (hd : d ≠ 0),
      X.map (lift a d hd) = A ∧ IncomingNoAffineSix X ∧
      (color X 0).card ≤ 7 ∧ (color X 1).card ≤ 7 := by
  obtain ⟨a,d,hd,X,_,hAX,he,ho⟩ := exists_two_color_coordinates A hA2
  have freeX := fourFrameNoSixForward hd hAX.symm hFree
  have c0 := opposite_color_cap7 aff5 freeX ho
  have c1 := opposite_color_cap7 aff5 freeX he
  rw [fourFrameDualOneForward] at c0
  rw [fourFrameDualZeroForward] at c1
  exact ⟨X,a,d,hd,hAX.symm,freeX,c0,c1⟩

end Another.Odd35.FourNonempty
end

section
/- Source unit Odd35TwoSiblingRepairCapV1; staged SHA-256 b03386fa0a46cf83dfd2445b88486d243d7ba848c1ef9089f5b76e0c97773b06. -/

/- Private, uncompiled. Fixed trial F and fixed actual sibling set Y.
   Bound the repaired target values, not the choices of an opposite
   source point. The exact-five-sibling ≤1 result is unchanged. -/
namespace Another.Odd35.FourNonempty
open A444ColorBridge

/-- Two disjoint pairs with the same positive gap give two distinct
    two-subsets with the same ordinary sum. -/
private theorem affineForbidsDisjointEqualGaps {F : Finset ℤ} {x y g : ℤ}
    (hF : Aff F) (hg : 0 < g) (hxy : x < y) (hDisjoint : x+g ≠ y)
    (hx : x ∈ F) (hxg : x+g ∈ F) (hy : y ∈ F) (hyg : y+g ∈ F) : False := by
  let P : Finset ℤ := {x,y+g}
  let Q : Finset ℤ := {x+g,y}
  have hP : P ⊆ F := by
    intro t ht
    change t ∈ ({x,y+g} : Finset ℤ) at ht
    simp only [Finset.mem_insert,Finset.mem_singleton] at ht
    rcases ht with rfl | rfl
    · exact hx
    · exact hyg
  have hQ : Q ⊆ F := by
    intro t ht
    change t ∈ ({x+g,y} : Finset ℤ) at ht
    simp only [Finset.mem_insert,Finset.mem_singleton] at ht
    rcases ht with rfl | rfl
    · exact hxg
    · exact hy
  have hne : x ≠ y+g := by omega
  have hp2 : P.card = 2 := by simp [P,hne]
  have hq2 : Q.card = 2 := by simp [Q,hDisjoint]
  have hpSum : total P = x+(y+g) := by simp [P,total,hne]
  have hqSum : total Q = (x+g)+y := by simp [Q,total,hDisjoint]
  have hs : total P = total Q := by rw [hpSum,hqSum]; omega
  have hEqual : P = Q := hF P Q hP hQ (hp2.trans hq2.symm) hs
  have hm : x ∈ P := by simp [P]
  have hMQ : x ∈ Q := hEqual ▸ hm
  change x ∈ ({x+g,y} : Finset ℤ) at hMQ
  simp only [Finset.mem_insert,Finset.mem_singleton] at hMQ
  omega

/-- Three different starts of a fixed positive gap contain two disjoint
    pairs: take the extremes, or the first two if the extremes touch. -/
theorem fixedPositiveGapStarts_le_two {F W : Finset ℤ} {g : ℤ}
    (hF : Aff F) (hg : 0 < g)
    (hEdges : ∀ x ∈ W, x ∈ F ∧ x+g ∈ F) :
    W.card ≤ 2 := by
  by_contra hBad
  obtain ⟨R,hRW,hR3⟩ := Finset.exists_subset_card_eq (show 3 ≤ W.card by omega)
  let E := R.orderEmbOfFin hR3
  let a := E 0
  let b := E 1
  let c := E 2
  have hMem (i : Fin 3) : E i ∈ W := hRW (Finset.orderEmbOfFin_mem R hR3 i)
  have hab : a < b := E.strictMono (show (0 : Fin 3) < 1 by decide)
  have hbc : b < c := E.strictMono (show (1 : Fin 3) < 2 by decide)
  obtain ⟨ha,hag⟩ := hEdges a (hMem 0)
  obtain ⟨hb,hbg⟩ := hEdges b (hMem 1)
  obtain ⟨hc,hcg⟩ := hEdges c (hMem 2)
  by_cases hTouch : a+g=c
  · exact affineForbidsDisjointEqualGaps hF hg hab (by omega) ha hag hb hbg
  · exact affineForbidsDisjointEqualGaps hF hg (by omega) hTouch ha hag hc hcg

/-- Repair at w demands the translated inclusion for the entire sibling
    set. Taking any two ordered siblings supplies a positive gap. -/
theorem fixedAffineRepairTargets_le_two {F Y W : Finset ℤ}
    (hF : Aff F) (hY : 2 ≤ Y.card)
    (hRepair : ∀ w ∈ W, ∀ y ∈ Y, y+(w+total F) ∈ F) :
    W.card ≤ 2 := by
  obtain ⟨D,hDY,hD2⟩ := Finset.exists_subset_card_eq hY
  let E := D.orderEmbOfFin hD2
  let a := E 0
  let b := E 1
  have hMem (i : Fin 2) : E i ∈ Y := hDY (Finset.orderEmbOfFin_mem D hD2 i)
  have hl : a < b := E.strictMono (show (0 : Fin 2) < 1 by decide)
  let g := b-a
  let shift : ℤ ↪ ℤ := ⟨fun w => a+(w+total F),by
    intro w v e
    change a+(w+total F)=a+(v+total F) at e
    omega⟩
  have hg : 0 < g := by dsimp [g]; omega
  have hEdges : ∀ x ∈ W.map shift, x ∈ F ∧ x+g ∈ F := by
    intro x hx
    obtain ⟨w,hw,rfl⟩ := Finset.mem_map.mp hx
    constructor
    · exact hRepair w hw a (hMem 0)
    · change a+(w+total F)+(b-a) ∈ F
      rw [show a+(w+total F)+(b-a)=b+(w+total F) by omega]
      exact hRepair w hw b (hMem 1)
  have hc := fixedPositiveGapStarts_le_two hF hg hEdges
  simpa only [Finset.card_map] using hc

/-- Use the actual pointwise alternative only for w outside the ordinary
    palette. It then forces repair for every sibling, not merely one. -/
theorem ordinaryMissingTargets_le_two {F Y W : Finset ℤ}
    (hF : Aff F) (hY : 2 ≤ Y.card) (hTrial : Trial Y W F) :
    (W.filter (fun w => w ∉ palette F)).card ≤ 2 := by
  apply fixedAffineRepairTargets_le_two hF hY
  intro w hw y hy
  obtain ⟨hwW,hwNot⟩ := Finset.mem_filter.mp hw
  exact (hTrial w hwW y hy).resolve_left (fun h => hwNot (mem_palette.mpr h))

private def repairTargetNeg : ℤ ↪ ℤ := ⟨fun z => -z,by
  intro x y e
  change -x = -y at e
  omega⟩

/-- Actual successors use w=-z, even outside the ordinary palette.
    No assumption is made that a repaired w is in an ordinary color. -/
theorem actualNonordinarySuccessors_le_two {F Y Z : Finset ℤ}
    (hF : Aff F) (hY : 2 ≤ Y.card)
    (hEither : ∀ z ∈ Z, ∀ y ∈ Y,
      P3 F (-z) ∨ y+(-z+total F) ∈ F) :
    (Z.filter (fun z => -z ∉ palette F)).card ≤ 2 := by
  let R := Z.filter (fun z => -z ∉ palette F)
  have hall : ∀ w ∈ R.map repairTargetNeg, ∀ y ∈ Y, y+(w+total F) ∈ F := by
    intro w hw y hy
    obtain ⟨z,hz,e⟩ := Finset.mem_map.mp hw
    have ez : -z=w := e
    obtain ⟨hzZ,hzNot⟩ := Finset.mem_filter.mp
      (show z ∈ Z.filter (fun z' => -z' ∉ palette F) from hz)
    rw [← ez]
    exact (hEither z hzZ y hy).resolve_left (fun h => hzNot (mem_palette.mpr h))
  have hc := fixedAffineRepairTargets_le_two hF hY hall
  simpa only [R,Finset.card_map] using hc

end Another.Odd35.FourNonempty
end

section
/- Source unit Odd35CorrectedElevenSevenFourV1; staged SHA-256 5f02d0927ebed544ad7c31ed16c224d9071c294f433773902352cdcff50ecd2f. -/

/- Private, uncompiled. The first import's transitive
   Odd35RepairedTenOccupancyPortV1 is the build copy with the optional
   Odd35CorrectedElevenSharedTrialPairV1.patch applied. No sign-off,
   artifact, dependency or existing source is changed by this draft. -/
namespace Another.Odd35.FourNonempty
open A444ColorBridge

private def correctedTrialNeg : ℤ ↪ ℤ := ⟨fun z => -z, by
  intro a b h
  change -a = -b at h
  omega⟩

/-- The ordinary joint core contributes at most five actual successors.
    Any remaining actual successor is in the nonordinary set of at least
    one fixed trial, with two exceptions per trial, even if overlapped. -/
theorem actualSuccessorsLeNineOfTwoTrials
    {F G Y Z : Finset ℤ} (hFA : Aff F) (hGA : Aff G) (hY2 : 2 ≤ Y.card)
    (hFAlt : ∀ z ∈ Z, ∀ y ∈ Y,
      P3 F (-z) ∨ y+(-z+total F) ∈ F)
    (hGAlt : ∀ z ∈ Z, ∀ y ∈ Y,
      P3 G (-z) ∨ y+(-z+total G) ∈ G)
    (hCommon : (palette F ∩ palette G).card ≤ 5) :
    Z.card ≤ 9 := by
  let O := (palette F ∩ palette G).map correctedTrialNeg
  let EF := Z.filter (fun z => -z ∉ palette F)
  let EG := Z.filter (fun z => -z ∉ palette G)
  have hO : O.card ≤ 5 := by simpa only [O,Finset.card_map] using hCommon
  have hEF : EF.card ≤ 2 := actualNonordinarySuccessors_le_two hFA hY2 hFAlt
  have hEG : EG.card ≤ 2 := actualNonordinarySuccessors_le_two hGA hY2 hGAlt
  have cover : Z ⊆ O ∪ (EF ∪ EG) := by
    intro z hz
    by_cases hzf : -z ∈ palette F
    · by_cases hzg : -z ∈ palette G
      · apply Finset.mem_union.mpr
        left
        exact Finset.mem_map.mpr ⟨-z,Finset.mem_inter.mpr ⟨hzf,hzg⟩,by
          change -(-z) = z
          omega⟩
      · have hb : z ∈ EG := Finset.mem_filter.mpr ⟨hz,hzg⟩
        exact Finset.mem_union.mpr (Or.inr (Finset.mem_union.mpr (Or.inr hb)))
    · have hb : z ∈ EF := Finset.mem_filter.mpr ⟨hz,hzf⟩
      exact Finset.mem_union.mpr (Or.inr (Finset.mem_union.mpr (Or.inl hb)))
  have h0 := Finset.card_le_card cover
  have h1 := Finset.card_union_le O (EF ∪ EG)
  have h2 := Finset.card_union_le EF EG
  omega

/-- Feed genuinely selected raw AFF5 trials into the earlier per-y edge
    dichotomy. The only assumption on sibling occupancy is at least two. -/
theorem correctedCapNineOfActualFixedTrials {B Y Z U : Finset ℤ} {r : ℤ}
    (E : RepairedTenTrials B) (hr : SignedRep r)
    (hBU : B ⊆ U) (hYU : Y ⊆ U) (hZU : Z ⊆ U)
    (hB : AllMod B 16 r) (hY : AllMod Y 16 (9*r)) (hZ : AllMod Z 16 (-3*r))
    (h2 : 2 ≤ Y.card) (hNo : ¬ Has7 U) : Z.card ≤ 9 := by
  obtain ⟨F,G,hF,hG,hF5,hG5,hFA,hGA,hCommon⟩ :=
    actualFixedTrialsWithCommonFive E
  have use (S : Finset ℤ) (hSB : S ⊆ B) (h5 : S.card = 5) (hA : Aff S) :
      ∀ z ∈ Z, ∀ y ∈ Y, P3 S (-z) ∨ y+(-z+total S) ∈ S := by
    intro z hz y hy
    exact actual_dichotomy_of_noDS7 hr (fun x hx => hB x (hSB hx)) h5 hA
      (hY y hy) (hZ z hz) (hSB.trans hBU) (hYU hy) (hZU hz) hNo
  exact actualSuccessorsLeNineOfTwoTrials hFA hGA h2
    (use F hF hF5 hFA) (use G hG hG5 hGA) hCommon

/-- Actual corrected 11-source 7+4 subrow. The source B's normalized
    7+4 split is an explicit input, not derived from card B = 11 alone.
    The opposite trial point t comes from the real four-site phase. -/
theorem correctedElevenSevenFour_le_nine
    {B X Y Z U : Finset ℤ} {a d p r : ℤ}
    (hd : d ≠ 0) (hr : SignedRep r)
    (hRaw : X.map (lift a d hd) = B)
    (h7 : (color X p).card = 7)
    (h4 : (X.filter (fun x => x%2 ≠ p%2)).card = 4)
    (hBU : B ⊆ U) (hYU : Y ⊆ U) (hZU : Z ⊆ U)
    (hB : AllMod B 16 r) (hY : AllMod Y 16 (9*r)) (hZ : AllMod Z 16 (-3*r))
    (h2 : 2 ≤ Y.card) (hNo : ¬ Has7 U) : Z.card ≤ 9 := by
  obtain ⟨t,ht⟩ := Finset.card_pos.mp
    (show 0 < (X.filter (fun x => x%2 ≠ p%2)).card by omega)
  obtain ⟨htX,htP⟩ := Finset.mem_filter.mp ht
  obtain ⟨E⟩ := repairedTenTrialsFromSevenPhase (p := p) hd hRaw h7 ⟨t,htX,htP⟩
  exact correctedCapNineOfActualFixedTrials E hr hBU hYU hZU hB hY hZ h2 hNo

end Another.Odd35.FourNonempty
end

section
/- Source unit Odd35CorrectedPointwiseTrialV1; staged SHA-256 adff03b10ae1fd4d4e9c81aa5c1443f1fed793aca58cdb1a5897b9a164d8f06c. -/

/- Private, uncompiled. Four-nonempty corrected weak edges only.
   Pointwise choice of the opposite source site for one w and one K;
   never an ordinary palette on the opposite phase for every choice. -/
namespace Another.Odd35.FourNonempty
open A444ColorBridge

/-- With two actual siblings, one has a nonzero additive displacement
    independent of the choice of b. At most the four translated sites
    of K can then be compatible with repair. -/
theorem someOppositePointDefeatsRepair {K Q Y : Finset ℤ} {w : ℤ}
    (hK : K.card = 4) (hQ : 5 ≤ Q.card) (hY : 2 ≤ Y.card)
    (hDisj : Disjoint Q K) :
    ∃ b ∈ Q, ∃ y ∈ Y, y+(w+total (insert b K)) ∉ insert b K := by
  obtain ⟨y1,hy1,y2,hy2,hne⟩ := Finset.one_lt_card.mp (show 1 < Y.card by omega)
  have someNonzero : ∃ y ∈ Y, y+w+total K ≠ 0 := by
    by_cases h : y1+w+total K = 0
    · exact ⟨y2,hy2,by omega⟩
    · exact ⟨y1,hy1,h⟩
  obtain ⟨y,hy,hy0⟩ := someNonzero
  let delta := y+w+total K
  let shift : ℤ ↪ ℤ := ⟨fun x => x-delta, by
    intro x z e
    change x-delta=z-delta at e
    omega⟩
  let Bad := K.map shift
  have hBad : Bad.card = 4 := by simpa only [Bad,Finset.card_map] using hK
  obtain ⟨b,hb,hbBad⟩ := Finset.exists_mem_notMem_of_card_lt_card
    (s := Bad) (t := Q) (by omega)
  have hbK : b ∉ K := fun hk => Finset.disjoint_left.mp hDisj hb hk
  have hTotal : total (insert b K) = b + total K := by simp [total,hbK]
  refine ⟨b,hb,y,hy,?_⟩
  intro hMem
  have eval : y+(w+total (insert b K)) = b+delta := by
    rw [hTotal]
    dsimp [delta]
    omega
  rw [eval] at hMem
  rcases Finset.mem_insert.mp hMem with eq|hm
  · apply hy0
    change b+(y+w+total K)=b at eq
    omega
  · apply hbBad
    exact Finset.mem_map.mpr ⟨b+delta,hm,by
      change b+delta-delta=b
      omega⟩

/-- Exact consumer of the previously constructed per-y edge
    alternative. The selected b is permitted to depend on w and K. -/
theorem someCorrectedTrialIsOrdinary {K Q Y : Finset ℤ} {w : ℤ}
    (hK : K.card = 4) (hQ : 5 ≤ Q.card) (hY : 2 ≤ Y.card)
    (hDisj : Disjoint Q K)
    (hEither : ∀ b ∈ Q, ∀ y ∈ Y, P3 (insert b K) w ∨
      y+(w+total (insert b K)) ∈ insert b K) :
    ∃ b ∈ Q, P3 (insert b K) w := by
  obtain ⟨b,hb,y,hy,hNot⟩ := someOppositePointDefeatsRepair (w := w) hK hQ hY hDisj
  exact ⟨b,hb,(hEither b hb y hy).resolve_right hNot⟩

end Another.Odd35.FourNonempty
end

section
/- Source unit Odd35CorrectedSamePhaseCoordinatesV1; staged SHA-256 6acb45e437f76d048a79013c8b9f3de7300d2df064b93945a41905dffe8e0626. -/

/- Private, uncompiled. Corrected four-nonempty edges with at least
   two siblings. A trial chosen separately for (z,K) supplies only
   own-phase R3 information, never entire ordinary InJ. -/
namespace Another.Odd35.FourNonempty
open A444ColorBridge

private theorem mapSubsetForCorrected {F X : Finset ℤ} (M : ℤ ↪ ℤ)
    (hF : F ⊆ X) : F.map M ⊆ X.map M := by
  intro x hx
  obtain ⟨y,hy,rfl⟩ := Finset.mem_map.mp hx
  exact Finset.mem_map.mpr ⟨y,hF hy,rfl⟩

/-- For each actual successor z and each fixed normalized AFF4 K,
    choose one opposite point making its trial ordinary. The returned
    w belongs to the raw lattice; the R3 inference is only on K's phase. -/
theorem correctedOwnPhaseFromFixedQuartet
    {X K Y Z U : Finset ℤ} {a d r p z : ℤ}
    (hd : d ≠ 0) (hr : SignedRep r)
    (hXU : X.map (lift a d hd) ⊆ U) (hYU : Y ⊆ U) (hZU : Z ⊆ U)
    (hX : AllMod (X.map (lift a d hd)) 16 r)
    (hY : AllMod Y 16 (9*r)) (hZ : AllMod Z 16 (-3*r))
    (hY2 : 2 ≤ Y.card) (hNo : ¬ Has7 U) (hz : z ∈ Z)
    (hK : K ⊆ X) (hK4 : K.card = 4) (hKA : Aff K) (hKC : AllMod K 2 p)
    (hOpp5 : 5 ≤ (X.filter (fun x => x%2 ≠ p%2)).card) :
    ∃ w : ℤ, -z = 3*a+d*w ∧ (w%2 = p%2 → w ∈ trialTriples K) := by
  let M := lift a d hd
  let Q := X.filter (fun x => x%2 ≠ p%2)
  let Kr := K.map M
  let Qr := Q.map M
  have hKr4 : Kr.card = 4 := by simpa only [Kr,Finset.card_map] using hK4
  have hQr5 : 5 ≤ Qr.card := by simpa only [Qr,Q,Finset.card_map] using hOpp5
  have hD : Disjoint Qr Kr := by
    refine Finset.disjoint_left.mpr ?_
    intro b hbQ hbK
    obtain ⟨t,ht,et⟩ := Finset.mem_map.mp (show b ∈ Q.map M from hbQ)
    obtain ⟨k,hk,ek⟩ := Finset.mem_map.mp (show b ∈ K.map M from hbK)
    have e : t = k := M.injective (et.trans ek.symm)
    have hop := (Finset.mem_filter.mp
      (show t ∈ X.filter (fun x => x%2 ≠ p%2) from ht)).2
    apply hop
    rw [e]
    exact hKC k hk
  have makeTrial (t : ℤ) (ht : t ∈ Q) :
      insert t K ⊆ X ∧ (insert t K).card = 5 ∧ Aff (insert t K) := by
    obtain ⟨htX,htP⟩ := Finset.mem_filter.mp
      (show t ∈ X.filter (fun x => x%2 ≠ p%2) from ht)
    have hNoK : t ∉ K := fun h => htP (hKC t h)
    refine ⟨?_,?_,aff_insert_other_color hKC htP hKA⟩
    · intro x hx
      rcases Finset.mem_insert.mp hx with rfl|hh
      · exact htX
      · exact hK hh
    · rw [Finset.card_insert_of_notMem hNoK,hK4] <;> decide
  have hAlt : ∀ b ∈ Qr, ∀ y ∈ Y,
      P3 (insert b Kr) (-z) ∨ y+(-z+total (insert b Kr)) ∈ insert b Kr := by
    intro b hb y hy
    obtain ⟨t,ht,rfl⟩ := Finset.mem_map.mp (show b ∈ Q.map M from hb)
    obtain ⟨hS,h5,hAff⟩ := makeTrial t ht
    have hSr := mapSubsetForCorrected M hS
    have hc : ((insert t K).map M).card = 5 := by simpa only [Finset.card_map] using h5
    have h := actual_dichotomy_of_noDS7 hr (fun x hx => hX x (hSr hx))
      hc (aff_lift hd hAff) (hY y hy) (hZ z hz) (hSr.trans hXU) (hYU hy) (hZU hz) hNo
    simpa only [Finset.map_insert] using h
  obtain ⟨b,hb,hOrd⟩ := someCorrectedTrialIsOrdinary (w := -z) hKr4 hQr5 hY2 hD hAlt
  obtain ⟨t,ht,rfl⟩ := Finset.mem_map.mp (show b ∈ Q.map M from hb)
  obtain ⟨_,h5,_⟩ := makeTrial t ht
  have hRawPal : -z ∈ palette ((insert t K).map (lift a d hd)) := by
    rw [Finset.map_insert]
    exact mem_palette.mpr hOrd
  rw [palette_map_lift_five (insert t K) h5 a d hd] at hRawPal
  obtain ⟨w,hw,e⟩ := Finset.mem_map.mp hRawPal
  have hco : 3*a+d*w = -z := e
  have htP := (Finset.mem_filter.mp
    (show t ∈ X.filter (fun x => x%2 ≠ p%2) from ht)).2
  refine ⟨w,hco.symm,?_⟩
  intro hp
  rcases normalizedTrialPhaseSplit hK4 hKC htP w hw with h|h
  · exact h.1
  · exact (htP (h.2.symm.trans hp)).elim

/-- One incoming AFF4 witness suffices to normalize the complete Z.
    Every subsequent K can choose its own opposite point, but its
    w must coincide by cancellation of the same nonzero d. -/
theorem correctedSamePhaseCoordinates
    {X Y Z U : Finset ℤ} {a d r : ℤ}
    (hd : d ≠ 0) (hr : SignedRep r)
    (hXU : X.map (lift a d hd) ⊆ U) (hYU : Y ⊆ U) (hZU : Z ⊆ U)
    (hX : AllMod (X.map (lift a d hd)) 16 r)
    (hY : AllMod Y 16 (9*r)) (hZ : AllMod Z 16 (-3*r))
    (hY2 : 2 ≤ Y.card) (hNo : ¬ Has7 U)
    (anchor : ∃ (p0 : ℤ) (K0 : Finset ℤ), K0 ⊆ X ∧ K0.card = 4 ∧
      Aff K0 ∧ AllMod K0 2 p0 ∧ 5 ≤ (X.filter (fun x => x%2 ≠ p0%2)).card) :
    ∃ W : Finset ℤ,
      W.map (lift (-3*a) (-d) (neg_ne_zero.mpr hd)) = Z ∧
      ∀ w ∈ W, ∀ (p : ℤ) (K : Finset ℤ), K ⊆ X → K.card = 4 →
        Aff K → AllMod K 2 p → 5 ≤ (X.filter (fun x => x%2 ≠ p%2)).card →
        w%2 = p%2 → w ∈ trialTriples K := by
  classical
  obtain ⟨p0,K0,hK0,h40,hA0,hC0,hOther0⟩ := anchor
  have hb (z : ↥Z) : ∃ w : ℤ, -(z : ℤ)=3*a+d*w := by
    obtain ⟨w,hw,_⟩ := correctedOwnPhaseFromFixedQuartet hd hr hXU hYU hZU hX
      hY hZ hY2 hNo z.property hK0 h40 hA0 hC0 hOther0
    exact ⟨w,hw⟩
  let coeff (z : ↥Z) := Classical.choose (hb z)
  have hCoeff (z : ↥Z) : -(z : ℤ)=3*a+d*coeff z := Classical.choose_spec (hb z)
  let W := (Finset.univ : Finset ↥Z).image coeff
  refine ⟨W,?_,?_⟩
  · ext z
    constructor
    · intro hz
      obtain ⟨w,hw,e⟩ := Finset.mem_map.mp hz
      obtain ⟨q,_,hq⟩ := Finset.mem_image.mp
        (show w ∈ (Finset.univ : Finset ↥Z).image coeff from hw)
      change -3*a+(-d)*w=z at e
      rw [← hq] at e
      have eq : (q : ℤ)=z := calc
        (q : ℤ) = -(3*a+d*coeff q) := by
          simpa only [neg_neg] using (congrArg (fun t : ℤ => -t) (hCoeff q))
        _ = -3*a+(-d)*coeff q := by ring
        _ = z := e
      exact eq ▸ q.property
    · intro hz
      let q : ↥Z := ⟨z,hz⟩
      refine Finset.mem_map.mpr ⟨coeff q,Finset.mem_image.mpr ⟨q,Finset.mem_univ _,rfl⟩,?_⟩
      change -3*a+(-d)*coeff q=z
      have h : -z=3*a+d*coeff q := hCoeff q
      calc
        -3*a+(-d)*coeff q = -(3*a+d*coeff q) := by ring
        _ = z := by
          simpa only [neg_neg] using (congrArg (fun t : ℤ => -t) h.symm)
  · intro w hw p K hK h4 hAff hColor hOther hp
    obtain ⟨q,_,hq⟩ := Finset.mem_image.mp
      (show w ∈ (Finset.univ : Finset ↥Z).image coeff from hw)
    obtain ⟨v,hv,h⟩ := correctedOwnPhaseFromFixedQuartet hd hr hXU hYU hZU hX
      hY hZ hY2 hNo q.property hK h4 hAff hColor hOther
    have e := hCoeff q
    have ev : v=w := (mul_left_cancel₀ hd (show d*v=d*coeff q by omega)).trans hq
    exact ev ▸ h (ev.symm ▸ hp)

end Another.Odd35.FourNonempty
end

section
/- Source unit Odd35CorrectedR3PhaseLocalV1; staged SHA-256 765c7f089ec431034926c0fe41ed6593dd411764774a657b0b43e8b991903d19. -/

/- Private, uncompiled. Only the own-phase R3 predicate, not InJ. -/
namespace Another.Odd35.FourNonempty
open A444ColorBridge

abbrev CorrectedOwnPhaseRows (X W : Finset ℤ) : Prop :=
  ∀ w ∈ W, ∀ (p : ℤ) (K : Finset ℤ), K ⊆ X → K.card = 4 →
    Aff K → AllMod K 2 p → 5 ≤ (X.filter (fun x => x%2 ≠ p%2)).card →
    w%2 = p%2 → w ∈ trialTriples K

abbrev ExistingFiveR3Witness : Prop :=
  ∀ {S : Finset ℤ}, 5 ≤ S.card →
    ∃ K L : Finset ℤ, K ⊆ S ∧ L ⊆ S ∧ K.card = 4 ∧ L.card = 4 ∧
      Aff K ∧ Aff L ∧ total K ≠ total L

abbrev ExistingDistinctR3Cap : Prop :=
  ∀ {K L : Finset ℤ}, K.card = 4 → L.card = 4 → total K ≠ total L →
    (trialTriples K ∩ trialTriples L).card ≤ 3

abbrev ExistingSixSeparatedR3 : Prop :=
  ∀ {S : Finset ℤ}, 6 ≤ S.card →
    ∃ K L : Finset ℤ, K ⊆ S ∧ L ⊆ S ∧ K.card = 4 ∧ L.card = 4 ∧
      Aff K ∧ Aff L ∧ Disjoint (trialTriples K) (trialTriples L)

private theorem correctedR3FromActualPhase
    {X W K : Finset ℤ} {p : ℤ} (rows : CorrectedOwnPhaseRows X W)
    (hK : K ⊆ color X p) (h4 : K.card = 4) (hA : Aff K)
    (hOpp : 5 ≤ (X.filter (fun x => x%2 ≠ p%2)).card) :
    color W p ⊆ trialTriples K := by
  intro w hw
  obtain ⟨hwW,hwP⟩ := Finset.mem_filter.mp hw
  exact rows w hwW p K
    (fun _ hx => (Finset.mem_filter.mp (hK hx)).1) h4 hA
    (fun _ hx => (Finset.mem_filter.mp (hK hx)).2) hOpp hwP

theorem correctedPhaseFive_le_three
    (pick : ExistingFiveR3Witness) (cap : ExistingDistinctR3Cap)
    {X W : Finset ℤ} {p : ℤ} (rows : CorrectedOwnPhaseRows X W)
    (h5 : 5 ≤ (color X p).card)
    (hOpp : 5 ≤ (X.filter (fun x => x%2 ≠ p%2)).card) :
    (color W p).card ≤ 3 := by
  obtain ⟨K,L,hK,hL,hK4,hL4,hKA,hLA,hTotals⟩ := pick h5
  have hK' := correctedR3FromActualPhase rows hK hK4 hKA hOpp
  have hL' := correctedR3FromActualPhase rows hL hL4 hLA hOpp
  have cover : color W p ⊆ trialTriples K ∩ trialTriples L :=
    fun _ hw => Finset.mem_inter.mpr ⟨hK' hw,hL' hw⟩
  exact (Finset.card_le_card cover).trans (cap hK4 hL4 hTotals)

theorem correctedPhaseSixOrSeven_eq_zero (pick : ExistingSixSeparatedR3)
    {X W : Finset ℤ} {p : ℤ} (rows : CorrectedOwnPhaseRows X W)
    (h6 : 6 ≤ (color X p).card)
    (hOpp : 5 ≤ (X.filter (fun x => x%2 ≠ p%2)).card) :
    (color W p).card = 0 := by
  obtain ⟨K,L,hK,hL,hK4,hL4,hKA,hLA,hD⟩ := pick h6
  have hK' := correctedR3FromActualPhase rows hK hK4 hKA hOpp
  have hL' := correctedR3FromActualPhase rows hL hL4 hLA hOpp
  apply Finset.card_eq_zero.mpr
  ext x
  constructor
  · intro hx
    exact (Finset.disjoint_left.mp hD (hK' hx) (hL' hx)).elim
  · simp

end Another.Odd35.FourNonempty
end

section
/- Source unit Odd35CorrectedR3ActualCapsV1; staged SHA-256 b63443b24ffb71ba6a3a1b145746b514002b311a497ff045c3ef0c7ad343c2e1. -/

/- Private and uncompiled. Actual corrected 11 (6+5), 12 and 13.
   Two phase caps use the same full target image, not separate samples. -/
namespace Another.Odd35.FourNonempty
open A444ColorBridge

private theorem opposite0 (X : Finset ℤ) :
    X.filter (fun x => x%2 ≠ (0:ℤ)%2) = color X 1 := by
  have h (x : ℤ) : x%2 ≠ (0:ℤ)%2 ↔ x%2 = (1:ℤ)%2 := by omega
  ext x
  simp only [color,Finset.mem_filter,h]

private theorem opposite1 (X : Finset ℤ) :
    X.filter (fun x => x%2 ≠ (1:ℤ)%2) = color X 0 := by
  have h (x : ℤ) : x%2 ≠ (1:ℤ)%2 ↔ x%2 = (0:ℤ)%2 := by omega
  ext x
  simp only [color,Finset.mem_filter,h]

theorem correctedCapsFromActualTwoPhases
    (five : ExistingFiveR3Witness) (cap : ExistingDistinctR3Cap)
    (six : ExistingSixSeparatedR3)
    {X Y Z U : Finset ℤ} {a d r : ℤ}
    (hd : d ≠ 0) (hr : SignedRep r)
    (hXU : X.map (lift a d hd) ⊆ U) (hYU : Y ⊆ U) (hZU : Z ⊆ U)
    (hX : AllMod (X.map (lift a d hd)) 16 r)
    (hY : AllMod Y 16 (9*r)) (hZ : AllMod Z 16 (-3*r))
    (hY2 : 2 ≤ Y.card) (hNo : ¬ Has7 U)
    (h0 : 5 ≤ (color X 0).card) (h1 : 5 ≤ (color X 1).card) :
    ((6 ≤ (color X 0).card ∨ 6 ≤ (color X 1).card) → Z.card ≤ 3) ∧
    (6 ≤ (color X 0).card → 6 ≤ (color X 1).card → Z.card = 0) := by
  have hO0 : 5 ≤ (X.filter (fun x => x%2 ≠ (0:ℤ)%2)).card := by
    simpa only [opposite0] using h1
  have hO1 : 5 ≤ (X.filter (fun x => x%2 ≠ (1:ℤ)%2)).card := by
    simpa only [opposite1] using h0
  obtain ⟨K,_,hK,_,h4K,_,hKA,_,_⟩ := five h0
  obtain ⟨W,hMap,hRows⟩ := correctedSamePhaseCoordinates hd hr hXU hYU hZU hX hY hZ hY2 hNo
    ⟨0,K,(fun _ hx => (Finset.mem_filter.mp (hK hx)).1),h4K,hKA,
      (fun _ hx => (Finset.mem_filter.mp (hK hx)).2),hO0⟩
  have hpart := color_partition_card W
  have hEq : W.card = Z.card := by
    have e := congrArg Finset.card hMap
    simpa only [Finset.card_map] using e
  have h3_0 := correctedPhaseFive_le_three five cap hRows h0 hO0
  have h3_1 := correctedPhaseFive_le_three five cap hRows h1 hO1
  have hZero0 (h : 6 ≤ (color X 0).card) :
      (color W 0).card = 0 := correctedPhaseSixOrSeven_eq_zero six hRows h hO0
  have hZero1 (h : 6 ≤ (color X 1).card) :
      (color W 1).card = 0 := correctedPhaseSixOrSeven_eq_zero six hRows h hO1
  constructor
  · intro h
    rcases h with h|h
    · have hZ0 := hZero0 h
      omega
    · have hZ1 := hZero1 h
      omega
  · intro hl hr'
    have hZ0 := hZero0 hl
    have hZ1 := hZero1 hr'
    omega

/-- The actual frame and the separately supplied per-colour upper
    bounds distinguish corrected eleven 6+5, twelve and thirteen. -/
theorem correctedElevenSixFiveTwelveThirteen
    (five : ExistingFiveR3Witness) (cap : ExistingDistinctR3Cap)
    (six : ExistingSixSeparatedR3)
    {B X Y Z U : Finset ℤ} {a d r : ℤ}
    (hd : d ≠ 0) (hr : SignedRep r) (hRaw : X.map (lift a d hd) = B)
    (hBU : B ⊆ U) (hYU : Y ⊆ U) (hZU : Z ⊆ U)
    (hB : AllMod B 16 r) (hY : AllMod Y 16 (9*r)) (hZ : AllMod Z 16 (-3*r))
    (hY2 : 2 ≤ Y.card) (hNo : ¬ Has7 U)
    (hMax0 : (color X 0).card ≤ 7) (hMax1 : (color X 1).card ≤ 7) :
    (B.card = 11 → 5 ≤ (color X 0).card → 5 ≤ (color X 1).card → Z.card ≤ 3) ∧
    (12 ≤ B.card → Z.card ≤ 3) ∧
    (13 ≤ B.card → Z.card = 0) := by
  have hEq : X.card = B.card := by
    have e := congrArg Finset.card hRaw
    simpa only [Finset.card_map] using e
  have hPart := color_partition_card X
  have rely (h0 : 5 ≤ (color X 0).card) (h1 : 5 ≤ (color X 1).card) :=
    correctedCapsFromActualTwoPhases (X := X) (a := a) five cap six hd hr
      (by simpa only [hRaw] using hBU) hYU hZU
      (by simpa only [hRaw] using hB) hY hZ hY2 hNo h0 h1
  constructor
  · intro h11 h0 h1
    exact (rely h0 h1).1 (by omega)
  · constructor
    · intro h12
      exact (rely (by omega) (by omega)).1 (by omega)
    · intro h13
      exact (rely (by omega) (by omega)).2 (by omega) (by omega)

end Another.Odd35.FourNonempty
end

section
/- Source unit Odd35CorrectedR3NamedBindingsV1; staged SHA-256 d4746c0f132a22953de0de2987ac387afb9b9af778732d631dc65f1b9b7c7477. -/

/- Private, uncompiled. Append the new two R3 forwards once to the SAME
   existing private Astra-3 module alias before its namespace end. Do
   not import a second copy of its declarations. -/
namespace Another.Odd35.FourNonempty

theorem correctedFiveR3BoundInputs : ExistingFiveR3Witness :=
  @Another.Odd35.OrdinaryThirteen.correctedFiveWitnessForward

theorem correctedTripleIntersectionBoundInput : ExistingDistinctR3Cap :=
  @Another.Odd35.OrdinaryThirteen.correctedDistinctTriplesCapForward

theorem correctedSixR3BoundInput : ExistingSixSeparatedR3 :=
  @Another.Odd35.OrdinaryThirteen.separatedAffFoursOfSix

end Another.Odd35.FourNonempty
end

section
/- Source unit Odd35ChainNineIncomingPortV1; staged SHA-256 a8d8130b625b9adede66901c3e9aabc72e700023f9c6ff5d4bb66871cf1ba929. -/

/- Private, uncompiled. Only the all-four chain9 edge. Keep all old
   certificates, the 9→10 provider, and the occupancy arithmetic unchanged. -/
namespace Another.Odd35.FourNonempty
open A444ColorBridge

abbrev ActualPolarNineFrame (B : Finset ℤ) : Prop :=
  ∃ (X : Finset ℤ) (base scale small : ℤ) (hd : scale ≠ 0),
    X.map (lift base scale hd) = B ∧
    (color X small).card ≤ 3 ∧ (dualColor X small).card ≤ 7

/-- The inherited 3/7 bounds and actual size nine imply 7+2 or 6+3,
    never the 5+4 weak row. Use the exact previously supplied bounds. -/
theorem nineInheritedPhaseConsumption_le_eight
    (caps : RevisedOrdinaryNineCaps) {X W : Finset ℤ} {small : ℤ}
    (h9 : X.card = 9) (hSmall : (color X small).card ≤ 3)
    (hOther : (dualColor X small).card ≤ 7) (hW : ∀ w ∈ W, InJ X w) :
    W.card ≤ 8 := by
  let big : ℤ := 1-small%2
  have opp (x : ℤ) : x%2 = big%2 ↔ x%2 ≠ small%2 := by
    dsimp [big]
    omega
  have opp' (x : ℤ) : x%2 ≠ big%2 ↔ x%2 = small%2 := by
    dsimp [big]
    omega
  have hb : color X big = dualColor X small := by
    ext x
    simp only [color,dualColor,Finset.mem_filter,opp]
  have hs : dualColor X big = color X small := by
    ext x
    simp only [color,dualColor,Finset.mem_filter,opp']
  have hPart : (color X small).card + (dualColor X small).card = X.card :=
    Finset.card_filter_add_card_filter_not (s := X) (fun x => x%2=small%2)
  by_cases h2 : (color X small).card = 2
  · have h7 : (color X big).card = 7 := by rw [hb]; omega
    have h2' : (dualColor X big).card = 2 := by simpa only [hs] using h2
    exact (caps.sevenTwo X W big h7 h2' hW).trans (by decide)
  · have h3 : (color X small).card = 3 := by omega
    have h6 : (color X big).card = 6 := by rw [hb]; omega
    have h3' : (dualColor X big).card = 3 := by simpa only [hs] using h3
    exact caps.sixThree X W big h6 h3' hW

/-- Feed the same actual intermediate coordinates to the uncorrected
    B→C edge. D (B's sibling) has at least six sites, so the result
    concerns all actual successors C, not an extracted subfamily. -/
theorem chainNineCapAfterActualFrame
    (caps : RevisedOrdinaryNineCaps) (aff5 : IncomingAffFive)
    {B C D U : Finset ℤ} {rB : ℤ}
    (hr : SignedRep rB)
    (hBU : B ⊆ U) (hCU : C ⊆ U) (hDU : D ⊆ U)
    (hB : AllMod B 16 rB) (hC : AllMod C 16 (-3*rB)) (hD : AllMod D 16 (9*rB))
    (hNo : ¬ Has7 U) (h9 : B.card = 9) (hD6 : 6 ≤ D.card)
    (frame : ActualPolarNineFrame B) : C.card ≤ 8 := by
  obtain ⟨X,base,scale,small,hd,hXB,hSmall,hOther⟩ := frame
  have hX9 : X.card = 9 := by
    have h := congrArg Finset.card hXB
    simpa only [Finset.card_map] using h.trans h9
  obtain ⟨W,hWC,hJ⟩ := actual_ordinary_J_image
    (X := X) (a := base) (d := scale) (Y := D) (Z := C) (U := U) hd hr
    (by simpa only [hXB] using hBU) hDU hCU
    (by simpa only [hXB] using hB) hD hC hD6 hNo (aff5 X (by omega))
  have hW := nineInheritedPhaseConsumption_le_eight caps hX9 hSmall hOther hJ
  have e := congrArg Finset.card hWC
  rw [Finset.card_map] at e
  exact e ▸ hW

/-- Exact Occupancy.Edge A.card B.card C.card D.card.chain9 type.
    The arithmetic field does not create the actual incoming frame. -/
theorem chainNineFieldFromActualIncoming
    (caps : RevisedOrdinaryNineCaps) (aff5 : IncomingAffFive)
    {A B C D U : Finset ℤ} {rB : ℤ}
    (hr : SignedRep rB)
    (hBU : B ⊆ U) (hCU : C ⊆ U) (hDU : D ⊆ U)
    (hB : AllMod B 16 rB) (hC : AllMod C 16 (-3*rB)) (hD : AllMod D 16 (9*rB))
    (hNo : ¬ Has7 U)
    (incoming : 6 ≤ C.card → 6 ≤ D.card → A.card = 9 → B.card = 9 →
      ActualPolarNineFrame B) :
    6 ≤ C.card → 6 ≤ D.card → A.card = 9 → B.card = 9 → C.card ≤ 8 := by
  intro hc hd ha hb
  exact chainNineCapAfterActualFrame caps aff5 hr hBU hCU hDU hB hC hD hNo
    hb hd (incoming hc hd ha hb)

end Another.Odd35.FourNonempty
end

section
/- Source unit Odd35ChainNineActualEdgesV1; staged SHA-256 dcb81dac568097260dcc79fb421c6a5dc038f5f1c236605bed3df111b3200f9c. -/

/- Private, uncompiled. Its transitive import Odd35IncomingNinePolarV1
   means the private build-copy of the original + the optional
   Odd35ChainNineSharedIncomingV1.patch, not an edited source of record. -/
namespace Another.Odd35.FourNonempty
open A444ColorBridge

/-- Fill Occupancy.Edge.chain9 from two actual uncorrected edges.
    Incoming and outgoing sibling sizes are separate hypotheses. -/
theorem chainNineFieldFromActualEdges
    (caps : RevisedOrdinaryNineCaps) (aff5 : IncomingAffFive)
    {A B C D U : Finset ℤ} {rA rB : ℤ}
    (hrA : SignedRep rA) (hrB : SignedRep rB)
    (hAU : A ⊆ U) (hBU : B ⊆ U) (hCU : C ⊆ U) (hDU : D ⊆ U)
    (hA : AllMod A 16 rA)
    (hBnextA : AllMod B 16 (-3*rA)) (hCsibA : AllMod C 16 (9*rA))
    (hB : AllMod B 16 rB)
    (hCnextB : AllMod C 16 (-3*rB)) (hDsibB : AllMod D 16 (9*rB))
    (hNo : ¬ Has7 U) (hNo6A : IncomingNoAffineSix A) (hNo6B : IncomingNoAffineSix B) :
    6 ≤ C.card → 6 ≤ D.card → A.card = 9 → B.card = 9 → C.card ≤ 8 := by
  refine chainNineFieldFromActualIncoming (A := A) caps aff5 hrB hBU hCU hDU
    hB hCnextB hDsibB hNo ?_
  intro hc _ ha hb
  exact actual_nine_to_large_polar_caps caps aff5 hrA hAU hBU hCU hA hBnextA hCsibA
    ha (by omega) hc hNo hNo6A hNo6B

end Another.Odd35.FourNonempty
end

section
/- Source unit Odd35FourOccupiedActualEdgesV1; staged SHA-256 7e92935bd92d98354450f669f9372b444f042837079a9129c30dd31727f77af2. -/

/- Private and not elaborated. This module only consumes existing geometric
   statements. It does not prove a LocalCaps row or either shape lemma.
   The staged imports include the shared incoming patch, the common trial
   pair patch, and all six forwards in the ONE ordinary-rows module. -/
namespace Another.Odd35.FourNonempty
open A444ColorBridge
open Another.Odd35.Integration

private theorem correctedRowsFromActualFrame
    {A B C X U : Finset ℤ} {a d r : ℤ} (hd : d ≠ 0) (hr : SignedRep r)
    (hRaw : X.map (lift a d hd) = A)
    (hAU : A ⊆ U) (hBU : B ⊆ U) (hCU : C ⊆ U)
    (hA : AllMod A 16 r) (hB : AllMod B 16 (-3*r)) (hC : AllMod C 16 (9*r))
    (hC2 : 2 ≤ C.card) (hNo : ¬ Has7 U)
    (cap0 : (color X 0).card ≤ 7) (cap1 : (color X 1).card ≤ 7) :
    (11 ≤ A.card → B.card ≤ 9) ∧
    (12 ≤ A.card → B.card ≤ 3) ∧ (13 ≤ A.card → B.card = 0) := by
  obtain ⟨cap11mid,cap12,cap13⟩ :=
    correctedElevenSixFiveTwelveThirteen correctedFiveR3BoundInputs
      correctedTripleIntersectionBoundInput correctedSixR3BoundInput
      hd hr hRaw hAU hCU hBU hA hC hB hC2 hNo cap0 cap1
  refine ⟨?_,cap12,cap13⟩
  intro h11
  by_cases h12 : 12 ≤ A.card
  · exact (cap12 h12).trans (by decide)
  have ha11 : A.card = 11 := by omega
  have cardX : X.card = A.card := by
    have e := congrArg Finset.card hRaw
    simpa only [Finset.card_map] using e
  have hPart := color_partition_card X
  by_cases h0 : 5 ≤ (color X 0).card
  · by_cases h1 : 5 ≤ (color X 1).card
    · exact (cap11mid ha11 h0 h1).trans (by decide)
    · have h7 : (color X 0).card = 7 := by omega
      have h4 : (dualColor X 0).card = 4 := by
        rw [fourFrameDualZeroForward]
        omega
      exact correctedElevenSevenFour_le_nine (p := 0) hd hr hRaw h7 h4
        hAU hCU hBU hA hC hB hC2 hNo
  · have h7 : (color X 1).card = 7 := by omega
    have h4 : (dualColor X 1).card = 4 := by
      rw [fourFrameDualOneForward]
      omega
    exact correctedElevenSevenFour_le_nine (p := 1) hd hr hRaw h7 h4
      hAU hCU hBU hA hC hB hC2 hNo

private theorem ordinaryRowFromActualEdge (aff5 : IncomingAffFive) (rows : LocalCaps)
    {A B C U : Finset ℤ} {r : ℤ} (hr : SignedRep r)
    (hAU : A ⊆ U) (hBU : B ⊆ U) (hCU : C ⊆ U)
    (hA : AllMod A 16 r) (hB : AllMod B 16 (-3*r)) (hC : AllMod C 16 (9*r))
    (hNo : ¬ Has7 U) (hFree : IncomingNoAffineSix A)
    (h9 : 9 ≤ A.card) (h13 : A.card ≤ 13) (hC6 : 6 ≤ C.card) :
    B.card ≤ Occupancy.ordinaryCap A.card := by
  obtain ⟨X,a,d,hd,hRaw,freeX,_,_⟩ := fourSourceFrame aff5 (by omega) hFree
  have cardX : X.card = A.card := by
    have e := congrArg Finset.card hRaw
    simpa only [Finset.card_map] using e
  obtain ⟨W,hMap,hJ⟩ := actual_ordinary_J_image (X := X) (a := a) hd hr
    (by simpa only [hRaw] using hAU) hCU hBU
    (by simpa only [hRaw] using hA) hC hB hC6 hNo
    (aff5 X (by omega))
  have cardW : W.card = B.card := by
    have e := congrArg Finset.card hMap
    simpa only [Finset.card_map] using e
  have h := rows X (by omega) (by omega) freeX W hJ
  simpa only [cardW,cardX] using h

/-- Return only the weak edge consequences for actual source, successor,
    and source sibling. In particular no B-sibling premise is used here. -/
theorem weakEdgeOfActualLifts (aff5 : IncomingAffFive) (rows : LocalCaps)
    {A B C U : Finset ℤ} {r : ℤ} (hr : SignedRep r)
    (hAU : A ⊆ U) (hBU : B ⊆ U) (hCU : C ⊆ U)
    (hA : AllMod A 16 r) (hB : AllMod B 16 (-3*r)) (hC : AllMod C 16 (9*r))
    (hNo : ¬ Has7 U) (hFree : IncomingNoAffineSix A) (h13 : A.card ≤ 13) :
    Occupancy.WeakEdge A.card B.card C.card := by
  have repaired (hc : 2 ≤ C.card) (ha : 2 ≤ A.card) :
      (11 ≤ A.card → B.card ≤ 9) ∧
      (12 ≤ A.card → B.card ≤ 3) ∧ (13 ≤ A.card → B.card = 0) := by
    obtain ⟨X,a,d,hd,hRaw,_,cap0,cap1⟩ := fourSourceFrame aff5 ha hFree
    exact correctedRowsFromActualFrame hd hr hRaw hAU hBU hCU hA hB hC hc hNo cap0 cap1
  have ordinary (hc : 6 ≤ C.card) (ha : 9 ≤ A.card) :=
    ordinaryRowFromActualEdge aff5 rows hr hAU hBU hCU hA hB hC hNo hFree ha h13 hc
  refine ⟨?_,?_,?_,?_,?_,?_⟩
  · intro hc ha
    exact (repaired hc (by omega)).1 ha
  · intro hc ha
    exact (repaired hc (by omega)).2.1 ha
  · intro hc ha
    exact (repaired hc (by omega)).2.2 ha
  · intro hc ha
    simpa only [ha, show Occupancy.ordinaryCap 9 = 11 by decide] using ordinary hc (by omega)
  · intro hc ha
    have h := ordinary hc (by omega)
    have h9 : A.card ≠ 9 := by omega
    by_cases h10 : A.card = 10
    · simpa [Occupancy.ordinaryCap,h9,h10] using h
    · by_cases h11 : A.card = 11
      · have h' : B.card ≤ 5 := by simpa [Occupancy.ordinaryCap,h9,h10,h11] using h
        omega
      · by_cases h12 : A.card = 12
        · have h' : B.card ≤ 3 := by simpa [Occupancy.ordinaryCap,h9,h10,h11,h12] using h
          omega
        · have h' : B.card ≤ 0 := by simpa [Occupancy.ordinaryCap,h9,h10,h11,h12] using h
          omega
  · intro hc ha
    have h := ordinary hc (by omega)
    have h9 : A.card ≠ 9 := by omega
    have h10 : A.card ≠ 10 := by omega
    by_cases h11 : A.card = 11
    · simpa [Occupancy.ordinaryCap,h9,h10,h11] using h
    · by_cases h12 : A.card = 12
      · have h' : B.card ≤ 3 := by simpa [Occupancy.ordinaryCap,h9,h10,h11,h12] using h
        omega
      · have h' : B.card ≤ 0 := by simpa [Occupancy.ordinaryCap,h9,h10,h11,h12] using h
        omega

/-- An edge comprises the three-lift weak edge and two actual-edge
    implications. C is A's sibling; D is B's sibling. -/
theorem actualEdgeOfFourLifts (aff5 : IncomingAffFive)
    (nine : RevisedOrdinaryNineCaps) (rows : LocalCaps)
    {A B C D U : Finset ℤ} {rA rB : ℤ}
    (hrA : SignedRep rA) (hrB : SignedRep rB)
    (hAU : A ⊆ U) (hBU : B ⊆ U) (hCU : C ⊆ U) (hDU : D ⊆ U)
    (hA : AllMod A 16 rA)
    (hBnextA : AllMod B 16 (-3*rA)) (hCsibA : AllMod C 16 (9*rA))
    (hB : AllMod B 16 rB)
    (hCnextB : AllMod C 16 (-3*rB)) (hDsibB : AllMod D 16 (9*rB))
    (hNo : ¬ Has7 U) (freeA : IncomingNoAffineSix A) (freeB : IncomingNoAffineSix B)
    (capA : A.card ≤ 13) : Occupancy.Edge A.card B.card C.card D.card :=
  ⟨weakEdgeOfActualLifts aff5 rows hrA hAU hBU hCU hA hBnextA hCsibA hNo freeA capA,
   chainNineFieldFromActualEdges nine aff5 hrA hrB hAU hBU hCU hDU
     hA hBnextA hCsibA hB hCnextB hDsibB hNo freeA freeB,
   repairedTenFromActualPolarEdge nine aff5 hrA hrB hAU hBU hCU hDU
     hA hBnextA hCsibA hB hCnextB hDsibB hNo freeA freeB⟩

end Another.Odd35.FourNonempty
end

section
/- Source unit Odd35FourOccupiedCycleV1; staged SHA-256 16eecc3f4341da9be871ad1511c1546560fa35b6a227173a339250f69d05500a. -/

/- Author-side draft only; not elaborated. This is the four-occupied
   consumer, not the top-level sign/dispatch or the threshold proofs.
   Its last theorem has the definitional type TopLevel.FourOccupiedPort
   after the two exact ordinary threshold inputs are supplied. -/
namespace Another.Odd35.FourNonempty
open A444ColorBridge
open Another.Odd35.Integration

private theorem castLiftResidue {X : Finset ℤ} {r s : ℤ}
    (h : AllMod X 16 r) (e : r % 16 = s % 16) : AllMod X 16 s :=
  fun x hx => (h x hx).trans e

/-- Assemble the same actual-edge theorem four times, keeping the order
    1 -> 13 -> 9 -> 5 -> 1 and the source/successor siblings distinct. -/
theorem actualFourCycle
    (aff5 : IncomingAffFive) (aff14 : AffAt 14 6)
    (nine : RevisedOrdinaryNineCaps) (rows : LocalCaps)
    {A B C D U : Finset ℤ}
    (hAU : A ⊆ U) (hBU : B ⊆ U) (hCU : C ⊆ U) (hDU : D ⊆ U)
    (hA : AllMod A 16 1) (hB : AllMod B 16 13)
    (hC : AllMod C 16 9) (hD : AllMod D 16 5)
    (neA : A.Nonempty) (neB : B.Nonempty) (neC : C.Nonempty) (neD : D.Nonempty)
    (hNo : ¬ Has7 U) :
    Occupancy.Cycle A.card B.card C.card D.card ∧
      A.card ≤ 13 ∧ B.card ≤ 13 ∧ C.card ≤ 13 ∧ D.card ≤ 13 := by
  have rA : SignedRep (1 : ℤ) := by decide
  have rB : SignedRep (13 : ℤ) := by decide
  have rC : SignedRep (9 : ℤ) := by decide
  have rD : SignedRep (5 : ℤ) := by decide
  have nextAB : AllMod B 16 (-3 * (1 : ℤ)) := castLiftResidue hB (by decide)
  have nextBC : AllMod C 16 (-3 * (13 : ℤ)) := castLiftResidue hC (by decide)
  have nextCD : AllMod D 16 (-3 * (9 : ℤ)) := castLiftResidue hD (by decide)
  have nextDA : AllMod A 16 (-3 * (5 : ℤ)) := castLiftResidue hA (by decide)
  have sibAC : AllMod C 16 (9 * (1 : ℤ)) := castLiftResidue hC (by decide)
  have sibBD : AllMod D 16 (9 * (13 : ℤ)) := castLiftResidue hD (by decide)
  have sibCA : AllMod A 16 (9 * (9 : ℤ)) := castLiftResidue hA (by decide)
  have sibDB : AllMod B 16 (9 * (5 : ℤ)) := castLiftResidue hB (by decide)
  obtain ⟨fa,ca⟩ := fourSourceNoSixAndCap aff14 rA hAU hCU hA sibAC neC hNo
  obtain ⟨fb,cb⟩ := fourSourceNoSixAndCap aff14 rB hBU hDU hB sibBD neD hNo
  obtain ⟨fc,cc⟩ := fourSourceNoSixAndCap aff14 rC hCU hAU hC sibCA neA hNo
  obtain ⟨fd,cd⟩ := fourSourceNoSixAndCap aff14 rD hDU hBU hD sibDB neB hNo
  have eAB := actualEdgeOfFourLifts aff5 nine rows rA rB hAU hBU hCU hDU
    hA nextAB sibAC hB nextBC sibBD hNo fa fb ca
  have eBC := actualEdgeOfFourLifts aff5 nine rows rB rC hBU hCU hDU hAU
    hB nextBC sibBD hC nextCD sibCA hNo fb fc cb
  have eCD := actualEdgeOfFourLifts aff5 nine rows rC rD hCU hDU hAU hBU
    hC nextCD sibCA hD nextDA sibDB hNo fc fd cc
  have eDA := actualEdgeOfFourLifts aff5 nine rows rD rA hDU hAU hBU hCU
    hD nextDA sibDB hA nextAB sibAC hNo fd fa cd
  exact ⟨⟨eAB,eBC,eCD,eDA⟩,ca,cb,cc,cd⟩

/-- Exact existing dispatcher argument. The ordinary table supplies
    11/7/5/3/0, not the weaker size-ten row for a different interface. -/
theorem fourOccupiedFromAssembledEdges
    (aff5 : AffAt 8 5) (aff14 : AffAt 14 6) (A B C D : Finset ℤ)
    (hA : AllMod A 16 1) (hB : AllMod B 16 13)
    (hC : AllMod C 16 9) (hD : AllMod D 16 5)
    (neA : A.Nonempty) (neB : B.Nonempty) (neC : C.Nonempty) (neD : D.Nonempty)
    (hNo : ¬ Has7 (((A ∪ B) ∪ C) ∪ D))
    (h35 : A.card + B.card + C.card + D.card = 35) : False := by
  let U := ((A ∪ B) ∪ C) ∪ D
  have hAU : A ⊆ U := fun x hx =>
    Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ hx))
  have hBU : B ⊆ U := fun x hx =>
    Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _ hx))
  have hCU : C ⊆ U := fun x hx =>
    Finset.mem_union_left _ (Finset.mem_union_right _ hx)
  have hDU : D ⊆ U := fun x hx => Finset.mem_union_right _ hx
  have nine := revisedNineWithAssembledOrdinaryForwards aff5
  have rows := Another.Odd35.OrdinaryThirteen.odd35OrdinaryLocalCapsOfRevisedNine aff5 nine
  obtain ⟨e,ca,cb,cc,cd⟩ :=
    actualFourCycle aff5 aff14 nine rows hAU hBU hCU hDU hA hB hC hD
      neA neB neC neD hNo
  exact Occupancy.fourNonempty e h35
    (Finset.card_pos.mpr neA) (Finset.card_pos.mpr neB)
    (Finset.card_pos.mpr neC) (Finset.card_pos.mpr neD) ca cb cc cd

end Another.Odd35.FourNonempty
end

/-- Revised Odd35, with an actual seven-element subset and injective subset
    sums, including the empty subset. No occupancy hypothesis at this entry. -/
theorem positive_odd35_dissociated7_revised (U : Finset ℤ) (h35 : U.card = 35)
    (hPositive : ∀ x ∈ U, 0 < x) (hOdd : ∀ x ∈ U, x % 2 = 1) :
    ∃ B : Finset ℤ, B ⊆ U ∧ B.card = 7 ∧
      (∀ S T : Finset ℤ, S ⊆ B → T ⊆ B → S.sum id = T.sum id → S = T) :=
  Another.Odd35.SignedThresholds.positiveOdd35FromSignedThresholds
    (Another.Odd35.FourNonempty.fourOccupiedFromAssembledEdges
      Another.Odd35.SignedThresholds.aff5AtEightFromSignedOdd8
      Another.Odd35.SignedThresholds.aff14AtLeastFromSigned)
    U h35 (fun x hx => ⟨hPositive x hx, hOdd x hx⟩)
