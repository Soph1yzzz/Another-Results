import Mathlib.Data.Finset.Card
import Mathlib.Data.List.Nodup
import Mathlib.Data.List.Sublists
import Init.Data.Nat.Bitwise.Lemmas
import Lean.Elab.Tactic.Omega

namespace OddEightLower

def sums (l : List ℕ) : List ℕ :=
  l.foldr (fun x a => a ++ a.map (fun y => x + y)) [0]

def reach : List ℕ → ℕ
  | [] => 1
  | x :: l => reach l ||| (reach l <<< x)

def test : List ℕ → Bool
  | [] => true
  | x :: l => test l && ((reach l &&& (reach l <<< x)) == 0)

theorem shifted (l : List ℕ) (x n : ℕ)
    (ih : ∀ m, (reach l).testBit m = true ↔ m ∈ sums l) :
    (reach l <<< x).testBit n = true ↔ n ∈ (sums l).map (fun y => x+y) := by
  rw [Nat.testBit_shiftLeft, Bool.and_eq_true, decide_eq_true_eq, ih, List.mem_map]
  constructor
  · rintro ⟨h, hm⟩
    exact ⟨n-x, hm, by omega⟩
  · rintro ⟨y, hy, rfl⟩
    exact ⟨by omega, by simpa using hy⟩

theorem reach_ok (l : List ℕ) (n : ℕ) :
    (reach l).testBit n = true ↔ n ∈ sums l := by
  induction l generalizing n with
  | nil => simp [reach, sums, Nat.testBit_one_eq_true_iff_self_eq_zero]
  | cons x l ih =>
    change (reach l ||| (reach l <<< x)).testBit n = true ↔
      n ∈ sums l ++ (sums l).map (fun y => x + y)
    rw [Nat.testBit_or, Bool.or_eq_true, ih, shifted l x n ih, List.mem_append]

theorem split_ok (l : List ℕ) (x : ℕ) :
    reach l &&& (reach l <<< x) = 0 ↔
      List.Disjoint (sums l) ((sums l).map (fun y => x+y)) := by
  constructor
  · intro hz n hn hm
    have ha := (reach_ok l n).mpr hn
    have hb := (shifted l x n (reach_ok l)).mpr hm
    have he : (reach l &&& (reach l <<< x)).testBit n = true := by
      rw [Nat.testBit_and, ha, hb] <;> rfl
    rw [hz, Nat.zero_testBit] at he
    contradiction
  · intro h
    apply Nat.eq_of_testBit_eq
    intro n
    rw [Nat.zero_testBit]
    cases he : (reach l &&& (reach l <<< x)).testBit n with
    | false => rfl
    | true =>
      rw [Nat.testBit_and, Bool.and_eq_true] at he
      exact (h ((reach_ok l n).mp he.1)
        ((shifted l x n (reach_ok l)).mp he.2)).elim

theorem test_ok (l : List ℕ) : test l = true ↔ (sums l).Nodup := by
  induction l with
  | nil => simp [test, sums]
  | cons x l ih =>
    change (test l && ((reach l &&& (reach l <<< x)) == 0)) = true ↔
      (sums l ++ (sums l).map (fun y => x + y)).Nodup
    rw [Bool.and_eq_true, beq_iff_eq, ih, split_ok, List.nodup_append']
    exact ⟨fun h => ⟨h.1, h.1.map (fun _ _ e => Nat.add_left_cancel e), h.2⟩,
      fun h => ⟨h.1, h.2.2⟩⟩

def mults : List ℕ := [9,15,21,27,33,39,45,63]
def units : List ℕ := [1,5,7,11,13,17,19,23,25,29,31,35,37,41,43,47,49,53,59,65,71]

def avoid : ℕ → ℕ → List ℕ → Bool
  | 0, _, _ => false
  | _+1, _, [] => true
  | n+1, z, x::l =>
     avoid (n+1) z l &&
       (!(z &&& (z <<< x) == 0) || avoid n (z ||| (z <<< x)) l)

theorem spoiled (A F : List ℕ) (h : test F = false) : test (A ++ F) = false := by
  induction A with
  | nil => exact h
  | cons x A ih => simp [test, ih]

theorem avoids (U G F : List ℕ) (k : ℕ) (h : avoid k (reach F) U = true)
    (hg : G ∈ List.sublistsLen k U) : test (G.reverse ++ F) = false := by
  induction U generalizing G F k with
  | nil =>
    cases k with
    | zero => simp [avoid] at h
    | succ n => simp at hg
  | cons x U ih =>
    cases k with
    | zero => simp [avoid] at h
    | succ n =>
      rw [List.sublistsLen_succ_cons, List.mem_append, List.mem_map] at hg
      rw [avoid, Bool.and_eq_true, Bool.or_eq_true] at h
      rcases hg with hh | ⟨L, hl, rfl⟩
      · exact ih G F (n+1) h.1 hh
      · rw [List.reverse_cons, List.append_assoc, List.singleton_append]
        rcases h.2 with hb | hr
        · apply spoiled
          have hc : ((reach F &&& (reach F <<< x)) == 0) = false := by simpa using hb
          simp only [test, hc, Bool.and_false]
        · exact ih L (x::F) n hr hl

def block (i j : ℕ) : Bool :=
  (List.sublistsLen i mults).all (fun F => !(test F) || avoid j (reach F) units)

theorem b43 : block 4 3 = true := by decide +kernel
theorem b52 : block 5 2 = true := by decide +kernel
theorem b61 : block 6 1 = true := by decide +kernel
theorem b70 : block 7 0 = true := by decide +kernel

theorem blocked (F G : List ℕ) (i j : ℕ) (b : block i j = true)
    (hf : F.Sublist mults) (fi : F.length = i)
    (hg : G.Sublist units) (gj : G.length = j) :
    ¬ (sums (G.reverse ++ F)).Nodup := by
  have q := List.all_eq_true.mp b F (List.mem_sublistsLen.mpr ⟨hf,fi⟩)
  have ht : test (G.reverse ++ F) = false := by
    rw [Bool.or_eq_true] at q
    rcases q with t|t
    · exact spoiled _ F (by simpa using t)
    · exact avoids units G F j t (List.mem_sublistsLen.mpr ⟨hg,gj⟩)
  intro h
  rw [(test_ok _).mpr h] at ht
  contradiction

def rows : List (List ℕ × List ℕ) :=
  [([9,13,19,21,23,25,31,35],[2,4,6,8,10,12,14,16,18,20,22,24,26,28,30,32,34,36,38,40,42,44,46,48,50,52,54,56,58,60,66,88]),
   ([17,19,49,51,153,155,221,223],[2,4,30,32,34,36,66,68,70,100,102,104,106,134,136,138,170,172,174,202,204,206,238,240,242,270,272,274,308,340,344,374,376,378,408,444])]

def covered (P : List ℕ) (d : ℕ) : Bool :=
  (List.sublistsLen 5 P).all (fun F => !(test F) ||
    !(reach F &&& (reach F <<< d) == 0))

theorem covered_spec (P : List ℕ) (d : ℕ) : covered P d = true ↔
    ∀ F ∈ List.sublistsLen 5 P, (sums F).Nodup → ∃ z ∈ sums F, d+z ∈ sums F := by
  rw [covered, List.all_eq_true]
  constructor
  · intro h F hf hg
    have q := h F hf
    rw [Bool.or_eq_true] at q
    rcases q with q|q
    · rw [(test_ok _).mpr hg] at q
      contradiction
    · by_contra nh
      have b : reach F &&& (reach F <<< d) = 0 := by
        apply (split_ok F d).mpr
        intro x hx hm
        obtain ⟨w,hw,rfl⟩ := List.mem_map.mp hm
        exact nh ⟨w,hw,hx⟩
      simp [b] at q
  · intro h F hf
    rw [Bool.or_eq_true]
    cases he : test F with
    | false => exact Or.inl rfl
    | true =>
      right
      obtain ⟨z,hz,hm⟩ := h F hf ((test_ok _).mp he)
      have b : reach F &&& (reach F <<< d) ≠ 0 := by
        intro b
        exact ((split_ok F d).mp b) hm (List.mem_map.mpr ⟨z,hz,rfl⟩)
      simp [b]

theorem sums_le (F : List ℕ) (x : ℕ) (h : x ∈ sums F) : x ≤ F.sum := by
  induction F generalizing x with
  | nil => simpa [sums] using h
  | cons a F ih =>
    change x ∈ sums F ++ (sums F).map (fun y => a+y) at h
    rw [List.sum_cons]
    rcases List.mem_append.mp h with h|h
    · exact (ih _ h).trans (Nat.le_add_left ..)
    · obtain ⟨y,hy,rfl⟩ := List.mem_map.mp h
      exact Nat.add_le_add_left (ih _ hy) a

theorem no_six : rows.all (fun r =>
    (List.sublistsLen 6 r.1).all (fun F => !(test F))) = true := by
  decide +kernel

theorem nonempty_five : rows.all (fun r =>
    (List.sublistsLen 5 r.1).any (fun F => test F && decide (F.sum < 512))) = true := by
  decide +kernel

theorem cap : rows.all (fun r => r.2.all (fun d => decide (d < 512))) = true := by
  decide +kernel

theorem sweep : rows.all (fun r => (List.range 512).all (fun d =>
    decide (d = 0 ∨ d % 2 ≠ 0) || (covered r.1 d == decide (d ∈ r.2)))) = true := by
  decide +kernel

theorem exact_row (r : List ℕ × List ℕ) (hr : r ∈ rows) :
    (∀ F ∈ List.sublistsLen 6 r.1, ¬ (sums F).Nodup) ∧
    (∃ F ∈ List.sublistsLen 5 r.1, (sums F).Nodup) ∧
    (∀ d : ℕ, 0 < d → d % 2 = 0 →
      (d ∈ r.2 ↔ ∀ F ∈ List.sublistsLen 5 r.1, (sums F).Nodup →
        ∃ z ∈ sums F, d+z ∈ sums F)) := by
  obtain ⟨W,hw,hc⟩ := List.any_eq_true.mp (List.all_eq_true.mp nonempty_five r hr)
  rw [Bool.and_eq_true, decide_eq_true_eq, test_ok] at hc
  refine ⟨?_,⟨W,hw,hc.1⟩,?_⟩
  · intro F hf h
    have q := List.all_eq_true.mp (List.all_eq_true.mp no_six r hr) F hf
    rw [(test_ok F).mpr h] at q
    contradiction
  · intro d hp he
    by_cases hd : d < 512
    · have q := List.all_eq_true.mp (List.all_eq_true.mp sweep r hr) d (List.mem_range.mpr hd)
      rw [Bool.or_eq_true, decide_eq_true_eq, beq_iff_eq] at q
      rcases q with q|q
      · omega
      · rw [← covered_spec, q, decide_eq_true_eq]
    · constructor
      · intro h
        have q := List.all_eq_true.mp (List.all_eq_true.mp cap r hr) d h
        exact (hd (of_decide_eq_true q)).elim
      · intro h
        obtain ⟨z,_,hz⟩ := h W hw hc.1
        exact (hd (lt_of_le_of_lt ((Nat.le_add_right d z).trans (sums_le W _ hz)) hc.2)).elim

def base : List ℕ := [17,19,49,51,153,155,221,223]
def grid : List ℕ := [2,4,30,32,34,36,66,68,70,100,102,104,106,134,136,138,170,172,174,202,204,206,238,240,242,270,272,274,308,340,344,374,376,378,408,444]

def scale (n x : ℕ) : ℕ := x + 2*n*((x+4)/17)
def widen (n d : ℕ) : ℕ := d + 2*n*((d+8)/17)
def Safe (x : ℕ) : Prop := 2 ≤ (x+4)%17 ∧ (x+4)%17 ≤ 10
def SafeList (F : List ℕ) : Prop := ∀ z ∈ sums F, Safe z

theorem safe_small : [5,6].all (fun k =>
    (List.sublistsLen k base).all (fun F =>
      (sums F).all (fun x => decide (2 ≤ (x+4)%17 ∧ (x+4)%17 ≤ 10)))) = true := by
  decide +kernel

theorem admissible {k : ℕ} (hk : k ∈ ([5,6] : List ℕ))
    {F : List ℕ} (hf : F ∈ List.sublistsLen k base) : SafeList F := by
  intro z hz
  unfold Safe
  exact of_decide_eq_true (List.all_eq_true.mp
    (List.all_eq_true.mp (List.all_eq_true.mp safe_small k hk) F hf) z hz)

theorem scale_strict (n : ℕ) : StrictMono (scale n) := by
  intro a b h
  unfold scale
  have w := Nat.mul_le_mul_left (2*n) (show (a+4)/17 ≤ (b+4)/17 by omega)
  omega

theorem widen_strict (n : ℕ) : StrictMono (widen n) := by
  intro a b h
  unfold widen
  have w := Nat.mul_le_mul_left (2*n) (show (a+8)/17 ≤ (b+8)/17 by omega)
  omega

theorem affine_add (n : ℕ) {a b : ℕ} (ha : Safe a) (hb : Safe b) :
    scale n a + scale n b = scale n (a+b) := by
  unfold Safe at ha hb
  have t : (a+b+4)/17 = (a+4)/17 + (b+4)/17 := by omega
  unfold scale
  rw [t, Nat.mul_add]
  omega

theorem affine_diff (n : ℕ) {a b : ℕ} (ha : Safe a) (hb : Safe b) (h : a ≤ b) :
    widen n (b-a) + scale n a = scale n b := by
  unfold Safe at ha hb
  have t : (b+4)/17 = (b-a+8)/17 + (a+4)/17 := by omega
  unfold scale widen
  rw [t, Nat.mul_add]
  omega

theorem copy (n : ℕ) (F : List ℕ) (hs : SafeList F) :
    sums (F.map (scale n)) = (sums F).map (scale n) := by
  induction F with
  | nil => simp [sums,scale]
  | cons a F ih =>
    have ht : SafeList F := fun z hz => hs z (List.mem_append.mpr (Or.inl hz))
    have hz : 0 ∈ sums F := by
      clear hs ht ih
      induction F with
      | nil => simp [sums]
      | cons x F ih => exact List.mem_append.mpr (Or.inl ih)
    have ha : Safe a := hs a (List.mem_append.mpr (Or.inr
      (List.mem_map.mpr ⟨0,hz,Nat.add_zero a⟩)))
    change sums (F.map (scale n)) ++ (sums (F.map (scale n))).map (fun y => scale n a + y) =
      (sums F ++ (sums F).map (fun y => a+y)).map (scale n)
    rw [ih ht,List.map_append,List.map_map,List.map_map]
    apply congrArg (List.append ((sums F).map (scale n)))
    apply List.map_congr_left
    intro y hy
    exact affine_add n ha (ht y hy)

theorem reflect (n : ℕ) (F : List ℕ) (hs : SafeList F) :
    (sums (F.map (scale n))).Nodup ↔ (sums F).Nodup := by
  rw [copy n F hs]
  exact ⟨fun h => List.Nodup.of_map _ h, fun h => h.map (scale_strict n).injective⟩

theorem unshift (n d : ℕ) (F : List ℕ) (hs : SafeList F) :
    (∃ z ∈ sums (F.map (scale n)), d+z ∈ sums (F.map (scale n))) ↔
    ∃ t, d = widen n t ∧ ∃ z ∈ sums F, t+z ∈ sums F := by
  rw [copy n F hs]
  constructor
  · rintro ⟨x,hx,hy⟩
    obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hx
    obtain ⟨b,hb,he⟩ := List.mem_map.mp hy
    have hab : a ≤ b := by
      by_contra hn
      have hh := scale_strict n (Nat.lt_of_not_ge hn)
      omega
    have hd := affine_diff n (hs a ha) (hs b hb) hab
    exact ⟨b-a, by omega, a, ha, by rwa [Nat.sub_add_cancel hab]⟩
  · rintro ⟨t,rfl,z,hz,h⟩
    have hh := affine_diff n (hs z hz) (hs _ h) (Nat.le_add_left z t)
    rw [Nat.add_sub_cancel] at hh
    exact ⟨scale n z,List.mem_map.mpr ⟨z,hz,rfl⟩,List.mem_map.mpr ⟨t+z,h,hh.symm⟩⟩

theorem slices (n k : ℕ) (P : List ℕ) :
    List.sublistsLen k (P.map (scale n)) = (List.sublistsLen k P).map (List.map (scale n)) := by
  induction P generalizing k with
  | nil => cases k <;> simp
  | cons a P ih =>
    cases k with
    | zero => simp
    | succ k => simp [List.sublistsLen_succ_cons, ih, List.map_map, Function.comp_def]

theorem family (n : ℕ) :
    (∀ F ∈ List.sublistsLen 6 (base.map (scale n)), ¬ (sums F).Nodup) ∧
    (∃ F ∈ List.sublistsLen 5 (base.map (scale n)), (sums F).Nodup) ∧
    (grid.map (widen n)).Nodup ∧ (grid.map (widen n)).length = 36 ∧
    (∀ d : ℕ, 0 < d → d % 2 = 0 →
      (d ∈ grid.map (widen n) ↔ ∀ F ∈ List.sublistsLen 5 (base.map (scale n)),
        (sums F).Nodup → ∃ z ∈ sums F, d+z ∈ sums F)) := by
  obtain ⟨no6,⟨F0,hf0,hg0⟩,cell⟩ := exact_row (base,grid) (by decide +kernel)
  have s0 := admissible (by decide) (show F0 ∈ List.sublistsLen 5 base from hf0)
  rw [slices n 6, slices n 5]
  refine ⟨?_,⟨F0.map (scale n),List.mem_map.mpr ⟨F0,hf0,rfl⟩,
    (reflect n _ s0).mpr hg0⟩,(show grid.Nodup by decide +kernel).map (widen_strict n).injective,
    by rw [List.length_map]; rfl,?_⟩
  · intro G hg
    obtain ⟨F,hf,rfl⟩ := List.mem_map.mp hg
    rw [reflect n _ (admissible (by decide) hf)]
    exact no6 F hf
  · intro d hp he
    have transfer : ∀ t, d = widen n t → 0 < t ∧ t % 2 = 0 := by
      intro t ht
      have hn : t ≠ 0 := by
        intro ho
        subst t
        simp [widen] at ht
        omega
      unfold widen at ht
      rw [Nat.mul_assoc] at ht
      omega
    constructor
    · intro hm G hg hr
      obtain ⟨F,hf,rfl⟩ := List.mem_map.mp hg
      obtain ⟨t,ht,hw⟩ := List.mem_map.mp hm
      have hs := admissible (by decide) hf
      obtain ⟨ha,hb⟩ := transfer t hw.symm
      have hwit := (cell t ha hb).mp ht F hf ((reflect n F hs).mp hr)
      exact (unshift n d F hs).mpr ⟨t,hw.symm,hwit⟩
    · intro hall
      have hw := hall _ (List.mem_map.mpr ⟨F0,hf0,rfl⟩) ((reflect n _ s0).mpr hg0)
      obtain ⟨t,ht,_⟩ := (unshift n d F0 s0).mp hw
      obtain ⟨ha,hb⟩ := transfer t ht
      apply List.mem_map.mpr
      refine ⟨t,(cell t ha hb).mpr ?_,ht.symm⟩
      intro F hf hg
      have hs := admissible (by decide) hf
      have hgMapped : (sums (F.map (scale n))).Nodup := by
        rw [copy n F hs]
        exact hg.map (scale_strict n).injective
      have hWitness := hall (F.map (scale n)) (List.mem_map.mpr ⟨F,hf,rfl⟩) hgMapped
      obtain ⟨t',ht',hz⟩ := (unshift n d F hs).mp hWitness
      have et := (widen_strict n).injective (ht'.symm.trans ht)
      rwa [et] at hz

end OddEightLower

theorem a1_mixed_eight_lower :
    (∀ F : List ℕ, F.Sublist [9,15,21,27,33,39,45,63] → 4 ≤ F.length →
      ∀ G : List ℕ, G.Sublist [1,5,7,11,13,17,19,23,25,29,31,35,37,41,43,47,49,53,59,65,71] → F.length + G.length = 7 →
      ¬ ((G.reverse ++ F).foldr (fun x a => a ++ a.map (fun y => x+y)) ([0] : List ℕ)).Nodup) ∧
    (∀ r ∈ ([([9,13,19,21,23,25,31,35],[2,4,6,8,10,12,14,16,18,20,22,24,26,28,30,32,34,36,38,40,42,44,46,48,50,52,54,56,58,60,66,88]),
   ([17,19,49,51,153,155,221,223],[2,4,30,32,34,36,66,68,70,100,102,104,106,134,136,138,170,172,174,202,204,206,238,240,242,270,272,274,308,340,344,374,376,378,408,444])] : List (List ℕ × List ℕ)),
      (∀ F ∈ List.sublistsLen 6 r.1, ¬ (F.foldr (fun x a => a ++ a.map (fun y => x+y)) ([0] : List ℕ)).Nodup) ∧
      (∃ F ∈ List.sublistsLen 5 r.1, (F.foldr (fun x a => a ++ a.map (fun y => x+y)) ([0] : List ℕ)).Nodup) ∧
      (∀ d : ℕ, 0 < d → d % 2 = 0 →
        (d ∈ r.2 ↔ ∀ F ∈ List.sublistsLen 5 r.1, (F.foldr (fun x a => a ++ a.map (fun y => x+y)) ([0] : List ℕ)).Nodup →
          ∃ z ∈ (F.foldr (fun x a => a ++ a.map (fun y => x+y)) ([0] : List ℕ)), d+z ∈ (F.foldr (fun x a => a ++ a.map (fun y => x+y)) ([0] : List ℕ))))) ∧
    (∀ n : ℕ,
    (∀ F ∈ List.sublistsLen 6 (([17,19,49,51,153,155,221,223] : List ℕ).map (fun x => x + 2*n*((x+4)/17))), ¬ (F.foldr (fun x a => a ++ a.map (fun y => x+y)) ([0] : List ℕ)).Nodup) ∧
    (∃ F ∈ List.sublistsLen 5 (([17,19,49,51,153,155,221,223] : List ℕ).map (fun x => x + 2*n*((x+4)/17))), (F.foldr (fun x a => a ++ a.map (fun y => x+y)) ([0] : List ℕ)).Nodup) ∧
    (([2,4,30,32,34,36,66,68,70,100,102,104,106,134,136,138,170,172,174,202,204,206,238,240,242,270,272,274,308,340,344,374,376,378,408,444] : List ℕ).map (fun x => x+2*n*((x+8)/17))).Nodup ∧ (([2,4,30,32,34,36,66,68,70,100,102,104,106,134,136,138,170,172,174,202,204,206,238,240,242,270,272,274,308,340,344,374,376,378,408,444] : List ℕ).map (fun x => x+2*n*((x+8)/17))).length = 36 ∧
    (∀ d : ℕ, 0 < d → d % 2 = 0 →
      (d ∈ ([2,4,30,32,34,36,66,68,70,100,102,104,106,134,136,138,170,172,174,202,204,206,238,240,242,270,272,274,308,340,344,374,376,378,408,444] : List ℕ).map (fun x => x+2*n*((x+8)/17)) ↔ ∀ F ∈ List.sublistsLen 5 (([17,19,49,51,153,155,221,223] : List ℕ).map (fun x => x + 2*n*((x+4)/17))),
        (F.foldr (fun x a => a ++ a.map (fun y => x+y)) ([0] : List ℕ)).Nodup → ∃ z ∈ (F.foldr (fun x a => a ++ a.map (fun y => x+y)) ([0] : List ℕ)), d+z ∈ (F.foldr (fun x a => a ++ a.map (fun y => x+y)) ([0] : List ℕ))))) := by
  refine ⟨?_, OddEightLower.exact_row, OddEightLower.family⟩
  · intro F hf h G hg he
    rcases (show F.length = 4 ∨ F.length = 5 ∨ F.length = 6 ∨ F.length = 7 by omega) with f|f|f|f
    · exact OddEightLower.blocked F G 4 3 OddEightLower.b43 hf f hg (by omega)
    · exact OddEightLower.blocked F G 5 2 OddEightLower.b52 hf f hg (by omega)
    · exact OddEightLower.blocked F G 6 1 OddEightLower.b61 hf f hg (by omega)
    · exact OddEightLower.blocked F G 7 0 OddEightLower.b70 hf f hg (by omega)
