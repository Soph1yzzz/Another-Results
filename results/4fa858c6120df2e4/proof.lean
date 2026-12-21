import Mathlib.Data.Finset.Card
import Mathlib.Data.List.Basic
import Mathlib.Data.List.Nodup
import Lean.Elab.Tactic.Omega

namespace OddRayWitness

def noHit : ℕ → List (List ℕ) → Bool
  | _, [] => false
  | 0, _::_ => true
  | k+1, w::W => w.all (fun x => noHit k (W.filter (fun l => !(l.contains x))))

theorem noHitSound (k : ℕ) (W : List (List ℕ)) (D : Finset ℕ)
    (hc : D.card ≤ k) (hh : ∀ w ∈ W, ∃ i ∈ w, i ∈ D) :
    noHit k W = false := by
  induction k generalizing W D with
  | zero =>
    cases W with
    | nil => rfl
    | cons w W =>
      obtain ⟨x,hx,hd⟩ := hh w (by simp)
      have hz : D.card = 0 := by omega
      have hD := Finset.card_eq_zero.mp hz
      simp [hD] at hd
  | succ k ih =>
    cases W with
    | nil => rfl
    | cons w W =>
      obtain ⟨x,hx,hd⟩ := hh w (by simp)
      have hc' : (D.erase x).card ≤ k := by
        rw [Finset.card_erase_of_mem hd]
        omega
      have hh' : ∀ l ∈ W.filter (fun l => !(l.contains x)), ∃ i ∈ l, i ∈ D.erase x := by
        intro l hl
        obtain ⟨hm,hf⟩ := List.mem_filter.mp hl
        obtain ⟨i,hi,hiD⟩ := hh l (List.mem_cons_of_mem _ hm)
        have hne : i ≠ x := by
          intro he
          subst i
          simp at hf
          exact hf hi
        exact ⟨i,hi,Finset.mem_erase.mpr ⟨hne,hiD⟩⟩
      have e := ih _ _ hc' hh'
      cases h : noHit (k+1) (w::W) with
      | false => rfl
      | true =>
        change w.all (fun x => noHit k (W.filter (fun l => !(l.contains x)))) = true at h
        have h' := List.all_eq_true.mp h x hx
        rw [e] at h'
        contradiction

def extra (w : List ℕ) : List ℕ := w.filter (fun i => decide (5 ≤ i))
def sums (l : List ℕ) : List ℕ := l.foldr (fun x a => a ++ a.map (fun y => x+y)) [0]
abbrev validWitness (v : ℕ → ℕ) (U : Finset ℕ) (w : List ℕ) : Prop :=
  w.length=6 ∧ w.Nodup ∧ 4 ∈ w ∧ (∀ i ∈ w, i<5 ∨ i∈U) ∧ (sums (w.map v)).Nodup

theorem witnessCover (v : ℕ → ℕ) (U T : Finset ℕ) (k : ℕ) (W : List (List ℕ))
    (hsub : T ⊆ U) (hT : T.card=10) (hU : U.card ≤ k+10)
    (hw : ∀ w ∈ W, validWitness v U w)
    (hc : noHit k (W.map extra)=true) :
    ∃ w : List ℕ, validWitness v T w := by
  let D := U \ T
  have hd : D.card ≤ k := by
    have h := Finset.card_sdiff_of_subset hsub
    change (U \ T).card ≤ k
    omega
  by_contra hn
  have hit : ∀ l ∈ W.map extra, ∃ i ∈ l, i ∈ D := by
    intro l hl
    obtain ⟨w,hm,rfl⟩ := List.mem_map.mp hl
    have hvalid := hw w hm
    obtain ⟨hlen,hnd,hroot,hinside,hgood⟩ := hvalid
    by_contra hmiss
    apply hn
    refine ⟨w,hlen,hnd,hroot,?_,hgood⟩
    intro i hi
    rcases hinside i hi with hlt|hiU
    · exact Or.inl hlt
    by_cases hlt : i<5
    · exact Or.inl hlt
    by_cases hiT : i∈T
    · exact Or.inr hiT
    have he : i ∈ extra w := List.mem_filter.mpr ⟨hi,decide_eq_true (by omega)⟩
    exact (hmiss ⟨i,he,Finset.mem_sdiff.mpr ⟨hiU,hiT⟩⟩).elim
  have h := noHitSound k (W.map extra) D hd hit
  rw [hc] at h
  contradiction

def values : List ℕ := [33,45,47,51,99,25,21,19,7,17,15,3,13,1,77,27,29,41,31,11,79]
def universe14 : Finset ℕ := {5,6,7,8,9,10,11,12,13,15,16,17,18,19}
def witnesses : List (List ℕ) :=
 [[0,1,2,4,5,9],[1,2,3,4,6,12],[0,1,3,4,8,18],[1,2,3,4,7,19],[1,2,3,4,5,10],[0,1,2,4,9,13]]
theorem witnessesGood : ∀ w ∈ witnesses, validWitness (fun i => values[i]?.getD 0) universe14 w := by
  decide +kernel
theorem covered : noHit 4 (witnesses.map extra) = true := by decide +kernel

end OddRayWitness

theorem oddRay99Witness (T : Finset ℕ)
    (hsub : T ⊆ ({5,6,7,8,9,10,11,12,13,15,16,17,18,19} : Finset ℕ)) (hT : T.card=10) :
    ∃ w : List ℕ, w.length=6 ∧ w.Nodup ∧ 4 ∈ w ∧
      (∀ i ∈ w, i<5 ∨ i∈T) ∧
      ((w.map (fun i => ([33,45,47,51,99,25,21,19,7,17,15,3,13,1,77,27,29,41,31,11,79] : List ℕ)[i]?.getD 0)).foldr
        (fun x a => a ++ a.map (fun y => x+y)) [0]).Nodup := by
  exact OddRayWitness.witnessCover _ OddRayWitness.universe14 T 4 OddRayWitness.witnesses
    hsub hT (by decide) OddRayWitness.witnessesGood OddRayWitness.covered
