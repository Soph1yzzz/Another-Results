import Mathlib.Data.Finset.Max
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Ring.Parity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

open Finset

private lemma odd_strictMono_step {N : ℕ} (o : Fin N → ℤ)
    (ho_mono : StrictMono o) (ho_odd : ∀ i, Odd (o i))
    (i j : Fin N) (hij : i.val ≤ j.val) :
    o i + 2 * ((j.val : ℤ) - (i.val : ℤ)) ≤ o j := by
  have hd : ∀ d : ℕ, ∀ (a b : Fin N), b.val = a.val + d →
      o a + 2 * (d : ℤ) ≤ o b := by
    intro d
    induction d with
    | zero =>
      intro a b hab
      have hEq : a = b := Fin.ext (by omega)
      subst hEq
      omega
    | succ d ih =>
      intro a b hab
      let c : Fin N := ⟨a.val + d, by omega⟩
      have h1 := ih a c rfl
      have hlt : o c < o b := ho_mono (show c < b from by simp [Fin.lt_def, c]; omega)
      rcases ho_odd c with ⟨kc, hkc⟩
      rcases ho_odd b with ⟨kb, hkb⟩
      omega
  have h := hd (j.val - i.val) i j (by omega)
  have hcast : ((j.val - i.val : ℕ) : ℤ) = (j.val : ℤ) - (i.val : ℤ) := by omega
  omega

private lemma sum_odd_le_upper : ∀ (n : ℕ) (S : Finset ℤ) (U : ℤ),
    S.card = n → (∀ x ∈ S, Odd x) → (∀ x ∈ S, x ≤ U) →
    S.sum id ≤ (n : ℤ) * U - (n : ℤ) * ((n : ℤ) - 1) := by
  intro n
  induction n with
  | zero =>
    intro S U hcard _ _
    rw [Finset.card_eq_zero.mp hcard]
    simp
  | succ n ih =>
    intro S U hcard hodd hle
    have hne : S.Nonempty := Finset.card_pos.mp (by omega)
    let m := S.max' hne
    have hm_mem : m ∈ S := Finset.max'_mem S hne
    have hm_le : m ≤ U := hle m hm_mem
    have hcard_er : (S.erase m).card = n := by
      rw [Finset.card_erase_of_mem hm_mem, hcard]
      omega
    have hodd_er : ∀ x ∈ S.erase m, Odd x := fun x hx => hodd x (Finset.mem_of_mem_erase hx)
    have hle_er : ∀ x ∈ S.erase m, x ≤ U - 2 := by
      intro x hx
      have hx_mem : x ∈ S := Finset.mem_of_mem_erase hx
      have hx_ne : x ≠ m := Finset.ne_of_mem_erase hx
      have hx_le : x ≤ m := Finset.le_max' S x hx_mem
      rcases hodd x hx_mem with ⟨kx, hkx⟩
      rcases hodd m hm_mem with ⟨km, hkm⟩
      omega
    have hih := ih (S.erase m) (U - 2) hcard_er hodd_er hle_er
    have hsum : S.sum id = (S.erase m).sum id + m := by
      have hsplit : m + (S.erase m).sum id = S.sum id := Finset.add_sum_erase S id hm_mem
      omega
    have hcast : ((n + 1 : ℕ) : ℤ) = (n : ℤ) + 1 := by omega
    rw [hcast]
    nlinarith only [hih, hsum, hm_le]

private lemma sum_odd_ge_lower : ∀ (n : ℕ) (S : Finset ℤ) (h : ℤ),
    S.card = n → (∀ x ∈ S, Odd x) → (∀ x ∈ S, h ≤ x) →
    (n : ℤ) * h + (n : ℤ) * ((n : ℤ) - 1) ≤ S.sum id := by
  intro n
  induction n with
  | zero =>
    intro S h hcard _ _
    rw [Finset.card_eq_zero.mp hcard]
    simp
  | succ n ih =>
    intro S h hcard hodd hge
    have hne : S.Nonempty := Finset.card_pos.mp (by omega)
    let m := S.min' hne
    have hm_mem : m ∈ S := Finset.min'_mem S hne
    have hm_ge : h ≤ m := hge m hm_mem
    have hcard_er : (S.erase m).card = n := by
      rw [Finset.card_erase_of_mem hm_mem, hcard]
      omega
    have hodd_er : ∀ x ∈ S.erase m, Odd x := fun x hx => hodd x (Finset.mem_of_mem_erase hx)
    have hge_er : ∀ x ∈ S.erase m, h + 2 ≤ x := by
      intro x hx
      have hx_mem : x ∈ S := Finset.mem_of_mem_erase hx
      have hx_ne : x ≠ m := Finset.ne_of_mem_erase hx
      have hx_ge : m ≤ x := Finset.min'_le S x hx_mem
      rcases hodd x hx_mem with ⟨kx, hkx⟩
      rcases hodd m hm_mem with ⟨km, hkm⟩
      omega
    have hih := ih (S.erase m) (h + 2) hcard_er hodd_er hge_er
    have hsum : S.sum id = (S.erase m).sum id + m := by
      have hsplit : m + (S.erase m).sum id = S.sum id := Finset.add_sum_erase S id hm_mem
      omega
    have hcast : ((n + 1 : ℕ) : ℤ) = (n : ℤ) + 1 := by omega
    rw [hcast]
    nlinarith only [hih, hsum, hm_ge]

private lemma sum_odd_mod_two (S : Finset ℤ) (hodd : ∀ x ∈ S, Odd x) :
    S.sum id % 2 = (S.card : ℤ) % 2 := by
  induction S using Finset.cons_induction with
  | empty => simp
  | cons a s ha ih =>
    rw [Finset.sum_cons, Finset.card_cons]
    change (a + s.sum id) % 2 = ((s.card + 1 : ℕ) : ℤ) % 2
    have ha_odd : Odd a := hodd a (Finset.mem_cons_self a s)
    have hs_odd : ∀ x ∈ s, Odd x := fun x hx => hodd x (Finset.mem_cons_of_mem hx)
    have hih := ih hs_odd
    rcases ha_odd with ⟨k, hk⟩
    have hcast : ((s.card + 1 : ℕ) : ℤ) = (s.card : ℤ) + 1 := by omega
    rw [hcast]
    omega

private lemma exists_signed_repr_of_not_dissoc {D : Finset ℤ} {e : ℤ}
    (he_not : e ∉ D)
    (hD : ∀ S₁ S₂ : Finset ℤ, S₁ ⊆ D → S₂ ⊆ D → S₁.sum id = S₂.sum id → S₁ = S₂)
    (h_not : ¬ (∀ S₁ S₂ : Finset ℤ, S₁ ⊆ insert e D → S₂ ⊆ insert e D →
      S₁.sum id = S₂.sum id → S₁ = S₂)) :
    ∃ P Q : Finset ℤ, P ⊆ D ∧ Q ⊆ D ∧ Disjoint P Q ∧ e + Q.sum id = P.sum id := by
  rcases Classical.not_forall.mp h_not with ⟨S₁, h1⟩
  rcases Classical.not_forall.mp h1 with ⟨S₂, h2⟩
  rcases Classical.not_imp.mp h2 with ⟨hS₁, h3⟩
  rcases Classical.not_imp.mp h3 with ⟨hS₂, h4⟩
  rcases Classical.not_imp.mp h4 with ⟨hsum, hne⟩
  let A := S₁ \ S₂
  let B := S₂ \ S₁
  have hdisj : Disjoint A B :=
    Finset.disjoint_left.mpr (fun x hx1 hx2 => (Finset.mem_sdiff.mp hx1).2 (Finset.mem_sdiff.mp hx2).1)
  have hA_sub : A ⊆ insert e D := Finset.Subset.trans Finset.sdiff_subset hS₁
  have hB_sub : B ⊆ insert e D := Finset.Subset.trans Finset.sdiff_subset hS₂
  have hsumAB : A.sum id = B.sum id := by
    have hd1 : Disjoint A (S₁ ∩ S₂) :=
      Finset.disjoint_left.mpr (fun x hx1 hx2 => (Finset.mem_sdiff.mp hx1).2 (Finset.mem_inter.mp hx2).2)
    have hu1 : A ∪ (S₁ ∩ S₂) = S₁ := by
      ext x
      simp only [A, Finset.mem_union, Finset.mem_sdiff, Finset.mem_inter]
      tauto
    have h1 : A.sum id + (S₁ ∩ S₂).sum id = S₁.sum id := by
      rw [← Finset.sum_union hd1, hu1]
    have hd2 : Disjoint B (S₂ ∩ S₁) :=
      Finset.disjoint_left.mpr (fun x hx1 hx2 => (Finset.mem_sdiff.mp hx1).2 (Finset.mem_inter.mp hx2).2)
    have hu2 : B ∪ (S₂ ∩ S₁) = S₂ := by
      ext x
      simp only [B, Finset.mem_union, Finset.mem_sdiff, Finset.mem_inter]
      tauto
    have h2 : B.sum id + (S₂ ∩ S₁).sum id = S₂.sum id := by
      rw [← Finset.sum_union hd2, hu2]
    rw [Finset.inter_comm] at h2
    omega
  have hAB_ne : A ≠ B := by
    intro hEq
    have hA_emp : A = ∅ := by
      ext x
      simp only [Finset.notMem_empty, iff_false]
      intro hx
      have hxB : x ∈ B := hEq ▸ hx
      exact (Finset.disjoint_left.mp hdisj hx) hxB
    have hB_emp : B = ∅ := hEq.symm.trans hA_emp
    have h12 : S₁ ⊆ S₂ := Finset.sdiff_eq_empty_iff_subset.mp hA_emp
    have h21 : S₂ ⊆ S₁ := Finset.sdiff_eq_empty_iff_subset.mp hB_emp
    exact hne (Finset.Subset.antisymm h12 h21)
  by_cases heA : e ∈ A
  · have heB : e ∉ B := Finset.disjoint_left.mp hdisj heA
    refine ⟨B, A.erase e, ?_, ?_, ?_, ?_⟩
    · intro x hx
      rcases Finset.mem_insert.mp (hB_sub hx) with rfl | hxD
      · exact absurd hx heB
      · exact hxD
    · intro x hx
      rcases Finset.mem_insert.mp (hA_sub (Finset.mem_of_mem_erase hx)) with rfl | hxD
      · exact absurd rfl (Finset.ne_of_mem_erase hx)
      · exact hxD
    · exact Disjoint.mono_right (Finset.erase_subset e A) hdisj.symm
    · have hA_sum : e + (A.erase e).sum id = A.sum id := Finset.add_sum_erase A id heA
      omega
  · by_cases heB : e ∈ B
    · refine ⟨A, B.erase e, ?_, ?_, ?_, ?_⟩
      · intro x hx
        rcases Finset.mem_insert.mp (hA_sub hx) with rfl | hxD
        · exact absurd hx heA
        · exact hxD
      · intro x hx
        rcases Finset.mem_insert.mp (hB_sub (Finset.mem_of_mem_erase hx)) with rfl | hxD
        · exact absurd rfl (Finset.ne_of_mem_erase hx)
        · exact hxD
      · exact Disjoint.mono_right (Finset.erase_subset e B) hdisj
      · have hB_sum : e + (B.erase e).sum id = B.sum id := Finset.add_sum_erase B id heB
        omega
    · exfalso
      have hA_D : A ⊆ D := by
        intro x hx
        rcases Finset.mem_insert.mp (hA_sub hx) with rfl | hxD
        · exact absurd hx heA
        · exact hxD
      have hB_D : B ⊆ D := by
        intro x hx
        rcases Finset.mem_insert.mp (hB_sub hx) with rfl | hxD
        · exact absurd hx heB
        · exact hxD
      exact hAB_ne (hD A B hA_D hB_D hsumAB)

theorem two_block_even_element_bound
    {t L N : ℕ} (ht : 2 ≤ t) (ht_even : Even t) (hL : t ≤ L) (hN : 2 * L - 1 ≤ N)
    (o : Fin N → ℤ) (ho_mono : StrictMono o)
    (ho_pos : ∀ i, 0 < o i) (ho_odd : ∀ i, Odd (o i))
    (iM : Fin N) (hiM : iM.val = N - 1)
    (e : ℤ) (he_pos : 0 < e) (he_even : Even e)
    (h_no_dissoc : ∀ D : Finset ℤ, D ⊆ insert e (Finset.image o Finset.univ) →
      D.card = t + 1 → ¬ (∀ S₁ S₂ : Finset ℤ, S₁ ⊆ D → S₂ ⊆ D →
        S₁.sum id = S₂.sum id → S₁ = S₂))
    (hX : ∃ D : Finset ℤ, D ⊆ (Finset.univ.filter (fun i : Fin N => i.val < L)).image o ∧
      D.card = t ∧ ∀ S₁ S₂ : Finset ℤ, S₁ ⊆ D → S₂ ⊆ D →
        S₁.sum id = S₂.sum id → S₁ = S₂)
    (hY : ∃ D : Finset ℤ, D ⊆ (Finset.univ.filter (fun i : Fin N => L - 1 ≤ i.val ∧ i.val < 2 * L - 1)).image o ∧
      D.card = t ∧ ∀ S₁ S₂ : Finset ℤ, S₁ ⊆ D → S₂ ⊆ D →
        S₁.sum id = S₂.sum id → S₁ = S₂) :
    ((t : ℤ) + 1) * e ≤ (t : ℤ) * ((t : ℤ) - 1) *
      (o iM - ((t : ℤ) - 1) - 2 * ((N : ℤ) - 2 * (L : ℤ) + 1)) := by
  have _ := he_pos
  let i0 : Fin N := ⟨0, by omega⟩
  let ih : Fin N := ⟨L - 1, by omega⟩
  let iU : Fin N := ⟨2 * L - 2, by omega⟩
  have hi0_val : i0.val = 0 := rfl
  have hih_val : ih.val = L - 1 := rfl
  have hiU_val : iU.val = 2 * L - 2 := rfl
  set h : ℤ := o ih
  set U : ℤ := o iU
  set M : ℤ := o iM
  have ht_z : (2 : ℤ) ≤ (t : ℤ) := by omega
  have hL_z : (t : ℤ) ≤ (L : ℤ) := by omega
  have h0_pos : 1 ≤ o i0 := ho_pos i0
  have hh_ge : 2 * (t : ℤ) - 1 ≤ h := by
    have hstep := odd_strictMono_step o ho_mono ho_odd i0 ih (by omega)
    rw [hi0_val, hih_val] at hstep
    omega
  have hU_ge : h + 2 * ((L : ℤ) - 1) ≤ U := by
    have hstep := odd_strictMono_step o ho_mono ho_odd ih iU (by omega)
    rw [hih_val, hiU_val] at hstep
    omega
  have hM_ge : U + 2 * ((N : ℤ) - 2 * (L : ℤ) + 1) ≤ M := by
    have hstep := odd_strictMono_step o ho_mono ho_odd iU iM (by omega)
    rw [hiU_val, hiM] at hstep
    omega
  have he_not_img : e ∉ Finset.image o Finset.univ := by
    intro hmem
    rcases Finset.mem_image.mp hmem with ⟨i, _, hi⟩
    rcases he_even with ⟨ke, hke⟩
    rcases ho_odd i with ⟨ko, hko⟩
    omega
  -- Bound (1) from block X
  rcases hX with ⟨DX, hDX_sub, hDX_card, hDX_dissoc⟩
  have hDX_img : DX ⊆ Finset.image o Finset.univ := by
    intro x hx
    rcases Finset.mem_image.mp (hDX_sub hx) with ⟨i, _, rfl⟩
    exact Finset.mem_image_of_mem o (Finset.mem_univ i)
  have he_not_DX : e ∉ DX := fun hmem => he_not_img (hDX_img hmem)
  have hDX_not_dissoc : ¬ (∀ S₁ S₂ : Finset ℤ, S₁ ⊆ insert e DX → S₂ ⊆ insert e DX →
      S₁.sum id = S₂.sum id → S₁ = S₂) := by
    apply h_no_dissoc (insert e DX)
    · exact Finset.insert_subset_insert e hDX_img
    · rw [Finset.card_insert_of_notMem he_not_DX, hDX_card]
  rcases exists_signed_repr_of_not_dissoc he_not_DX hDX_dissoc hDX_not_dissoc with
    ⟨P1, Q1, hP1_sub, hQ1_sub, _, hsum1⟩
  have hQ1_nonneg : 0 ≤ Q1.sum id := by
    apply Finset.sum_nonneg
    intro x hx
    simp only [id_eq]
    rcases Finset.mem_image.mp (hDX_img (hQ1_sub hx)) with ⟨i, _, rfl⟩
    exact le_of_lt (ho_pos i)
  have hP1_odd : ∀ x ∈ P1, Odd x := by
    intro x hx
    rcases Finset.mem_image.mp (hDX_img (hP1_sub hx)) with ⟨i, _, rfl⟩
    exact ho_odd i
  have hP1_le : ∀ x ∈ P1, x ≤ h := by
    intro x hx
    rcases Finset.mem_image.mp (hDX_sub (hP1_sub hx)) with ⟨i, hi, rfl⟩
    have hiL : i.val < L := (Finset.mem_filter.mp hi).2
    exact ho_mono.monotone (show i ≤ ih from by simp [Fin.le_def, ih]; omega)
  have hP1_card : P1.card ≤ t := by
    calc P1.card ≤ DX.card := Finset.card_le_card hP1_sub
    _ = t := hDX_card
  have hP1_sum := sum_odd_le_upper P1.card P1 h rfl hP1_odd hP1_le
  have hbound1 : e ≤ (t : ℤ) * h - (t : ℤ) * ((t : ℤ) - 1) := by
    have hdiff : ((t : ℤ) - (P1.card : ℤ)) * (h - ((t : ℤ) + (P1.card : ℤ) - 1)) ≥ 0 := by
      apply mul_nonneg <;> omega
    nlinarith only [hsum1, hQ1_nonneg, hP1_sum, hdiff]
  -- Bound (2) from block Y
  rcases hY with ⟨DY, hDY_sub, hDY_card, hDY_dissoc⟩
  have hDY_img : DY ⊆ Finset.image o Finset.univ := by
    intro x hx
    rcases Finset.mem_image.mp (hDY_sub hx) with ⟨i, _, rfl⟩
    exact Finset.mem_image_of_mem o (Finset.mem_univ i)
  have he_not_DY : e ∉ DY := fun hmem => he_not_img (hDY_img hmem)
  have hDY_not_dissoc : ¬ (∀ S₁ S₂ : Finset ℤ, S₁ ⊆ insert e DY → S₂ ⊆ insert e DY →
      S₁.sum id = S₂.sum id → S₁ = S₂) := by
    apply h_no_dissoc (insert e DY)
    · exact Finset.insert_subset_insert e hDY_img
    · rw [Finset.card_insert_of_notMem he_not_DY, hDY_card]
  rcases exists_signed_repr_of_not_dissoc he_not_DY hDY_dissoc hDY_not_dissoc with
    ⟨P2, Q2, hP2_sub, hQ2_sub, hPQ2_disj, hsum2⟩
  have hP2_odd : ∀ x ∈ P2, Odd x := by
    intro x hx
    rcases Finset.mem_image.mp (hDY_img (hP2_sub hx)) with ⟨i, _, rfl⟩
    exact ho_odd i
  have hQ2_odd : ∀ x ∈ Q2, Odd x := by
    intro x hx
    rcases Finset.mem_image.mp (hDY_img (hQ2_sub hx)) with ⟨i, _, rfl⟩
    exact ho_odd i
  have hP2_ge : ∀ x ∈ P2, h ≤ x := by
    intro x hx
    rcases Finset.mem_image.mp (hDY_sub (hP2_sub hx)) with ⟨i, hi, rfl⟩
    have hiL : L - 1 ≤ i.val := (Finset.mem_filter.mp hi).2.1
    exact ho_mono.monotone (show ih ≤ i from by simp [Fin.le_def, ih]; omega)
  have hP2_le : ∀ x ∈ P2, x ≤ U := by
    intro x hx
    rcases Finset.mem_image.mp (hDY_sub (hP2_sub hx)) with ⟨i, hi, rfl⟩
    have hiU : i.val < 2 * L - 1 := (Finset.mem_filter.mp hi).2.2
    exact ho_mono.monotone (show i ≤ iU from by simp [Fin.le_def, iU]; omega)
  have hQ2_ge : ∀ x ∈ Q2, h ≤ x := by
    intro x hx
    rcases Finset.mem_image.mp (hDY_sub (hQ2_sub hx)) with ⟨i, hi, rfl⟩
    have hiL : L - 1 ≤ i.val := (Finset.mem_filter.mp hi).2.1
    exact ho_mono.monotone (show ih ≤ i from by simp [Fin.le_def, ih]; omega)
  have hPQ2_card : P2.card + Q2.card ≤ t := by
    calc P2.card + Q2.card = (P2 ∪ Q2).card := (Finset.card_union_of_disjoint hPQ2_disj).symm
    _ ≤ DY.card := Finset.card_le_card (Finset.union_subset hP2_sub hQ2_sub)
    _ = t := hDY_card
  have hP2_mod := sum_odd_mod_two P2 hP2_odd
  have hQ2_mod := sum_odd_mod_two Q2 hQ2_odd
  have hPQ2_parity : ((P2.card : ℤ) + (Q2.card : ℤ)) % 2 = 0 := by
    rcases he_even with ⟨ke, hke⟩
    omega
  have hbound2 : e ≤ ((t : ℤ) - 1) * U - ((t : ℤ) - 1) * ((t : ℤ) - 2) - h := by
    by_cases hp_eq : P2.card = t
    · exfalso
      have hQ2_zero : Q2 = ∅ := Finset.card_eq_zero.mp (by omega)
      rw [hQ2_zero, Finset.sum_empty, add_zero] at hsum2
      have hP2_low := sum_odd_ge_lower P2.card P2 h rfl hP2_odd hP2_ge
      rw [hp_eq] at hP2_low
      nlinarith only [hsum2, hP2_low, hbound1, ht_z]
    · by_cases hp_pred : P2.card = t - 1
      · have hQ2_pos : 1 ≤ Q2.card := by
          rcases ht_even with ⟨kt, hkt⟩
          omega
        have hQ2_ne : Q2.Nonempty := Finset.card_pos.mp (by omega)
        rcases hQ2_ne with ⟨q0, hq0⟩
        have hQ2_sum_ge : h ≤ Q2.sum id := by
          have hrest : 0 ≤ (Q2.erase q0).sum id := by
            apply Finset.sum_nonneg
            intro x hx
            simp only [id_eq]
            have hx_ge := hQ2_ge x (Finset.mem_of_mem_erase hx)
            omega
          have hq0_ge : h ≤ q0 := hQ2_ge q0 hq0
          have hsplit : q0 + (Q2.erase q0).sum id = Q2.sum id := Finset.add_sum_erase Q2 id hq0
          omega
        have hP2_up := sum_odd_le_upper P2.card P2 U rfl hP2_odd hP2_le
        have hcast : (P2.card : ℤ) = (t : ℤ) - 1 := by omega
        rw [hcast] at hP2_up
        nlinarith only [hsum2, hQ2_sum_ge, hP2_up]
      · have hp_le2 : P2.card ≤ t - 2 := by omega
        have hQ2_nonneg : 0 ≤ Q2.sum id := by
          apply Finset.sum_nonneg
          intro x hx
          simp only [id_eq]
          have hx_ge := hQ2_ge x hx
          omega
        have hP2_up := sum_odd_le_upper P2.card P2 U rfl hP2_odd hP2_le
        have hdiff1 : (((t : ℤ) - 2) - (P2.card : ℤ)) * (U - (((t : ℤ) - 2) + (P2.card : ℤ) - 1)) ≥ 0 := by
          apply mul_nonneg <;> omega
        nlinarith only [hsum2, hQ2_nonneg, hP2_up, hdiff1, hU_ge, hL_z]
  -- Combine (1) + t * (2) and U <= M - 2*(N - 2*L + 1)
  have hcomb : ((t : ℤ) + 1) * e ≤ (t : ℤ) * ((t : ℤ) - 1) * (U - ((t : ℤ) - 1)) := by
    nlinarith only [hbound1, hbound2, ht_z]
  have htt_nonneg : 0 ≤ (t : ℤ) * ((t : ℤ) - 1) := by nlinarith only [ht_z]
  nlinarith only [hcomb, htt_nonneg, hM_ge]
